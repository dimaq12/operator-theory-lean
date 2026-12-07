#!/usr/bin/env python3
"""Circular variation in Theorem 1.6 of Lorist-Meyries-Veraar (arXiv:2608.06272) and
upper-triangular block operators (Chalmoukis-Tsikalas-Yakubovich, arXiv:2512.10025, Questions 1, 2, 4).

CPU-only numerical companion to the Lean module
OperatorTheoryNotes/SmallKreissAndSimilarity.lean (sections CircleVariation, LMVAssembly, FoguelBlock).

Notation. theta_j = c_j pi 3^(-B 2^j), c_j = 1 (j odd), 2 (j even) (Lean `lacGrid`; B = 2 is the grid of
LMV), zeta_j = -exp(-i theta_j), xi_j(z) = exp(z zeta_j - |z|), V(z) = sum_j |xi_{j+1}(z) - xi_j(z)|.
Theorem 1.6 gives K_s(T_n) <= 1 + 5 alpha/(1-alpha) sup_z V(z) (Lean `circOp_theorem`, exponential form).

Blocks
  GRID  exact integer check of the phase locking zeta_j^N = -(-1)^j, N = 3^(B 4^n), j <= 2n
        (Lean `circPt_lacGrid_pow`) and of its failure for the grid with all factors pi
        (Lean `circPt_pow_odd_multiple`)
  CERT  the explicit three-point point z of Lean `three_point_lower_bound`: V(z) >= 5/2 for B = 2..6
  VAR   numerical supremum of V over z for B = 2, 3, 4 (grid search + local refinement);
        implied constant C = 5 sup V of the route through Proposition 2.1
  Q2    NUMERICAL probe: N x N strictly upper-triangular Toeplitz matrices (N <= 32) tuned to Kreiss
        constant K in {1.01, 1.05, 1.1}; max_n ||T^n|| against log N. Question 2 stays OPEN.
  FOG   block operators T = [[S*, G], [0, S]] with truncated Hankel G, g_m = (m+1)^(-1-beta),
        beta in {1/3, 1/2, 1}: exact power formula (Lean `blockOp_pow`), Hankel collapse
        offDiag_k = k S*^(k-1) G, the bound ||offDiag_k|| <= ||T^k|| (Lean `norm_offDiag_apply_le`),
        and the sandwich  max_k ||offDiag_k|| <= cond(S_Lyap)  (Lean `blockOp_similarity_lower_bound`
        and `similar_to_contraction_of_pow_norm_le_one`). Question 4 stays OPEN.
"""
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""

import json
import math
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "09_small_kreiss_asymptotics_and_foguel"
RNG = np.random.default_rng(20261208)
T0 = time.time()
RESULTS = {"task": "companion computation",
           "source": "arXiv:2608.06272 Theorem 1.6; arXiv:2512.10025 Questions 1, 2, 4",
           "blocks": {}}
CHECKS = []
NAN_COUNT = 0


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": detail})
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")


def finite(x):
    global NAN_COUNT
    a = np.asarray(x, dtype=complex)
    bad = int(np.sum(~np.isfinite(a)))
    NAN_COUNT += bad
    return bad == 0


def opn(X):
    return float(np.linalg.norm(X, 2))


# ---------------------------------------------------------------- grid helpers
def grid(B, J):
    """theta_1..theta_J as floats (index 0 unused)."""
    th = [0.0]
    for j in range(1, J + 1):
        c = 1.0 if j % 2 == 1 else 2.0
        th.append(c * math.pi * 3.0 ** (-(B * 2 ** j)))
    return np.array(th)


def variation(r, psi, th):
    """V(z) for z = -r e^{i psi}, stable form: xi = exp(-2 r sin^2(u/2) + i r sin u), u = psi - theta."""
    u = psi - th[1:]
    xi = np.exp(-2.0 * r * np.sin(u / 2.0) ** 2 + 1j * r * np.sin(u))
    return float(np.sum(np.abs(np.diff(xi))))


# ================================================================ GRID
def blk_grid():
    rows = []
    ok_lock = True
    ok_fail = True
    for B in (2, 3, 4):
        for n in (1, 2, 3):
            N = 3 ** (B * 4 ** n)
            for j in range(1, 2 * n + 1):
                d = 3 ** (B * 2 ** j)
                M, rem = divmod(N, d)
                c = 1 if j % 2 == 1 else 2
                # exp(-i N theta_j) = exp(-i c pi M) = (-1)^(c M); zeta^N = (-1)^N (-1)^(c M)
                zN = (-1) ** ((N + c * M) % 2)
                ok_lock &= (rem == 0) and (M % 2 == 1) and (zN == -(-1) ** j)
            # all-pi grid: phases (-1)^(N/3^(B 2^j)) are all -1 -> zeta^N all equal
            alt = 0
            for j in range(1, 2 * n):
                p1 = (-1) ** ((N + N // 3 ** (B * 2 ** j)) % 2)
                p2 = (-1) ** ((N + N // 3 ** (B * 2 ** (j + 1))) % 2)
                alt += int(p1 == -p2)
            ok_fail &= alt == 0
            rows.append({"B": B, "n": n, "log3_N": B * 4 ** n, "alternations_all_pi_grid": alt})
    check("GRID phase locking zeta_j^N = -(-1)^j (exact integers, B=2..4, n=1..3)", ok_lock)
    check("GRID all-pi grid has no alternating pair", ok_fail)
    return {"rows": rows}


# ================================================================ CERT
def blk_cert():
    out = {}
    worst = 10.0
    for B in range(2, 7):
        th = grid(B, 3)
        t1, t2, t3 = th[1], th[2], th[3]
        delta, psi = (t2 - t3) / 2.0, (t2 + t3) / 2.0
        r = math.pi / (2.0 * math.sin(delta))
        val = variation(r, psi, th)  # = |xi2 - xi1| + |xi3 - xi2|
        u = psi - th[1:]
        xi = np.exp(-2.0 * r * np.sin(u / 2.0) ** 2 + 1j * r * np.sin(u))
        finite(xi)
        hyp = (0 < t3 < t2) and (t2 <= 2 / math.pi * t1 ** 2 * (1 + 1e-12)) and (t1 <= 1 / 16)
        out[f"B={B}"] = {"V3": val, "abs_xi1": float(abs(xi[0])), "m": float(abs(xi[1])), "hyp": hyp}
        worst = min(worst, val) if hyp else -1.0
    check("CERT three-point value >= 5/2 at the Lean point z (B=2..6)", worst >= 2.5,
          f"min={worst:.6f}")
    return out


# ================================================================ VAR
def sup_variation(B, J=8, n_a=161, n_r=121, n_ref=400):
    th = grid(B, J)
    best = (0.0, None)
    for m in range(1, J - 1):
        s = th[m + 1]
        for a in np.linspace(-1.0, 3.0, n_a):
            psi = a * s
            for lr in np.linspace(-1.0, 4.0, n_r):
                r = 10.0 ** lr / s
                v = variation(r, psi, th)
                if v > best[0]:
                    best = (v, (r, psi))
    # local refinement (random multiplicative steps)
    v0, (r0, p0) = best
    scale_p = max(abs(p0), th[J])
    step = 0.2
    for _ in range(n_ref):
        r1 = r0 * math.exp(step * RNG.normal())
        p1 = p0 + step * scale_p * RNG.normal()
        v1 = variation(r1, p1, th)
        if v1 > v0:
            v0, r0, p0 = v1, r1, p1
        else:
            step *= 0.995
    return v0, r0, p0


def blk_var():
    out = {}
    sups = []
    for B in (2, 3, 4):
        v, r, p = sup_variation(B)
        finite([v, r, p])
        sups.append(v)
        out[f"B={B}"] = {"sup_V": v, "r": r, "psi": p, "implied_C": 5 * v}
        print(f"  VAR B={B}: sup V ~ {v:.6f}, implied C ~ {5 * v:.3f}")
    check("VAR numerical sup V >= 5/2 (consistent with Lean lower bound)", min(sups) >= 2.5,
          f"min sup={min(sups):.4f}")
    check("VAR numerical sup V <= 10 (consistent with the paper's upper bound)", max(sups) <= 10,
          f"max sup={max(sups):.4f}")
    check("VAR constant below 2.2 is not attained (sup V > 2.2 for all B)", min(sups) > 2.2)
    check("VAR sup V does not decrease to 2 as B grows (spread < 0.2)", max(sups) - min(sups) < 0.2,
          f"spread={max(sups) - min(sups):.4f}")
    return out


# ================================================================ Q2
def kreiss_const(T, rgrid):
    N = T.shape[0]
    I = np.eye(N)
    best = 0.0
    for r in rgrid:
        s = np.linalg.svd(r * I - T, compute_uv=False)[-1]
        best = max(best, (r - 1.0) / s)
    return best


def blk_q2():
    out = {}
    rgrid = 1.0 + np.logspace(-3, 2, 120)
    ok = True
    for N in (8, 16, 32):
        J = np.diag(np.ones(N - 1), 1)
        fams = {"jordan": J, "toeplitz_1/k": sum(np.linalg.matrix_power(J, k) / k for k in range(1, N))}
        for name, base in fams.items():
            for K in (1.01, 1.05, 1.1):
                lo, hi = 0.0, 2.0
                for _ in range(40):
                    mid = (lo + hi) / 2
                    if kreiss_const(mid * base, rgrid) <= K:
                        lo = mid
                    else:
                        hi = mid
                T = lo * base
                Kc = kreiss_const(T, rgrid)
                pows = []
                P = np.eye(N)
                for _ in range(1, N + 1):
                    P = P @ T
                    pows.append(opn(P))
                finite(pows)
                mx = max(pows)
                ok &= (Kc <= K + 1e-9) and (mx <= math.e * K * N)
                out[f"N={N},{name},K={K}"] = {"eps": lo, "kreiss": Kc, "max_pow": mx, "log_N": math.log(N)}
    check("Q2 NUMERICAL tuned matrices respect Kreiss-Spijker  max ||T^n|| <= e K N", ok)
    out["status"] = "OPEN (numerical probe only; says nothing about a uniform delta)"
    return out


# ================================================================ FOG
def block_data(M, beta):
    S = np.diag(np.ones(M - 1), -1)          # forward shift
    Ss = S.T                                 # backward shift
    g = np.array([(m + 1.0) ** (-1.0 - beta) for m in range(M)])
    G = np.array([[g[i + j] if i + j < M else 0.0 for j in range(M)] for i in range(M)])
    T = np.block([[Ss, G], [np.zeros((M, M)), S]])
    return S, Ss, G, T


def blk_fog():
    out = {}
    ok_pow = ok_hank = ok_dom = ok_sand = True
    for beta in (1 / 3, 1 / 2, 1.0):
        M = 160
        S, Ss, G, T = block_data(M, beta)
        P = np.eye(2 * M)
        offs, tn = [], []
        res_pow = res_hank = 0.0
        for k in range(1, 121):
            P = P @ T
            off = sum(np.linalg.matrix_power(Ss, k - 1 - j) @ G @ np.linalg.matrix_power(S, j)
                      for j in range(k)) if k <= 24 else None
            off_h = k * np.linalg.matrix_power(Ss, k - 1) @ G
            if off is not None:
                res_pow = max(res_pow, float(np.max(np.abs(P[:M, M:] - off))))
                res_hank = max(res_hank, float(np.max(np.abs(off - off_h))))
            else:
                res_pow = max(res_pow, float(np.max(np.abs(P[:M, M:] - off_h))))
            offs.append(opn(off_h))
            tn.append(opn(P))
        finite(offs + tn)
        ok_pow &= res_pow < 1e-9
        ok_hank &= res_hank < 1e-9
        ok_dom &= all(o <= t * (1 + 1e-10) for o, t in zip(offs, tn))
        # growth of ||offDiag_k|| = k ||S*^(k-1) G|| on a large truncation (rows k-1.. of G)
        Mb = 1200
        gb = np.array([(m + 1.0) ** (-1.0 - beta) for m in range(2 * Mb + 400)])
        kk = np.unique(np.geomspace(8, 300, 10).astype(int))
        big = []
        for k in kk:
            idx = np.arange(k - 1, k - 1 + Mb)
            Gk = gb[idx[:, None] + np.arange(Mb)[None, :]]
            big.append(k * opn(Gk))
        finite(big)
        slope = float(np.polyfit(np.log(kk), np.log(np.array(big)), 1)[0])
        # sandwich on a small truncation: lower bound <= cond of the Lyapunov similarity
        m = 40
        _, _, _, Tm = block_data(m, beta)
        Q = np.zeros((2 * m, 2 * m))
        Pk = np.eye(2 * m)
        for _ in range(2 * m):
            Q += Pk.T @ Pk
            Pk = Pk @ Tm
        ev = np.linalg.eigvalsh(Q)
        cond = float(math.sqrt(ev[-1] / ev[0]))
        Sh = np.linalg.cholesky(Q).T  # Q = Sh^T Sh, ||Sh x||^2 = q(x)
        contr = opn(Sh @ Tm @ np.linalg.inv(Sh))
        lower = 0.0
        Pk = np.eye(2 * m)
        for _ in range(2 * m):
            Pk = Pk @ Tm
            lower = max(lower, opn(Pk[:m, m:]))
        ok_sand &= (lower <= cond * (1 + 1e-9)) and contr <= 1 + 1e-9
        out[f"beta={beta:.4f}"] = {"M": M, "power_formula_residual": res_pow,
                                   "hankel_collapse_residual": res_hank,
                                   "max_offdiag_k<=120": max(offs), "max_power_k<=120": max(tn),
                                   "growth_exponent_offdiag_large_truncation": slope,
                                   "k_values": kk.tolist(), "offdiag_norms_large_truncation": big,
                                   "sandwich_m": m, "similarity_lower_bound": lower,
                                   "lyapunov_cond_upper_bound": cond, "lyapunov_contraction_norm": contr}
        print(f"  FOG beta={beta:.3f}: max offdiag(M=160)={max(offs):.4f}, growth exponent={slope:.3f}, "
              f"sandwich {lower:.4f} <= {cond:.4f}")
    check("FOG exact power formula (offDiag_k = sum_j S*^(k-1-j) G S^j), k <= 120", ok_pow)
    check("FOG Hankel collapse offDiag_k = k S*^(k-1) G", ok_hank)
    check("FOG ||offDiag_k|| <= ||T^k|| (all k, beta)", ok_dom)
    check("FOG sandwich max_k ||offDiag_k|| <= cond(S_Lyap), ||S T S^-1|| <= 1", ok_sand)
    out["status"] = "Question 4 OPEN (finite truncations are always similar to contractions)"
    return out


def main():
    RESULTS["blocks"]["GRID"] = blk_grid()
    RESULTS["blocks"]["CERT"] = blk_cert()
    RESULTS["blocks"]["VAR"] = blk_var()
    RESULTS["blocks"]["Q2"] = blk_q2()
    RESULTS["blocks"]["FOG"] = blk_fog()
    RESULTS["checks"] = CHECKS
    RESULTS["nan_count"] = NAN_COUNT
    RESULTS["runtime_s"] = time.time() - T0
    npass = sum(c["pass"] for c in CHECKS)
    ok = npass == len(CHECKS) and NAN_COUNT == 0
    RESULTS["status"] = "PASS" if ok else "FAIL"
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(RESULTS, f, indent=2, default=str)
    L = RESULTS["blocks"]
    lines = [
        "# Circular variation in LMV Theorem 1.6 and upper-triangular block operators: numerical companion",
        "",
        "- three-point values at the Lean point (B=2..6): "
        + ", ".join(f"{k}: {v['V3']:.4f}" for k, v in L["CERT"].items()),
        "- numerical sup of the circular variation: "
        + ", ".join(f"{k}: {v['sup_V']:.4f} (C = {v['implied_C']:.2f})" for k, v in L["VAR"].items()),
        "- Lean lower bound: sup V >= 5/2 for every B >= 2, so C = 5 sup V >= 12.5 on this route;"
        " a constant below 2.2 for sup V (C = 11) is impossible.",
        "- block operators: " + ", ".join(
            f"{k}: max offDiag {v['max_offdiag_k<=120']:.3f}, growth exponent {v['growth_exponent_offdiag_large_truncation']:.3f}"
            for k, v in L["FOG"].items() if k.startswith("beta")),
        "",
        "Status: Question 1 is answered by LMV Theorem 1.6 (strong Kreiss form, alpha(K) = (K-1)/(K-1+C));"
        " Questions 2 and 4 remain OPEN. The Q2 block is a numerical probe only.",
        "",
        "## Checks",
    ]
    for c in CHECKS:
        lines.append(f"- [{'x' if c['pass'] else ' '}] {c['name']} {c['detail']}")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{'PASS' if ok else 'FAIL'}: {npass}/{len(CHECKS)} checks, NaN={NAN_COUNT}, "
          f"runtime={RESULTS['runtime_s']:.1f}s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
