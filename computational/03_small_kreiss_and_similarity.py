#!/usr/bin/env python3
"""Chalmoukis–Tsikalas–Yakubovich, arXiv:2512.10025, Section 6, Questions 6.2, 6.3, 6.4.

CPU-only numerical bench accompanying the Lean module
OperatorTheoryNotes/SmallKreissAndSimilarity.lean.

Blocks
  Q4A  exact Lyapunov similarity  ||T^N|| <= 1  =>  S = (sum_{j<N} T^j* T^j)^{1/2},  ||S T S^-1|| <= 1
  Q4D  norm-only diagonal Lyapunov certificate: algebraic identity (requires w_inf = 0)
  Q4B  Pisier threshold: limsup b_k^2 log k = inf  =>  sum b_k^2/k = inf (paper Theorem 1.4 then applies);
       the converse fails (b_k^2 = 1/(log k loglog k)); open regime of Q4 = {sum b_k^2/k < inf};
       telescoping check of the paper's Foguel-Hankel coefficients
  K1   endpoint K = 1  <=>  numerical radius <= 1;  sup_n ||A^n|| <= 2;  A = [[0,2],[0,0]] sharp
  Q2   small-Kreiss local search: empirical LOWER bounds for P(N, 1+eps), N <= 8 (says nothing on delta)
  Q3   (a) paper's Thm resolvcounter counterexample is a block-graded shift: e^{i th}-rotation invariant spectrum,
           so sigma(Y) contains the whole circle (not {1});
       (b) Foguel-Hankel F of Theorem 1.4: every |lambda|<1 is an eigenvalue, so sigma(F) = closed disk;
       (c) Abel lemma: b_n -> 0 gives eps(x) -> 0;
       (d) Neumann-series bound with growing psi(n) gives NO eps(x) -> 0 (tower heuristic proves nothing).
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
from scipy.linalg import sqrtm
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "03_small_kreiss_and_similarity"
RNG = np.random.default_rng(20261207)
T0 = time.time()
RESULTS = {"task": "companion computation", "source": "arXiv:2512.10025 Sec. 6; arXiv:2608.06272", "blocks": {}}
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


def opn(A):
    return float(np.linalg.norm(A, 2))


# ---------------------------------------------------------------- Kreiss constant
def kreiss_grid(A, nr=48, nth=128, rmin=1e-4, rmax=1e3):
    n = A.shape[0]
    rs = 1.0 + np.logspace(math.log10(rmin), math.log10(rmax), nr)
    th = np.linspace(0, 2 * np.pi, nth, endpoint=False)
    Z = (rs[:, None] * np.exp(1j * th)[None, :]).ravel()
    M = Z[:, None, None] * np.eye(n)[None] - A[None]
    smin = np.linalg.svd(M, compute_uv=False)[:, -1]
    vals = (np.abs(Z) - 1.0) / smin
    k = int(np.argmax(vals))
    return float(vals[k]), Z[k]


def kreiss(A, refine=True):
    """K(A) = sup_{|z|>1} (|z|-1) ||(z-A)^{-1}||  (grid + local refinement; a lower estimate of the sup)."""
    K, z0 = kreiss_grid(A)
    if not refine:
        return K
    n = A.shape[0]

    def f(p):
        lr, t = p
        r = 1.0 + math.exp(lr)
        z = r * np.exp(1j * t)
        s = np.linalg.svd(z * np.eye(n) - A, compute_uv=False)[-1]
        return -(r - 1.0) / s

    best = K
    p0 = [math.log(abs(z0) - 1.0), float(np.angle(z0))]
    res = minimize(f, p0, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 400})
    best = max(best, -res.fun)
    return float(best)


def numrad(A, nth=720):
    th = np.linspace(0, 2 * np.pi, nth, endpoint=False)
    w = 0.0
    for t in th:
        H = (np.exp(1j * t) * A + np.exp(-1j * t) * A.conj().T) / 2
        w = max(w, float(np.linalg.eigvalsh(H)[-1]))
    return w


def power_sup(A, nmax=400):
    P = np.eye(A.shape[0], dtype=complex)
    best = 1.0
    for _ in range(nmax):
        P = P @ A
        best = max(best, opn(P))
        if opn(P) < 1e-14:
            break
    return best


# ================================================================ Q4A
def block_q4a():
    rows = []
    worst_contr, worst_cond_ratio, worst_id = 0.0, 0.0, 0.0
    for trial in range(60):
        d = int(RNG.integers(3, 13))
        N = int(RNG.integers(1, d + 3))
        if trial % 2 == 0:
            A = np.triu(RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d)), 1) * RNG.uniform(0.5, 3)
        else:
            A = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        AN = np.linalg.matrix_power(A, N)
        nAN = opn(AN)
        T = A / (nAN ** (1.0 / N)) if nAN > 1e-12 else A
        TN = np.linalg.matrix_power(T, N)
        Ps = [np.linalg.matrix_power(T, j) for j in range(N)]
        P = sum(Q.conj().T @ Q for Q in Ps)
        S = sqrtm(P)
        S = (S + S.conj().T) / 2
        Si = np.linalg.inv(S)
        contr = opn(S @ T @ Si)
        cond = opn(S) * opn(Si)
        bound = math.sqrt(sum(opn(Q) ** 2 for Q in Ps))
        x = RNG.normal(size=d) + 1j * RNG.normal(size=d)
        q = lambda v: sum(np.linalg.norm(Q @ v) ** 2 for Q in Ps)
        ident = abs(q(T @ x) + np.linalg.norm(x) ** 2 - q(x) - np.linalg.norm(TN @ x) ** 2) / (1 + q(x))
        finite([contr, cond, bound, ident])
        worst_contr = max(worst_contr, contr)
        worst_cond_ratio = max(worst_cond_ratio, cond / bound)
        worst_id = max(worst_id, ident)
        rows.append({"d": d, "N": N, "normT": opn(T), "normTN": opn(TN), "normSTSinv": contr,
                     "cond": cond, "bound": bound})
    maxnormT = max(r["normT"] for r in rows)
    check("Q4A ||S T S^-1|| <= 1 (60 trials)", worst_contr <= 1 + 1e-8, f"max={worst_contr:.12f}")
    check("Q4A cond(S) <= sqrt(sum ||T^j||^2)", worst_cond_ratio <= 1 + 1e-8, f"max ratio={worst_cond_ratio:.6f}")
    check("Q4A Lyapunov identity q(Tx)+|x|^2 = q(x)+|T^N x|^2", worst_id < 1e-10, f"max rel err={worst_id:.2e}")
    check("Q4A nontrivial (some ||T|| > 1)", maxnormT > 1.5, f"max ||T||={maxnormT:.3f}")
    RESULTS["blocks"]["Q4A_lyapunov_similarity"] = {
        "max_norm_STSinv": worst_contr, "max_cond_over_bound": worst_cond_ratio,
        "max_identity_rel_err": worst_id, "max_normT": maxnormT, "samples": rows[:8]}


# ================================================================ Q4D
def block_q4d():
    J = 4000
    w = 0.5 ** np.arange(J + 1)
    b = 0.1 / np.arange(1, J + 1)
    lhs = np.sum((w[:-1] - w[1:]) * (1 + b) ** 2)
    rhs = w[0] + np.sum((w[:-1] - w[1:]) * (2 * b + b ** 2))
    worst = w[0] - lhs  # worst-case lower bound for q_w(x)-q_w(Tx) from norm bounds alone (|x|=1)
    finite([lhs, rhs, worst])
    check("Q4D identity sum (w_{j-1}-w_j)(1+b_j)^2 = w_0 + sum (w_{j-1}-w_j)(2b_j+b_j^2) (w_inf=0)",
          abs(lhs - rhs) < 1e-12, f"diff={abs(lhs-rhs):.1e}")
    check("Q4D norm-only certificate is negative (inconclusive, not a disproof)", worst < 0, f"{worst:.6f}")
    RESULTS["blocks"]["Q4D_diagonal_weights"] = {
        "w": "2^-j", "b": "0.1/j", "w0_minus_worstcase": worst,
        "note": "Only shows that the bounds ||T^j x|| <= (1+b_j)||x|| alone cannot certify q_w(Tx) <= q_w(x); "
                "it does NOT show q_w fails for an actual T (for a contraction it never fails)."}


# ================================================================ Q4B
def block_q4b():
    K = 10 ** 7
    k = np.arange(3, K + 1, dtype=float)
    L = np.log(k)
    LL = np.log(np.log(k + 10.0))
    seqs = {
        "(log k)^(-1/2+0.05)": L ** (-0.45),
        "(log k)^(-1/2)": L ** (-0.5),
        "(log k loglog k)^(-1/2)": (L * LL) ** (-0.5),
        "(log k)^(-1/2-0.05)": L ** (-0.55),
        "(log k)^(-1)": 1.0 / L,
        "1/k": 1.0 / k,
    }
    out = {}
    for name, b in seqs.items():
        terms = b ** 2 / k
        cs = np.cumsum(terms)
        s_half = float(cs[K // 100 - 3])
        s_full = float(cs[-1])
        bl = b ** 2 * L
        finite([s_full, bl[-1]])
        out[name] = {"partial_1e5": s_half, "partial_1e7": s_full, "growth_1e5_to_1e7": s_full - s_half,
                     "b2logk_at_1e7": float(bl[-1]), "b2logk_at_1e5": float(bl[K // 100 - 3])}
    # analytic classification (integral test):
    cls = {"(log k)^(-1/2+0.05)": ("diverges", "inf"), "(log k)^(-1/2)": ("diverges", "bounded"),
           "(log k loglog k)^(-1/2)": ("diverges", "->0"), "(log k)^(-1/2-0.05)": ("converges", "->0"),
           "(log k)^(-1)": ("converges", "->0"), "1/k": ("converges", "->0")}
    for name in out:
        out[name]["sum_b2_over_k (integral test)"] = cls[name][0]
        out[name]["b2_log_k"] = cls[name][1]
    # converse-failure witness: diverging series while b^2 log k -> 0
    w = out["(log k loglog k)^(-1/2)"]
    check("Q4B converse fails: sum diverges (growth) while b^2 log k decreases",
          w["growth_1e5_to_1e7"] > 0.05 and w["b2logk_at_1e7"] < w["b2logk_at_1e5"],
          f"growth={w['growth_1e5_to_1e7']:.4f}, b2logk 1e5->1e7: {w['b2logk_at_1e5']:.4f}->{w['b2logk_at_1e7']:.4f}")
    # lemma check on the unbounded case: partial sum >= b_K^2 log K
    b = L ** (-0.45)
    cs = np.cumsum(b ** 2 / k)
    idx = np.array([10 ** p for p in range(2, 8)]) - 3
    # k runs from 3, so cs[idx] = sum_{k=3}^{K} b_k^2/k with K = k[idx]; antitone b and
    # sum_{k=3}^{K} 1/k >= log((K+1)/3) give the bound exactly, with no slack.
    lhs, rhs = cs[idx], b[idx] ** 2 * (L[idx] - math.log(3))
    lemma_ok = bool(np.all(lhs >= rhs))
    RESULTS.setdefault("blocks", {}).setdefault("Q4B_lemma_margin", {})["min_lhs_minus_rhs"] = float(np.min(lhs - rhs))
    check("Q4B lemma sum_{k<=K} b_k^2/k >= b_K^2 (log K - log 3) [antitone b]", lemma_ok)
    # paper's Foguel-Hankel telescoping: |a_n|^2 = beta_{n+1}/(n+1)^2 - beta_{n+2}/(n+2)^2
    M = 2 * 10 ** 6
    res = {}
    for bname, beta in {"1/log(n+1)": lambda n: 1.0 / np.log(n + 1.0),
                        "1/log(n+1)^2": lambda n: 1.0 / np.log(n + 1.0) ** 2}.items():
        n = np.arange(0, M, dtype=float)
        a2 = beta(n + 1) / (n + 1) ** 2 - beta(n + 2) / (n + 2) ** 2
        tail = np.cumsum(a2[::-1])[::-1]  # sum_{k>=n}
        nn = np.arange(2, 2000)
        tel = nn.astype(float) ** 2 * (tail[nn - 1] + beta(float(M) + 1) / (M + 1.0) ** 2)
        err = float(np.max(np.abs(tel - beta(nn.astype(float))) / beta(nn.astype(float))))
        car = np.cumsum((n + 1) ** 2 * a2)
        res[bname] = {"telescoping_rel_err": err, "sum_(k+1)^2|a_k|^2 at 1e4": float(car[10 ** 4]),
                      "at 2e6": float(car[-1])}
        finite([err, car[-1]])
    check("Q4B Foguel-Hankel telescoping n^2 sum_{k>=n-1}|a_k|^2 = beta_n", max(r["telescoping_rel_err"] for r in res.values()) < 1e-6)
    RESULTS["blocks"]["Q4B_pisier_threshold"] = {"sequences": out, "foguel_hankel": res,
        "conclusion": "Paper Theorem 1.4 (beta=b^2) excludes every antitone b_k->0 with sum b_k^2/k = inf; "
                      "this includes all b with limsup b_k sqrt(log k) = inf (Lean lemma) and strictly more "
                      "(e.g. (log k loglog k)^(-1/2)). Q4 remains open exactly for sum b_k^2/k < inf."}


# ================================================================ K = 1 endpoint
def block_k1():
    rows = {}
    for a in [1.0, 2.0, 2.02, 2.2, 3.0]:
        A = np.array([[0, a], [0, 0]], dtype=complex)
        K = kreiss(A)
        rows[str(a)] = {"kreiss": K, "numrad": numrad(A), "sup_pow": power_sup(A)}
        finite([K])
    check("K1 A=[[0,2],[0,0]] has Kreiss constant 1", abs(rows["2.0"]["kreiss"] - 1) < 1e-6,
          f"K={rows['2.0']['kreiss']:.9f}, ||A||=2")
    check("K1 a=2.02 exceeds Kreiss 1", rows["2.02"]["kreiss"] > 1 + 1e-6, f"K={rows['2.02']['kreiss']:.6f}")
    # exact algebra: (r-1)(1+sqrt(1+r^2)) <= r^2  <=>  slack r^2 >= 0
    r = 1 + np.logspace(-6, 4, 2000)
    slack = r ** 2 - (r - 1) * (1 + np.sqrt(1 + r ** 2))
    check("K1 exact inequality (r-1)(1+sqrt(1+r^2)) <= r^2", bool(np.all(slack >= -1e-9)))
    # random matrices normalized to numerical radius 1
    worstK, worstP = 0.0, 0.0
    for t in range(40):
        d = int(RNG.integers(2, 7))
        A = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        if t % 2:
            A = np.triu(A, 1)
        A = A / numrad(A)
        worstK = max(worstK, kreiss(A))
        worstP = max(worstP, power_sup(A, 200))
    finite([worstK, worstP])
    check("K1 w(A)=1 => Kreiss <= 1 (40 random)", worstK <= 1 + 1e-5, f"max K={worstK:.7f}")
    check("K1 w(A)=1 => sup_n ||A^n|| <= 2 (Berger+polarization)", worstP <= 2 + 1e-6, f"max={worstP:.6f}")
    RESULTS["blocks"]["K1_endpoint"] = {"nilpotent": rows, "random_max_kreiss": worstK, "random_max_pow": worstP,
        "theorem": "K(A)=1 <=> w(A)<=1 (Lean); ||A||<=2w(A) (Lean); Berger w(A^n)<=w(A)^n (cited) => "
                   "P(N,1)=2 for N>=2, P(1,1)=1; sharp example [[0,2],[0,0]] (Lean)."}


# ================================================================ Q2 local search
def block_q2():
    eps_list = [0.01, 0.02, 0.05, 0.1]
    Ns = [2, 3, 4, 6, 8]
    table = {}
    budget = 70
    for eps in eps_list:
        table[str(eps)] = {}
        for N in Ns:
            best = 1.0
            bestK = None
            # seed: nilpotent shift scaled to numerical radius 1 (K = 1), then grow
            S = np.diag(np.ones(N - 1), 1).astype(complex)
            cur = S / numrad(S)
            # scale up until K hits 1+eps (bisection on t)
            lo, hi = 1.0, 3.0
            for _ in range(25):
                mid = (lo + hi) / 2
                if kreiss(mid * cur, refine=False) <= 1 + eps:
                    lo = mid
                else:
                    hi = mid
            cur = lo * cur
            bestK = kreiss(cur)
            while bestK > 1 + eps:
                cur = cur * 0.999
                bestK = kreiss(cur)
            best = power_sup(cur)
            for it in range(budget):
                step = 0.15 * (0.97 ** it)
                C = cur + step * np.triu(RNG.normal(size=(N, N)) + 1j * RNG.normal(size=(N, N)), 1) * np.abs(cur).max()
                Kc = kreiss(C, refine=False)
                if Kc > 1 + eps:
                    C = C * ((1 + eps) / Kc) ** 0.5
                    Kc = kreiss(C, refine=False)
                if Kc <= 1 + eps:
                    p = power_sup(C)
                    if p > best:
                        Kr = kreiss(C)
                        if Kr <= 1 + eps + 1e-6:
                            best, cur, bestK = p, C, Kr
            finite([best, bestK])
            table[str(eps)][str(N)] = {"lower_bound_P": best, "kreiss_verified": bestK}
        Ps = [table[str(eps)][str(N)]["lower_bound_P"] for N in Ns]
        slope = float(np.polyfit(np.log(Ns), np.log(Ps), 1)[0])
        table[str(eps)]["loglog_slope_N2to8"] = slope
        print(f"  Q2 eps={eps}: P_lower={['%.4f' % p for p in Ps]} slope={slope:.4f}")
    allok = all(table[str(e)][str(N)]["kreiss_verified"] <= 1 + e + 1e-6 for e in eps_list for N in Ns)
    check("Q2 all search outputs satisfy K <= 1+eps (refined)", allok)
    check("Q2 lower bounds exceed endpoint value 2 for eps>0 somewhere",
          any(table[str(e)][str(N)]["lower_bound_P"] > 2 for e in eps_list for N in Ns))
    RESULTS["blocks"]["Q2_small_kreiss_search"] = {"table": table,
        "caveat": "Empirical lower bounds only, N<=8, local search; no information on a universal delta. "
                  "Known: LMV (2608.06272) d^{alpha_K}, alpha_K=(K-1)/(C+K-1) -> 0; Q2 open."}


# ================================================================ Q3
def block_q3():
    # (a) block-graded backward shift with matrix weights (as T_{m,c} truncations): rotation covariance
    m, N = 4, 30
    W = [RNG.normal(size=(m, m)) + 1j * RNG.normal(size=(m, m)) for _ in range(N - 1)]
    X = np.zeros((m * N, m * N), dtype=complex)
    for k in range(N - 1):
        X[k * m:(k + 1) * m, (k + 1) * m:(k + 2) * m] = W[k]
    worst = 0.0
    for th in np.linspace(0.1, 6.0, 9):
        D = np.kron(np.diag(np.exp(-1j * th * np.arange(N))), np.eye(m))
        worst = max(worst, opn(D @ X @ np.linalg.inv(D) - np.exp(1j * th) * X))
    check("Q3a block shift: D X D^-1 = e^{i th} X  => sigma rotation-invariant, hence sigma(Y) contains T",
          worst < 1e-10, f"residual={worst:.1e}")
    # (b) backward shift eigenvectors (Foguel-Hankel F: (k,0) eigenvector of F for S_K^* k = lambda k)
    L = 4000
    res = []
    for lam in [0.3, 0.9 * np.exp(1j), 0.99, -0.995]:
        v = lam ** np.arange(L)
        Sv = np.concatenate([v[1:], [0]])
        res.append(float(np.linalg.norm(Sv - lam * v) / np.linalg.norm(v)))
    finite(res)
    check("Q3b backward shift: S* v_lambda = lambda v_lambda (|lambda|<1) => sigma(F) = closed disk",
          max(res) < 1e-6, f"max trunc residual={max(res):.1e}")
    # (c) Abel lemma: b_n = 1/sqrt(log(n+2))
    xs = [1e-1, 1e-2, 1e-3, 1e-4, 1e-5]
    eps_c = []
    for x in xs:
        n = np.arange(0, int(60 / x))
        eps_c.append(float(x * np.sum((1 / np.sqrt(np.log(n + 2.0))) * (1 + x) ** (-(n + 1.0)))))
    finite(eps_c)
    check("Q3c Abel excess eps(x) decreasing to 0 for b_n=(log n)^-1/2",
          all(eps_c[i + 1] < eps_c[i] for i in range(len(xs) - 1)), f"{['%.4f' % e for e in eps_c]}")
    # (d) growing psi: Neumann bound x*sum psi(n)(1+x)^{-n-1} - 1 does NOT go to 0
    eps_d = []
    for x in xs:
        n = np.arange(0, int(60 / x))
        psi = np.log(np.log(n + np.e ** np.e))
        eps_d.append(float(x * np.sum(psi * (1 + x) ** (-(n + 1.0))) - 1.0))
    finite(eps_d)
    check("Q3d Neumann-series excess increases for psi=loglog (tower heuristic gives no eps->0)",
          all(eps_d[i + 1] > eps_d[i] for i in range(len(xs) - 1)), f"{['%.4f' % e for e in eps_d]}")
    RESULTS["blocks"]["Q3"] = {"rotation_residual": worst, "shift_eigen_residuals": res,
                               "abel_eps": dict(zip(map(str, xs), eps_c)), "neumann_excess_loglog": dict(zip(map(str, xs), eps_d)),
                               "conclusion": "Paper's Thm (eps-resolvent, non-power-bounded) example has sigma(Y) ⊇ T; "
                                             "Foguel-Hankel F has sigma(F) = closed disk. Neither has sigma ∩ T = {1}. "
                                             "Slowly growing ||T^n|| does not by itself give eps(0+)=0 (the Neumann bound "
                                             "diverges). Q3 remains open in both forms."}


def main():
    for blk in (block_q4a, block_q4d, block_q4b, block_k1, block_q2, block_q3):
        t = time.time()
        blk()
        print(f"  ({blk.__name__}: {time.time()-t:.1f}s)")
    npass = sum(c["pass"] for c in CHECKS)
    ok = npass == len(CHECKS) and NAN_COUNT == 0
    RESULTS["checks"] = CHECKS
    RESULTS["nan_count"] = NAN_COUNT
    RESULTS["runtime_s"] = time.time() - T0
    RESULTS["status"] = {
        "Q2": "OPEN (not resolved). Endpoint K=1: P(N,1)=2 (N>=2) proved modulo Berger (cited).",
        "Q3": "OPEN (not resolved). A tower-horocycle disproof does not work: power growth bounds give no eps->0; "
              "known examples have sigma ∩ T = T.",
        "Q4": "OPEN (not resolved). Proved: ||T^N||<=1 => similar to contraction (Lean, explicit S). "
              "Negative answer known for all antitone b with sum b_k^2/k = inf (paper Theorem 1.4), "
              "covering limsup b_k sqrt(log k) = inf (Lean lemma). Open: sum b_k^2/k < inf.",
    }
    RESULTS["all_pass"] = bool(ok)
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(RESULTS, f, indent=2, default=str)
    write_report(npass, ok)
    print(f"{'PASS' if ok else 'FAIL'}: {npass}/{len(CHECKS)} checks, NaN={NAN_COUNT}, runtime={RESULTS['runtime_s']:.1f}s")
    return 0 if ok else 1


def write_report(npass, ok):
    B = RESULTS["blocks"]
    q2 = B["Q2_small_kreiss_search"]["table"]
    lines = [
        f"# {STEM} — report",
        "",
        "Source: Chalmoukis–Tsikalas–Yakubovich, arXiv:2512.10025, §6 (Questions 6.2, 6.3, 6.4, referred to below as Q2, Q3, Q4); Lorist–Meyries–Veraar, arXiv:2608.06272.",
        f"Lean: `OperatorTheoryNotes/SmallKreissAndSimilarity.lean` (standard axioms).",
        "",
        f"**Result: {'PASS' if ok else 'FAIL'} — {npass}/{len(CHECKS)} checks, NaN = {NAN_COUNT}, runtime {RESULTS['runtime_s']:.1f} s.**",
        "",
        "## Status of the questions (none is resolved)",
        "",
        f"- **Q2:** {RESULTS['status']['Q2']}",
        f"- **Q3:** {RESULTS['status']['Q3']}",
        f"- **Q4:** {RESULTS['status']['Q4']}",
        "",
        "## Q4 (A) Lyapunov similarity",
        f"60 random `T` with `‖T^N‖ = 1` (max `‖T‖` = {B['Q4A_lyapunov_similarity']['max_normT']:.2f}): "
        f"max `‖STS⁻¹‖` = {B['Q4A_lyapunov_similarity']['max_norm_STSinv']:.12f}, "
        f"max cond/bound = {B['Q4A_lyapunov_similarity']['max_cond_over_bound']:.4f}.",
        "Lean: `similar_to_contraction_of_pow_norm_le_one` (S via CFC square root, `IsUnit`, all bounds).",
        "",
        "## Q4 (diagonal weights) — restated",
        "The statement 'any diagonal weight fails whenever b_k>0' is false as stated (for a contraction it never fails). "
        "True statement: the norm bounds `‖T^j x‖ ≤ (1+b_j)‖x‖` alone cannot certify `q_w(Tx) ≤ q_w(x)`; the displayed identity needs `w_∞ = 0`. "
        f"Example `w_j=2^-j, b_j=0.1/j`: worst case `w_0 − Σ(w_(j-1)−w_j)(1+b_j)²` = {B['Q4D_diagonal_weights']['w0_minus_worstcase']:.5f} < 0.",
        "",
        "## Q4 (B) Pisier threshold — restated",
        "Theorem 1.4 of the paper (Introduction) already gives non-similarity for every antitone `b_k → 0` with `Σ b_k²/k = ∞` (take `β = b²`). "
        "Lean `not_summable_of_unbounded_sq_log`: unbounded `b_K² log K` ⟹ `Σ b_k²/k = ∞`, so the case `limsup b_k√log k = ∞` "
        "case is contained in the paper's theorem; the converse fails (`b_k² = 1/(log k loglog k)`). "
        "The `(log k)^(-1/2)` scale is not the threshold; the boundary of what is known is `Σ b_k²/k < ∞` "
        "(within the paper's Foguel–Hankel family, with Lemma 5.2(ii) two-sided, non-similarity ⟺ Σβ_n/n = ∞, so that family cannot reach the open regime).",
        "",
        "| b_k | Σ b_k²/k | b_k² log k |",
        "|---|---|---|",
    ]
    for name, v in B["Q4B_pisier_threshold"]["sequences"].items():
        lines.append(f"| {name} | {v['sum_b2_over_k (integral test)']} (partial 1e7: {v['partial_1e7']:.3f}) | {v['b2_log_k']} |")
    k1 = B["K1_endpoint"]
    lines += [
        "",
        "## Endpoint K = 1 (Q2 context)",
        f"`K([[0,2],[0,0]])` = {k1['nilpotent']['2.0']['kreiss']:.9f}, `‖A‖ = 2`; `K([[0,2.02],[0,0]])` = {k1['nilpotent']['2.02']['kreiss']:.6f}. "
        f"40 random `w(A)=1`: max K = {k1['random_max_kreiss']:.7f}, max `sup_n‖A^n‖` = {k1['random_max_pow']:.5f}.",
        "Lean: `numRadius_le_one_of_kreiss_one`, `kreiss_one_of_numRadius_le_one`, `norm_apply_le_two_of_numRadius_le_one`, "
        "`kreiss_one_nilpotent_example`. With Berger's power inequality (cited, not formalized): `P(N,1) = 2` for `N ≥ 2`.",
        "This does not bear on Q2 (Q2 concerns fixed `K > 1`; LMV gives `α_K → 0`).",
        "",
        "## Q2 small-Kreiss local search (empirical lower bounds for P(N,1+ε), N = 2,3,4,6,8)",
        "",
        "| ε | N=2 | N=3 | N=4 | N=6 | N=8 | log-log slope |",
        "|---|---|---|---|---|---|---|",
    ]
    for e, row in q2.items():
        lines.append(f"| {e} | " + " | ".join(f"{row[str(N)]['lower_bound_P']:.4f}" for N in [2, 3, 4, 6, 8])
                     + f" | {row['loglog_slope_N2to8']:.3f} |")
    lines += [
        "",
        "Caveat: tiny N, local search, lower bounds only; no evidence for or against a universal δ. "
        "Macaev dyadic bound and Nikolski exponent: not addressed.",
        "",
        "## Q3",
        "- The paper's eps-resolvent counterexample `Y = ⊕ X_{1,N}(c_N)` is a block-graded backward shift: "
        "`D_θ Y D_θ⁻¹ = e^{iθ} Y`, so `σ(Y)` is rotation invariant and, with `r(Y) = 1`, contains the whole circle.",
        "- The Foguel–Hankel `F` (Theorem 1.4): `(k,0)` with `S_K* k = λk` is an eigenvector for every `|λ| < 1`, so `σ(F)` is the closed disk.",
        "- So neither known example has `σ(T) ∩ 𝕋 = {1}`; the suggestion that `−F` does is false.",
        "- A 'tower horocycle' disproof is invalid: arbitrarily slow growth `‖T^n‖ ≤ ψ(n) → ∞` gives, through the Neumann series, "
        f"an excess `x Σ ψ(n)(1+x)^(-n-1) − 1` that grows (ψ = loglog: {['%.3f' % v for v in B['Q3']['neumann_excess_loglog'].values()]}), not `ε(0⁺) = 0`. "
        "LMV's operators have Kreiss constant `≤ 1 + Cα/(1−α)` (fixed), not a bound with `ε(0⁺)=0`.",
        f"- Abel lemma (Lean `abel_excess_tendsto_zero`): `b_n → 0` ⟹ `ε(x) → 0`; for `b_n = (log n)^(-1/2)`: {['%.4f' % v for v in B['Q3']['abel_eps'].values()]}.",
        "",
        "## Checks",
    ]
    for c in CHECKS:
        lines.append(f"- [{'x' if c['pass'] else ' '}] {c['name']} {c['detail']}")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    sys.exit(main())
