#!/usr/bin/env python3
"""Müller–Tomilov, arXiv:2606.22715: numerical-range boundaries, polynomial calculi and
invariant subspaces.

CPU-only numerical companion to the Lean module
OperatorTheoryNotes/NumericalRangeInvariantSubspaces.lean. Everything below is NUMERICAL; the
general invariant subspace problem on Hilbert space remains OPEN. The Crouzeix constant 1 + sqrt 2
is due to Crouzeix and Palencia; the constant 2 (Crouzeix's conjecture) was proved by E. Lorist and
F. L. Schwenninger ("A solution to Crouzeix's conjecture", arXiv:2608.03841) and independently by
S. Jin ("The numerical range is a 2-spectral set", 2026). The completely bounded (matrix-valued)
version remains open (arXiv:2608.03841, Section 3). None of these theorems is formalized in our
Lean code, where the calculus constant K is a hypothesis.

Blocks
  SA    self-adjointness from a collinear numerical range: for T = eta^{-1}(S - a) with S Hermitian,
        the rotated numerical range is real and eta T + a I is Hermitian
  CRZ   polynomial calculus on the numerical range: ratios ||p(T)|| / max_{W(T)} |p| for truncated
        Toeplitz operators S_N + a S_N^* (and perturbations), random and locally optimized
        polynomials; compared with 2 (Lorist-Schwenninger, Jin) and 1 + sqrt 2 (Crouzeix-Palencia)
  HULL  the separating polynomial p(w) = R + u - v w of the Lean proof of
        `polyHull_subset_of_convex`: |p(z)| > max_K |p| for points z outside a convex set
  RES   the geometric polynomials r_n(z) = sum_{k<n} (z - c)^k / (z0 - c)^{k+1}: r_n(T) converges
        to (z0 - T)^{-1} for z0 outside a disk containing W(T), with error O(theta^n)
  DINI  the square Dini-log integral of omega(d) = c (log log (e^e/d))^{-1/2}: the integral over
        [eps, d0] versus the exact lower bound c^2 (log log (e - log eps) - log log (e - log d0)),
        and the derivative of the primitive -log log (e - log d)
  SHIFT bilateral weighted shifts with 2-periodic weights (Section 4): spectral radius
        sqrt(w1 w2) versus numerical radius; equality only for constant moduli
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
from scipy.integrate import quad
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "10_invariant_subspaces_crouzeix2_and_toeplitz"
RNG = np.random.default_rng(20261208)
T0 = time.time()
RESULTS = {"task": "companion computation",
           "source": "arXiv:2606.22715 Theorem 1.3, Lemma 1.4, Corollary 1.5, Example 3.3, Section 4",
           "blocks": {}}
CHECKS = []
NAN_COUNT = 0
N_THETA = 720


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": detail})
    print(f"  [{'PASS' if ok else 'FAIL'}] {name} {detail}", flush=True)


def finite(*arrs):
    global NAN_COUNT
    for a in arrs:
        a = np.asarray(a, dtype=complex)
        NAN_COUNT += int(np.sum(~np.isfinite(a)))


def shift(n):
    return np.diag(np.ones(n - 1), -1).astype(complex)


def wboundary(T, n_theta=N_THETA):
    """Boundary points of the numerical range via the support function."""
    pts = []
    for th in np.linspace(0, 2 * np.pi, n_theta, endpoint=False):
        H = (np.exp(-1j * th) * T + np.exp(1j * th) * T.conj().T) / 2
        w, V = np.linalg.eigh(H)
        x = V[:, -1]
        pts.append(np.vdot(x, T @ x))
    return np.array(pts)


def wsupport(T, n_theta=N_THETA):
    ths = np.linspace(0, 2 * np.pi, n_theta, endpoint=False)
    h = []
    for th in ths:
        H = (np.exp(-1j * th) * T + np.exp(1j * th) * T.conj().T) / 2
        h.append(np.linalg.eigvalsh(H)[-1])
    return ths, np.array(h)


def polyval_mat(coef, T):
    n = T.shape[0]
    P = np.zeros_like(T)
    for c in coef[::-1]:
        P = P @ T + c * np.eye(n)
    return P


def blk_sa():
    B = {}
    worst_im, worst_herm = 0.0, 0.0
    for _ in range(20):
        n = 6
        A = RNG.normal(size=(n, n)) + 1j * RNG.normal(size=(n, n))
        S = (A + A.conj().T) / 2
        eta = np.exp(1j * RNG.uniform(0, 2 * np.pi))
        a = RNG.normal() + 1j * RNG.normal()
        T = (S - a * np.eye(n)) / eta
        for _ in range(50):
            x = RNG.normal(size=n) + 1j * RNG.normal(size=n)
            x /= np.linalg.norm(x)
            z = np.vdot(x, T @ x)
            worst_im = max(worst_im, abs((eta * z + a).imag))
        R = eta * T + a * np.eye(n)
        worst_herm = max(worst_herm, np.linalg.norm(R - R.conj().T))
    finite(worst_im, worst_herm)
    B.update(max_imag_part=worst_im, max_hermitian_defect=worst_herm)
    check("SA: rotated numerical range is real", worst_im < 1e-12, f"max |Im| {worst_im:.2e}")
    check("SA: eta T + a I is Hermitian", worst_herm < 1e-12, f"defect {worst_herm:.2e}")
    return B


def blk_crz():
    B = {"instances": []}
    worst = 0.0
    for a in (0.0, 0.3, 0.6):
        for pert in (0.0, 0.15):
            n = 12
            S = shift(n)
            T = S + a * S.conj().T
            if pert > 0:
                T = T + pert * (RNG.normal(size=(n, n)) + 1j * RNG.normal(size=(n, n))) / math.sqrt(n)
            bd = wboundary(T)
            # dense sample of the boundary by linear interpolation
            bd_dense = np.concatenate([np.linspace(bd[k], bd[(k + 1) % len(bd)], 6, endpoint=False)
                                       for k in range(len(bd))])

            def ratio(c):
                coef = c[: len(c) // 2] + 1j * c[len(c) // 2:]
                num = np.linalg.norm(polyval_mat(coef, T), 2)
                den = np.max(np.abs(np.polyval(coef[::-1], bd_dense)))
                return num / den

            best = 0.0
            for deg in (1, 2, 3, 5, 7):
                for _ in range(6):
                    c0 = RNG.normal(size=2 * (deg + 1))
                    best = max(best, ratio(c0))
                    res = minimize(lambda c: -ratio(c), c0, method="Nelder-Mead",
                                   options={"maxiter": 400, "xatol": 1e-6, "fatol": 1e-9})
                    best = max(best, -res.fun)
            finite(best)
            worst = max(worst, best)
            B["instances"].append({"a": a, "perturbation": pert, "max_ratio": best})
    B["max_ratio_overall"] = worst
    check("CRZ: max ||p(T)|| / max_W |p| <= 1 + sqrt 2 (theorem)", worst <= 1 + math.sqrt(2) + 1e-9,
          f"max ratio {worst:.4f}")
    check("CRZ: max ratio <= 2 on all sampled instances (theorem of Lorist-Schwenninger and Jin; numerical check)",
          worst <= 2 + 1e-9, f"max ratio {worst:.4f}")
    return B


def blk_hull():
    B = {}
    margin_min = float("inf")
    count = 0
    for _ in range(40):
        K = RNG.normal(size=8) + 1j * RNG.normal(size=8)
        # convex set C = convex hull of K; test points z outside C
        for _ in range(10):
            th = RNG.uniform(0, 2 * np.pi)
            v = np.exp(1j * th)  # functional f(w) = Re(v w)
            fK = np.real(v * K)
            u = fK.min() - RNG.uniform(0.05, 1.0)  # u < f(b) on C
            z = (u - RNG.uniform(0.01, 1.0)) / v + 1j * RNG.normal() / v  # f(z) < u
            fz = np.real(v * z)
            if not fz < u:
                continue
            rho = np.max(np.abs(K))
            Bb = abs(v) * rho
            d = u - fz
            R = abs(u) + Bb + Bb ** 2 / (2 * d) + 1
            pK = R + u - v * K
            pz = R + u - v * z
            margin = abs(pz) - math.sqrt(R ** 2 + Bb ** 2)
            ok_bound = np.all(np.abs(pK) <= math.sqrt(R ** 2 + Bb ** 2) + 1e-12)
            finite(pK, pz, margin)
            margin_min = min(margin_min, margin if ok_bound else -1.0)
            count += 1
    B.update(tests=count, min_margin=margin_min)
    check("HULL: |p(z)| > sqrt(R^2 + B^2) >= max_K |p| for the separating polynomial",
          margin_min > 0, f"min margin {margin_min:.3e} over {count} tests")
    return B


def blk_res():
    B = {}
    n = 10
    S = shift(n)
    T = S + 0.4 * S.conj().T
    c = 0.0
    R = np.max(np.abs(wboundary(T)))  # W(T) inside the closed disk of radius R
    rates = []
    worst_rate_gap = 0.0
    for z0 in (1.8 * R, -2.0j * R, 1.3 * R * np.exp(0.7j)):
        theta = R / abs(z0 - c)
        Rinv = np.linalg.inv(z0 * np.eye(n) - T)
        errs = []
        for m in (10, 20, 40, 80, 160):
            rn = np.zeros((n, n), dtype=complex)
            P = np.eye(n, dtype=complex)
            for k in range(m):
                rn += P / (z0 - c) ** (k + 1)
                P = P @ (T - c * np.eye(n))
            errs.append(np.linalg.norm(rn - Rinv, 2))
        finite(errs)
        ms = (10, 20, 40, 80, 160)
        pairs = [(errs[j + 1] / errs[j]) ** (1 / (ms[j + 1] - ms[j]))
                 for j in range(len(ms) - 1) if errs[j + 1] > 1e-12]
        rate = pairs[-1] if pairs else 0.0
        rates.append({"z0": str(z0), "theta": theta, "errors": errs, "empirical_rate": rate})
        worst_rate_gap = max(worst_rate_gap, rate - theta)
    B.update(R=R, cases=rates)
    check("RES: geometric polynomials converge to the resolvent outside the disk",
          all(r["errors"][-1] < 1e-6 for r in rates),
          f"final errors {[f'{r['errors'][-1]:.1e}' for r in rates]}")
    check("RES: empirical geometric rate <= theta = R / |z0 - c| (+0.05 pre-asymptotic slack)",
          worst_rate_gap <= 0.05,
          f"max(rate - theta) {worst_rate_gap:.2e}")
    return B


def blk_dini():
    B = {}
    c = 1.0
    d0 = 0.5
    L0 = -math.log(d0)

    def integral_L(L1):
        # int_{eps}^{d0} omega^2/(d log(1/d)) dd = int_{L0}^{L1} dL / (L log(e + L)),  L = -log d,
        # computed in s = log L
        val, err = quad(lambda s: c ** 2 / math.log(math.e + math.exp(s)), math.log(L0), math.log(L1),
                        limit=400)
        return val

    def lower(L1):
        return c ** 2 * (math.log(math.log(math.e + L1)) - math.log(math.log(math.e + L0)))

    rows = []
    ok_lower = True
    for L1 in (1e1, 1e3, 1e6, 1e12, 1e50, 1e150, 1e300):
        I = integral_L(L1)
        lb = lower(L1)
        rows.append({"log_one_over_eps": L1, "integral": I, "lower_bound": lb})
        ok_lower &= I >= lb - 1e-9
        finite(I, lb)
    mono = all(rows[k + 1]["integral"] > rows[k]["integral"] for k in range(len(rows) - 1))
    # direct check in the original variable on a moderate range
    eps = 1e-8
    f = lambda d: c ** 2 / (math.log(math.e - math.log(d)) * d * (-math.log(d)))
    direct, _ = quad(lambda s: f(math.exp(s)) * math.exp(s), math.log(eps), math.log(d0), limit=400)
    via_L = integral_L(-math.log(eps))
    # derivative of the primitive G(d) = -log log (e - log d)
    G = lambda d: -math.log(math.log(math.e - math.log(d)))
    g = lambda d: 1 / (d * (math.e - math.log(d)) * math.log(math.e - math.log(d)))
    der_err = 0.0
    for dd in (1e-6, 1e-3, 0.1, 0.4, 0.9):
        h = dd * 1e-6
        fd = (G(dd + h) - G(dd - h)) / (2 * h)
        der_err = max(der_err, abs(fd - g(dd)) / abs(g(dd)))
    finite(direct, via_L, der_err)
    B.update(rows=rows, direct_eps_1em8=direct, via_L_eps_1em8=via_L, primitive_derivative_relerr=der_err)
    check("DINI: integral >= exact lower bound c^2 (loglog(e - log eps) - loglog(e - log d0))", ok_lower,
          f"at log(1/eps)=1e300: {rows[-1]['integral']:.4f} >= {rows[-1]['lower_bound']:.4f}")
    check("DINI: integral increases without bound along eps -> 0 (slowly)", mono and rows[-1]["integral"] > 6,
          f"values {[round(r['integral'], 3) for r in rows]}")
    check("DINI: substitution L = log(1/d) agrees with direct quadrature",
          abs(direct - via_L) < 1e-7 * max(1, abs(direct)), f"{direct:.10f} vs {via_L:.10f}")
    check("DINI: derivative of -log log(e - log d) equals the comparison integrand", der_err < 1e-6,
          f"rel. err {der_err:.2e}")
    return B


def blk_shift():
    B = {"cases": []}
    n = 400
    ok_r = True
    ok_eq = True
    for (w1, w2) in ((1.0, 1.0), (2.0, 2.0), (1.0, 2.0), (0.5, 3.0)):
        w = np.array([w1 if k % 2 == 0 else w2 for k in range(n)])
        Bw = np.zeros((n, n), dtype=complex)
        for k in range(n):
            Bw[(k + 1) % n, k] = w[k]  # periodic truncation of B e_k = w_k e_{k+1}
        ev = np.linalg.eigvals(Bw)
        r = np.max(np.abs(ev))
        _, h = wsupport(Bw, 90)
        omega = np.max(h)
        finite(r, omega)
        B["cases"].append({"w1": w1, "w2": w2, "spectral_radius": r, "numerical_radius": omega,
                           "geometric_mean": math.sqrt(w1 * w2), "arithmetic_mean": (w1 + w2) / 2})
        ok_r &= abs(r - math.sqrt(w1 * w2)) < 1e-8
        if w1 == w2:
            ok_eq &= abs(omega - r) < 1e-8
        else:
            ok_eq &= omega > r + 1e-3
    check("SHIFT: spectral radius equals sqrt(w1 w2) for 2-periodic weights", ok_r, "")
    check("SHIFT: numerical radius = spectral radius iff the weights have constant modulus "
          "(sampled cases)", ok_eq, "")
    return B


def main():
    RESULTS["blocks"]["SA"] = blk_sa()
    RESULTS["blocks"]["CRZ"] = blk_crz()
    RESULTS["blocks"]["HULL"] = blk_hull()
    RESULTS["blocks"]["RES"] = blk_res()
    RESULTS["blocks"]["DINI"] = blk_dini()
    RESULTS["blocks"]["SHIFT"] = blk_shift()
    RESULTS["checks"] = CHECKS
    RESULTS["nan_count"] = NAN_COUNT
    RESULTS["runtime_s"] = time.time() - T0
    npass = sum(c["pass"] for c in CHECKS)
    ok = npass == len(CHECKS) and NAN_COUNT == 0
    RESULTS["status"] = "PASS" if ok else "FAIL"
    RESULTS["all_pass"] = bool(ok)
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(RESULTS, f, indent=2, default=str)
    L = RESULTS["blocks"]
    lines = [
        "# Numerical ranges, polynomial calculi and invariant subspaces (Müller–Tomilov, "
        "arXiv:2606.22715): numerical companion",
        "",
        "All results are NUMERICAL. The general invariant subspace problem on Hilbert space is OPEN; "
        "Crouzeix's constant 2 was proved by E. Lorist and F. L. Schwenninger (A solution to Crouzeix's "
        "conjecture, arXiv:2608.03841) and independently by S. Jin (The numerical range is a 2-spectral "
        "set, 2026); the completely bounded version remains open (arXiv:2608.03841, Section 3). Our Lean "
        "code keeps the calculus constant K as a hypothesis.",
        "",
        f"- maximal sampled ratio ||p(T)|| / max_W |p|: {L['CRZ']['max_ratio_overall']:.4f}",
        f"- separating-polynomial margin (minimum): {L['HULL']['min_margin']:.3e}",
        f"- square Dini-log integral at log(1/eps) = 1e300: {L['DINI']['rows'][-1]['integral']:.4f} "
        f"(lower bound {L['DINI']['rows'][-1]['lower_bound']:.4f}); divergence is of order "
        "log log log(1/eps)",
        "",
        "Caveats: polynomial ratios are local maximizers over low degrees on truncated matrices; the "
        "numerical range is computed from a finite support-function grid; the weighted shifts are "
        "periodic truncations.",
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
