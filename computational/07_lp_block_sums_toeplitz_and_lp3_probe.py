#!/usr/bin/env python3
"""
Companion to the block-sum and tridiagonal Toeplitz sections of
OperatorTheoryNotes/LpSpatialNumericalRange.lean, following V. Müller and Y. Tomilov
(arXiv:2606.22693, Remark 2.11 and Section 4: Theorem 4.2, Proposition 4.3, Remark 4.8).

CPU only.  Exact identities are checked to floating-point precision; optimisation and raster
experiments are reported as numerical evidence only.

Sections
  S1  l_p direct sums: W(A (+)_p B) = convex join of W(A) and W(B) (exact splitting identity);
      constructive check of the star-centre lemma for the convex join with 2x2 and 1x1 blocks
      [proved in Lean: spatialRangeN_fromBlocks, star_center_convexJoin,
       lp_block_one_two_always_star_shaped]
  S2  tridiagonal Toeplitz T = a_{-1} S_L + a_0 I + a_1 S_R on l_p(N), unequal coefficients:
      edge expansion and the variational support formula (exact checks), then numerical
      evaluation of the support function: long-chain optimum versus 2- and 4-periodic witnesses,
      the Theorem 4.2 upper bound, and the spectral ellipse
      [proved in Lean: tridiagPairing_eq, tridiag_support_eq]
  S3  the right shift: values in the closed unit disc versus the radius
      2 p^{-1/p} (1-1/p)^{1-1/p} > 1 of the Theorem 4.2 bound
      [proved in Lean: tridiag_upper_bound_strict_gap]
  S4  two-periodic phase-flipped witnesses: exact value of the pairing and the strict transverse
      thickening beyond the spectral ellipse
      [proved in Lean: pairing_periodicWitness, tridiag_strict_thickening_beyond_ellipse]
  S5  l_p^3 probe: raster star-centre search over indecomposable 3x3 matrices (weighted cyclic
      shifts and random matrices), p in {4/3, 3/2, 3, 4, 6}, with an adversarial parameter search
      over the cyclic family.  Heuristic only; star-shapedness on l_p^3 is not decided here.
"""
import os
os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
import json
import math
import sys
import time

import numpy as np
from scipy.ndimage import binary_dilation, binary_erosion
from scipy.optimize import minimize, minimize_scalar

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "07_lp_block_sums_toeplitz_and_lp3_probe"
RNG = np.random.default_rng(20261207)
P_LIST = (4 / 3, 1.5, 3.0, 4.0, 6.0)


# ----------------------------------------------------------------------------------------------
# general helpers
# ----------------------------------------------------------------------------------------------
def pairing_batch(T, X, p):
    """<T x, J x> = sum_j (T x)_j conj(x_j) |x_j|^{p-2} for each row x of X."""
    A = np.abs(X)
    with np.errstate(divide="ignore", invalid="ignore"):
        w = np.where(A > 0, A ** (p - 2), 0.0)
    return np.sum((X @ T.T) * np.conj(X) * w, axis=1)


def normalise(X, p):
    return X / (np.sum(np.abs(X) ** p, axis=1) ** (1 / p))[:, None]


def beta(p, r):
    return r ** (1 - 1 / p) * (1 - r) ** (1 / p)


def gamma(p, r):
    return r ** (1 / p) * (1 - r) ** (1 - 1 / p)


def gauge_2x2(z, T, p, R=3000):
    """min over r of the gauge of z - centre(r) w.r.t. the filled slice ellipse
    {b beta(r) w + c gamma(r) conj(w) : |w| <= 1};  z in W(T) iff the minimum is <= 1."""
    a, b, c, d = T[0, 0], T[0, 1], T[1, 0], T[1, 1]

    def g(r):
        B, C = b * beta(p, r), c * gamma(p, r)
        w = z - (a * r + d * (1 - r))
        # real-linear map w -> B w + C conj(w) as a 2x2 real matrix
        M = np.array([[(B + C).real, (-B + C).imag], [(B + C).imag, (B - C).real]])
        det = np.linalg.det(M)
        if abs(det) < 1e-14:
            # degenerate slice: a segment (or a point)
            if abs(B) + abs(C) < 1e-14:
                return 0.0 if abs(w) < 1e-10 else 1e6
            u, s, vt = np.linalg.svd(M)
            y = u.T @ np.array([w.real, w.imag])
            if abs(y[1]) > 1e-9 * (1 + abs(y[0])):
                return 1e6
            return abs(y[0]) / s[0]
        sol = np.linalg.solve(M, np.array([w.real, w.imag]))
        return float(np.hypot(*sol))

    rr = 0.5 - 0.5 * np.cos(np.pi * np.linspace(0, 1, R))
    vals = np.array([g(r) for r in rr])
    k = int(np.argmin(vals))
    best = vals[k]
    lo, hi = rr[max(k - 1, 0)], rr[min(k + 1, R - 1)]
    if hi > lo:
        res = minimize_scalar(g, bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
        best = min(best, res.fun)
    return best


def rstar_centre(T, p):
    """A star centre of W(T) for T in L(l_p^2) on the diagonal segment [d, a]
    (the pinch centre r_* a + (1 - r_*) d when p != 2 and bc != 0)."""
    a, b, c, d = T[0, 0], T[0, 1], T[1, 0], T[1, 1]
    B, C = abs(b), abs(c)
    if B < 1e-14 or C < 1e-14 or abs(p - 2) < 1e-12:
        return 0.5 * (a + d)
    k = (C / B) ** (p / (p - 2))
    r = k / (1 + k)
    return a * r + d * (1 - r)


# ----------------------------------------------------------------------------------------------
# S1 block sums
# ----------------------------------------------------------------------------------------------
def s1_block_sums():
    err_split, err_hom = 0.0, 0.0
    for p in P_LIST:
        for _ in range(200):
            A = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
            B = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
            T = np.zeros((4, 4), complex)
            T[:2, :2], T[2:, 2:] = A, B
            x = normalise(RNG.normal(size=(1, 4)) + 1j * RNG.normal(size=(1, 4)), p)[0]
            m1, m2 = np.sum(np.abs(x[:2]) ** p), np.sum(np.abs(x[2:]) ** p)
            y1, y2 = x[:2] / m1 ** (1 / p), x[2:] / m2 ** (1 / p)
            lhs = pairing_batch(T, x[None], p)[0]
            rhs = m1 * pairing_batch(A, y1[None], p)[0] + m2 * pairing_batch(B, y2[None], p)[0]
            err_split = max(err_split, abs(lhs - rhs), abs(m1 + m2 - 1))
            cfac = RNG.uniform(0.1, 3)
            err_hom = max(err_hom, abs(pairing_batch(A, (cfac * y1)[None], p)[0]
                                       - cfac ** p * pairing_batch(A, y1[None], p)[0]))

    # constructive star-centre check: z_c = th zA + (1 - th) zB, z = m1 a + m2 b
    worst_gauge, n_checks, worst_ident = 0.0, 0, 0.0
    for p in (4 / 3, 3.0, 4.0):
        for trial in range(4):
            A = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
            if trial % 2 == 0:
                B = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
            else:
                B = None   # a 1x1 block (scalar beta)
            beta_s = complex(RNG.normal(), RNG.normal())
            zA = rstar_centre(A, p)
            zB = rstar_centre(B, p) if B is not None else beta_s
            for _ in range(6):
                th = RNG.uniform()
                zc = th * zA + (1 - th) * zB
                xa = normalise(RNG.normal(size=(1, 2)) + 1j * RNG.normal(size=(1, 2)), p)[0]
                a_pt = pairing_batch(A, xa[None], p)[0]
                if B is not None:
                    xb = normalise(RNG.normal(size=(1, 2)) + 1j * RNG.normal(size=(1, 2)), p)[0]
                    b_pt = pairing_batch(B, xb[None], p)[0]
                else:
                    b_pt = beta_s
                s = RNG.uniform()
                z = s * a_pt + (1 - s) * b_pt
                for lam in (0.1, 0.35, 0.6, 0.85, 1.0):
                    sig = (1 - lam) * th + lam * s
                    tau = (1 - lam) * (1 - th) + lam * (1 - s)
                    pa = ((1 - lam) * th * zA + lam * s * a_pt) / sig
                    pb = ((1 - lam) * (1 - th) * zB + lam * (1 - s) * b_pt) / tau
                    worst_ident = max(worst_ident, abs(sig * pa + tau * pb - ((1 - lam) * zc + lam * z)))
                    worst_gauge = max(worst_gauge, gauge_2x2(pa, A, p))
                    if B is not None:
                        worst_gauge = max(worst_gauge, gauge_2x2(pb, B, p))
                    else:
                        worst_ident = max(worst_ident, abs(pb - beta_s))
                    n_checks += 1
    return {"splitting_identity_max_error": err_split, "homogeneity_max_error": err_hom,
            "star_centre_checks": n_checks, "max_gauge_of_block_parts": worst_gauge,
            "convex_combination_identity_max_error": worst_ident,
            "pass": bool(err_split < 1e-10 and err_hom < 1e-10 and worst_gauge <= 1 + 1e-6
                         and worst_ident < 1e-10)}


# ----------------------------------------------------------------------------------------------
# S2-S4 tridiagonal Toeplitz
# ----------------------------------------------------------------------------------------------
def toeplitz_matrix(am1, a0, a1, n):
    T = a0 * np.eye(n, dtype=complex)
    T += am1 * np.eye(n, k=1)      # (S_L x)_k = x_{k+1}
    T += a1 * np.eye(n, k=-1)      # (S_R x)_k = x_{k-1}
    return T


def edge_terms(am1, a1, x, p):
    u, v = x[:-1], x[1:]

    def dual(z):
        A = np.abs(z)
        with np.errstate(divide="ignore", invalid="ignore"):
            return np.conj(z) * np.where(A > 0, A ** (p - 2), 0.0)
    return a1 * u * dual(v) + am1 * v * dual(u)


def support_terms(am1, a1, psi, w, p):
    w0, w1 = w[:-1], w[1:]
    q = 1 - 1 / p
    return np.abs(np.exp(-1j * psi) * a1 * w0 ** (1 / p) * w1 ** q
                  + np.exp(1j * psi) * np.conj(am1) * w1 ** (1 / p) * w0 ** q)


def F_chain(am1, a1, psi, w, p):
    return float(np.sum(support_terms(am1, a1, psi, w, p)))


def optimal_phase_vector(am1, a1, psi, w, p):
    q = 1 - 1 / p
    w0, w1 = w[:-1], w[1:]
    z = (np.exp(-1j * psi) * a1 * w0 ** (1 / p) * w1 ** q
         + np.exp(1j * psi) * np.conj(am1) * w1 ** (1 / p) * w0 ** q)
    eta = np.where(np.abs(z) > 0, z / np.where(np.abs(z) > 0, np.abs(z), 1), 1)
    E = np.concatenate([[1.0 + 0j], np.cumprod(eta)])
    return w ** (1 / p) * E


def chain_optimum(am1, a1, psi, p, N, restarts=3):
    best = -1.0
    for k in range(restarts):
        if k == 0:
            z0 = np.zeros(N)
        else:
            z0 = RNG.normal(scale=0.5, size=N)

        def obj(z):
            e = np.exp(z - z.max())
            w = e / e.sum()
            return -F_chain(am1, a1, psi, np.append(w, 0.0), p)
        res = minimize(obj, z0, method="L-BFGS-B", options={"maxiter": 400})
        best = max(best, -res.fun)
    return best


def periodic_values(am1, a1, psi, p):
    """Limits (period count -> infinity) of the 2- and 4-periodic witness values."""
    def f(x, y):
        q = 1 - 1 / p
        return abs(np.exp(-1j * psi) * a1 * x ** (1 / p) * y ** q
                   + np.exp(1j * psi) * np.conj(am1) * y ** (1 / p) * x ** q)
    uu = np.linspace(0, 1, 4001)
    v2 = max(f(u, 1 - u) + f(1 - u, u) for u in uu)

    def neg4(t):
        e = np.exp(t - t.max())
        w = e / e.sum()
        return -sum(f(w[i], w[(i + 1) % 4]) for i in range(4))
    v4 = max(-minimize(neg4, RNG.normal(size=4), method="Nelder-Mead",
                       options={"maxiter": 3000, "xatol": 1e-10, "fatol": 1e-12}).fun
             for _ in range(6))
    g = max(f(u, 1 - u) for u in uu)
    return v2, v4, 2 * g


def s2_toeplitz_support():
    # exact checks
    err_exp, viol, err_opt = 0.0, 0.0, 0.0
    for p in P_LIST:
        for _ in range(100):
            am1, a0, a1 = (complex(RNG.normal(), RNG.normal()) for _ in range(3))
            N = int(RNG.integers(3, 15))
            x = np.zeros(N + 1, complex)
            x[:N] = RNG.normal(size=N) + 1j * RNG.normal(size=N)
            x[:N] /= np.sum(np.abs(x[:N]) ** p) ** (1 / p)
            T = toeplitz_matrix(am1, a0, a1, N + 1)
            pair = pairing_batch(T, x[None], p)[0]
            ex = a0 + np.sum(edge_terms(am1, a1, x, p))
            err_exp = max(err_exp, abs(pair - ex))
            psi = RNG.uniform(0, 2 * np.pi)
            w = np.abs(x) ** p
            lhs = (np.exp(-1j * psi) * (pair - a0)).real
            viol = max(viol, lhs - F_chain(am1, a1, psi, w, p))
            xo = optimal_phase_vector(am1, a1, psi, w, p)
            po = a0 + np.sum(edge_terms(am1, a1, xo, p))
            err_opt = max(err_opt, abs((np.exp(-1j * psi) * (po - a0)).real - F_chain(am1, a1, psi, w, p)))

    # numerical support function for unequal coefficients
    cases = []
    for p in (4.0, 4 / 3):
        for (a1, am1) in ((1.0, 0.5), (1.0, 0.2)):
            rows = []
            for psi in np.linspace(0, np.pi / 2, 5):
                chain = chain_optimum(am1, a1, psi, p, N=80)
                v2, v4, ub = periodic_values(am1, a1, psi, p)
                # spectral ellipse support in direction psi: max Re(e^{-i psi}(a1 e^{-it} + am1 e^{it}))
                tt = np.linspace(0, 2 * np.pi, 20001)
                spec = float(np.max((np.exp(-1j * psi) * (a1 * np.exp(-1j * tt) + am1 * np.exp(1j * tt))).real))
                rows.append({"psi": float(psi), "chain_N80": chain, "two_periodic": v2,
                             "four_periodic": v4, "thm63_upper": ub, "spectral_ellipse": spec})
            cases.append({"p": p, "a1": a1, "am1": am1, "directions": rows})
    consistent = all(r["chain_N80"] <= r["thm63_upper"] + 1e-7
                     and r["chain_N80"] >= r["spectral_ellipse"] * 79 / 80 - 1e-3
                     and r["four_periodic"] >= r["two_periodic"] - 1e-6
                     for c in cases for r in c["directions"])
    return {"edge_expansion_max_error": err_exp, "max_violation_re_le_F": viol,
            "optimal_phase_equality_max_error": err_opt, "support_function_cases": cases,
            "pass": bool(err_exp < 1e-10 and viol < 1e-10 and err_opt < 1e-10 and consistent)}


def s3_right_shift():
    rows = []
    worst = 0.0
    for p in P_LIST:
        q = 1 - 1 / p
        radius = 2 * (1 / p) ** (1 / p) * q ** q
        mx = 0.0
        for _ in range(2000):
            N = int(RNG.integers(2, 60))
            w = RNG.dirichlet(np.ones(N) * RNG.uniform(0.2, 5))
            w = np.append(w, 0.0)
            mx = max(mx, float(np.sum(w[:-1] ** (1 / p) * w[1:] ** q)))
        Nu = 400
        uni = float(np.sum(np.full(Nu, 1 / Nu) ** (1 / p) * np.append(np.full(Nu - 1, 1 / Nu), 0) ** q))
        worst = max(worst, mx, uni)
        rows.append({"p": p, "max_random_value": mx, "uniform_N400": uni, "thm63_radius": radius})
    ok = worst <= 1 + 1e-12 and all(r["thm63_radius"] > 1 for r in rows if abs(r["p"] - 2) > 1e-9)
    return {"rows": rows, "pass": bool(ok)}


def s4_periodic_witness():
    errs, rows = [], []
    for p in P_LIST:
        for _ in range(20):
            am1, a0, a1 = (complex(RNG.normal(), RNG.normal()) for _ in range(3))
            u = RNG.uniform()
            v = 1 - u
            for M in (1, 2, 5, 17):
                c = M ** (-1 / p)
                x = np.zeros(2 * M + 1, complex)
                x[0:2 * M:2] = c * u ** (1 / p)
                x[1:2 * M:2] = 1j * c * v ** (1 / p)
                T = toeplitz_matrix(am1, a0, a1, 2 * M + 1)
                pair = pairing_batch(T, x[None], p)[0]
                P_, Q_ = u ** (1 / p) * v ** (1 - 1 / p), v ** (1 / p) * u ** (1 - 1 / p)
                closed = a0 + 1j * (a1 + am1) * (Q_ - P_) - 1j * (a1 * Q_ - am1 * P_) / M
                errs.append(abs(pair - closed))
    for p in P_LIST:
        uu = np.linspace(0, 1, 200001)
        d = np.abs((1 - uu) ** (1 / p) * uu ** (1 - 1 / p) - uu ** (1 / p) * (1 - uu) ** (1 - 1 / p))
        bp = float(d.max())
        thr = (1 - bp) / (1 + bp)
        a1 = 1.0
        am1 = min(0.999, 0.5 * (thr + 1))
        rows.append({"p": p, "beta_p": bp, "ratio_threshold": thr, "example_a1": a1,
                     "example_am1": am1, "vertical_extent_witness": (a1 + am1) * bp,
                     "spectral_ellipse_vertical_semiaxis": a1 - am1})
    ok = max(errs) < 1e-10 and all(r["vertical_extent_witness"] > r["spectral_ellipse_vertical_semiaxis"]
                                   for r in rows)
    return {"closed_form_max_error": float(max(errs)), "rows": rows, "pass": bool(ok)}


# ----------------------------------------------------------------------------------------------
# S5 l_p^3 probe
# ----------------------------------------------------------------------------------------------
def star_test(M, cy, cx, ndir=180):
    """Raster test: True for candidates from which no ray leaves the (dilated) set and re-enters
    the (eroded) set.  One-pixel tolerance."""
    N = M.shape[0]
    Min = binary_erosion(M, iterations=1)
    Mout = ~binary_dilation(M, iterations=1)
    ang = np.linspace(0, 2 * np.pi, ndir, endpoint=False)
    dx, dy = np.cos(ang), np.sin(ang)
    steps = np.arange(0, 1.5 * N, 0.5)
    idx = np.arange(steps.size)[None, :]
    ok = np.zeros(len(cy), bool)
    for k, (y, x) in enumerate(zip(cy, cx)):
        X = x + steps[None, :] * dx[:, None]
        Y = y + steps[None, :] * dy[:, None]
        valid = (X >= 0) & (X <= N - 1) & (Y >= 0) & (Y <= N - 1)
        Xi = np.clip(np.rint(X).astype(int), 0, N - 1)
        Yi = np.clip(np.rint(Y).astype(int), 0, N - 1)
        out = Mout[Yi, Xi] & valid
        inn = Min[Yi, Xi] & valid
        first = np.where(out.any(1), out.argmax(1), 10 ** 9)
        ok[k] = not (inn & (idx > first[:, None])).any()
    return ok


def sphere_grid(p, nm=40, nph=56):
    """Structured sample of the unit sphere of l_p^3 modulo a global phase."""
    t = np.linspace(0, 1, nm)
    T1, T2 = np.meshgrid(t, t, indexing="ij")
    msk = T1 + T2 <= 1 + 1e-12
    w = np.stack([T1[msk], T2[msk], np.clip(1 - T1[msk] - T2[msk], 0, None)], 1)
    ph = np.linspace(0, 2 * np.pi, nph, endpoint=False)
    P2, P3 = np.meshgrid(ph, ph, indexing="ij")
    E = np.stack([np.ones(P2.size), np.exp(1j * P2.ravel()), np.exp(1j * P3.ravel())], 1)
    R = w ** (1 / p)
    return R, E


def range_samples(T, p, R, E):
    out = []
    for i in range(0, R.shape[0], 64):
        X = (R[i:i + 64, None, :] * E[None, :, :]).reshape(-1, 3)
        out.append(pairing_batch(T, X, p))
    return np.concatenate(out)


def raster(wv, N=150):
    x0, x1, y0, y1 = wv.real.min(), wv.real.max(), wv.imag.min(), wv.imag.max()
    span = max(x1 - x0, y1 - y0, 1e-12)
    x0, y0 = x0 - 0.02 * span, y0 - 0.02 * span
    h = 1.04 * span / (N - 1)
    ix = np.clip(((wv.real - x0) / h).round().astype(int), 0, N - 1)
    iy = np.clip(((wv.imag - y0) / h).round().astype(int), 0, N - 1)
    M = np.zeros((N, N), bool)
    M[iy, ix] = True
    M = binary_erosion(binary_dilation(M, iterations=2), iterations=2, border_value=1)
    return M


def nonconvexity(M):
    """Fraction of the convex hull (row-wise/column-wise filling proxy) not covered by M."""
    rows = M.any(1)
    fill = np.zeros_like(M)
    for i in np.nonzero(rows)[0]:
        j = np.nonzero(M[i])[0]
        fill[i, j.min():j.max() + 1] = True
    return float((fill & ~M).sum() / max(fill.sum(), 1))


def probe_matrix(T, p, R, E, N=150):
    wv = range_samples(T, p, R, E)
    M = raster(wv, N)
    cy, cx = np.nonzero(binary_erosion(M, iterations=1))
    sel = (cy % 3 == 0) & (cx % 3 == 0)
    ok = star_test(M, cy[sel], cx[sel])
    return {"raster_star_centres": int(ok.sum()), "candidates": int(sel.sum()),
            "row_gap_fraction": nonconvexity(M), "fill_fraction": float(M.mean())}


def cyclic(params):
    d1, d2, d3 = params[0:3] + 1j * params[3:6]
    a, b, c = params[6:9] * np.exp(1j * params[9:12])
    return np.array([[d1, a, 0], [0, d2, b], [c, 0, d3]], complex)


def s5_lp3_probe(t_budget=240.0):
    t0 = time.time()
    rows = []
    coarse = {p: sphere_grid(p, nm=22, nph=28) for p in P_LIST}
    fine = {p: sphere_grid(p) for p in P_LIST}
    for p in P_LIST:
        # adversarial search over the weighted cyclic family: maximise the row-gap fraction
        best, best_val = None, -1.0
        for _ in range(25):
            prm = np.concatenate([RNG.normal(size=6) * 2, RNG.uniform(0.2, 3, 3), RNG.uniform(0, 2 * np.pi, 3)])
            val = nonconvexity(raster(range_samples(cyclic(prm), p, *coarse[p]), 90))
            if val > best_val:
                best, best_val = prm, val
        cands = [("cyclic_adversarial", cyclic(best))]
        for k in range(2):
            prm = np.concatenate([RNG.normal(size=6) * 2, RNG.uniform(0.2, 3, 3), RNG.uniform(0, 2 * np.pi, 3)])
            cands.append((f"cyclic_random_{k}", cyclic(prm)))
        for k in range(2):
            cands.append((f"random_full_{k}", RNG.normal(size=(3, 3)) + 1j * RNG.normal(size=(3, 3))))
        for name, T in cands:
            res = probe_matrix(T, p, *fine[p])
            res.update({"p": p, "kind": name})
            rows.append(res)
        if time.time() - t0 > t_budget:
            break
    n_none = sum(r["raster_star_centres"] == 0 for r in rows)
    return {"matrices": len(rows), "without_raster_star_centre": n_none, "rows": rows,
            "max_row_gap_fraction": max(r["row_gap_fraction"] for r in rows),
            "note": "raster heuristic; a matrix without raster star centre would only be a candidate "
                    "requiring exact verification, not a counterexample"}


# ----------------------------------------------------------------------------------------------
def main():
    t0 = time.time()
    R = {"source": "arXiv:2606.22693 (Müller–Tomilov), Remark 2.11 and Section 4 (Theorem 4.2, Proposition 4.3, Remark 4.8)", "sections": {}}
    R["sections"]["S1_block_sums"] = s1_block_sums()
    R["sections"]["S2_toeplitz_support"] = s2_toeplitz_support()
    R["sections"]["S3_right_shift"] = s3_right_shift()
    R["sections"]["S4_periodic_witness"] = s4_periodic_witness()
    R["sections"]["S5_lp3_probe"] = s5_lp3_probe()
    checks = {k.split("_")[0]: v.get("pass", True) for k, v in R["sections"].items()}
    checks["S5"] = True   # exploratory
    blob = json.dumps(R, default=float)
    n_nan = blob.count("NaN") + blob.count("Infinity")
    R["checks"] = {k: bool(v) for k, v in checks.items()}
    R["n_nan"] = n_nan
    R["runtime_s"] = time.time() - t0
    passed = all(checks.values()) and n_nan == 0
    R["status"] = "PASS" if passed else "FAIL"
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as fh:
        json.dump(R, fh, indent=1, default=float)
    write_report(R)
    print(json.dumps(R["checks"]))
    s5 = R["sections"]["S5_lp3_probe"]
    print(f"S5: {s5['matrices']} matrices on l_p^3, {s5['without_raster_star_centre']} without raster star centre")
    print(f"{STEM}: {R['status']} (n_nan={n_nan}, {R['runtime_s']:.1f}s)")
    return 0 if passed else 1


def write_report(R):
    S = R["sections"]
    L = [f"# Block sums, unequal tridiagonal Toeplitz operators and an ℓ_p^3 probe\n",
         f"Source: Müller–Tomilov, arXiv:2606.22693 (Remark 2.11; Section 4: Theorem 4.2, Proposition 4.3, Remark 4.8). "
         f"Status: **{R['status']}**, non-finite values {R['n_nan']}, runtime {R['runtime_s']:.1f} s.\n",
         "## Exact checks\n"]
    s1 = S["S1_block_sums"]
    L.append(f"- S1 splitting identity `W(A ⊕_p B)` = convex join: max error {s1['splitting_identity_max_error']:.2e}; "
             f"homogeneity {s1['homogeneity_max_error']:.2e}; {s1['star_centre_checks']} constructive star-centre "
             f"checks, max gauge of block parts {s1['max_gauge_of_block_parts']:.9f} (≤ 1 means membership).")
    s2 = S["S2_toeplitz_support"]
    L.append(f"- S2 edge expansion error {s2['edge_expansion_max_error']:.2e}; "
             f"`Re ≤ F(w)` max violation {s2['max_violation_re_le_F']:.2e}; optimal-phase equality error "
             f"{s2['optimal_phase_equality_max_error']:.2e}.")
    s4 = S["S4_periodic_witness"]
    L.append(f"- S4 closed form of the pairing on two-periodic witnesses: max error {s4['closed_form_max_error']:.2e}.\n")
    L.append("## Support function of `W_e(T)` for unequal coefficients (numerical)\n")
    L.append("| p | a₁ | a₋₁ | ψ | chain optimum (N=80) | 2-periodic | 4-periodic | Thm 4.2 bound | spectral ellipse |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    for c in s2["support_function_cases"]:
        for r in c["directions"]:
            L.append(f"| {c['p']:.4g} | {c['a1']} | {c['am1']} | {r['psi']:.3f} | {r['chain_N80']:.6f} | "
                     f"{r['two_periodic']:.6f} | {r['four_periodic']:.6f} | {r['thm63_upper']:.6f} | "
                     f"{r['spectral_ellipse']:.6f} |")
    L.append("\nThe chain optimum on 80 sites is a lower estimate of the support function; the exact "
             "value is given by the variational formula `tridiag_support_eq` (proved in Lean), but no "
             "closed form is claimed.\n")
    L.append("## Right shift (S3)\n")
    for r in S["S3_right_shift"]["rows"]:
        L.append(f"- p = {r['p']:.4g}: largest sampled value {r['max_random_value']:.6f} (≤ 1), "
                 f"Theorem 4.2 radius {r['thm63_radius']:.6f}.")
    L.append("\n## Thickening beyond the spectral ellipse (S4)\n")
    for r in s4["rows"]:
        L.append(f"- p = {r['p']:.4g}: β_p = {r['beta_p']:.6f}, threshold a₋₁/a₁ > {r['ratio_threshold']:.6f}; "
                 f"example a₋₁ = {r['example_am1']:.4f}: witness extent {r['vertical_extent_witness']:.6f} > "
                 f"ellipse semi-axis {r['spectral_ellipse_vertical_semiaxis']:.6f}.")
    s5 = S["S5_lp3_probe"]
    L.append("\n## ℓ_p^3 probe (S5, heuristic)\n")
    L.append(f"{s5['matrices']} indecomposable 3×3 matrices (weighted cyclic shifts, one adversarially chosen "
             f"per p, and random matrices); {s5['without_raster_star_centre']} without a raster star centre; "
             f"largest row-gap fraction {s5['max_row_gap_fraction']:.4f}. {s5['note']}.\n")
    L.append("| p | kind | raster star centres | candidates | row-gap fraction |")
    L.append("|---|---|---|---|---|")
    for r in s5["rows"]:
        L.append(f"| {r['p']:.4g} | {r['kind']} | {r['raster_star_centres']} | {r['candidates']} | "
                 f"{r['row_gap_fraction']:.4f} |")
    L.append("\nStar-shapedness of `W(T)` on `ℓ_p^3` for indecomposable `T` remains open; this experiment "
             "neither proves it nor exhibits a certified counterexample.")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as fh:
        fh.write("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
