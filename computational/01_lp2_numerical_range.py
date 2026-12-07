#!/usr/bin/env python3
"""
Müller & Tomilov (arXiv:2606.22693): star-shapedness of the spatial numerical range
W(T) on l_p^n and the finite-dimensional Crouzeix constants C^V_{n,p}, C^W_{n,p}.

CPU only.  Every check is either an exact identity verified to
floating-point precision, or a numerical discovery experiment whose outcome is reported as such
(no numerical experiment below is claimed to resolve an open problem).

Sections
  S1  Müller–Tomilov l_p^2 parametrisation  <Tx,Jx> = a r + d(1-r) + b beta e^{i th} + c gamma e^{-i th}
  S2  ellipse form + pinch parameter r_* = k/(1+k), k = (C/B)^{p/(p-2)}  (unique degenerate slice)
  S3  rational t-parametrisation (r = t^p/(1+t^p)), exact for p = 4 over Q
  S4  filled-tube theorem  W(T) = U_r K_r (filled ellipses)   [proved in Lean: filled_tube]
  S5  reproduction of the paper's l_3^2 example (0, 6 in W(S), 3 not in W(S))
  S6  star-centre scan on l_p^2, p in {4, 6, 8, 4/3}: raster kernel search over the full
      normal-form parameter space (alpha = 1, b = B >= 0, c = C e^{i psi})
  S7  equal-diagonal star-shapedness (a = d) check            [proved in Lean: star_shaped_of_diag_eq]
  S8  Monte-Carlo star-centre exploration on l_p^3, l_p^4
  S9  Crouzeix scale: Rudin-Shapiro lower bounds for the truncated / cyclic shift, n^{alpha_p}
      comparison inequality, 2x2 nilpotent exact value
"""
import os
os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
import json
import math
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import numpy as np
from scipy.ndimage import binary_dilation, binary_erosion

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "01_lp2_numerical_range"
RNG = np.random.default_rng(20260621)


# ----------------------------------------------------------------------------------------------
# l_p^2 geometry
# ----------------------------------------------------------------------------------------------
def beta(p, r):
    return r ** (1 - 1 / p) * (1 - r) ** (1 / p)


def gamma(p, r):
    return r ** (1 / p) * (1 - r) ** (1 - 1 / p)


def pairing(T, x, p):
    """<T x, J x> on l_p^n,  J(x)_j = x_j |x_j|^{p-2} (unit x)."""
    Jx = x * np.abs(x) ** (p - 2)
    return np.sum((T @ x) * np.conj(Jx))


def rgrid(R):
    u = np.linspace(0, 1, R)
    return 0.5 - 0.5 * np.cos(np.pi * u)


def member_2x2(z, p, B, C, psi, R=1200):
    """z in W(S), S = [[1, B],[C e^{i psi}, -1]] on l_p^2, via the filled-tube theorem:
    z in W  <=>  exists r with z in the filled ellipse K_r."""
    rr = rgrid(R)
    be, ga, s = beta(p, rr), gamma(p, rr), 2 * rr - 1
    A = B * be + C * ga
    D = np.abs(B * be - C * ga)
    rot = np.exp(-0.5j * psi)
    zf = np.ravel(z)
    out = np.zeros(zf.size, bool)
    Ainv = np.where(A > 0, 1 / np.maximum(A, 1e-300), np.inf)
    Dinv = np.where(D > 0, 1 / np.maximum(D, 1e-300), np.inf)
    with np.errstate(over="ignore", invalid="ignore"):
        for i in range(0, zf.size, 4000):
            u = rot * (zf[i:i + 4000, None] - s[None, :])
            X, Y = np.abs(u.real), np.abs(u.imag)
            # gauge <= 1, with degenerate slices handled as segments (0*inf -> nan -> treat as 0)
            gx = np.nan_to_num(X * Ainv, nan=0.0, posinf=np.inf)
            gy = np.nan_to_num(Y * Dinv, nan=0.0, posinf=np.inf)
            g = gx ** 2 + gy ** 2
            out[i:i + 4000] = (g <= 1 + 1e-12).any(1)
    return out.reshape(np.shape(z))


def hollow_samples(p, B, C, psi, R=800, Th=256):
    rr = rgrid(R)
    th = np.linspace(0, 2 * np.pi, Th, endpoint=False)
    be, ga = beta(p, rr), gamma(p, rr)
    return (2 * rr[:, None] - 1 + B * be[:, None] * np.exp(1j * th)[None]
            + C * np.exp(1j * psi) * ga[:, None] * np.exp(-1j * th)[None]).ravel()


def raster_2x2(p, B, C, psi, N):
    hs = hollow_samples(p, B, C, psi)
    x0, x1, y0, y1 = hs.real.min(), hs.real.max(), hs.imag.min(), hs.imag.max()
    pad = 0.03 * max(x1 - x0, y1 - y0, 1e-9)
    xs = np.linspace(x0 - pad, x1 + pad, N)
    ys = np.linspace(y0 - pad, y1 + pad, N)
    Z = xs[None, :] + 1j * ys[:, None]
    return member_2x2(Z, p, B, C, psi), xs, ys


def star_test(M, cy, cx, ndir=240):
    """For candidate pixels (cy, cx): True if no ray from the candidate leaves the (dilated)
    set and re-enters the (eroded) set.  Raster-level test with one-pixel tolerance."""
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


def kernel_2x2(args):
    p, B, C, psi, N = args
    M, xs, ys = raster_2x2(p, B, C, psi, N)
    Min = binary_erosion(M, iterations=1)
    # stage 1: candidates on the diagonal segment [d, a] = [-1, 1] (the real axis)
    iy0 = int(np.argmin(np.abs(ys)))
    cx = np.nonzero(Min[iy0])[0]
    cy = np.full(cx.size, iy0)
    ok = star_test(M, cy, cx, ndir=180)
    stage = 1
    if not ok.any():
        # stage 2: full candidate grid
        cy, cx = np.nonzero(Min)
        sel = (cy % 3 == 0) & (cx % 3 == 0)
        cy, cx = cy[sel], cx[sel]
        ok = star_test(M, cy, cx, ndir=180)
        stage = 2
    centres = xs[cx[ok]] + 1j * ys[cy[ok]]
    return dict(p=p, B=B, C=C, psi=psi, stage=stage, n_centres=int(ok.sum()),
                n_candidates=int(len(cy)),
                centre_min_re=float(centres.real.min()) if ok.any() else None,
                centre_max_re=float(centres.real.max()) if ok.any() else None,
                area_frac=float(M.mean()))


def rstar(p, B, C):
    if p == 2.0 or B == 0 or C == 0:
        return 0.5
    k = (C / B) ** (p / (p - 2))
    return k / (1 + k)


def gauge_min(z, p, B, C, psi, R=4000):
    """min over r in [0,1] of the filled-ellipse gauge of z (normal form a = 1, d = -1), with a
    bounded scalar refinement around the best grid point.  z in W  <=>  value <= 1."""
    from scipy.optimize import minimize_scalar
    if B == 0 and C == 0:
        # diagonal T: every slice is the single point c(r), so W(T) = [d, a] = [-1, 1] exactly
        return 0.0 if (abs(z.imag) <= 1e-12 and abs(z.real) <= 1 + 1e-12) else 1e300
    rot = np.exp(-0.5j * psi)

    def g(r):
        r = np.clip(r, 0.0, 1.0)
        be, ga = beta(p, r), gamma(p, r)
        A = B * be + C * ga
        D = np.abs(B * be - C * ga)
        u = rot * (z - (2 * r - 1))
        X, Y = np.abs(u.real), np.abs(u.imag)
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            gx = np.where(A > 0, (X / np.where(A > 0, A, 1)) ** 2, np.where(X > 1e-14, np.inf, 0.0))
            gy = np.where(D > 0, (Y / np.where(D > 0, D, 1)) ** 2, np.where(Y > 1e-14, np.inf, 0.0))
        return gx + gy

    rr = rgrid(R)
    vals = g(rr)
    i = int(np.argmin(vals))
    best = float(vals[i])
    if best > 1:
        lo, hi = rr[max(i - 2, 0)], rr[min(i + 2, R - 1)]
        if hi > lo:
            res = minimize_scalar(lambda r: float(np.minimum(g(np.array(r)), 1e300)), bounds=(lo, hi),
                                  method="bounded", options={"xatol": 1e-14})
            best = min(best, float(res.fun))
    return best


def s10_star_centre():
    out = {}
    # (a) beta''/beta = gamma''/gamma = -alpha(1-alpha)/(r^2(1-r)^2), central differences
    worst = 0.0
    for p in (1.3, 4 / 3, 2.0, 3.0, 4.0, 6.0, 10.0):
        a_ = 1 / p
        r = np.linspace(0.05, 0.95, 181)
        h = 1e-4
        for f in (beta, gamma):
            d2 = (f(p, r + h) - 2 * f(p, r) + f(p, r - h)) / h ** 2
            target = -a_ * (1 - a_) / (r ** 2 * (1 - r) ** 2) * f(p, r)
            worst = max(worst, float(np.max(np.abs(d2 - target) / np.maximum(np.abs(target), 1e-3))))
    out["second_derivative_identity_max_rel_err"] = worst

    # (b) axis inequalities A_pm(r_lam) >= lam A_pm(r1) on 1000 random + adversarial T
    rng = np.random.default_rng(85)
    mats = [(3.0, 1 / abs(8 + 0.2j), 1.2 / abs(8 + 0.2j), -2 * np.angle(8 + 0.2j))]  # paper's S
    specials = [2.0, 4 / 3, 4.0, 6.0, 1.05, 1.95, 2.05, 30.0]
    while len(mats) < 1000:
        k = len(mats)
        p = specials[k % len(specials)] if k % 3 == 0 else float(np.exp(rng.uniform(np.log(1.02), np.log(40))))
        B, C = np.exp(rng.uniform(np.log(1e-2), np.log(1e2), 2))
        if k % 17 == 0:
            B = 0.0
        if k % 19 == 0:
            C = 0.0
        if k % 7 == 0:
            C = B * (1 + 1e-6 * rng.normal())
        mats.append((p, float(B), float(C), float(rng.uniform(0, 2 * np.pi))))
    r1 = np.linspace(0, 1, 401)
    lam = np.linspace(0, 1, 41)
    worst_axis = 0.0
    for (p, B, C, psi) in mats:
        r0 = rstar(p, B, C)
        rl = (1 - lam[:, None]) * r0 + lam[:, None] * r1[None, :]
        Ap1, Am1 = B * beta(p, r1) + C * gamma(p, r1), np.abs(B * beta(p, r1) - C * gamma(p, r1))
        Apl, Aml = B * beta(p, rl) + C * gamma(p, rl), np.abs(B * beta(p, rl) - C * gamma(p, rl))
        scale = max(B, C, 1e-300)
        viol = max(float(np.max(lam[:, None] * Ap1 - Apl)), float(np.max(lam[:, None] * Am1 - Aml))) / scale
        worst_axis = max(worst_axis, viol)
    out["n_matrices"] = len(mats)
    out["axis_inequality_max_violation_rel"] = worst_axis
    # paper's S: r_* = 216/341, z_* = (91/341)(8 + i/5)
    rs = rstar(3.0, 1.0, 1.2)
    zs = (2 * rs - 1) * (8 + 0.2j)
    out["paper_S_rstar"] = rs
    out["paper_S_rstar_minus_216_over_341"] = abs(rs - 216 / 341)
    out["paper_S_zstar"] = [zs.real, zs.imag]

    # (c) independent membership test of segment points (1-lam) z_* + lam z, z in W
    nfail, ntest = 0, 0
    worst_g = 0.0
    sub = mats[:120]
    for (p, B, C, psi) in sub:
        r0 = rstar(p, B, C)
        zstar = 2 * r0 - 1
        rr = rng.uniform(0, 1, 25)
        th = rng.uniform(0, 2 * np.pi, 25)
        zz = (2 * rr - 1) + B * beta(p, rr) * np.exp(1j * th) + C * np.exp(1j * psi) * gamma(p, rr) * np.exp(-1j * th)
        for z in zz:
            for lmb in (0.05, 0.25, 0.5, 0.75, 0.95):
                w = (1 - lmb) * zstar + lmb * z
                gm = gauge_min(w, p, B, C, psi)
                ntest += 1
                worst_g = max(worst_g, gm)
                if gm > 1 + 1e-7:
                    nfail += 1
    out["segment_membership_tests"] = ntest
    out["segment_membership_failures"] = nfail
    out["segment_membership_max_min_gauge"] = worst_g
    out["pass"] = bool(worst < 1e-3 and worst_axis < 1e-10 and nfail == 0
                       and out["paper_S_rstar_minus_216_over_341"] < 1e-12)
    out["status_note"] = ("l_p^2: proved in Lean (muller_tomilov_lp2_always_star_shaped); "
                          "l_p^n (n >= 3) and l_p: open; Crouzeix growth question: open")
    return out


# ----------------------------------------------------------------------------------------------
def main():
    t0 = time.time()
    R = {"source": "arXiv:2606.22693 (Müller–Tomilov): Introduction, Section 2.3 (Proposition 2.10, Remark 2.11), Question 4.18",
         "sections": {}}
    checks = {}

    # S1 parametrisation ------------------------------------------------------------------------
    errs = []
    for p in (4.0, 6.0, 8.0, 4 / 3, 3.0, 1.5):
        for _ in range(200):
            T = RNG.normal(size=(2, 2)) + 1j * RNG.normal(size=(2, 2))
            r = RNG.uniform(0.01, 0.99)
            th = RNG.uniform(0, 2 * np.pi)
            x = np.array([r ** (1 / p), np.exp(1j * th) * (1 - r) ** (1 / p)])
            normp = np.sum(np.abs(x) ** p)
            w1 = pairing(T, x, p)
            a, b, c, d = T[0, 0], T[0, 1], T[1, 0], T[1, 1]
            w2 = a * r + d * (1 - r) + b * beta(p, r) * np.exp(1j * th) + c * gamma(p, r) * np.exp(-1j * th)
            errs.append(max(abs(w1 - w2), abs(normp - 1)))
    R["sections"]["S1_parametrisation"] = {"max_abs_error": float(max(errs)), "samples": len(errs)}
    checks["S1"] = max(errs) < 1e-12

    # S2 ellipse form + pinch ---------------------------------------------------------------------
    errs_e, errs_pinch, uniq = [], [], []
    for p in (4.0, 6.0, 8.0, 4 / 3, 3.0):
        for _ in range(100):
            B, C = RNG.uniform(0.1, 5, 2)
            ph, ps, th = RNG.uniform(0, 2 * np.pi, 3)
            r = RNG.uniform(0.01, 0.99)
            be, ga = beta(p, r), gamma(p, r)
            lhs = B * np.exp(1j * ph) * be * np.exp(1j * th) + C * np.exp(1j * ps) * ga * np.exp(-1j * th)
            eta = th + (ph - ps) / 2
            rhs = np.exp(1j * (ph + ps) / 2) * ((B * be + C * ga) * np.cos(eta) + 1j * (B * be - C * ga) * np.sin(eta))
            errs_e.append(abs(lhs - rhs))
            k = (C / B) ** (p / (p - 2))
            rs = k / (1 + k)
            errs_pinch.append(abs(B * beta(p, rs) - C * gamma(p, rs)) / (B + C))
            rr = np.linspace(1e-6, 1 - 1e-6, 20001)
            f = B * beta(p, rr) - C * gamma(p, rr)
            uniq.append(int(np.sum(np.sign(f[1:]) != np.sign(f[:-1]))))
    R["sections"]["S2_ellipse_and_pinch"] = {
        "ellipse_form_max_err": float(max(errs_e)),
        "pinch_residual_max": float(max(errs_pinch)),
        "sign_changes_of_Bbeta_minus_Cgamma": sorted(set(uniq))}
    checks["S2"] = max(errs_e) < 1e-12 and max(errs_pinch) < 1e-12 and set(uniq) == {1}

    # S3 rational t-parametrisation (exact over Q at p = 4) ---------------------------------------
    exact_ok = True
    for t in (Fraction(1, 3), Fraction(2, 1), Fraction(7, 5), Fraction(1, 1)):
        r = t ** 4 / (1 + t ** 4)
        be_t = t ** 3 / (1 + t ** 4)
        ga_t = t / (1 + t ** 4)
        # beta^4 = r^3 (1-r) and gamma^4 = r (1-r)^3 exactly
        exact_ok &= (be_t ** 4 == r ** 3 * (1 - r)) and (ga_t ** 4 == r * (1 - r) ** 3)
    errs_t = []
    for p in (4.0, 6.0, 4 / 3, 3.0):
        for t in np.geomspace(0.05, 20, 50):
            r = t ** p / (1 + t ** p)
            errs_t.append(abs(beta(p, r) - t ** (p - 1) / (1 + t ** p)) + abs(gamma(p, r) - t / (1 + t ** p)))
    R["sections"]["S3_rational_t_param"] = {"p4_exact_over_Q": bool(exact_ok), "float_max_err": float(max(errs_t))}
    checks["S3"] = exact_ok and max(errs_t) < 1e-9

    # S4 filled tube == hollow tube ----------------------------------------------------------------
    s4 = []
    for (p, B, C, psi) in [(3.0, 1 / abs(8 + .2j), 1.2 / abs(8 + .2j), -2 * np.angle(8 + .2j)),
                           (4.0, 2.0, 0.7, 1.0), (4 / 3, 1.5, 1.5, 2.5), (6.0, 0.3, 3.0, 0.4)]:
        M, xs, ys = raster_2x2(p, B, C, psi, 220)
        hs = hollow_samples(p, B, C, psi, 4000, 1024)
        ix = np.clip(np.rint((hs.real - xs[0]) / (xs[1] - xs[0])).astype(int), 0, len(xs) - 1)
        iy = np.clip(np.rint((hs.imag - ys[0]) / (ys[1] - ys[0])).astype(int), 0, len(ys) - 1)
        H = np.zeros_like(M)
        H[iy, ix] = True
        filled_not_hollow = int((M & ~binary_dilation(H, iterations=1)).sum())
        s4.append({"p": p, "B": B, "C": C, "psi": psi, "filled_pixels": int(M.sum()),
                   "filled_not_hit_by_hollow_tube": filled_not_hollow})
    R["sections"]["S4_filled_tube"] = s4
    checks["S4"] = all(d["filled_not_hit_by_hollow_tube"] == 0 for d in s4)

    # S5 the paper's l_3^2 example ------------------------------------------------------------------
    a = 8 + 0.2j
    B5, C5, psi5 = 1 / abs(a), 1.2 / abs(a), -2 * np.angle(a)
    mem = {v: bool(member_2x2(np.array([v / a]), 3.0, B5, C5, psi5, R=400001)[0]) for v in (0.0, 3.0, 6.0)}
    M5, xs5, ys5 = raster_2x2(3.0, B5, C5, psi5, 260)
    Min5 = binary_erosion(M5, iterations=1)
    cy5, cx5 = np.nonzero(Min5)
    sel = (cy5 % 2 == 0) & (cx5 % 2 == 0)
    ok5 = star_test(M5, cy5[sel], cx5[sel])
    cen5 = (xs5[cx5[sel][ok5]] + 1j * ys5[cy5[sel][ok5]]) * a  # back to original coordinates
    R["sections"]["S5_paper_l3_example"] = {
        "membership": {str(k): v for k, v in mem.items()},
        "raster_star_centres_found": int(ok5.sum()),
        "centres_original_coords_re_range": [float(cen5.real.min()), float(cen5.real.max())] if ok5.any() else None,
        "centres_original_coords_im_range": [float(cen5.imag.min()), float(cen5.imag.max())] if ok5.any() else None,
        "note": "trace centre 0 is not a star centre (paper); raster search finds star centres near "
                "the segment [d,a] at positive real part (numerical, not certified)"}
    checks["S5"] = mem[0.0] and mem[6.0] and (not mem[3.0])

    # S6 star-centre scan on l_p^2 --------------------------------------------------------------------
    ps = [4.0, 6.0, 8.0, 4 / 3]
    Bs = list(np.geomspace(0.2, 5.0, 4))
    psis = list(np.linspace(0, np.pi, 4))
    jobs = [(p, float(B), float(C), float(s), 120) for p in ps for B in Bs for C in Bs for s in psis]
    with Pool(min(6, os.cpu_count() or 1)) as pool:
        res6 = pool.map(kernel_2x2, jobs, chunksize=4)
    no_centre = [r for r in res6 if r["n_centres"] == 0]
    stage2 = [r for r in res6 if r["stage"] == 2]
    R["sections"]["S6_lp2_star_scan"] = {
        "n_matrices": len(res6), "p_values": ps,
        "n_without_raster_star_centre": len(no_centre),
        "n_needing_off_axis_centre": len(stage2),
        "examples_without_centre": no_centre[:10],
        "examples_off_axis": stage2[:10],
        "min_centres": int(min(r["n_centres"] for r in res6))}
    checks["S6"] = (len(no_centre) == 0) and all(np.isfinite([r["area_frac"] for r in res6]))

    # S7 equal diagonal (a = d) -> star centre a -------------------------------------------------------
    s7 = []
    for (p, B, C, psi) in [(4.0, 2.0, 0.5, 1.0), (4 / 3, 1.0, 3.0, 2.0), (6.0, 1.0, 1.0, 0.3), (8.0, 0.2, 4.0, 2.9)]:
        # S = [[0, B],[C e^{i psi}, 0]]: alpha = 0; use member test with alpha = 0 via a direct raster
        rr = rgrid(1500)
        be, ga = beta(p, rr), gamma(p, rr)
        A = B * be + C * ga
        D = np.abs(B * be - C * ga)
        rot = np.exp(-0.5j * psi)
        th = np.linspace(0, 2 * np.pi, 720, endpoint=False)
        pts = (B * be[:, None] * np.exp(1j * th) + C * np.exp(1j * psi) * ga[:, None] * np.exp(-1j * th)).ravel()
        pts = pts[RNG.choice(pts.size, 3000, replace=False)]
        bad = 0
        for lam in np.linspace(0, 1, 21):
            z = lam * pts
            u = rot * z
            with np.errstate(divide="ignore", invalid="ignore"):
                with np.errstate(over="ignore"):
                    g = np.nan_to_num((u.real[:, None] / A[None]) ** 2, nan=0.0) + np.nan_to_num((u.imag[:, None] / D[None]) ** 2, nan=0.0)
            bad += int((~(g <= 1 + 1e-9).any(1)).sum())
        s7.append({"p": p, "B": B, "C": C, "psi": psi, "segment_points_outside_W": bad})
    R["sections"]["S7_equal_diagonal_star"] = s7
    checks["S7"] = all(d["segment_points_outside_W"] == 0 for d in s7)

    # S8 l_p^3, l_p^4 Monte-Carlo exploration --------------------------------------------------------
    s8 = []
    for n in (3, 4):
        for p in (4.0, 4 / 3, 6.0):
            for trial in range(3):
                T = RNG.normal(size=(n, n)) + 1j * RNG.normal(size=(n, n))
                m = 400000
                x = RNG.normal(size=(m, n)) + 1j * RNG.normal(size=(m, n))
                # bias towards sparse vectors (boundary of W is often attained near faces)
                mask = RNG.uniform(size=(m, n)) < 0.25
                x[mask] *= RNG.uniform(0, 0.05, size=mask.sum())
                x /= (np.sum(np.abs(x) ** p, 1) ** (1 / p))[:, None]
                Jx = x * np.abs(x) ** (p - 2)
                w = np.sum((x @ T.T) * np.conj(Jx), 1)
                N = 140
                x0, x1, y0, y1 = w.real.min(), w.real.max(), w.imag.min(), w.imag.max()
                ix = np.clip(((w.real - x0) / (x1 - x0) * (N - 1)).round().astype(int), 0, N - 1)
                iy = np.clip(((w.imag - y0) / (y1 - y0) * (N - 1)).round().astype(int), 0, N - 1)
                M = np.zeros((N, N), bool)
                M[iy, ix] = True
                M = binary_erosion(binary_dilation(M, iterations=2), iterations=2, border_value=1)
                cy, cx = np.nonzero(binary_erosion(M, iterations=1))
                sel = (cy % 3 == 0) & (cx % 3 == 0)
                ok = star_test(M, cy[sel], cx[sel], ndir=180)
                s8.append({"n": n, "p": p, "trial": trial, "raster_star_centres": int(ok.sum()),
                           "candidates": int(sel.sum()), "fill_fraction": float(M.mean())})
    R["sections"]["S8_lp3_lp4_exploration"] = s8
    checks["S8"] = True

    # S9 Crouzeix scale ------------------------------------------------------------------------------
    def rudin_shapiro(s):
        P, Q = np.array([1.0]), np.array([1.0])
        for _ in range(s):
            P, Q = np.concatenate([P, Q]), np.concatenate([P, -Q])
        return P

    s9 = {}
    for p in (4.0, 4 / 3, 6.0, 1.5):
        q = p / (p - 1)
        alpha = abs(1 / p - 0.5)
        rows = []
        for s in range(2, 13):
            c = rudin_shapiro(s)
            m = c.size
            F = np.fft.fft(c, 64 * m)
            sup = float(np.abs(F).max())
            # truncated shift S_m: ||f(S)|| >= max(||f(S) e_0||_p, ||f(S)^T e_{m-1}||_q) = m^{max(1/p,1/q)}
            lower = m ** max(1 / p, 1 / q) / sup
            rows.append({"m": m, "sup_disc": sup, "lower_bound_ratio": lower,
                         "lower_over_m_alpha": lower / m ** alpha, "upper_e_m_alpha": math.e * m ** alpha})
        ms = np.array([r["m"] for r in rows], float)
        lb = np.array([r["lower_bound_ratio"] for r in rows])
        slope = float(np.polyfit(np.log(ms[3:]), np.log(lb[3:]), 1)[0])
        s9[f"p={p:.4g}"] = {"alpha_p": alpha, "fitted_exponent": slope, "rows": rows}
    # comparison inequality sum|x|^2 <= n^{1-2/p} (sum |x|^p)^{2/p}  (Lean: sum_sq_le_card_mul_Lp)
    worst = 0.0
    for _ in range(2000):
        n = int(RNG.integers(1, 40))
        p = float(RNG.uniform(2.01, 12))
        x = RNG.normal(size=n) * (RNG.uniform(size=n) < 0.7)
        lhs = np.sum(np.abs(x) ** 2)
        rhs = n ** (1 - 2 / p) * np.sum(np.abs(x) ** p) ** (2 / p)
        worst = max(worst, lhs - rhs)
    # 2x2 nilpotent J: W(J) = closed disc of radius rho_p = p^{-1/p} q^{-1/q}; f(z) = z gives
    # C^V_{2,p} >= C(J, z) = 1/rho_p
    nil = {}
    for p in (4.0, 4 / 3, 6.0, 2.0, 3.0):
        q = p / (p - 1)
        rr = np.linspace(0, 1, 200001)
        rho_num = float(beta(p, rr).max())
        rho = p ** (-1 / p) * q ** (-1 / q)
        nil[f"p={p:.4g}"] = {"rho_p_closed_form": rho, "rho_p_numeric": rho_num, "ratio_1_over_rho": 1 / rho}
    R["sections"]["S9_crouzeix"] = {"rudin_shapiro_shift": s9, "comparison_ineq_max_violation": worst,
                                    "nilpotent_2x2": nil}
    checks["S9"] = (worst <= 1e-9 and all(abs(v["fitted_exponent"] - v["alpha_p"]) < 0.08 for v in s9.values())
                    and all(abs(v["rho_p_closed_form"] - v["rho_p_numeric"]) < 1e-8 for v in nil.values()))

    # S10: l_p^2 star-shapedness with centre z_* = r_* a + (1 - r_*) d ----------------------------
    R["sections"]["S10_lp2_star_centre"] = s10_star_centre()
    checks["S10"] = R["sections"]["S10_lp2_star_centre"]["pass"]

    # ------------------------------------------------------------------------------------------------
    blob = json.dumps(R, default=float)
    n_nan = blob.count("NaN") + blob.count("Infinity")
    R["checks"] = {k: bool(v) for k, v in checks.items()}
    R["n_nan"] = n_nan
    R["runtime_s"] = time.time() - t0
    passed = all(checks.values()) and n_nan == 0
    R["status"] = "PASS" if passed else "FAIL"
    R["all_pass"] = bool(passed)
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as fh:
        json.dump(R, fh, indent=1, default=float)
    write_report(R)
    print(json.dumps(R["checks"]))
    print(f"S6: {R['sections']['S6_lp2_star_scan']['n_matrices']} matrices, "
          f"{R['sections']['S6_lp2_star_scan']['n_without_raster_star_centre']} without raster star centre, "
          f"{R['sections']['S6_lp2_star_scan']['n_needing_off_axis_centre']} needing off-axis centre")
    print(f"{STEM}: {R['status']} (n_nan={n_nan}, {R['runtime_s']:.1f}s)")
    return 0 if passed else 1


def write_report(R):
    S = R["sections"]
    L = []
    L.append(f"# Müller–Tomilov (arXiv:2606.22693): star-shapedness on ℓ_p^n and Crouzeix constants\n")
    L.append(f"Status: **{R['status']}**, NaN count {R['n_nan']}, runtime {R['runtime_s']:.1f} s.\n")
    L.append("## What is proved (Lean 4, `OperatorTheoryNotes/LpSpatialNumericalRange.lean`)\n")
    L.append("- `pairing2_param`, `unit_sphere_param`: the ℓ_p^2 parametrisation of ⟨Tx, Jx⟩.")
    L.append("- `ellipse_form`: slices are ellipses with semi-axes Bβ+Cγ, |Bβ−Cγ|.")
    L.append("- `pinch_iff`, `pinch_iff_ratio`, `rStar_mem`, `rStar_pinch`, `pinch_unique`: for p ≠ 2, B, C > 0 the "
             "slice degenerates exactly at r_* = κ/(1+κ), κ = (C/B)^{p/(p−2)}, and only there.")
    L.append("- `betaF_tparam`, `gammaF_tparam`, `betaF_four`, `gammaF_four`: rational t-parametrisation; at p = 4 "
             "β = t³/(1+t⁴), γ = t/(1+t⁴).")
    L.append("- `filled_tube`: every point a r + d(1−r) + bβ(r)ω + cγ(r)ω̄ with |ω| ≤ 1 lies in W(T): "
             "W(T) is the union of the *filled* slice ellipses.")
    L.append("- `star_shaped_of_diag_eq`: if a = d then W(T) ⊂ ℂ is star-shaped with centre a (all b, c, all p > 1).")
    L.append("- `sum_sq_le_card_mul_Lp`: Σ|x_i|² ≤ n^{1−2/p}(Σ|x_i|^p)^{2/p} (p > 2), the source of n^{|1/p−1/2|}.")
    L.append("- `betaF_deriv2`, `gammaF_deriv2` (β'' = −α(1−α)β/(r²(1−r)²), same for γ, α = 1/p), "
             "`concaveOn_of_pos_comb_beta_gamma`, `concaveOn_axisPlus`, `concaveOn_axisMinus_right/left`, "
             "`star_of_axes_bound`, `star_center_rStar`, `star_center_of_const_sign`, and "
             "**`muller_tomilov_lp2_always_star_shaped`** (+ `'` for arbitrary a, b, c, d ∈ ℂ): for every 1 < p < ∞ "
             "and every T ∈ L(ℓ_p^2), W(T) is star-shaped; centre z_* = r_* a + (1−r_*) d when p ≠ 2 and bc ≠ 0, "
             "any point of [d, a] otherwise. `rStar_paper_example`: r_* = 216/341 for the paper's S.\n")
    L.append("## Numerical checks\n")
    L.append(f"- S1 parametrisation: max error {S['S1_parametrisation']['max_abs_error']:.2e} over "
             f"{S['S1_parametrisation']['samples']} samples.")
    L.append(f"- S2 ellipse form error {S['S2_ellipse_and_pinch']['ellipse_form_max_err']:.2e}; pinch residual "
             f"{S['S2_ellipse_and_pinch']['pinch_residual_max']:.2e}; sign changes of Bβ−Cγ on (0,1): "
             f"{S['S2_ellipse_and_pinch']['sign_changes_of_Bbeta_minus_Cgamma']}.")
    L.append(f"- S3 p = 4 rational parametrisation exact over ℚ: {S['S3_rational_t_param']['p4_exact_over_Q']}.")
    L.append("- S4 filled vs hollow tube (raster): " + ", ".join(
        f"p={d['p']:.3g}: {d['filled_not_hit_by_hollow_tube']} uncovered" for d in S["S4_filled_tube"]) + ".")
    s5 = S["S5_paper_l3_example"]
    L.append(f"- S5 paper's ℓ_3^2 example: membership {s5['membership']}; raster star centres found: "
             f"{s5['raster_star_centres_found']}, real parts in {s5['centres_original_coords_re_range']} "
             f"(original coordinates).")
    s6 = S["S6_lp2_star_scan"]
    L.append(f"- S6 ℓ_p^2 scan (p ∈ {{4, 6, 8, 4/3}}, normal form α = 1, b = B, c = C e^{{iψ}}): "
             f"{s6['n_matrices']} matrices; without raster star centre: {s6['n_without_raster_star_centre']}; "
             f"needing an off-axis centre: {s6['n_needing_off_axis_centre']}.")
    L.append("- S7 equal diagonal: " + ", ".join(
        f"p={d['p']:.3g}: {d['segment_points_outside_W']} bad" for d in S["S7_equal_diagonal_star"]) + ".")
    s8 = S["S8_lp3_lp4_exploration"]
    L.append(f"- S8 ℓ_p^3 / ℓ_p^4 Monte-Carlo (raster, heuristic): star centres found in "
             f"{sum(1 for d in s8 if d['raster_star_centres'] > 0)}/{len(s8)} random samples.")
    s9 = S["S9_crouzeix"]
    L.append("- S9 Crouzeix scale (truncated shift, Rudin–Shapiro polynomials): fitted exponents " + ", ".join(
        f"{k}: {v['fitted_exponent']:.3f} (α_p = {v['alpha_p']:.3f})" for k, v in s9["rudin_shapiro_shift"].items())
        + f"; comparison inequality max violation {s9['comparison_ineq_max_violation']:.2e}; 2×2 nilpotent "
        "lower bounds C^V_{2,p} ≥ 1/ρ_p = p^{1/p} q^{1/q}: " + ", ".join(
            f"{k}: {v['ratio_1_over_rho']:.4f}" for k, v in s9["nilpotent_2x2"].items()) + ".\n")
    L.append("## Status of the open problems (honest)\n")
    s10 = S["S10_lp2_star_centre"]
    L.append(f"- S10: β''/β identity max rel. error {s10['second_derivative_identity_max_rel_err']:.2e}; "
             f"axis inequality A_±(r_λ) ≥ λA_±(r_1) on {s10['n_matrices']} matrices, max violation "
             f"{s10['axis_inequality_max_violation_rel']:.2e}; independent membership of "
             f"{s10['segment_membership_tests']} segment points [z_*, z]: {s10['segment_membership_failures']} failures; "
             f"paper's S: r_* = {s10['paper_S_rstar']:.6f} (216/341), z_* = {s10['paper_S_zstar'][0]:.4f} + "
             f"{s10['paper_S_zstar'][1]:.4f}i.\n")
    L.append("- **ℓ_p^2: solved (positive).** For every 1 < p < ∞ and every T ∈ L(ℓ_p^2), W(T) is star-shaped "
             "(Lean: `muller_tomilov_lp2_always_star_shaped`, standard axioms). Proof: filled-tube theorem + "
             "concavity of A_+ on [0,1] and of A_− on [0,r_*] and [r_*,1] (from β''/β = γ''/γ = −α(1−α)/(r²(1−r)²)), "
             "with A_−(r_*) = 0; the centres c(r) = r a + (1−r) d are affine in r and the axis directions do not depend on r.")
    L.append("- **ℓ_p^n (n ≥ 3) and ℓ_p: still open.** S8 is a heuristic raster exploration only; the paper's "
             "Remark 2.11 shows that block embeddings do not transfer the 2×2 mechanism.")
    L.append("- Question 4.18 of arXiv:2606.22693 (finite-dimensional Crouzeix growth): **still open**. The bench reproduces the lower "
             "scale n^{α_p} (Rudin–Shapiro) and the comparison inequality; no upper bound C_p n^{α_p} for general "
             "T is claimed.")
    L.append("- An exact ℚ[i] certificate of an empty star kernel cannot exist on ℓ_p^2: "
             "by the theorem above every W(T) there is star-shaped.")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as fh:
        fh.write("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
