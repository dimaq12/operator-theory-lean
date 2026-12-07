#!/usr/bin/env python3
"""
Numerical companion.

(I)  Müller--Tomilov arXiv:2612.00340, Section 6 (irrational rotations):
     numerical certificate for Lemma 6.1 (cocycle h_t), the weights beta_k,
     the backward intertwiner b_k (finiteness of sup_k b~_k on compacts away from
     lambda^{-1}), the fiber intertwining V_x S_x = S_{Rx} V_x, exact l_q norms
     of S_x, V_x for q in {1, 2, inf} (the Banach-scale input for
     L^p(T, l_q(Z))), and the Domar hypotheses for every fiber.
     The machine-checked statements are in
     OperatorTheoryNotes/IrrationalRotationHyperinvariant.lean.

(II) Lorist--van Neerven--Veraar--Weis arXiv:2608.20266, Section 3.4, open question
     stated after Corollary 3.10:
     R-sectorial operator without maximal regularity on l^1 / L^1?
     Probe on l^1_N: the exact L^1(R_+; l^1_N) maximal-regularity constant
         M(A) = max_i int_0^inf ||A e^{-tA} e_i||_1 dt
     (Minkowski upper bound + approximate-identity lower bound), against a
     certified lower bound for the R-bound of {lam (lam + A)^{-1}} obtained
     from the l^1 square function (Szarek constant 1/sqrt 2).
     This is a probe: it does not resolve the open problem.

CPU only, deterministic.
"""
import os
os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(v, "1")

import json
import math
import sys
import time

import numpy as np
from scipy.linalg import expm

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "05_rotation_hyperinvariant"
T0 = time.time()
ALPHA = (math.sqrt(5.0) - 1.0) / 2.0  # irrational rotation number
CHECKS = {}
RES = {}


def check(name, ok, info=None):
    CHECKS[name] = bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  {info}" if info is not None else ""))


def g_rot(y):
    """lift of d(x,1)/pi: 2|y - round y|"""
    return 2.0 * np.abs(y - np.round(y))


def h_t(t, y):
    """h_t(y) = min_{0<=j<=floor t} (j + t g(y - j alpha)); exact (terms j>t exceed F_0)."""
    y = np.asarray(y, dtype=float)
    best = t * g_rot(y)
    for j in range(1, int(math.floor(t)) + 1):
        best = np.minimum(best, j + t * g_rot(y - j * ALPHA))
    return best


# ---------------------------------------------------------------- (I.1) cocycle
Y = np.linspace(0.0, 1.0, 4001)
ts = [0.5, 1.0, 3.0, 10.0, 31.6, 100.0]
rec_err, bound_ok, lip_ok, mono_ok = 0.0, True, True, True
prev = None
for t in ts:
    h = h_t(t, Y)
    hR = h_t(t, Y + ALPHA)
    rhs = np.minimum(t * g_rot(Y + ALPHA), 1.0 + h)
    rec_err = max(rec_err, float(np.max(np.abs(hR - rhs))))
    bound_ok &= bool(np.all(h >= -1e-12) and np.all(h <= t * g_rot(Y) + 1e-12))
    if prev is not None:
        tp, hp = prev
        d = h - hp
        mono_ok &= bool(np.all(d >= -1e-12))
        lip_ok &= bool(np.all(d <= (t - tp) + 1e-12))
    prev = (t, h)
check("cocycle recursion h_t(Rx)=min(t g(Rx),1+h_t(x))", rec_err < 1e-12, f"max err {rec_err:.2e}")
check("0 <= h_t <= t g", bound_ok)
check("monotone in t and h_v-h_t <= v-t", mono_ok and lip_ok)

# x-Lipschitz constant 2t
t = 10.0
h = h_t(t, Y)
slopes = np.abs(np.diff(h)) / np.diff(Y)
check("h_t is 2t-Lipschitz in x", float(slopes.max()) <= 2 * t + 1e-6, f"max slope {slopes.max():.3f} <= {2*t}")

# ||h_t||/t -> 0
Ys = np.linspace(0.0, 1.0, 2001)
sup_ratio = {}
for t in [10.0, 100.0, 1000.0, 5000.0]:
    sup_ratio[t] = float(h_t(t, Ys).max() / t)
vals = list(sup_ratio.values())
tt = np.array(list(sup_ratio.keys())); rr = np.array(vals)
decay_exp = float(np.polyfit(np.log(tt), np.log(rr), 1)[0])
check("||h_t||_inf / t decreasing to 0", all(a > b for a, b in zip(vals, vals[1:])) and vals[-1] < 0.05
      and decay_exp < -0.3, f"{ {k: round(v, 5) for k, v in sup_ratio.items()} }, fitted exponent {decay_exp:.3f}")
RES["sup_h_over_t_fitted_exponent"] = decay_exp
RES["sup_h_over_t"] = sup_ratio

# eventual increment on E_c = {g(y+alpha) >= c}
inc = {}
for c in [0.5, 0.2, 0.1]:
    mask = g_rot(Ys + ALPHA) >= c
    t_ok = None
    for t in [2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0, 500.0]:
        d = h_t(t, Ys[mask] + ALPHA) - h_t(t, Ys[mask])
        if np.max(np.abs(d - 1.0)) < 1e-12:
            t_ok = t
            break
    inc[c] = t_ok
check("eventual increment h_t(Rx)=h_t(x)+1 on {g(Rx)>=c}", all(v is not None for v in inc.values()),
      f"first t from grid: {inc}")
RES["increment_threshold_t"] = {str(k): v for k, v in inc.items()}

# ---------------------------------------------------------------- (I.2) weights and Domar
KMAX = 2500
xs = np.linspace(0.003, 0.997, 333)  # grid on [0,1)


def pq_table(y):
    """p_n = h_{sqrt n}(y), q_n = sqrt n - p_n for n = 0..KMAX+1 (vectorised over y)."""
    P = np.empty((KMAX + 2, y.size))
    for n in range(KMAX + 2):
        P[n] = h_t(math.sqrt(n), y)
    Q = np.sqrt(np.arange(KMAX + 2))[:, None] - P
    return P, Q


P_x, Q_x = pq_table(xs)
P_R, Q_R = pq_table(xs + ALPHA)
n_idx = np.arange(KMAX + 2)[:, None]
# log beta_n (n>=1) = -4n - 5p_n ; log beta_{-n} = -4n - 5q_n ; log beta_0 = 0
logb_pos_x = -4 * n_idx - 5 * P_x
logb_neg_x = -4 * n_idx - 5 * Q_x
logb_pos_R = -4 * n_idx - 5 * P_R
logb_neg_R = -4 * n_idx - 5 * Q_R
for arr in (logb_pos_x, logb_neg_x, logb_pos_R, logb_neg_R):
    arr[0] = 0.0


def logbeta(k, which):
    if which == "x":
        return logb_pos_x[k] if k >= 0 else logb_neg_x[-k]
    return logb_pos_R[k] if k >= 0 else logb_neg_R[-k]


steps_ok = bool(np.all(np.diff(P_x, axis=0) >= -1e-12) and np.all(np.diff(Q_x, axis=0) >= -1e-12)
                and np.all(np.diff(P_x, axis=0) <= np.diff(np.sqrt(np.arange(KMAX + 2)))[:, None] + 1e-12)
                and np.all(np.diff(Q_x, axis=0) <= np.diff(np.sqrt(np.arange(KMAX + 2)))[:, None] + 1e-12))
check("0 <= p_n - p_{n-1}, q_n - q_{n-1} <= sqrt n - sqrt(n-1)", steps_ok)

# Domar: log v_k = sum_{j<k} log beta_j (k>0); log v_k = -sum_{j=k}^{-1} log beta_j (k<0)
lv_pos = np.vstack([np.zeros(xs.size), np.cumsum(logb_pos_x[:KMAX], axis=0)])  # k = 0..KMAX
lv_neg = np.vstack([np.zeros(xs.size), np.cumsum(-logb_neg_x[1:KMAX + 1], axis=0)])  # k = 0,-1,..,-KMAX
conc = np.all(np.diff(lv_pos, 2, axis=0) <= 1e-9)
conv = np.all(np.diff(lv_neg, 2, axis=0) >= -1e-9)  # m=|k| -> log v_{-m}; reflection keeps convexity
k = np.arange(1, KMAX + 1)[:, None]
root_pos = np.exp(lv_pos[1:] / k).sum(axis=0)
root_neg = np.exp(-lv_neg[1:] / k).sum(axis=0)  # v_k^{1/k} with k<0: exp(log v_k / k), k=-|k|
liminf_pos = (lv_pos[3:] / (k[2:] ** 2)).max()
check("Domar (i): log v_k concave k>=0, convex k<=0, every fiber", bool(conc and conv))
check("Domar (ii): sum_k v_k^{1/k} finite (uniform in x)", float(max(root_pos.max(), root_neg.max())) < 10,
      f"max partial sums {root_pos.max():.4f}, {root_neg.max():.4f}")
check("Domar (iii): log v_k/k^2 <= -4/3 < -log 3 for k>=3", float(liminf_pos) <= -4 / 3 + 1e-12,
      f"max {liminf_pos:.4f}, -log3={-math.log(3):.4f}")

# ---------------------------------------------------------------- (I.3) backward intertwiner
# log b~_k (k>0) = sum_{j=0}^{k-1} (log beta_{j-1}(Rx) - log beta_j(x))
inc_pos = np.array([logbeta(j - 1, "R") - logbeta(j, "x") for j in range(KMAX)])
logbt_pos = np.cumsum(inc_pos, axis=0)                     # k = 1..KMAX
# log b~_k (k<0) = sum_{j=k}^{-1} (log beta_j(x) - log beta_{j-1}(Rx))
inc_neg = np.array([logbeta(-m, "x") - logbeta(-m - 1, "R") for m in range(1, KMAX + 1)])
logbt_neg = np.cumsum(inc_neg, axis=0)                     # k = -1..-KMAX
logbt = np.vstack([logbt_neg[::-1], np.zeros(xs.size), logbt_pos])  # k = -KMAX..KMAX
Csup = logbt.max(axis=0)
gR = g_rot(xs + ALPHA)
away = gR >= 0.25
tail_slope_pos = (logbt_pos[-1] - logbt_pos[-501]) / 500.0
tail_slope_neg = (logbt_neg[-1] - logbt_neg[-501]) / 500.0
argmax_k = np.argmax(logbt, axis=0) - KMAX
check("sup_k log b~_k finite and attained inside window on {g(Rx)>=1/4}",
      bool(np.all(np.isfinite(Csup[away])) and np.all(np.abs(argmax_k[away]) < KMAX - 500)),
      f"max C = {Csup[away].max():.2f}, max |argmax k| = {np.abs(argmax_k[away]).max()}")
check("tails of log b~_k decrease with slope ~ -1 on {g(Rx)>=1/4}",
      bool(np.all(tail_slope_pos[away] < -0.8) and np.all(tail_slope_neg[away] < -0.8)),
      f"slopes in [{min(tail_slope_pos[away].min(), tail_slope_neg[away].min()):.3f}, "
      f"{max(tail_slope_pos[away].max(), tail_slope_neg[away].max()):.3f}]")
# normalisation b_0 = g(Rx) exp(-C(x)) gives b_k <= g(Rx) <= 1
logb = logbt - Csup + np.log(np.maximum(gR, 1e-300))
check("normalised b_k(x) <= g(Rx) <= 1 on {g(Rx)>=1/4}",
      bool(np.all(np.exp(logb[:, away]) <= gR[away] + 1e-12)))
# C(x) grows as Rx -> 1 (x -> lambda^{-1})
order = np.argsort(gR)
near = order[:5]
RES["C_near_lambda_inv"] = [(float(gR[i]), float(Csup[i])) for i in near]
RES["C_away_max"] = float(Csup[away].max())
check("C(x) blows up near lambda^{-1} (needs x-dependent b_0)", float(Csup[near].max()) > float(Csup[away].max()),
      f"C at g(Rx)={gR[near[0]]:.4f}: {Csup[near[0]]:.2f}; away max {Csup[away].max():.2f}")

# recursion residual b_{k+1}(x) beta_k(x) = b_k(x) beta_{k-1}(Rx), in logs
res = 0.0
for kk in range(-KMAX + 1, KMAX - 1):
    lhs = logb[kk + 1 + KMAX] + logbeta(kk, "x")
    rhs = logb[kk + KMAX] + logbeta(kk - 1, "R")
    res = max(res, float(np.max(np.abs(lhs - rhs)[away])))
check("weight recursion b_{k+1}beta_k(x) = b_k beta_{k-1}(Rx)", res < 1e-8, f"max log-residual {res:.2e}")

# ---------------------------------------------------------------- (I.4) fiber matrices, l_q norms
Nw = 60  # truncated window k=-Nw..Nw
ok_comm, ok_norm = True, True
comm_res = 0.0
for i in np.where(away)[0][::40]:
    ks = np.arange(-Nw, Nw + 1)
    S_x = np.zeros((ks.size, ks.size)); S_R = np.zeros_like(S_x); V_x = np.zeros_like(S_x)
    for a, kk in enumerate(ks):
        if a + 1 < ks.size:
            S_x[a + 1, a] = math.exp(float(logbeta(kk, "x")[i]))
            S_R[a + 1, a] = math.exp(float(logbeta(kk, "R")[i]))
        if a >= 1:
            V_x[a - 1, a] = math.exp(float(logb[kk + KMAX, i]))
    A = V_x @ S_x
    B = S_R @ V_x
    inner = slice(2, ks.size - 2)
    scale = max(np.abs(A[inner, inner]).max(), 1e-300)
    comm_res = max(comm_res, float(np.abs(A - B)[inner, inner].max() / scale))
    supb = np.abs(V_x).max()
    n1 = np.abs(V_x).sum(axis=0).max(); ninf = np.abs(V_x).sum(axis=1).max(); n2 = np.linalg.norm(V_x, 2)
    ok_norm &= abs(n1 - supb) < 1e-12 and abs(ninf - supb) < 1e-12 and abs(n2 - supb) < 1e-9 * max(supb, 1)
check("fiber intertwining V_x S_x = S_{Rx} V_x (interior of window)", comm_res < 1e-9, f"rel res {comm_res:.2e}")
check("||V_x||_{l_q} = sup_k b_k(x) for q=1,2,inf (Riesz-Thorin: all q)", ok_norm)

# ---------------------------------------------------------------- (I.5) ergodic step sanity
rng = np.random.default_rng(27)
Z = rng.random(200000)
cfun = lambda y: np.floor(7 * np.sin(2 * np.pi * y) ** 2 + 3 * np.cos(6 * np.pi * y))
mean_drift = float(np.mean(cfun((Z + ALPHA) % 1.0) - cfun(Z)))
check("integral of c(Rx)-c(x) = 0 for bounded c (so c(Rx)<=c(x)-1 is impossible)", abs(mean_drift) < 0.05,
      f"MC mean {mean_drift:.4f}")

# ---------------------------------------------------------------- (II) DMR on l^1 probe
TQ = np.concatenate([[0.0], np.logspace(-6, 3, 1400)])


def dmr_l1_constant(A):
    """M(A) = max_i int_0^inf ||A e^{-tA} e_i||_1 dt (trapezoid in t on log grid + tail)."""
    w, Vv = np.linalg.eig(A)
    Vi = np.linalg.inv(Vv)
    vals = []
    for t in TQ:
        K = (Vv * (w * np.exp(-t * w))) @ Vi
        vals.append(np.abs(K.real).sum(axis=0))
    vals = np.array(vals)
    integ = np.trapezoid(vals, TQ, axis=0)
    return float(integ.max())


def sect_and_R_lb(A, nlam=40, trials=60):
    """sup_lam ||lam(lam+A)^{-1}||_1 and a certified lower bound for the R-bound on l^1."""
    N = A.shape[0]
    lams = np.logspace(-3, math.log10(max(4.0 * np.abs(np.diag(A)).max(), 10.0)), nlam)
    Ts = [lam * np.linalg.inv(lam * np.eye(N) + A) for lam in lams]
    sect = max(np.abs(T).sum(axis=0).max() for T in Ts)
    best = sect  # one-operator families give the uniform bound
    r = np.random.default_rng(5)
    for _ in range(trials):
        m = r.integers(2, nlam + 1)
        idx = r.choice(nlam, size=m, replace=False)
        cols = r.integers(0, N, size=m)
        X = np.zeros((m, N)); X[np.arange(m), cols] = 1.0
        Yv = np.array([Ts[j] @ X[a] for a, j in enumerate(idx)])
        num = np.sqrt((Yv ** 2).sum(axis=0)).sum()
        den = np.sqrt((X ** 2).sum(axis=0)).sum()
        best = max(best, num / den / math.sqrt(2.0))
    return float(sect), float(best)


dmr = {}
# family 1: diagonal A = diag(2^n) -> M = 1 exactly
for N in [4, 8, 16]:
    A = np.diag(2.0 ** np.arange(N))
    dmr[f"diag_N{N}"] = {"M": dmr_l1_constant(A)}
check("diagonal positive A on l^1: L^1-DMR constant M = 1", all(abs(v["M"] - 1) < 2e-3 for v in dmr.values()),
      {k: round(v["M"], 5) for k, v in dmr.items()})
# family 2: A = D (I + kappa S), D = diag(2^n), S lower shift
fam2 = {}
for kappa in [0.5, 1.0]:
    for N in [4, 8, 12, 16]:
        D = np.diag(2.0 ** np.arange(N))
        Sh = np.diag(np.ones(N - 1), -1)
        A = D @ (np.eye(N) + kappa * Sh)
        M = dmr_l1_constant(A)
        sect, Rlb = sect_and_R_lb(A)
        fam2[f"k{kappa}_N{N}"] = {"M": M, "sect": sect, "R_lb": Rlb, "M_over_Rlb": M / Rlb}
dmr.update(fam2)
ratios = [v["M_over_Rlb"] for v in fam2.values()]
check("probe family D(I+kS): all constants finite, no NaN", all(np.isfinite(list(v.values())).all() for v in fam2.values()),
      f"M/R_lb range [{min(ratios):.3f}, {max(ratios):.3f}]")
RES["dmr_l1_probe"] = dmr

# ---------------------------------------------------------------- summary
nan_free = all(np.isfinite(np.array([x for v in dmr.values() for x in v.values()])))
nan_free &= bool(np.all(np.isfinite(Csup[away])))
check("0 NaN in all reported quantities", nan_free)
RES["checks"] = CHECKS
RES["alpha"] = ALPHA
RES["runtime_s"] = round(time.time() - T0, 2)
npass = sum(CHECKS.values())
RES["pass"] = f"{npass}/{len(CHECKS)}"
ALL_PASS = npass == len(CHECKS)
RES["all_pass"] = bool(ALL_PASS)
RES["status"] = "PASS" if ALL_PASS else "FAIL"
with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
    json.dump(RES, f, indent=2, default=float)

fam_lines = "\n".join(
    f"| {k} | {v['M']:.4f} | {v['sect']:.4f} | {v['R_lb']:.4f} | {v['M_over_Rlb']:.4f} |" for k, v in fam2.items())
report = f"""# hyperinvariant construction on L^p(T, l_q(Z)) and DMR on l^1

Run: {time.strftime('%Y-%m-%d %H:%M:%S')}, runtime {RES['runtime_s']} s, alpha = (sqrt5-1)/2.
Checks: **{npass}/{len(CHECKS)} PASS**.

## I. Müller--Tomilov arXiv:2612.00340, Section 6 (irrational rotations)

| quantity | value |
|---|---|
| recursion error h_t(Rx) - min(t g(Rx), 1 + h_t(x)) | {rec_err:.1e} |
| sup h_t / t at t = 10, 100, 1000, 5000 | {', '.join(f'{v:.4f}' for v in sup_ratio.values())} (fitted t^{decay_exp:.3f}) |
| first t (grid) with h_t(Rx)=h_t(x)+1 on g(Rx)>=0.5, 0.2, 0.1 | {', '.join(str(v) for v in inc.values())} |
| max_x sup_k log b~_k(x) on g(Rx) >= 1/4 | {Csup[away].max():.3f} |
| sup_k log b~_k at g(Rx) = {gR[near[0]]:.4f} | {Csup[near[0]]:.3f} |
| fiber intertwining relative residual | {comm_res:.1e} |
| max_k log v_k / k^2 (k >= 3) vs -log 3 | {liminf_pos:.4f} vs {-math.log(3):.4f} |

Machine-checked in `OperatorTheoryNotes/IrrationalRotationHyperinvariant.lean` (44 theorems,
standard axioms only): cocycle bounds, recursion, increment rule, Lipschitz continuity, steps of
p_n, q_n, the uniform estimate h_t <= J + eps t for every irrational alpha (hence ||h_t||/t -> 0),
the eventual increment on {{g(Rx) >= c}}, Domar (i)-(iii) for logarithmic weights a_n >= 4n and for
a_n = 4n + 5 p_n, the telescoping bound of the backward-intertwiner weights, the fiber
intertwining identity, standard tails, the fiber step e_c in M_x => e_(c-1) in M_(Rx), and the
ergodic dichotomy (all E_c null or all conull).

Banach scale. Every step of the hyperinvariance argument except the fiber decomposition is
q-independent: ||S_x||_(l_q) = sup_k beta_k(x), ||V_x||_(l_q) = sup_k b_k(x) for all q (checked
exactly for q = 1, 2, inf), V S = S V is a coordinate identity, and the fiber step and the ergodic
step use no orthogonality. The two remaining inputs for L^p(T, l_q(Z)), 1 <= p, q < inf, are
(a) Domar's theorem on weighted l^q (Domar 1981 is stated for weighted l^p, 1 <= p < inf) and
(b) the description of closed L^inf-submodules of L^p(T; l_q) as {{f : f(x) in M_x a.e.}} with a
measurable closed-subspace-valued M_x (decomposable sets, Hiai--Umegaki 1977), together with a
Castaing representation to pass S M in M and V M in M to the fibers. These are literature inputs,
not machine-checked here; the extension is a paper-level argument, not a Lean theorem.

The backward intertwiner needs an x-dependent normalisation b_0(x): sup_k b~_k(x) is finite on
compacts avoiding lambda^(-1) but grows as Rx -> 1 (table above), exactly as in the paper.

## II. Lorist--van Neerven--Veraar--Weis arXiv:2608.20266, Section 3.4 (open question after Corollary 3.10)

Exact formula used: on L^1(R_+; l^1_N), the maximal-regularity operator f -> int_0^t A e^(-(t-s)A) f(s) ds
has norm M(A) = max_i int_0^inf ||A e^(-tA) e_i||_1 dt (Minkowski for the upper bound, the
convex function x -> int ||K(t)x|| dt is maximised at extreme points +-e_i; approximate identities
eta^(-1) 1_[0,eta] e_i give the lower bound).

Consequence: for every positive diagonal A on l^1, M(A) = 1 (each kernel lam e^(-lam t) has
L^1-norm 1), so a counterexample on l^1 must be non-diagonal. Probe family A = D(I + kappa S):

| case | M(A) | sup ||lam(lam+A)^-1||_1 | R-bound lower bound | M / R_lb |
|---|---|---|---|---|
{fam_lines}

Finite-dimensional constants are always finite; the probe records growth rates only. The open
question after Corollary 3.10 is **not** resolved by these computations.
"""
with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
    f.write(report)
failed = [k for k, v in CHECKS.items() if not v]
if failed:
    for k in failed:
        print(f"FAIL: {k}")
    print(f"05_rotation_hyperinvariant FAIL {npass}/{len(CHECKS)} runtime {RES['runtime_s']}s")
    sys.exit(1)
print(f"05_rotation_hyperinvariant PASS {npass}/{len(CHECKS)} runtime {RES['runtime_s']}s")
sys.exit(0)
