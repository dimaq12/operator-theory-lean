#!/usr/bin/env python3
"""Numerical companion.

Part G: Oliva-Maza--Tomilov arXiv:2606.02807, Section 5.2 (the question following Remark 5.2)
        and Theorem 6.2 (Guichardet conditions / incomplete tensor products of operators).
Part D: Król--Latushkin--Tomilov arXiv:2611.14951 (diffusion phenomenon), Theorem 1.4 and Section 5.2.

Checks are finite-dimensional / scalar models of the mechanisms formalized in
OperatorTheoryNotes/IncompleteTensorProducts.lean.  CPU only.
"""
import json, math, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "04_tensor_products_and_diffusion"
rng = np.random.default_rng(20261207)
results = {}
checks = {}


def opnorm(M):
    return float(np.linalg.norm(M, 2))


# ---------------- Part G ----------------
# G0: finite tensor products: ||A_1 x ... x A_N|| = prod ||A_n||, and multiplicativity on elementary tensors
N0 = 8
As = [rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)) for _ in range(N0)]
K = As[0]
for A in As[1:]:
    K = np.kron(K, A)
lhs = opnorm(K)
rhs = float(np.prod([opnorm(A) for A in As]))
us = [rng.normal(size=2) + 1j * rng.normal(size=2) for _ in range(N0)]
x = us[0]
for u in us[1:]:
    x = np.kron(x, u)
img = float(np.linalg.norm(K @ x))
img_pred = float(np.prod([np.linalg.norm(A @ u) for A, u in zip(As, us)]))
results["G0_kron_norm_identity_relerr"] = abs(lhs - rhs) / rhs
results["G0_elementary_multiplicativity_relerr"] = abs(img - img_pred) / img_pred
checks["G0"] = results["G0_kron_norm_identity_relerr"] < 1e-10 and results["G0_elementary_multiplicativity_relerr"] < 1e-10

# G1: Guichardet conditions (c) of Theorem 6.2 of arXiv:2606.02807, tested on a convergent and on a
# divergent sequence, with y_n = e_0.
#   convergent: A_n = I + c_n R_n, c_n = 0.5/n^2, ||R_n|| = 1 random;
#   divergent:  A_n = D = diag(1/2, 2).
# For each sequence compute the partial products  Pmax_N = prod_{n<N} max(1, ||A_n||)  and
# Pdiag_N = prod_{n<N} <A_n y_n, y_n>  and the Guichardet sum  S_N = sum_{n<N} |1 - <A_n y_n, y_n>|.
Nmax = 4000
e0 = np.array([1.0, 0.0])
c = 0.5 / np.arange(1, Nmax + 1) ** 2
mx = np.empty(Nmax); dg = np.empty(Nmax)
for n in range(Nmax):
    R = rng.normal(size=(2, 2)); R /= opnorm(R)
    A = np.eye(2) + c[n] * R
    mx[n] = max(1.0, opnorm(A)); dg[n] = float(e0 @ A @ e0)
Pmax = np.cumprod(mx); Pdiag = np.cumprod(dg); S = np.cumsum(np.abs(1.0 - dg))
csum = float(c.sum())
# genuine bounds: ||A_n|| <= 1 + c_n gives Pmax_N <= exp(sum c_n); |1 + z| >= exp(-2|z|) for |z| <= 1/2
# gives |Pdiag_N| >= exp(-2 sum c_n) > 0; the Cauchy tail gives |Pdiag_N - Pdiag_M| <= |Pdiag_M| (exp(2 tail_M) - 1).
Ms = [250, 500, 1000, 2000]
tails = {M: float(c[M:].sum()) for M in Ms}
cauchy = {M: float(abs(Pdiag[-1] - Pdiag[M - 1]) / abs(Pdiag[M - 1])) for M in Ms}
cauchy_bound = {M: math.expm1(2 * tails[M]) for M in Ms}
results["G1_conv_sum_c"] = csum
results["G1_conv_sup_partial_prod_max1norm"] = float(Pmax.max())
results["G1_conv_bound_exp_sum_c"] = math.exp(csum)
results["G1_conv_prod_diag_limit_proxy"] = float(Pdiag[-1])
results["G1_conv_min_abs_partial_prod_diag"] = float(np.abs(Pdiag).min())
results["G1_conv_lower_bound_exp_minus_2sum_c"] = math.exp(-2 * csum)
results["G1_conv_guichardet_sum"] = float(S[-1])
results["G1_conv_cauchy_rel_increment"] = {str(M): cauchy[M] for M in Ms}
results["G1_conv_cauchy_rel_bound"] = {str(M): cauchy_bound[M] for M in Ms}
conv_ok = (Pmax.max() <= math.exp(csum) * (1 + 1e-12)
           and np.all(np.diff(Pmax) >= -1e-15)                     # monotone and bounded => converges
           and np.abs(Pdiag).min() >= math.exp(-2 * csum)
           and abs(Pdiag[-1]) > 0.5
           and S[-1] <= csum * (1 + 1e-12)
           and all(cauchy[M] <= cauchy_bound[M] * (1 + 1e-9) for M in Ms)
           and cauchy[2000] < 1e-3)
# divergent sequence: the same quantities computed from the matrix D itself
Dg = np.diag([0.5, 2.0])
ND = np.array([10, 20, 40, 60])
dmax = max(1.0, opnorm(Dg)); ddiag = float(e0 @ Dg @ e0)
Pmax_D = {int(N): dmax ** int(N) for N in ND}
Pdiag_D = {int(N): ddiag ** int(N) for N in ND}
S_D = {int(N): int(N) * abs(1.0 - ddiag) for N in ND}
results["G1_div_partial_prod_max1norm"] = {str(k): v for k, v in Pmax_D.items()}
results["G1_div_partial_prod_diag"] = {str(k): v for k, v in Pdiag_D.items()}
results["G1_div_guichardet_sum"] = {str(k): v for k, v in S_D.items()}
div_ok = (all(Pmax_D[int(N)] >= 2.0 ** int(N) * (1 - 1e-12) for N in ND)          # unbounded
          and Pmax_D[60] > 1e17 * math.exp(csum)                                       # exceeds the convergent bound
          and all(Pdiag_D[int(N)] <= 0.5 ** int(N) * (1 + 1e-12) for N in ND)       # collapses to 0
          and Pdiag_D[60] < 1e-17
          and S_D[60] >= 30 - 1e-9)
results["G1_convergent_pass"] = bool(conv_ok)
results["G1_divergent_pass"] = bool(div_ok)
checks["G1"] = bool(conv_ok and div_ok)

# G2: degenerate regime A_n = diag(1/2, 2), y_n = e_0.
D = np.diag([0.5, 2.0])
normD = opnorm(D); normDe0 = float(np.linalg.norm(D @ e0))
trunc = {}
for Kfree in (0, 3, 10):
    vals = []
    for Ntot in (Kfree + 5, Kfree + 20, Kfree + 60):
        # worst case u_n = e_1 on the free block
        vals.append(2.0 ** Kfree * 0.5 ** (Ntot - Kfree))
    trunc[str(Kfree)] = vals
# explicit finite check: (D x ... x D)(e1^{xK} x e0^{x(N-K)}) has norm 2^K 2^{-(N-K)}
Kf, Nt = 3, 10
DK = D
for _ in range(Nt - 1):
    DK = np.kron(DK, D)
e1 = np.array([0.0, 1.0])
v = e1
for _ in range(Kf - 1):
    v = np.kron(v, e1)
for _ in range(Nt - Kf):
    v = np.kron(v, e0)
results["G2_normD"] = normD
results["G2_norm_D_e0"] = normDe0
results["G2_prod_norm_N60"] = normD ** 60
results["G2_truncated_image_norms"] = trunc
results["G2_explicit_kron_relerr"] = abs(np.linalg.norm(DK @ v) - 2.0 ** Kf * 0.5 ** (Nt - Kf)) / (2.0 ** Kf * 0.5 ** (Nt - Kf))
checks["G2"] = bool(abs(normD - 2) < 1e-12 and abs(normDe0 - 0.5) < 1e-12 and trunc["10"][-1] < 1e-14
                    and results["G2_explicit_kron_relerr"] < 1e-10)

# ---------------- Part D ----------------
# D1: commuting pencils: sup_{a,b>=0} |s| |b/(isb+a)| <= 1  (theta = 1)
s_grid = np.logspace(-3, 4, 60)
a_grid = np.concatenate([[0.0], np.logspace(-6, 6, 400)])
b_grid = np.concatenate([[0.0], np.logspace(-6, 3, 200)])
worst = 0.0
for s in s_grid:
    AA, BB = np.meshgrid(a_grid, b_grid)
    den = np.abs(1j * s * BB + AA)
    with np.errstate(divide="ignore", invalid="ignore"):
        val = np.where(BB > 0, s * BB / den, 0.0)
    worst = max(worst, float(np.nanmax(val)))
results["D1_commuting_sup_s_times_RDB"] = worst
checks["D1"] = worst <= 1 + 1e-12

# D1b: finite-dimensional non-commuting 2x2 pencils give only integer exponents (theta in {0,1})
Bm = np.diag([1.0, 0.0])
def pencil_exponent(Am):
    ss = np.logspace(2, 6, 9)
    nr = [opnorm(np.linalg.solve(1j * s * Bm + Am, Bm)) for s in ss]
    return float(-np.polyfit(np.log(ss), np.log(nr), 1)[0])
results["D1b_exponent_d_nonzero"] = pencil_exponent(np.array([[1.0, 0.7], [0.7, 1.0]]))
results["D1b_exponent_d_zero"] = pencil_exponent(np.array([[1.0, 0.7], [0.7, 0.0]]))
checks["D1b"] = abs(results["D1b_exponent_d_nonzero"] - 1) < 1e-3 and abs(results["D1b_exponent_d_zero"]) < 1e-3

# D2: slow root and gap hierarchy (b = 1)
def slow_root(a, bb):
    return (-bb + np.sqrt(bb * bb - 4 * a)) / 2
bb = 1.0
ag = np.linspace(0, 0.25, 20001)
r = slow_root(ag, bb)
results["D2_root_residual_max"] = float(np.max(np.abs(r ** 2 + bb * r + ag)))
results["D2_upper_violation"] = float(np.max(r - (-ag / bb)))
results["D2_lower_violation"] = float(np.max((-ag / bb - 4 * ag ** 2 / bb ** 3) - r))
ts = np.logspace(0, 4, 41)
gap_t = []; gapw_t2 = []
for t in ts:
    g = np.abs(np.exp(r * t) - np.exp(-ag / bb * t))
    gap_t.append(float(np.max(g) * t))
    gapw_t2.append(float(np.max(ag * g) * t * t))
results["D2_sup_t_gap"] = max(gap_t)
results["D2_bound_16e-2"] = 16 * math.exp(-2) / bb
results["D2_sup_t2_weighted_gap"] = max(gapw_t2)
results["D2_bound_108e-3"] = 108 * math.exp(-3)
checks["D2"] = bool(results["D2_root_residual_max"] < 1e-12 and results["D2_upper_violation"] <= 1e-15
                    and results["D2_lower_violation"] <= 1e-15
                    and results["D2_sup_t_gap"] <= results["D2_bound_16e-2"]
                    and results["D2_sup_t2_weighted_gap"] <= results["D2_bound_108e-3"])

# D3: full HE vs PE in the commuting model (u'' + b u' + a u = 0, b v' + a v = 0), x0 = y0 = 1, x1 = 0
def he_mode(a, bb, t):
    disc = np.sqrt(bb * bb - 4 * a)
    rp = (-bb + disc) / 2; rm = (-bb - disc) / 2
    # u(0)=1, u'(0)=0
    cp = -rm / (rp - rm); cm = rp / (rp - rm)
    return cp * np.exp(rp * t) + cm * np.exp(rm * t)
ag2 = np.linspace(1e-6, 0.24, 40001)   # avoid the double root a = b^2/4
sup_t_diff = []
L2 = {"v": [], "diff": [], "diff_rangeA": []}
for t in ts:
    u = he_mode(ag2, bb, t); vv = np.exp(-ag2 / bb * t)
    d = np.abs(u - vv)
    sup_t_diff.append(float(np.max(d) * t))
    da = ag2[1] - ag2[0]
    L2["v"].append(math.sqrt(float(np.sum(vv ** 2) * da)))
    L2["diff"].append(math.sqrt(float(np.sum(d ** 2) * da)))
    L2["diff_rangeA"].append(math.sqrt(float(np.sum((ag2 * d) ** 2) * da)))
sel = ts >= 300
slopes = {k: float(np.polyfit(np.log(ts[sel]), np.log(np.array(vv_)[sel]), 1)[0]) for k, vv_ in L2.items()}
results["D3_sup_a_t_times_diff_max"] = max(sup_t_diff)
results["D3_L2_slopes"] = slopes
checks["D3"] = bool(max(sup_t_diff) < 10 and abs(slopes["v"] + 0.5) < 0.05 and abs(slopes["diff"] + 1.5) < 0.05
                    and abs(slopes["diff_rangeA"] + 2.5) < 0.05)

# bookkeeping
flat = []
def walk(o):
    if isinstance(o, dict):
        for vv_ in o.values(): walk(vv_)
    elif isinstance(o, (list, tuple)):
        for vv_ in o: walk(vv_)
    elif isinstance(o, float):
        flat.append(o)
walk(results)
nan_count = sum(1 for f in flat if not math.isfinite(f))
results["nan_count"] = nan_count
results["checks"] = {k: bool(v) for k, v in checks.items()}
ok = all(checks.values()) and nan_count == 0
results["status"] = "PASS" if ok else "FAIL"
results["all_pass"] = bool(ok)
with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
    json.dump(results, f, indent=2)

report = f"""# {STEM}

Status: **{results['status']}** ({sum(checks.values())}/{len(checks)} checks, NaN = {nan_count})

## Part G — arXiv:2606.02807, Section 5.2 and Theorem 6.2
Source check: the question raised in Section 5.2 (following Remark 5.2) is answered inside the same manuscript:
Theorem 6.2 gives (a) factorwise well-defined and nonzero ⇔ (b) strong-limit
well-defined and nonzero ⇔ (c) A_n ≠ 0, ∏ max(1,‖A_n‖) < ∞, ∑|1 − ⟨A_n y_n, y_n⟩| < ∞, with norm identity;
Propositions 6.6 and 6.7 show the nonvanishing assumption is essential.
This bench and the Lean module do not claim a new resolution; they check / formalize the mechanism.

- G0 finite tensor norm identity rel.err = {results['G0_kron_norm_identity_relerr']:.2e}; elementary multiplicativity rel.err = {results['G0_elementary_multiplicativity_relerr']:.2e}
- G1 Guichardet conditions (c), convergent A_n = I + (0.5/n²)R_n: sup_N ∏ max(1,‖A_n‖) = {results['G1_conv_sup_partial_prod_max1norm']:.6f} ≤ e^{{Σc_n}} = {results['G1_conv_bound_exp_sum_c']:.6f}; ∏⟨A_n e0,e0⟩ → {results['G1_conv_prod_diag_limit_proxy']:.6f} (min |partial product| {results['G1_conv_min_abs_partial_prod_diag']:.6f} ≥ e^{{−2Σc_n}} = {results['G1_conv_lower_bound_exp_minus_2sum_c']:.6f}; relative increment after N = 2000: {results['G1_conv_cauchy_rel_increment']['2000']:.2e} ≤ {results['G1_conv_cauchy_rel_bound']['2000']:.2e}); Guichardet sum {results['G1_conv_guichardet_sum']:.6f}. Divergent A_n = diag(1/2,2): ∏_{{n<60}} max(1,‖A_n‖) = {results['G1_div_partial_prod_max1norm']['60']:.3e} (unbounded), ∏_{{n<60}}⟨A_n e0,e0⟩ = {results['G1_div_partial_prod_diag']['60']:.3e} (collapses to 0), Guichardet sum at N = 60: {results['G1_div_guichardet_sum']['60']:.1f}. Pass: convergent {results['G1_convergent_pass']}, divergent {results['G1_divergent_pass']}
- G2 diag(1/2,2): ‖D‖ = {results['G2_normD']}, ‖D e0‖ = {results['G2_norm_D_e0']}, ∏_{{n<60}}‖D‖ = {results['G2_prod_norm_N60']:.3e}; truncated image norms (K=10 free, N=70): {results['G2_truncated_image_norms']['10'][-1]:.3e}

## Part D — arXiv:2611.14951, Theorem 1.4 and Section 5.2
- D1 commuting pencils: sup |s|·|b/(isb+a)| = {results['D1_commuting_sup_s_times_RDB']:.6f} ≤ 1, i.e. θ = 1 always; commuting models cannot test θ < 1.
- D1b 2×2 non-commuting pencils: decay exponents {results['D1b_exponent_d_nonzero']:.4f} and {results['D1b_exponent_d_zero']:.4f} (only integers in finite dimension).
- D2 slow root: residual {results['D2_root_residual_max']:.1e}; sup_a t·gap = {results['D2_sup_t_gap']:.4f} ≤ 16e^-2 = {results['D2_bound_16e-2']:.4f}; sup_a t²·a·gap = {results['D2_sup_t2_weighted_gap']:.4f} ≤ 108e^-3 = {results['D2_bound_108e-3']:.4f}
- D3 full HE vs PE (commuting, b = 1, a ∈ (0,0.24]): sup_a t|u−v| ≤ {results['D3_sup_a_t_times_diff_max']:.4f}; L² log-log slopes {slopes}
- Open (not resolved here): θ ∈ (0,1) counterparts of parts (ii),(iii) of Theorem 1.4 (Section 5.2 establishes them only for θ = 1) and the inclusion
  B_D^{{1/2}}(Ω) ⊂ R(Ω) on domains without the Poincaré property (Section 2.3). A t^(-(1+θ)) profile is not derived or tested here.
"""
with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
    f.write(report)
print(json.dumps(results["checks"]))
print(f"{STEM}: {results['status']} ({sum(checks.values())}/{len(checks)} checks, NaN={nan_count})")
sys.exit(0 if ok else 1)
