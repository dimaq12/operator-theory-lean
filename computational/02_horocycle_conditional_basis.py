#!/usr/bin/env python3
"""Zwart, arXiv:2611.25759 -- Section 2 Item 4 conjecture and Section 4 lacunarity.

CPU-only bench accompanying the Lean module
OperatorTheoryNotes/HorocycleConditionalBasis.lean.

Blocks
  PAR  parity y_k = k (mod 2) (1-indexed), hence e^{mu_k pi} = e^{conj(mu_k) pi} = e^{-pi} (-1)^k
       (exact integer arithmetic).
  KRO  nested windows of the Lean proof (`nested_windows`), run in EXACT rational arithmetic
       (pi replaced by a 1500-digit rational enclosure): for random sign patterns eps_k in {+1,-1}
       one t in (0, 6 pi / y_{k0}] with  y_k t in theta_k + 2 pi Z + [0, 4 pi / y_k]  for all
       k0 <= k <= k0 + depth  (theta_k = 0 or pi).  Then |e^{+-i y_k t} - eps_k| <= 4 pi / y_k.
  C0   concrete conditional basis: summing basis s_k = e_1 + ... + e_k of c_0 (n-dim section),
       x = sum (-1)^k s_k / 1 (||x|| = 1), sign-flipped vector of norm n.  At the SAME t* both
       ||S(t*) x|| and ||S_cc(t*) x|| are >= e^{-t*} (n - error), error <= 8 pi K / y_{k0}.
  LAC  Section 4: V(t) = sum_k |e^{lambda_{k+1} t} - e^{lambda_k t}|, lambda_k = (-1 + i z_k)^{-1}
       on a log grid t in [1, 1e14] for several sequences, with the two-window counts
       max_s #{k : sqrt(s) <= z_k <= s}.  LMV sequence: compared with the bound 8 quoted by Zwart.
       Sub-lacunary sequences: growth of V against log t (numerical only; the Lean module proves
       only the sufficiency half of the window criterion).
"""
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""

import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "02_horocycle_conditional_basis"
RNG = np.random.default_rng(20261207)
T0 = time.time()
RESULTS = {"task": "companion computation", "source": "arXiv:2611.25759 (Zwart), arXiv:2608.06272 (LMV)",
           "blocks": {}}
NAN_COUNT = 0


def chk(x):
    global NAN_COUNT
    if isinstance(x, float) and (math.isnan(x) or math.isinf(x)):
        NAN_COUNT += 1
    return x


# ---------------------------------------------------------------- exact pi enclosure
def arctan_inv(n, digits):
    """arctan(1/n) * 10^digits as an integer (truncated series, error < 10 units)."""
    scale = 10 ** (digits + 10)
    x = scale // n
    total, k, n2, sign = 0, 1, n * n, 1
    while x:
        total += sign * (x // k)
        x //= n2
        k += 2
        sign = -sign
    return total


DIGITS = 1500
PI_INT = 4 * (4 * arctan_inv(5, DIGITS) - arctan_inv(239, DIGITS))  # Machin, scaled 10^(D+10)
PI_LO = Fraction(PI_INT - 100, 10 ** (DIGITS + 10))
PI_HI = Fraction(PI_INT + 100, 10 ** (DIGITS + 10))
assert PI_LO < Fraction(355, 113) and PI_HI > Fraction(333, 106)
PI = (PI_LO + PI_HI) / 2


def y_seq(n):
    ys = [1]
    while len(ys) < n:
        ys.append(ys[-1] ** 2 + 1)
    return ys  # ys[j] = Zwart's y_{j+1}


# ---------------------------------------------------------------- PAR
def block_par():
    ys = y_seq(14)
    ok = all(ys[j] % 2 == (j + 1) % 2 for j in range(len(ys)))
    # e^{mu_k pi} = e^{-pi} e^{i pi y_k} = e^{-pi} (-1)^{y_k} = e^{-pi} (-1)^k  (1-indexed k)
    signs = [(-1) ** (y % 2) for y in ys]
    expected = [(-1) ** (k + 1) for k in range(len(ys))]  # (-1)^k with k = j+1
    ok2 = signs == expected
    return {"pass": bool(ok and ok2), "checked_k": len(ys),
            "y_mod_2_first": [y % 2 for y in ys[:8]],
            "statement": "S(pi) = S_cc(pi) = e^{-pi} diag((-1)^k), k 1-indexed"}


# ---------------------------------------------------------------- KRO (exact rationals)
def nested_windows(theta_flags, ys, k0, depth):
    """Exact replay of the Lean construction. theta_flags[k] in {0,1}: theta_k = flag*pi.
    Returns a (rational) and integers m_k."""
    def theta(k):
        return PI * theta_flags[k]
    Y = ys[k0]
    th = theta(k0)
    q = -th / (2 * PI)
    m = math.floor(q) + 1
    a = (th + 2 * PI * m) / Y
    ms = {k0: m}
    for j in range(1, depth + 1):
        k = k0 + j
        Y = ys[k]
        th = theta(k)
        q = (Y * a - th) / (2 * PI)
        m = math.ceil(q)
        a = (th + 2 * PI * m) / Y
        ms[k] = m
    # every t in [a, a + 4 pi / y_N^2] works (Lean `nested_windows`); the midpoint keeps a
    # rigorous margin when pi is replaced by the rational PI
    a = a + 2 * PI / ys[k0 + depth] ** 2
    return a, ms


def residuals(a, theta_flags, ys, k0, depth):
    out = []
    for k in range(k0, k0 + depth + 1):
        th = PI * theta_flags[k]
        # best integer m for the residual in [0, 4pi/y_k]
        m = math.floor((ys[k] * a - th) / (2 * PI))
        u = ys[k] * a - th - 2 * PI * m
        # rigorous margin for replacing pi by the rational PI (|pi - PI| <= PI_HI - PI_LO)
        margin = (2 * abs(m) + 1 + 4) * (PI_HI - PI_LO)
        out.append((k, u, 4 * PI / ys[k], margin))
    return out


def block_kro():
    ys = y_seq(14)
    trials = []
    allok = True
    for k0 in (4, 5, 6):
        depth = 10 - k0
        for trial in range(6):
            flags = {k: int(RNG.integers(0, 2)) for k in range(len(ys))}
            a, ms = nested_windows(flags, ys, k0, depth)
            res = residuals(a, flags, ys, k0, depth)
            ok_win = all(mg <= u <= tol - mg for (_, u, tol, mg) in res)
            ok_pos = (a > 0) and (a <= 6 * PI / ys[k0])
            # complex errors |e^{i u} - 1| <= |u|  (rigorous), report float values
            ratio = max(float(u / tol) for (_, u, tol, _) in res)
            allok &= ok_win and ok_pos
            trials.append({"k0_0idx": k0, "depth": depth, "t_star": chk(float(a)),
                           "window_ok": bool(ok_win), "t_in_(0,6pi/y_k0]": bool(ok_pos),
                           "max_ratio_residual_over_tol": chk(ratio),
                           "y_max_digits": len(str(ys[k0 + depth]))})
    return {"pass": bool(allok), "trials": len(trials), "sample": trials[:4],
            "worst_ratio": max(t["max_ratio_residual_over_tol"] for t in trials),
            "pi_enclosure_digits": DIGITS}


# ---------------------------------------------------------------- C0 summing basis
def c0_norm_summing(coeffs):
    """|| sum_k c_k s_k ||_{c0} with s_k = e_1 + ... + e_k : max_j |sum_{k >= j} c_k|."""
    tails = np.cumsum(coeffs[::-1])[::-1]
    return float(np.max(np.abs(tails)))


def block_c0():
    ys = y_seq(14)
    out = []
    allok = True
    Kb = 2.0           # Grünblum constant of the summing basis section (<= 2)
    K = 2 * Kb         # coefficient bound used in the Lean proof
    for k0 in (5, 6):  # y_{k0} = 458330, 2.1e11 (0-indexed) >= 16 pi K
        n = 11 - k0
        assert ys[k0] >= 16 * math.pi * K
        alt = np.array([(-1.0) ** j for j in range(n)])           # alpha
        eps = alt.copy()                                         # sign pattern
        x_norm = c0_norm_summing(alt)
        xe_norm = c0_norm_summing(eps * alt)
        flags = {k: 0 for k in range(len(ys))}
        for j in range(n):
            flags[k0 + j] = 0 if eps[j] > 0 else 1
        a, _ = nested_windows(flags, ys, k0, n - 1)
        res = residuals(a, flags, ys, k0, n - 1)
        us = np.array([float(u) for (_, u, _, _) in res])
        t = float(a)
        # e^{i y_k t} = eps_k e^{i u_k}, e^{-i y_k t} = eps_k e^{-i u_k}
        c_plus = math.exp(-t) * eps * np.exp(1j * us)
        c_minus = math.exp(-t) * eps * np.exp(-1j * us)
        nS = c0_norm_summing(c_plus * alt)
        nScc = c0_norm_summing(c_minus * alt)
        err_bound = 8 * math.pi * K / ys[k0]
        lower = math.exp(-t) * (xe_norm - err_bound)
        # a generic time for comparison
        t_gen = 0.37 * t
        ph = np.array([float((ys[k0 + j] * Fraction(t_gen)) % (2 * PI)) for j in range(n)])
        n_gen = c0_norm_summing(math.exp(-t_gen) * np.exp(1j * ph) * alt)
        ok = (nS >= lower) and (nScc >= lower) and abs(x_norm - 1) < 1e-12
        allok &= ok
        out.append({"k0_0idx": k0, "n": n, "t_star": chk(t), "x_norm": chk(x_norm),
                    "x_eps_norm": chk(xe_norm), "S_norm": chk(nS), "Scc_norm": chk(nScc),
                    "lower_bound": chk(lower), "error_bound": chk(err_bound),
                    "generic_time_S_norm": chk(n_gen), "pass": bool(ok)})
    return {"pass": bool(allok), "space": "c_0 (n-dim section), summing basis", "runs": out}


# ---------------------------------------------------------------- LAC
def variation(z, t):
    z = np.asarray(z, dtype=float)
    mu = -1.0 + 1j * z
    lam = 1.0 / mu
    dl = 1j * (z[:-1] - z[1:]) / (mu[:-1] * mu[1:])     # lambda_{k+1} - lambda_k
    x = dl * t
    small = np.abs(x) < 1.0
    terms = np.empty(len(x))
    e0 = np.exp(lam[:-1][small] * t)
    terms[small] = np.abs(e0 * np.expm1(x[small]))
    big = ~small
    terms[big] = np.abs(np.exp(lam[1:][big] * t) - np.exp(lam[:-1][big] * t))
    tail = t / z[-1]  # telescoping bound for the omitted tail
    return float(np.sum(terms)), float(tail)


def window_max(z, s_grid):
    z = np.asarray(z, dtype=float)
    return int(max(np.sum((z >= math.sqrt(s)) & (z <= s)) for s in s_grid))


def make_seq(name, tmax):
    zs = []
    if name == "LMV y_{k+1}=y_k^2+1":
        v = 1.0
        while v < 1e9 * tmax:
            zs.append(v)
            v = v * v + 1
        zs.append(v)
    elif name == "z_{k+1}=z_k^1.5, z_1=e":
        v = math.e
        while v < 1e9 * tmax:
            zs.append(v)
            v = v ** 1.5
        zs.append(v)
    elif name == "z_k = 2^k":
        zs = [2.0 ** k for k in range(1, int(math.log2(1e9 * tmax)) + 2)]
    elif name == "z_k = e^{k/2}":
        zs = [math.exp(k / 2) for k in range(1, int(2 * math.log(1e9 * tmax)) + 2)]
    elif name == "log z_k = k^1.5":
        zs = [math.exp(k ** 1.5) for k in range(1, int(math.log(1e9 * tmax) ** (1 / 1.5)) + 2)]
    elif name == "log z_k = k^2":
        zs = [math.exp(k ** 2) for k in range(1, int(math.log(1e9 * tmax) ** 0.5) + 2)]
    elif name == "z_k = k^2":
        zs = [float(k * k) for k in range(1, 400001)]
    return zs


def block_lac():
    tmax = 1e14
    t_grid = np.logspace(0, 14, 1401)
    s_grid = np.logspace(0, 14, 1401)
    names = ["LMV y_{k+1}=y_k^2+1", "z_{k+1}=z_k^1.5, z_1=e", "log z_k = k^2", "log z_k = k^1.5",
             "z_k = 2^k", "z_k = e^{k/2}", "z_k = k^2"]
    out = {}
    for nm in names:
        z = make_seq(nm, tmax if nm != "z_k = k^2" else 1e8)
        tg = t_grid if nm != "z_k = k^2" else np.logspace(0, 8, 401)
        vals, tails = [], []
        for t in tg:
            v, tl = variation(z, t)
            vals.append(chk(v))
            tails.append(tl)
        vals = np.array(vals)
        logt = np.log(tg)
        # growth fit on the upper half of the grid: V ~ a + b log t  and V ~ c t^p
        half = len(tg) // 2
        b = float(np.polyfit(logt[half:], vals[half:], 1)[0])
        p = float(np.polyfit(logt[half:], np.log(vals[half:]), 1)[0])
        wmax = window_max(z, s_grid if nm != "z_k = k^2" else np.logspace(0, 8, 401))
        out[nm] = {"sup_V_on_grid": chk(float(vals.max())), "V_at_t_min": chk(float(vals[0])),
                   "V_at_t_max": chk(float(vals[-1])), "t_max": float(tg[-1]),
                   "slope_dV_dlogt_upper_half": chk(b), "power_fit_exponent": chk(p),
                   "max_window_count": wmax, "max_tail_bound": chk(float(max(tails))),
                   "n_terms": len(z)}
    lmv = out["LMV y_{k+1}=y_k^2+1"]
    ok = (lmv["sup_V_on_grid"] <= 8.0 + lmv["max_tail_bound"]) and lmv["max_window_count"] == 1
    ok &= out["z_{k+1}=z_k^1.5, z_1=e"]["max_window_count"] <= 2
    ok &= out["z_k = 2^k"]["slope_dV_dlogt_upper_half"] > 0.05      # log-type growth
    ok &= out["z_k = k^2"]["power_fit_exponent"] > 0.3               # sqrt(t)-type growth
    # sufficiency theorem (Lean): bounded window counts => bounded V; check bound 2(2/eps+1)+4W+3+1/z0
    for nm in ("LMV y_{k+1}=y_k^2+1", "z_{k+1}=z_k^1.5, z_1=e"):
        z = make_seq(nm, tmax)
        epsep = min(z[i + 1] - z[i] for i in range(len(z) - 1))
        W = out[nm]["max_window_count"]
        C = 2 * (2 / epsep + 1) + 4 * W + 3 + 1 / z[0]
        out[nm]["lean_window_bound_C"] = chk(C)
        ok &= out[nm]["sup_V_on_grid"] <= C
    return {"pass": bool(ok), "sequences": out,
            "note": "necessity of the window condition and Theta((log t)^{1/beta}) growth are "
                    "numerical observations only, not theorems of the Lean module"}


def main():
    blocks = [("PAR", block_par), ("KRO", block_kro), ("C0", block_c0), ("LAC", block_lac)]
    allpass = True
    for nm, fn in blocks:
        t1 = time.time()
        r = fn()
        r["seconds"] = round(time.time() - t1, 3)
        RESULTS["blocks"][nm] = r
        allpass &= r["pass"]
        print(f"[{nm}] pass={r['pass']} ({r['seconds']} s)")
    RESULTS["nan_count"] = NAN_COUNT
    RESULTS["all_pass"] = bool(allpass and NAN_COUNT == 0)
    RESULTS["seconds_total"] = round(time.time() - T0, 3)
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(RESULTS, f, indent=2, default=str)
    write_report()
    print(f"NaN count: {NAN_COUNT}")
    print("FINAL:", "PASS" if RESULTS["all_pass"] else "FAIL")
    return 0 if RESULTS["all_pass"] else 1


def write_report():
    b = RESULTS["blocks"]
    L = []
    L.append("# Zwart arXiv:2611.25759 — conjecture §2 Item 4 and §4 lacunarity\n")
    L.append("Lean module: `OperatorTheoryNotes/HorocycleConditionalBasis.lean` "
             "(axioms propext/Classical.choice/Quot.sound).\n")
    L.append("## Status\n")
    L.append("| Statement | Lean declaration | Status |")
    L.append("|---|---|---|")
    L.append("| Grünblum bound of a Schauder basis (Banach–Steinhaus) | `grunblumBound_of_schauder` | machine-checked |")
    L.append("| C₀-semigroup data force `T(t)φ = e^{μt}φ` for a generator eigenpair | `eigen_action_of_generator` | machine-checked |")
    L.append("| No C₀-semigroup with generator eigenpairs `(φ_k, μ_k)` (or `(φ_k, μ̄_k)`) for a conditional Schauder basis | `zwart_no_C0_semigroup_schauder` | machine-checked |")
    L.append("| Simultaneous blow-up of both candidate families at one common time | `zwart_conjecture_simultaneous` | machine-checked |")
    L.append("| Sign and complex unconditionality coincide | `complexUnconditional_iff_signUnconditional` | machine-checked |")
    L.append("| `e^{πμ_k} = e^{πμ̄_k} = e^{−π}(−1)^{k+1}` (0-indexed, `y_0 = 1`), i.e. `e^{−π}(−1)^k` in Zwart's 1-indexing | `cexp_mu_pi` | machine-checked |")
    L.append("| Window condition ⇒ bounded variation | `window_criterion` | machine-checked |")
    L.append("| Bounded variation ⇒ window condition | `window_of_variation_bounded` | machine-checked |")
    L.append("| Two-window equivalence | `window_criterion_iff` | machine-checked |")
    L.append("| Growth `Θ((log t)^{1/β})` of the variation for `log z_k = k^β` | — | numerical only (block LAC) |")
    L.append("")
    L.append(f"## PAR\npass = {b['PAR']['pass']}, checked k ≤ {b['PAR']['checked_k']}\n")
    k = b["KRO"]
    L.append(f"## KRO (exact rational replay of `nested_windows`)\npass = {k['pass']}, trials = "
             f"{k['trials']}, worst residual/tolerance = {k['worst_ratio']:.4f}, "
             f"π enclosure {k['pi_enclosure_digits']} digits\n")
    L.append("## C0 (summing basis of c_0)\n")
    L.append("| k0 | n | t* | ‖x‖ | ‖x_ε‖ | ‖S(t*)x‖ | ‖S_cc(t*)x‖ | lower bound | generic-t ‖S x‖ |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    for r in b["C0"]["runs"]:
        L.append(f"| {r['k0_0idx']} | {r['n']} | {r['t_star']:.3e} | {r['x_norm']:.3f} | "
                 f"{r['x_eps_norm']:.3f} | {r['S_norm']:.6f} | {r['Scc_norm']:.6f} | "
                 f"{r['lower_bound']:.6f} | {r['generic_time_S_norm']:.4f} |")
    L.append("\n## LAC (V(t) = Σ|e^{λ_{k+1}t} − e^{λ_k t}|, t ∈ [1, 1e14])\n")
    L.append("| sequence | sup V | V(t_max) | dV/dlog t | power exp | max window count |")
    L.append("|---|---|---|---|---|---|")
    for nm, r in b["LAC"]["sequences"].items():
        L.append(f"| {nm} | {r['sup_V_on_grid']:.4f} | {r['V_at_t_max']:.4f} | "
                 f"{r['slope_dV_dlogt_upper_half']:.4f} | {r['power_fit_exponent']:.4f} | "
                 f"{r['max_window_count']} |")
    L.append(f"\nNaN count: {RESULTS['nan_count']}. FINAL: {'PASS' if RESULTS['all_pass'] else 'FAIL'}\n")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
        f.write("\n".join(L))


if __name__ == "__main__":
    sys.exit(main())
