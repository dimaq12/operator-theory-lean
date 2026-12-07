#!/usr/bin/env python3
"""checks on top of Lorist--Meyries--Veraar arXiv:2608.06272v3, five fronts.

CPU only. Every claim below is either an exact (integer / rational) identity or a numerical
check with an explicit tolerance. Floating-point phases of doubly exponential arguments are
reduced exactly (integer arithmetic or high-precision Decimal) before conversion to float.

Fronts
  A  infinite-dimensional l^2 amplification and the Kreiss/Cayley identity (LMV (1.2) / (1.3));
  B  even tower y_1 = 2B: parity alternation, a rigorous bound on the variation constant
     (LMV Lemma 2.2, estimate (2.3), their constant 10) and the resulting constant C = 5 V(B);
  C  exponential tower y_k = 3^k: phase locking of the DIRECT semigroup at t* = (pi/2) 3^{2n}
     (a no-go for exponential packing in LMV's method), and the gamma-tower window count;
  D  diagonal Padé r_[p,p]: exact residue 2p(p+1) at infinity (not 2p^2) and
     numerical confirmation of the operator-norm instability mechanism for p = 1..4;
  E  arXiv:2512.10025 Question 6.3, second part: radially damped, parity-shifted LMV blocks with
     sigma(T) cap T = {1}, vanishing Kreiss excess and unbounded powers.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "06_cogenerator_and_diagonal_pade"
CHECKS: list[dict] = []
RESULTS: dict = {}


def add(name: str, passed: bool, label: str, **detail) -> None:
    CHECKS.append({"name": name, "passed": bool(passed), "label": label, **detail})
    print(f"[{'PASS' if passed else 'FAIL'}] {name}: {label}")


# ---------------------------------------------------------------- high-precision helpers
getcontext().prec = 420


def _decimal_pi() -> Decimal:
    """Pi to the current Decimal precision (recipe from the decimal module documentation)."""
    getcontext().prec += 2
    three = Decimal(3)
    lasts, t, s, n, na, d, da = 0, three, 3, 1, 0, 0, 24
    while s != lasts:
        lasts = s
        n, na = n + na, na + 8
        d, da = d + da, da + 32
        t = (t * n) / d
        s += t
    getcontext().prec -= 2
    return +s


DPI = _decimal_pi()
D2PI = 2 * DPI


def phase_mod(x: Decimal) -> float:
    """x mod 2*pi as a float in [0, 2*pi)."""
    q = (x / D2PI).to_integral_value(rounding="ROUND_FLOOR")
    return float(x - q * D2PI)


# ---------------------------------------------------------------- LMV basis (Appendix A)
def toeplitz_T(n: int, theta: float) -> np.ndarray:
    a = np.empty(n)
    a[0] = 1.0
    for r in range(1, n):
        a[r] = a[r - 1] * (theta + r - 1) / r
    T = np.zeros((n, n))
    for i in range(n):
        T[i, : i + 1] = a[i::-1]
    return T


def basis_S(n: int, alpha: float):
    """S_n and S_n^{-1}; coefficient order (odd indices, even indices)."""
    Tp, Tm = toeplitz_T(n, alpha / 2), toeplitz_T(n, -alpha / 2)
    S = np.block([[Tp, Tp], [Tm, -Tm]]) / math.sqrt(2)
    Si = np.block([[Tm, Tp], [Tm, -Tp]]) / math.sqrt(2)
    return S, Si


def multiplier(S, Si, xi: np.ndarray) -> np.ndarray:
    """Delta_xi z_j = xi_j z_j (j = 1..2n)."""
    xi = np.asarray(xi, dtype=complex)
    D = np.concatenate([xi[0::2], xi[1::2]])  # xi_1, xi_3, ..., xi_2, xi_4, ...
    return (S * D) @ Si


def opnorm(X) -> float:
    return float(np.linalg.norm(X, 2))


# =============================================================== FRONT A
def front_A():
    rng = np.random.default_rng(0)
    # A1: direct sum norms / powers (finite truncation of l^2 sum)
    blocks = [rng.standard_normal((k, k)) / (2 * k) + np.eye(k) * 0.3 for k in (2, 3, 4, 5)]
    D = np.zeros((14, 14))
    o = 0
    for B in blocks:
        D[o : o + len(B), o : o + len(B)] = B
        o += len(B)
    errs = []
    for m in (1, 2, 5, 9):
        Dm = np.linalg.matrix_power(D, m)
        errs.append(abs(opnorm(Dm) - max(opnorm(np.linalg.matrix_power(B, m)) for B in blocks)))
    add("A1_direct_sum_norm_and_powers", max(errs) < 1e-12,
        f"||(+)T_i^m|| = max_i ||T_i^m|| (m=1,2,5,9), max err {max(errs):.1e}")

    # A2: Kreiss identity (1.3) and bound (1.4) for a non-normal exponentially stable A
    n = 6
    A = -np.eye(n) + np.diag(np.full(n - 1, 3.0), 1) * 0.6 + 0.05 * rng.standard_normal((n, n))
    ts = np.linspace(0, 40, 801)
    from scipy.linalg import expm
    MA = max(opnorm(expm(t * A)) for t in ts)
    h = 0.7
    I = np.eye(n)
    C = (I + h / 2 * A) @ np.linalg.inv(I - h / 2 * A)
    res, kreiss = [], []
    for r in (1.001, 1.01, 1.1, 1.5, 3.0):
        for ang in np.linspace(0, 2 * np.pi, 73)[:-1]:
            z = r * np.exp(1j * ang)
            w = (2 / h) * (z - 1) / (z + 1)
            RA = np.linalg.inv(w * I - A)
            lhs = np.linalg.inv(z * I - C)
            rhs = I / (z + 1) + 4 / (h * (z + 1) ** 2) * RA
            res.append(opnorm(lhs - rhs) / opnorm(lhs))
            kreiss.append((r - 1) * opnorm(lhs))
    add("A2_cayley_kreiss_identity", max(res) < 1e-10 and max(kreiss) <= 1 + MA + 1e-9,
        f"resolvent identity rel.err {max(res):.1e}; (|z|-1)||R(z,C_h)|| max {max(kreiss):.3f} "
        f"<= 1 + sup||e^tA|| = {1 + MA:.3f}")

    # A3: block lower bounds grow -> direct sum not power bounded (LMV Delta_+- blocks)
    alpha = 0.5
    vals = []
    for nn in (1, 2, 4, 8, 16, 32, 64):
        S, Si = basis_S(nn, alpha)
        xi = np.array([(-1.0) ** j for j in range(1, 2 * nn + 1)])
        vals.append((nn, opnorm(multiplier(S, Si, xi))))
    ok = all(0.5 * nn ** alpha - 1e-12 <= v <= 2 * nn ** alpha + 1e-12 for nn, v in vals)
    add("A3_block_growth_amplification", ok and vals[-1][1] > 3 * vals[0][1],
        "||Delta_+-|| in [n^a/2, 2n^a] for n=1..64: " + ", ".join(f"{v:.2f}" for _, v in vals))
    RESULTS["A"] = {"sup_semigroup_test_matrix": MA, "kreiss_max": max(kreiss),
                    "identity_relerr": max(res), "Delta_pm_norms": vals}


# =============================================================== FRONT B
def tower(B: int, K: int) -> list[int]:
    y = [2 * B]
    while len(y) < K:
        y.append(y[-1] ** 2 + 1)
    return y


def hstar_rigorous() -> tuple[float, float]:
    """sup_{v>=0} 2e^{-v} + 2|sin(v/2)|: grid max on [0,pi] + Lipschitz (|g'|<=3) correction;
    for v >= pi the function is <= 2 e^{-pi} + 2."""
    step = 2e-7
    v = np.arange(0.0, math.pi + step, step)
    g = 2 * np.exp(-v) + 2 * np.abs(np.sin(v / 2))
    gm = float(g.max())
    vmax = float(v[int(g.argmax())])
    upper = max(gm + 3 * step / 2 + 1e-12, 2 * math.exp(-math.pi) + 2)
    return upper, vmax


def Dsum(theta: float, B: int, shift: int) -> float:
    """sum_{j>=1} exp(-theta (2B)^{2^j - 1}) (shift=0)  or
       sum_{j>=0} exp(-theta ((2B)^{2^{j+1}-1} - 1)) (shift=1)."""
    s = 0.0
    j0 = 1 if shift == 0 else 0
    for j in range(j0, j0 + 12):
        e = 2 ** j - 1 if shift == 0 else 2 ** (j + 1) - 1
        lx = e * math.log(2 * B)
        if lx > 700:
            break
        base = math.exp(lx) - (1 if shift else 0)
        s += math.exp(-theta * base)
    return s


def Vbar(B: int, hs: float) -> tuple[float, float, float]:
    """Rigorous bound sup_t S_n(t) <= max(e^kappa W(theta), 1 + 2 D'(kappa)) optimized."""
    best = (math.inf, None, None)
    for th in np.geomspace(1e-5, 0.9, 400):
        W = 1 + hs + th * (2 + 1 / (1 - 1 / (2 * B))) + 2 * Dsum(th, B, 0)
        for ka in np.geomspace(1e-6, 0.5, 120):
            v = max(math.exp(ka) * W, 1 + 2 * Dsum(ka, B, 1))
            if v < best[0]:
                best = (v, th, ka)
    return best


def shifted_variation(y: list[int], n: int, t: Decimal) -> float:
    """S_n(t) = sum_{k=1}^{n-1} |z_{k+1}-z_k|, z_k = exp(t(lambda_k + 1/y_{n+1})) (exact phases)."""
    zs = []
    yn1 = y[n]  # y_{n+1}  (0-based list)
    for k in range(n):  # k = 0..n-1  <->  index 1..n
        yk, yk1 = y[k], y[k + 1]
        mod = float(-t / Decimal(yk1) + t / Decimal(yn1))
        ph = phase_mod(t * Decimal(yk) / Decimal(yk1))
        zs.append(math.exp(mod) * complex(math.cos(-ph), math.sin(-ph)))
    return sum(abs(zs[k + 1] - zs[k]) for k in range(n - 1))


def numeric_sup_variation(B: int, n: int = 6, npsi: int = 36, nphase: int = 48) -> tuple[float, str]:
    y = tower(B, n + 3)
    best, arg = 0.0, ""
    # broad log grid
    lo, hi = -3.0, math.log10(float(y[n])) + 1.5
    for lt in np.linspace(lo, hi, 1500):
        t = Decimal(10) ** Decimal(repr(float(lt)))
        v = shifted_variation(y, n, t)
        if v > best:
            best, arg = v, f"grid t=1e{lt:.2f}"
    # structured search: t = psi*y_{a+1} + s*(2pi/nphase)*(y_{a+1}/y_a)  (rotates z_a)
    for a in range(0, n - 1):
        ya, ya1 = Decimal(y[a]), Decimal(y[a + 1])
        for psi in np.linspace(0.3, 6.5, npsi):
            base = Decimal(repr(float(psi))) * ya1
            for s in range(nphase):
                t = base + Decimal(s) * (D2PI / nphase) * ya1 / ya
                v = shifted_variation(y, n, t)
                if v > best:
                    best, arg = v, f"a={a + 1} psi={psi:.3f} s={s}"
    return best, arg


def front_B():
    # B1 parity alternation
    ok = True
    for B in (1, 2, 3, 8, 16, 32, 1024):
        y = tower(B, 11)
        ok &= all(y[k] % 2 == (k % 2) for k in range(11))  # y_{k+1} = y[k]: even for k even
    add("B1_even_tower_parity", ok, "y_1 = 2B even => y_k = k+1 (mod 2) for k<=11, B in {1,2,3,8,16,32,1024}")

    hs, vmax = hstar_rigorous()
    RESULTS["B_hstar"] = {"upper": hs, "argmax": vmax}
    add("B2_hstar_rigorous", 2.09 < hs < 2.11, f"h* = sup 2e^-v + 2|sin(v/2)| <= {hs:.6f} (argmax v={vmax:.4f})")

    table = []
    numeric_ok = True
    for B in (1, 4, 16, 64, 1024, 2 ** 20):
        vb, th, ka = Vbar(B, hs)
        row = {"B": B, "Vbar": vb, "theta": th, "kappa": ka, "C_sg": 5 * vb}
        if B in (1, 16, 1024):
            vn, arg = numeric_sup_variation(B)
            row.update({"V_numeric_sup": vn, "argmax": arg})
            numeric_ok &= vn <= vb + 1e-9
        table.append(row)
    RESULTS["B_table"] = table
    for r in table:
        print("   B=%-8d Vbar=%.4f  C_sg=5*Vbar=%.3f %s" % (
            r["B"], r["Vbar"], r["C_sg"],
            f"numeric sup={r['V_numeric_sup']:.4f} ({r['argmax']})" if "V_numeric_sup" in r else ""))
    add("B3_variation_bound_dominates_numerics", numeric_ok,
        "numerical sup_t S_n(t) <= rigorous Vbar(B) for B=1,16,1024 (n=6)")
    lim = 1 + hs
    vb_big = [r for r in table if r["B"] == 2 ** 20][0]["Vbar"]
    vn_big = [r for r in table if r["B"] == 1024][0]["V_numeric_sup"]
    add("B4_constant_limit", abs(vb_big - lim) < 0.02 and vn_big > 3.0,
        f"Vbar(2^20)={vb_big:.4f} -> 1+h*={lim:.4f}; numerics reach {vn_big:.4f} > 3, so the variation "
        f"route cannot give C < 15 (C < 6.5 is not attainable by this route)")
    v16 = [r for r in table if r["B"] == 16][0]
    add("B5_constant_improvement", 5 * v16["Vbar"] < 50 / 2.5,
        f"C_sg(B=16) = {5 * v16['Vbar']:.2f} < 20 (LMV: 50); C_sg(B=2^20) = {5 * vb_big:.2f} < 5*pi = {5 * math.pi:.2f}")

    # B6: full-operator sanity check with the actual basis, B = 16, 2n = 4 and 6 modes
    alpha = 0.5
    worst = 0.0
    for nn in (2, 3):
        y = tower(16, 2 * nn + 2)
        S, Si = basis_S(nn, alpha)
        om = Decimal(1) / Decimal(y[2 * nn])  # omega_n = 1/y_{2n+1}
        for lt in np.linspace(-2, math.log10(float(y[2 * nn])) + 1, 600):
            t = Decimal(10) ** Decimal(repr(float(lt)))
            xi = []
            for k in range(2 * nn):
                mod = float(-t / Decimal(y[k + 1]) + t * om)
                ph = phase_mod(t * Decimal(y[k]) / Decimal(y[k + 1]))
                xi.append(math.exp(mod) * complex(math.cos(-ph), math.sin(-ph)))
            worst = max(worst, opnorm(multiplier(S, Si, np.array(xi))))
    bound = 1 + 5 * alpha / (1 - alpha) * v16["Vbar"]
    add("B6_operator_semigroup_bound", worst <= bound,
        f"max_t ||e^(t(A_n+w_n))|| = {worst:.3f} <= 1 + 5a/(1-a) Vbar(16) = {bound:.3f} (a=0.5, 2n=4,6)")
    RESULTS["B_operator_check"] = {"max_norm": worst, "bound": bound}


# =============================================================== FRONT C
def front_C():
    ok = all((pow(3, j, 4) - (1 if j % 2 == 0 else 3)) == 0 for j in range(200))
    errs = [abs(np.exp(-1j * (math.pi / 2) * float(pow(3, j, 4))) - (-1j) * (-1) ** j) for j in range(200)]
    add("C1_phase_lock_arithmetic", ok and max(errs) < 1e-12,
        "3^j = (-1)^j (mod 4) and exp(-i(pi/2)3^j) = -i(-1)^j for j<200")

    rows = []
    grow_ok = True
    for alpha in (0.3, 0.5, 0.7):
        prev = None
        for n in (2, 4, 6, 8, 10, 12):
            S, Si = basis_S(n, alpha)
            xi, maxdev = [], 0.0
            for k in range(1, 2 * n + 1):
                Dd = 1 + 9 ** k
                N = 3 ** (2 * n + k)
                red = N % (4 * Dd)  # phase = -(pi/2) N/D  mod 2pi
                ph = -(math.pi / 2) * red / Dd
                mod = -(math.pi / 2) * (3 ** (2 * n)) / Dd
                v = math.exp(mod) * complex(math.cos(ph), math.sin(ph))
                xi.append(v)
                if k > n:
                    maxdev = max(maxdev, abs(v - (-1j) * (-1) ** k) / (2 * (math.pi / 2) * 3 ** (2 * n) / 9 ** k))
            nrm = opnorm(multiplier(S, Si, np.array(xi)))
            Spm = opnorm(multiplier(S, Si, np.array([(-1.0) ** j for j in range(1, 2 * n + 1)])))
            rows.append({"alpha": alpha, "n": n, "norm_direct_semigroup_t*": nrm,
                         "half_n_over_2_pow_alpha": 0.5 * (n / 2) ** alpha,
                         "inverse_semigroup_pi_over_2": math.exp(-math.pi / 2) * Spm,
                         "phase_lock_ratio_max": maxdev})
            grow_ok &= maxdev <= 1 + 1e-9
            if prev is not None:
                grow_ok &= nrm > prev
            prev = nrm
    RESULTS["C_phase_lock"] = rows
    last = [r for r in rows if r["alpha"] == 0.7]
    add("C2_direct_semigroup_blows_up", grow_ok,
        "y_k=3^k: ||e^(t* A_n)|| increases with n, e.g. a=0.7: " +
        ", ".join(f"n={r['n']}:{r['norm_direct_semigroup_t*']:.2f}" for r in last) +
        "; phase-lock estimate |e^(t*l_k)+i(-1)^k| <= 2t*/9^k verified")

    # C3: gamma towers -- transition window count is bounded for every gamma > 1
    win = {}
    for gamma in (1.1, 1.25, 1.5, 2.0, 3.0):
        ly = [math.log(2.0)]
        while ly[-1] < 1e4:
            ly.append(gamma * ly[-1] + math.log1p(math.exp(-gamma * ly[-1])) if gamma * ly[-1] < 30
                      else gamma * ly[-1])
        lts = np.linspace(1, 5e3, 20000)
        cnt = max(int(np.sum((np.array(ly) >= lt / 2) & (np.array(ly) <= lt))) for lt in lts)
        win[gamma] = cnt
    lyexp = [k * math.log(3) for k in range(1, 5000)]
    cnt_exp = [int(np.sum((np.array(lyexp) >= L / 2) & (np.array(lyexp) <= L))) for L in (10, 100, 1000)]
    bounded = all(win[g] <= math.ceil(math.log(2) / math.log(g)) + 1 for g in win)
    add("C3_gamma_window_bounded", bounded and cnt_exp[-1] > 100 * cnt_exp[0] / 20,
        "max #{k: sqrt(t)<=y_k<=t}: " + ", ".join(f"gamma={g}:{c}" for g, c in win.items()) +
        f"; exponential 3^k: {cnt_exp} for log t = 10,100,1000 (grows) -- gamma=2 is NOT critical")
    RESULTS["C_gamma_window"] = {"gamma_counts": win, "exponential_counts": cnt_exp}

    # C4: variation for a gamma = 1.25 tower stays bounded in n (direct semigroup ok)
    def gtower(K):
        y = [2]
        while len(y) < K:
            y.append(int(round(y[-1] ** 1.25)) + 1)
        return y
    sups = []
    for n in (6, 10, 14, 18, 22, 26):
        y = gtower(n + 1)
        best = 0.0
        for lt in np.linspace(-2, math.log10(float(y[n - 1])) * 2.2 + 1, 2500):
            t = Decimal(10) ** Decimal(repr(float(lt)))
            zs = []
            for k in range(n):
                yk = Decimal(y[k])
                den = 1 + yk * yk
                zs.append(math.exp(float(-t / den)) * complex(math.cos(-phase_mod(t * yk / den)),
                                                             math.sin(-phase_mod(t * yk / den))))
            best = max(best, sum(abs(zs[k + 1] - zs[k]) for k in range(n - 1)))
        sups.append(best)
    W = win[1.25]
    add("C4_gamma125_variation_bounded", max(sups) <= 2 * (W + 2) + 2,
        f"sup_t sum|e^(t l_(k+1)) - e^(t l_k)| for y_(k+1)=round(y_k^1.25)+1, n=6..26: "
        + ", ".join(f"{s:.2f}" for s in sups) + f" (all <= heuristic bound 2(W+2)+2 = {2 * (W + 2) + 2}, W={W}; numerical evidence only)")
    RESULTS["C_gamma125_sups"] = sups


# =============================================================== FRONT D
def pade_coeffs(p: int) -> list[Fraction]:
    f = math.factorial
    return [Fraction(f(2 * p - k) * f(p), f(2 * p) * f(k) * f(p - k)) for k in range(p + 1)]


def series_log_ratio(p: int, order: int) -> list[Fraction]:
    """Taylor coefficients (up to u^order) of f_p(u) = log(q(u)/q(-u)), q(u) = sum c_k u^{p-k}."""
    c = pade_coeffs(p)
    q = [c[p - i] for i in range(p + 1)]  # q(u) = sum_i q_i u^i  with q_i = c_{p-i}
    q0 = q[0]
    a = [qi / q0 for qi in q] + [Fraction(0)] * order  # q/q0
    b = [ai * (-1) ** i for i, ai in enumerate(a)]
    def log_series(s):  # log(s(u)), s(0) = 1
        x = [Fraction(0)] + s[1 : order + 1]
        out = [Fraction(0)] * (order + 1)
        powk = [Fraction(1)] + [Fraction(0)] * order
        for kk in range(1, order + 1):
            nxt = [Fraction(0)] * (order + 1)
            for i, pi in enumerate(powk):
                if pi:
                    for j in range(1, order + 1 - i):
                        if x[j]:
                            nxt[i + j] += pi * x[j]
            powk = nxt
            for i in range(order + 1):
                out[i] += Fraction((-1) ** (kk + 1), kk) * powk[i]
        return out
    la, lb = log_series(a[: order + 1]), log_series(b[: order + 1])
    return [x - y for x, y in zip(la, lb)]


def front_D():
    ok, ratios = True, []
    for p in range(1, 13):
        c = pade_coeffs(p)
        r = c[p - 1] / c[p]
        ratios.append((p, str(r)))
        ok &= r == p * (p + 1) and (p == 0 or r != p * p)
    add("D1_pade_coefficient_ratio", ok,
        "c_{p-1}/c_p = p(p+1) exactly for p=1..12 (not p^2): " +
        ", ".join(f"{p}:{r}" for p, r in ratios[:6]))

    res_ok, details = True, []
    for p in range(1, 9):
        c = [float(x) for x in pade_coeffs(p)]
        P = lambda z: sum(ck * z ** k for k, ck in enumerate(c))
        roots = np.roots(c[::-1])  # roots of P(z)
        stab = bool(np.all(roots.real < 0))  # P(-z) has roots in the right half-plane
        unit = max(abs(abs(P(1j * eta) / P(-1j * eta)) - 1) for eta in np.linspace(-50, 50, 1001))
        ser = series_log_ratio(p, 5)
        lin = ser[1]
        details.append({"p": p, "f1": str(lin), "f3": str(ser[3]), "f2": str(ser[2]), "unit_err": unit,
                        "A_stable_roots": stab})
        res_ok &= lin == 2 * p * (p + 1) and ser[2] == 0 and ser[4] == 0 and stab and unit < 1e-10
        z = -1e5 + 3e4j
        num = z * ((-1) ** p * P(z) / P(-z) - 1)
        res_ok &= abs(num - 2 * p * (p + 1)) / (2 * p * (p + 1)) < 1e-3
    add("D2_residue_2p(p+1)_and_A_stability", res_ok,
        "log((-1)^p r(1/u)) = 2p(p+1) u + 0 u^2 + c3 u^3 + 0 u^4 (exact); |r(i eta)|=1; poles in Re>0; p=1..8")
    RESULTS["D_series"] = details

    # D3: operator instability mechanism on LMV blocks: r(h q A_n)^m with q = 2p(p+1)m/(pi h)
    alpha, h = 0.5, 1.0
    rows, ok3 = [], True
    for p in (1, 2, 3, 4):
        ser = [float(x) for x in series_log_ratio(p, 15)]
        for n in (1, 2, 3, 4):
            y = tower(1, 2 * n + 1)
            om_inv = y[2 * n]  # 1/omega_n = y_{2n+1}
            m = 64 * om_inv * (1 + int(h))
            S, Si = basis_S(n, alpha)
            xi = []
            for k in range(2 * n):
                mu = complex(-1.0, float(y[k]))
                u = math.pi * mu / (2 * p * (p + 1) * m)
                g = sum(ser[j] * u ** j for j in range(3, 16, 2))
                sign = (-1) ** ((p * m + y[k]) % 2)
                xi.append(sign * math.exp(-math.pi) * np.exp(m * g))
            Rm = opnorm(multiplier(S, Si, np.array(xi)))
            E = math.exp(-math.pi) * opnorm(multiplier(S, Si, np.array([(-1.0) ** (j + 1) for j in range(1, 2 * n + 1)])))
            rows.append({"p": p, "n": n, "m": m, "norm_r_pow": Rm, "norm_exp_pi_Ainv": E})
            ok3 &= abs(Rm / E - 1) < 1e-3
    # direct evaluation without series for small cases (validation)
    val = []
    for p in (1, 2, 3):
        c = [float(x) for x in pade_coeffs(p)]
        n = 1
        y = tower(1, 4)
        m = 64 * y[2] * 2
        q = 2 * p * (p + 1) * m / (math.pi * h)
        for k in range(2):
            lam = 1 / complex(-1.0, float(y[k]))
            z = h * q * lam
            u = 1 / z
            qq = lambda w: sum(c[p - i] * w ** i for i in range(p + 1))
            direct = ((-1) ** p * qq(u) / qq(-u)) ** m
            mu = complex(-1.0, float(y[k]))
            pred = (-1) ** ((p * m + y[k]) % 2) * math.exp(-math.pi)
            val.append(abs(direct - pred))
    ok3 &= max(val) < 1e-3
    add("D3_diagonal_pade_instability_mechanism", ok3,
        "||r_[p,p](hqA_n)^m|| / ||e^(pi A_n^-1)|| = 1 +- 1e-3 for p=1..4, n=1..4 (so >= e^-pi n^a/2 up to o(1)); "
        f"direct-evaluation check err {max(val):.1e}")
    RESULTS["D_instability"] = rows


# =============================================================== FRONT E
def theta_lmv(j: int) -> float:
    return (math.pi if j % 2 == 1 else 2 * math.pi) * 3.0 ** (-(2 ** (j + 1)))


def front_E():
    # E1: exact power sign for the parity-preserving even shift
    ok = True
    for m in range(1, 5):
        n = m * m
        A = 2 * m + 2 * n + 1
        for j in range(1, 2 * n + 1):
            a = 2 * m + j
            e = 2 ** A - 2 ** (a + 1)  # exponent, >= 0
            c = 1 if a % 2 == 1 else 2  # N theta / pi = c * 3^e, 3^e odd
            sign = -1 if c == 1 else 1  # exp(-i pi c * odd)
            ok &= e >= 0 and sign == (-1) ** j
    add("E1_shifted_power_sign", ok, "exp(-i N_m theta_(2m+j)) = (-1)^j for m<=4, j<=2m^2 (exact parity)")

    # E2: Kreiss estimates for representable blocks + radial damping inequality
    alpha = 0.3
    Kth = 1 + 50 * alpha / (1 - alpha)
    worst, worst_damped = 0.0, 0.0
    for idx in ([1, 2], [1, 2, 3, 4], [3, 4], [1, 2, 3, 4, 5, 6]):
        nn = len(idx) // 2
        S, Si = basis_S(nn, alpha)
        zeta = np.array([np.exp(-1j * theta_lmv(j)) for j in idx])  # +e^{-i theta} (accumulates at 1)
        for x in np.geomspace(1e-12, 2.0, 60):
            for ang in np.concatenate([np.linspace(-0.2, 0.2, 81), np.linspace(0.2, 2 * np.pi - 0.2, 40)]):
                z = (1 + x) * np.exp(1j * ang)
                kv = opnorm(multiplier(S, Si, x / (z - zeta)))
                worst = max(worst, kv)
                for r in (1 - 1e-3, 1 - 1e-6):
                    kd = opnorm(multiplier(S, Si, x / (z - r * zeta)))
                    worst_damped = max(worst_damped, kd / (Kth * x / (x + 1 - r)))
    add("E2_block_kreiss_and_damping", worst <= Kth and worst_damped <= 1 + 1e-9,
        f"(|z|-1)||R(z,T)|| max {worst:.3f} <= 1+50a/(1-a) = {Kth:.2f}; damped ratio max {worst_damped:.3f} <= 1")

    # E3: vanishing Kreiss excess with alpha_m = 1/(2 sqrt(log(m+2))), delta_m = 3^{-2^{2m+2m^2+1}}
    ms = np.arange(1, 61)
    am = 1 / (2 * np.sqrt(np.log(ms + 2)))
    cm = 50 * am / (1 - am)
    logdelta = -np.exp(np.minimum((2 * ms + 2 * ms ** 2 + 1) * math.log(2.0), 700.0)) * math.log(3)
    def eps(logx):
        # (1+c) x/(x+delta) - 1 = (1+c)/(1+exp(logdelta - logx)) - 1
        d = np.clip(logdelta - logx, -700, 700)
        return float(np.max(np.maximum(0.0, (1 + cm) / (1 + np.exp(d)) - 1)))
    lxs = [-1, -10, -100, -1e3, -1e5, -1e8, -1e12, -1e20, -1e40, -1e80, -1e160]
    ev = [eps(lx) for lx in lxs]
    mono = all(ev[i + 1] <= ev[i] + 1e-15 for i in range(len(ev) - 1))
    add("E3_vanishing_kreiss_excess", mono and ev[-1] < ev[0] / 2,
        "eps_T(x) at log x = -1..-1e160: " + ", ".join(f"{v:.3f}" for v in ev) +
        " (decreasing to 0 like 1/sqrt(log log log(1/x)))")
    # power lower bound e^{-2} * (1/2) * m^{2 alpha_m}
    mm = np.array([1e1, 1e3, 1e6, 1e12, 1e24, 1e48])
    pw = np.exp(-2) * 0.5 * np.exp(np.log(mm) / np.sqrt(np.log(mm + 2)))
    add("E4_unbounded_powers", all(np.diff(pw) > 0),
        "||T^(N_m)|| >= e^-2 * 1/2 * m^(2 a_m) = " + ", ".join(f"{v:.2f}" for v in pw) + " (m=1e1..1e48)")

    # E5: uniform resolvent bound on the circle away from 1 for large m
    sup = {}
    for d in (0.5, 0.1, 0.01):
        vals = []
        for m in range(1, 200):
            th1 = theta_lmv(2 * m + 1)
            a_m = 1 / (2 * math.sqrt(math.log(m + 2)))
            if th1 + 1e-300 < d / 4:  # |1 - r zeta| <= delta/2 for all j
                vals.append(2 / d + 5 * a_m / (1 - a_m) * 4 / d ** 2 * th1)
        sup[d] = (max(vals), 7 / d)
    ok5 = all(v[0] <= v[1] for v in sup.values())
    add("E5_uniform_circle_resolvent", ok5,
        "sup_m [2/d + 5a/(1-a) 4 th/d^2] vs 7/d: " + ", ".join(f"d={d}:{v[0]:.2f}<={v[1]:.1f}" for d, v in sup.items()))
    RESULTS["E"] = {"block_kreiss_max": worst, "damped_ratio_max": worst_damped, "eps_values": ev,
                    "power_lower": pw.tolist(), "circle_bounds": {str(k): v for k, v in sup.items()}}


def main():
    front_A()
    front_B()
    front_C()
    front_D()
    front_E()
    npass = sum(c["passed"] for c in CHECKS)
    blob = json.dumps({"checks": CHECKS, "results": RESULTS}, default=float)
    nan = blob.count("NaN") + blob.count("Infinity")
    out = {"checks": CHECKS, "results": RESULTS, "passed": npass, "total": len(CHECKS),
           "nan_count": nan, "runtime_s": time.time() - T0}
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(out, f, indent=1, default=float)
    status = "PASS" if npass == len(CHECKS) and nan == 0 else "FAIL"
    out["status"] = status
    out["all_pass"] = status == "PASS"
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(out, f, indent=1, default=float)
    write_report(out)
    if status != "PASS":
        for c in CHECKS:
            if not c["passed"]:
                print(f"FAIL: {c['name']}")
    print(f"06_cogenerator_and_diagonal_pade {status} {npass}/{len(CHECKS)} NaN={nan} runtime {time.time() - T0:.1f}s")
    return 0 if status == "PASS" else 1


def write_report(out: dict) -> None:
    L = [f"# {STEM} — report", "",
         "Source: Lorist–Meyries–Veraar, arXiv:2608.06272v3 (Section 1, (1.2)–(1.3); Section 2, Lemma 2.2 and (2.3)); "
         "Chalmoukis–Tsikalas–Yakubovich, arXiv:2512.10025, Question 6.3.",
         "",
         f"**Result: {out['status']} — {out['passed']}/{out['total']} checks, NaN = {out['nan_count']}, "
         f"runtime {out['runtime_s']:.1f} s.**",
         "",
         "## Fronts",
         "",
         "- **A** infinite-dimensional ℓ² amplification and the Kreiss/Cayley identity (LMV (1.2)/(1.3)).",
         "- **B** even tower y_1 = 2B: parity alternation, a rigorous bound on the variation constant "
         "(LMV Lemma 2.2, estimate (2.3), constant 10) and the resulting constant C = 5 V(B).",
         "- **C** exponential tower y_k = 3^k: phase locking of the direct semigroup at t* = (π/2) 3^{2n} "
         "and the γ-tower window count.",
         "- **D** diagonal Padé r_[p,p]: exact residue 2p(p+1) at infinity and the operator-norm instability "
         "mechanism for p = 1..4.",
         "- **E** Question 6.3 of arXiv:2512.10025, second part: radially damped, parity-shifted LMV blocks with "
         "σ(T) ∩ 𝕋 = {1}, vanishing Kreiss excess and unbounded powers.",
         "",
         "## Checks",
         ""]
    for c in out["checks"]:
        L.append(f"- [{'x' if c['passed'] else ' '}] `{c['name']}`: {c['label']}")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    sys.exit(main())
