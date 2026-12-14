#!/usr/bin/env python3
"""Interval-arithmetic certificate: (1 - exp(-x^a))^(1/a) is not a Bernstein function at a = 961/1000.

Let g(x) = (1 - e^{-x^a})^{1/a} with the rational exponent a = ALPHA0 and fix the rational point
m = M0.  If g were a Bernstein function, Bernstein's theorem would give g'(x) = int e^{-xs} sigma(ds)
with a positive measure sigma on [0, oo), hence

    mu_k := (-1)^k g^{(k+1)}(m) = int s^k e^{-ms} sigma(ds),      k = 0, 1, 2, ...

and for every real vector q = (q_0, ..., q_d)

    Phi(q) := sum_{i,j} q_i q_j (-1)^{i+j} g^{(i+j+1)}(m) = sum_{i,j} q_i q_j mu_{i+j}
            = int q(s)^2 e^{-ms} sigma(ds) >= 0.

(This positivity statement is proved in Lean 4 as
OperatorTheoryNotes.BernsteinExplicitRationalAlphaBound.hankelFunctional_nonneg.)
The data file hankel_certificate_961_1000.json contains an integer vector q of degree d.
This script encloses Phi(q) in a ball and checks that the whole ball lies in (-oo, 0).

Method A (primary): the Taylor coefficients of g at m are computed with Arb (python-flint) by
truncated power-series arithmetic, x = m + t, g = exp(a^{-1} log(1 - exp(-exp(a log x)))).  Arb
returns rigorous enclosures of every coefficient of a truncated composition; the derivative
g^{(k)}(m) is k! times the k-th coefficient.

Method B (independent cross-check): the same Taylor coefficients are computed with mpmath's interval
arithmetic (mpmath.iv), using the classical recurrences for log and exp of power series.

Phi(q) = sum_n mu_n c_n with c_n = sum_{i+j=n} q_i q_j computed in exact integer arithmetic.

Usage:
    python3 exp_bernstein_critical_alpha.py            # verify the stored certificate (A and B)
    python3 exp_bernstein_critical_alpha.py --rebuild  # recompute the vector q from scratch
                                                       # (LDL^T factorisation of the Hankel matrix)
Exit status 0 exactly when all checks pass.
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "hankel_certificate_961_1000.json"

PREC_BITS = 4000  # working precision for both interval methods


def load_certificate():
    data = json.loads(DATA.read_text())
    alpha = Fraction(data["alpha"])
    m = Fraction(data["m"])
    q = [int(v) for v in data["q"]]
    return alpha, m, q


def convolution(q):
    c = [0] * (2 * len(q) - 1)
    for i, a in enumerate(q):
        if a:
            for j, b in enumerate(q):
                c[i + j] += a * b
    return c


# ---------------------------------------------------------------- Method A: Arb (python-flint)
def taylor_coefficients_arb(alpha, m, n_terms, prec):
    from flint import arb, arb_series, ctx
    ctx.prec = prec
    ctx.cap = n_terms
    a = arb(alpha.numerator) / alpha.denominator
    x = arb_series([arb(m.numerator) / m.denominator, 1])
    u = (a * x.log()).exp()                 # x^a
    w = 1 - (-u).exp()                      # 1 - e^{-x^a}
    g = ((1 / a) * w.log()).exp()           # w^{1/a}
    coeffs = g.coeffs()
    coeffs += [arb(0)] * (n_terms - len(coeffs))
    return coeffs


def phi_arb(alpha, m, q, prec):
    from flint import arb
    d = len(q) - 1
    c = taylor_coefficients_arb(alpha, m, 2 * d + 2, prec)
    conv = convolution(q)
    total = arb(0)
    fact = arb(1)
    for n in range(2 * d + 1):
        fact *= (n + 1)                     # (n+1)!
        mu = fact * c[n + 1]
        if n % 2:
            mu = -mu
        if conv[n]:
            total += mu * conv[n]
    return total


# ---------------------------------------------------------------- Method B: mpmath.iv
def taylor_coefficients_iv(alpha, m, n_terms, prec):
    from mpmath import iv
    iv.prec = prec
    N = n_terms
    a = iv.mpf(alpha.numerator) / alpha.denominator

    def s_log(f):
        out = [iv.log(f[0])] + [iv.mpf(0)] * (N - 1)
        inv0 = 1 / f[0]
        for n in range(1, N):
            acc = f[n] * n
            for k in range(1, n):
                acc -= k * out[k] * f[n - k]
            out[n] = acc * inv0 / n
        return out

    def s_exp(f):
        out = [iv.exp(f[0])] + [iv.mpf(0)] * (N - 1)
        for n in range(1, N):
            acc = iv.mpf(0)
            for k in range(1, n + 1):
                acc += k * f[k] * out[n - k]
            out[n] = acc / n
        return out

    x = [iv.mpf(m.numerator) / m.denominator, iv.mpf(1)] + [iv.mpf(0)] * (N - 2)
    u = s_exp([a * v for v in s_log(x)])
    e = s_exp([-v for v in u])
    w = [1 - e[0]] + [-v for v in e[1:]]
    g = s_exp([v / a for v in s_log(w)])
    return g


def phi_iv(alpha, m, q, prec):
    from mpmath import iv
    d = len(q) - 1
    c = taylor_coefficients_iv(alpha, m, 2 * d + 2, prec)
    conv = convolution(q)
    total = iv.mpf(0)
    fact = 1
    for n in range(2 * d + 1):
        fact *= (n + 1)
        if conv[n]:
            term = c[n + 1] * (fact * conv[n])
            total += -term if n % 2 else term
    return total


# ---------------------------------------------------------------- rebuild mode
def rebuild(alpha, m, d, prec, digits):
    """Recompute an integer witness vector: first negative pivot of the LDL^T factorisation of the
    Hankel matrix [mu_{i+j}]_{i,j<=d}; q = L^{-T} e_k, scaled and rounded to integers."""
    import mpmath as mp
    from flint import arb
    mp.mp.dps = int(prec * 0.30103) - 20
    c = taylor_coefficients_arb(alpha, m, 2 * d + 2, prec)
    mu = []
    fact = arb(1)
    for n in range(2 * d + 1):
        fact *= (n + 1)
        v = fact * c[n + 1]
        mu.append(mp.mpf((-v if n % 2 else v).mid().str(mp.mp.dps, radius=False)))
    n = d + 1
    L = [[mp.mpf(0)] * n for _ in range(n)]
    D = [mp.mpf(0)] * n
    k_neg = None
    for k in range(n):
        D[k] = mu[2 * k] - sum(L[k][j] ** 2 * D[j] for j in range(k))
        if D[k] <= 0:
            k_neg = k
            break
        L[k][k] = mp.mpf(1)
        for i in range(k + 1, n):
            L[i][k] = (mu[i + k] - sum(L[i][j] * L[k][j] * D[j] for j in range(k))) / D[k]
    if k_neg is None:
        return None
    y = [mp.mpf(0)] * (k_neg + 1)
    y[k_neg] = mp.mpf(1)
    for i in range(k_neg - 1, -1, -1):
        y[i] = -sum(L[j][i] * y[j] for j in range(i + 1, k_neg + 1))
    mx = max(abs(v) for v in y)
    return [int(mp.nint(v / mx * mp.mpf(10) ** digits)) for v in y]


def _dyadic(man, exp):
    """The exact rational number man * 2**exp."""
    man, exp = int(man), int(exp)
    return Fraction(man * 2 ** exp) if exp >= 0 else Fraction(man, 2 ** (-exp))


def _order(x):
    """Rough decimal order of magnitude of a nonnegative Fraction, as a string '1e<k>'."""
    if x == 0:
        return "0"
    k = len(str(x.numerator)) - len(str(x.denominator))
    return f"1e{k}"


def arb_endpoints_exact(x):
    """Exact endpoints [mid - rad, mid + rad] of an Arb ball, as Fractions."""
    mid = _dyadic(*x.mid().man_exp())
    rad = _dyadic(*x.rad().man_exp())
    return mid - rad, mid + rad


def iv_endpoints_exact(x):
    """Exact endpoints of an mpmath.iv interval, as Fractions (from the raw mpf tuples)."""
    from mpmath.libmp import to_rational
    a, b = x._mpi_
    return Fraction(*to_rational(a)), Fraction(*to_rational(b))


def main():
    checks = []
    alpha, m, q = load_certificate()
    d = len(q) - 1
    print(f"alpha0 = {alpha} = {float(alpha)},  m = {m},  deg q = {d},  "
          f"derivatives g', ..., g^({2 * d + 1}) at m;  largest |q_i| has "
          f"{max(len(str(abs(v))) for v in q)} digits")

    if "--rebuild" in sys.argv:
        t0 = time.time()
        q_new = rebuild(alpha, m, d, PREC_BITS, 100)
        ok = q_new is not None and len(q_new) == len(q)
        print(f"[rebuild] LDL^T witness recomputed: degree {None if q_new is None else len(q_new) - 1}"
              f" ({time.time() - t0:.1f} s)")
        if q_new is not None:
            val = phi_arb(alpha, m, q_new, PREC_BITS)
            print(f"[rebuild] Phi(q_rebuilt) in {val.str(10)}")
            ok = ok and bool(val < 0)
        checks.append(("rebuilt witness also gives a certified negative value", ok))

    t0 = time.time()
    phiA = phi_arb(alpha, m, q, PREC_BITS)
    tA = time.time() - t0
    print(f"[A: Arb]       Phi(q) in {phiA.str(12)}   ({tA:.2f} s)")
    upperA = phiA.mid() + phiA.rad()
    print(f"               upper end of the ball: {upperA.str(6, radius=False)}")
    checks.append(("A: the Arb ball for Phi(q) lies in (-oo, 0)", bool(phiA < 0)))

    t0 = time.time()
    phiB = phi_iv(alpha, m, q, PREC_BITS)
    tB = time.time() - t0
    from mpmath import iv, mpf, nstr
    print(f"[B: mpmath.iv] Phi(q) in [{nstr(mpf(phiB.a), 12)}, {nstr(mpf(phiB.b), 12)}]   ({tB:.2f} s)")
    checks.append(("B: the mpmath interval for Phi(q) lies in (-oo, 0)", bool(phiB.b < 0)))

    # the two enclosures must intersect; the endpoints are compared as exact rationals
    # (the Arb midpoint and radius and the mpmath.iv endpoints are dyadic numbers, converted
    # without rounding), not after conversion to 53-bit floats
    loA, hiA = arb_endpoints_exact(phiA)
    loB, hiB = iv_endpoints_exact(phiB)
    lo, hi = max(loA, loB), min(hiA, hiB)
    ok_overlap = lo <= hi
    print(f"[A vs B]       exact overlap of the enclosures: {ok_overlap};  widths: "
          f"A ~ {_order(hiA - loA)}, B ~ {_order(hiB - loB)}, overlap ~ "
          f"{_order(hi - lo) if ok_overlap else 'empty'}")
    checks.append(("A and B enclosures are consistent (exact overlap)", ok_overlap))

    # sanity: alpha = 1/2 control.  For a = 1/2, g(x) = (1 - e^{-sqrt x})^2 is a Bernstein
    # function (Gomilko-Tomilov), so no Hankel functional can be negative there.
    val_half = phi_arb(Fraction(1, 2), m, q, PREC_BITS)
    print(f"[control] same q at alpha = 1/2: Phi in {val_half.str(6)}")
    checks.append(("control: same functional is positive at alpha = 1/2", bool(val_half > 0)))

    for name, ok in checks:
        print(("PASS " if ok else "FAIL ") + name)
    allok = all(ok for _, ok in checks)
    print(f"all checks passed: {allok}")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
