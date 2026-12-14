# Interval certificate: a power substitution that is not a Bernstein function

This directory contains the computer-assisted part of the proof of the theorem
"`T_{961/1000}(1 - e^{-z})` is not a Bernstein function" in the paper *Power conjugations of
Bernstein functions and products of generalised Stieltjes transforms* (Theorem "A witness at a
fixed exponent").

Write `g(x) = (1 - exp(-x^a))^(1/a)` with `a = 961/1000`, and fix the point `m = 75`. If `g`
were a Bernstein function, then for every real vector `q = (q_0, ..., q_d)`

    Phi(q) = sum_{i,j} q_i q_j (-1)^(i+j) g^(i+j+1)(m) = int q(s)^2 e^(-ms) sigma(ds) >= 0,

where `g'(x) = int e^(-xs) sigma(ds)`. This positivity statement is proved in Lean 4
(`OperatorTheoryNotes.BernsteinExplicitRationalAlphaBound.hankelFunctional_nonneg`, for functions
whose derivative is the Laplace transform of a positive measure; Bernstein's theorem is not
formalised). The file `hankel_certificate_961_1000.json` stores an integer vector `q` of degree
75. The script encloses `Phi(q)` in an interval and checks that the interval lies in `(-oo, 0)`.

The sign of `Phi(q)` is established by interval arithmetic, not in Lean:

* method A: Arb ball arithmetic (through python-flint) on truncated power series for
  `g(m + t) = exp(a^-1 log(1 - exp(-exp(a log(m + t)))))`, at 4000 bits;
* method B: an independent implementation of the same Taylor recurrences in `mpmath.iv`.

The script also checks that the two enclosures overlap and, as a control, that the same functional
is positive at `a = 1/2`, where `g` is a Bernstein function by the theorem of Gomilko and Tomilov.

## Running

```
pip install -r requirements.txt
python3 exp_bernstein_critical_alpha.py            # verification, about 1.5 s
python3 exp_bernstein_critical_alpha.py --rebuild  # also recompute q from the LDL^T factorisation
```

The script prints both enclosures, PASS/FAIL lines, and `all checks passed: True`; the exit status
is 0 exactly when all checks pass.

| script | paper item | expected key output | time |
|---|---|---|---|
| `exp_bernstein_critical_alpha.py` | Theorem "A witness at a fixed exponent", Remark on its status | `Phi(q)` enclosed in `[-1.91939924296e+52 +/- 1.61e+40]` (both methods); control at `a = 1/2` positive | 1.4 s |
| `exp_bernstein_critical_alpha.py --rebuild` | construction of `q` | first negative pivot at degree 75, rebuilt vector also certified | 3.2 s |
