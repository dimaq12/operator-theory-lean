# 03_small_kreiss_and_similarity — report

Source: Chalmoukis–Tsikalas–Yakubovich, arXiv:2512.10025, §6 (Questions 6.2, 6.3, 6.4, referred to below as Q2, Q3, Q4); Lorist–Meyries–Veraar, arXiv:2608.06272.
Lean: `OperatorTheoryNotes/SmallKreissAndSimilarity.lean` (standard axioms).

**Result: PASS — 20/20 checks, NaN = 0, runtime 94.1 s.**

## Status of the questions (none is resolved)

- **Q2:** OPEN (not resolved). Endpoint K=1: P(N,1)=2 (N>=2) proved modulo Berger (cited).
- **Q3:** OPEN (not resolved). A tower-horocycle disproof does not work: power growth bounds give no eps->0; known examples have sigma ∩ T = T.
- **Q4:** OPEN (not resolved). Proved: ||T^N||<=1 => similar to contraction (Lean, explicit S). Negative answer known for all antitone b with sum b_k^2/k = inf (paper Theorem 1.4), covering limsup b_k sqrt(log k) = inf (Lean lemma). Open: sum b_k^2/k < inf.

## Q4 (A) Lyapunov similarity
60 random `T` with `‖T^N‖ = 1` (max `‖T‖` = 17.63): max `‖STS⁻¹‖` = 1.000000000000, max cond/bound = 1.0000.
Lean: `similar_to_contraction_of_pow_norm_le_one` (S via CFC square root, `IsUnit`, all bounds).

## Q4 (diagonal weights) — restated
The statement 'any diagonal weight fails whenever b_k>0' is false as stated (for a contraction it never fails). True statement: the norm bounds `‖T^j x‖ ≤ (1+b_j)‖x‖` alone cannot certify `q_w(Tx) ≤ q_w(x)`; the displayed identity needs `w_∞ = 0`. Example `w_j=2^-j, b_j=0.1/j`: worst case `w_0 − Σ(w_(j-1)−w_j)(1+b_j)²` = -0.14445 < 0.

## Q4 (B) Pisier threshold — restated
Theorem 1.4 of the paper (Introduction) already gives non-similarity for every antitone `b_k → 0` with `Σ b_k²/k = ∞` (take `β = b²`). Lean `not_summable_of_unbounded_sq_log`: unbounded `b_K² log K` ⟹ `Σ b_k²/k = ∞`, so the case `limsup b_k√log k = ∞` case is contained in the paper's theorem; the converse fails (`b_k² = 1/(log k loglog k)`). The `(log k)^(-1/2)` scale is not the threshold; the boundary of what is known is `Σ b_k²/k < ∞` (within the paper's Foguel–Hankel family, with Lemma 5.2(ii) two-sided, non-similarity ⟺ Σβ_n/n = ∞, so that family cannot reach the open regime).

| b_k | Σ b_k²/k | b_k² log k |
|---|---|---|
| (log k)^(-1/2+0.05) | diverges (partial 1e7: 3.279) | inf |
| (log k)^(-1/2) | diverges (partial 1e7: 2.853) | bounded |
| (log k loglog k)^(-1/2) | diverges (partial 1e7: 2.058) | ->0 |
| (log k)^(-1/2-0.05) | converges (partial 1e7: 2.500) | ->0 |
| (log k)^(-1) | converges (partial 1e7: 1.007) | ->0 |
| 1/k | converges (partial 1e7: 0.077) | ->0 |

## Endpoint K = 1 (Q2 context)
`K([[0,2],[0,0]])` = 1.000000000, `‖A‖ = 2`; `K([[0,2.02],[0,0]])` = 1.000050. 40 random `w(A)=1`: max K = 1.0000000, max `sup_n‖A^n‖` = 2.00000.
Lean: `numRadius_le_one_of_kreiss_one`, `kreiss_one_of_numRadius_le_one`, `norm_apply_le_two_of_numRadius_le_one`, `kreiss_one_nilpotent_example`. With Berger's power inequality (cited, not formalized): `P(N,1) = 2` for `N ≥ 2`.
This does not bear on Q2 (Q2 concerns fixed `K > 1`; LMV gives `α_K → 0`).

## Q2 small-Kreiss local search (empirical lower bounds for P(N,1+ε), N = 2,3,4,6,8)

| ε | N=2 | N=3 | N=4 | N=6 | N=8 | log-log slope |
|---|---|---|---|---|---|---|
| 0.01 | 2.3035 | 2.4328 | 2.3808 | 2.2194 | 2.0895 | -0.081 |
| 0.02 | 2.4414 | 2.6372 | 2.6171 | 2.4832 | 2.3609 | -0.035 |
| 0.05 | 2.7387 | 3.0797 | 3.1385 | 3.0843 | 2.9930 | 0.054 |
| 0.1 | 3.1162 | 3.6525 | 3.8245 | 3.8797 | 3.8468 | 0.141 |

Caveat: tiny N, local search, lower bounds only; no evidence for or against a universal δ. Macaev dyadic bound and Nikolski exponent: not addressed.

## Q3
- The paper's eps-resolvent counterexample `Y = ⊕ X_{1,N}(c_N)` is a block-graded backward shift: `D_θ Y D_θ⁻¹ = e^{iθ} Y`, so `σ(Y)` is rotation invariant and, with `r(Y) = 1`, contains the whole circle.
- The Foguel–Hankel `F` (Theorem 1.4): `(k,0)` with `S_K* k = λk` is an eigenvector for every `|λ| < 1`, so `σ(F)` is the closed disk.
- So neither known example has `σ(T) ∩ 𝕋 = {1}`; the suggestion that `−F` does is false.
- A 'tower horocycle' disproof is invalid: arbitrarily slow growth `‖T^n‖ ≤ ψ(n) → ∞` gives, through the Neumann series, an excess `x Σ ψ(n)(1+x)^(-n-1) − 1` that grows (ψ = loglog: ['0.144', '0.464', '0.838', '1.145', '1.384']), not `ε(0⁺) = 0`. LMV's operators have Kreiss constant `≤ 1 + Cα/(1−α)` (fixed), not a bound with `ε(0⁺)=0`.
- Abel lemma (Lean `abel_excess_tendsto_zero`): `b_n → 0` ⟹ `ε(x) → 0`; for `b_n = (log n)^(-1/2)`: ['0.7363', '0.5169', '0.4057', '0.3440', '0.3043'].

## Checks
- [x] Q4A ||S T S^-1|| <= 1 (60 trials) max=1.000000000000
- [x] Q4A cond(S) <= sqrt(sum ||T^j||^2) max ratio=1.000000
- [x] Q4A Lyapunov identity q(Tx)+|x|^2 = q(x)+|T^N x|^2 max rel err=6.12e-16
- [x] Q4A nontrivial (some ||T|| > 1) max ||T||=17.634
- [x] Q4D identity sum (w_{j-1}-w_j)(1+b_j)^2 = w_0 + sum (w_{j-1}-w_j)(2b_j+b_j^2) (w_inf=0) diff=2.2e-16
- [x] Q4D norm-only certificate is negative (inconclusive, not a disproof) -0.144452
- [x] Q4B converse fails: sum diverges (growth) while b^2 log k decreases growth=0.1290, b2logk 1e5->1e7: 0.4093->0.3597
- [x] Q4B lemma sum_{k<=K} b_k^2/k >= b_K^2 (log K - log 3) [antitone b] 
- [x] Q4B Foguel-Hankel telescoping n^2 sum_{k>=n-1}|a_k|^2 = beta_n 
- [x] K1 A=[[0,2],[0,0]] has Kreiss constant 1 K=1.000000000, ||A||=2
- [x] K1 a=2.02 exceeds Kreiss 1 K=1.000050
- [x] K1 exact inequality (r-1)(1+sqrt(1+r^2)) <= r^2 
- [x] K1 w(A)=1 => Kreiss <= 1 (40 random) max K=1.0000000
- [x] K1 w(A)=1 => sup_n ||A^n|| <= 2 (Berger+polarization) max=2.000000
- [x] Q2 all search outputs satisfy K <= 1+eps (refined) 
- [x] Q2 lower bounds exceed endpoint value 2 for eps>0 somewhere 
- [x] Q3a block shift: D X D^-1 = e^{i th} X  => sigma rotation-invariant, hence sigma(Y) contains T residual=7.0e-14
- [x] Q3b backward shift: S* v_lambda = lambda v_lambda (|lambda|<1) => sigma(F) = closed disk max trunc residual=2.0e-10
- [x] Q3c Abel excess eps(x) decreasing to 0 for b_n=(log n)^-1/2 ['0.7363', '0.5169', '0.4057', '0.3440', '0.3043']
- [x] Q3d Neumann-series excess increases for psi=loglog (tower heuristic gives no eps->0) ['0.1438', '0.4642', '0.8376', '1.1445', '1.3844']
