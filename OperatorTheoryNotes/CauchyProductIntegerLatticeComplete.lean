import Mathlib
import OperatorTheoryNotes.CauchyProductAllEvenCorners

/-!
# Products of generalized Cauchy transforms on the positive integer lattice

Let `𝒰 ⊆ (0,∞)²` be the set of pairs `(α₁, α₂)` such that for all `μⱼ ∈ M⁺_{αⱼ}(ℝ)` there is a
positive `μ ∈ M⁺_{α₁+α₂}(ℝ)` with `C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[μ]` (Gomilko–Tomilov,
J. Anal. Math. 155 (2025), arXiv:2210.03474, final remarks).  The module
`CauchyProductAllEvenCorners` proves `(2ℕ₊)² ⊆ 𝒰`.  The paper accompanying this library shows
that conversely no pair `(a, b) ∈ ℕ₊²` with `a` or `b` odd lies in `𝒰`.  This module contains
the finite and elementary analytic ingredients of that argument.

## Polynomial collapse at integer orders

For integers `a, b ≥ 1` the kernel `g(x) = (1-x)^{a-1} (1+x)^{b-1}` is a polynomial of degree
at most `D = (a-1) + (b-1)`, so its Taylor polynomial of order `D` at `0` is `g` itself
(`taylorAtZero_kernelFun`).  The renormalized profile `H = g 1_{[-1,1]} - T_D g` therefore
vanishes on `[-1,1]` and equals `-g` outside.  It is negative on `(1,∞)` when `a` is odd
(`integer_profile_neg_on_Ioi_of_odd_left`), negative on `(-∞,-1)` when `b` is odd
(`integer_profile_neg_on_Iio_of_odd_right`), and nonnegative off `[-1,1]` exactly at the even
pairs (`integer_profile_nonneg_outside_iff_even_even`).

In Feynman coordinates the same fact reads: for every parity the two exterior rays represent
`-(z+s)^{-a} (z+t)^{-b}` (`signed_exterior_representation`), and the exterior weight
`-c u^p (1-u)^q` is negative on `u < 0` when `p` is even and on `u > 1` when `q` is even.

## Regularized Cauchy kernel

`regularizedCauchy m t w = 1/(t-w) - ∑_{k<m-1} w^k/t^{k+1}` equals
`w^{m-1} / ((t-w) t^{m-1})` (`regularizedCauchy_subtraction_identity`), is bounded by
`2 (A+1)^{m-1} |t|^{-m}` for `|Re w| ≤ A`, `0 < Im w ≤ 1`, `|t| ≥ 2A+1`
(`norm_regularizedCauchy_le`), has imaginary part tending to `0` as `w → x ∈ ℝ`
(`tendsto_im_regularizedCauchy_tail_zero`), and the tail integrals against a measure with
finite `|t|^{-m}`-mass tend to `0` by dominated convergence
(`tendsto_integral_im_regularizedCauchy_tail`).

## Domination modulo polynomials

A function that is `≤ -δₖ Rₖ^{D+1}` on `[2Rₖ, 3Rₖ]` with `δₖ Rₖ → ∞` cannot be made almost
everywhere nonnegative by adding a polynomial of degree `≤ D`
(`no_nonneg_measure_of_neg_profile_mod_poly`); for the lacunary scales `Rₖ = 2^{2^k}` and
weights `εₖ = k^{-2}` one has `εₖ² Rₖ → ∞` (`tendsto_lacunary_scale`).

Not formalized here (proved in the paper): the uniqueness of real representing measures modulo
polynomial densities (the Stieltjes inversion step), and the measure-level assembly of the
lacunary counterexample.
-/

open Real MeasureTheory Set Filter Topology Complex
open scoped Polynomial

namespace OperatorTheoryNotes.CauchyProductIntegerLatticeComplete

open OperatorTheoryNotes.CauchyProductAllEvenCorners

/-! ## Polynomial collapse of the renormalized profile -/

/-- The kernel `g_{a,b}(x) = (1-x)^{a-1} (1+x)^{b-1}`. -/
noncomputable def kernelFun (a b : ℕ) (x : ℝ) : ℝ := (1 - x) ^ (a - 1) * (1 + x) ^ (b - 1)

/-- The kernel as a real polynomial. -/
noncomputable def kernelPoly (a b : ℕ) : ℝ[X] :=
  (1 - Polynomial.X) ^ (a - 1) * (1 + Polynomial.X) ^ (b - 1)

theorem kernelPoly_eval (a b : ℕ) (x : ℝ) : (kernelPoly a b).eval x = kernelFun a b x := by
  simp [kernelPoly, kernelFun]

theorem kernelPoly_natDegree_le (a b : ℕ) :
    (kernelPoly a b).natDegree ≤ (a - 1) + (b - 1) := by
  unfold kernelPoly
  refine (Polynomial.natDegree_mul_le).trans (add_le_add ?_ ?_)
  · refine Polynomial.natDegree_pow_le.trans ?_
    have : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    calc (a - 1) * (1 - Polynomial.X : ℝ[X]).natDegree ≤ (a - 1) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = a - 1 := mul_one _
  · refine Polynomial.natDegree_pow_le.trans ?_
    have : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    calc (b - 1) * (1 + Polynomial.X : ℝ[X]).natDegree ≤ (b - 1) * 1 :=
          Nat.mul_le_mul_left _ this
      _ = b - 1 := mul_one _

/-- The Taylor polynomial of order `D` at `0` of a real function. -/
noncomputable def taylorAtZero (f : ℝ → ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (D + 1), iteratedDeriv j f 0 / (j.factorial : ℝ) * x ^ j

theorem iteratedDeriv_polynomial_eval (P : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun x => P.eval x) = fun x => (Polynomial.derivative^[j] P).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    exact Polynomial.deriv _

/-- A polynomial of degree `≤ D` coincides with its Taylor polynomial of order `D` at `0`. -/
theorem taylorAtZero_polynomial_eval {P : ℝ[X]} {D : ℕ} (hP : P.natDegree ≤ D) (x : ℝ) :
    taylorAtZero (fun y => P.eval y) D x = P.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  unfold taylorAtZero
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_polynomial_eval]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_ne_zero j))]

/-- **Polynomial collapse.**  At integer orders the order-`D` Taylor polynomial of the kernel,
`D = (a-1) + (b-1)`, is the kernel itself on all of `ℝ`. -/
theorem taylorAtZero_kernelFun (a b : ℕ) (x : ℝ) :
    taylorAtZero (kernelFun a b) ((a - 1) + (b - 1)) x = kernelFun a b x := by
  have h : kernelFun a b = fun y => (kernelPoly a b).eval y :=
    funext fun y => (kernelPoly_eval a b y).symm
  rw [h]
  exact taylorAtZero_polynomial_eval (kernelPoly_natDegree_le a b) x

/-- The renormalized profile `H_{a,b} = g 1_{[-1,1]} - T_D g`, `D = (a-1) + (b-1)`. -/
noncomputable def integerProfile (a b : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Icc (-1) 1) (kernelFun a b) x - taylorAtZero (kernelFun a b) ((a - 1) + (b - 1)) x

theorem integerProfile_eq_zero_of_mem (a b : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    integerProfile a b x = 0 := by
  rw [integerProfile, Set.indicator_of_mem hx, taylorAtZero_kernelFun, sub_self]

theorem integerProfile_eq_neg_of_not_mem (a b : ℕ) {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    integerProfile a b x = -kernelFun a b x := by
  rw [integerProfile, Set.indicator_of_notMem hx, taylorAtZero_kernelFun, zero_sub]

theorem pow_pred_pos_of_odd {a : ℕ} (ha : Odd a) {y : ℝ} (hy : y ≠ 0) : 0 < y ^ (a - 1) := by
  obtain ⟨k, rfl⟩ := ha
  rw [show 2 * k + 1 - 1 = 2 * k by omega]
  exact (even_two_mul k).pow_pos hy

/-- If `a` is odd, the integer profile is negative on `(1, ∞)`. -/
theorem integer_profile_neg_on_Ioi_of_odd_left {a : ℕ} (b : ℕ) (ha : Odd a) {x : ℝ}
    (hx : 1 < x) : integerProfile a b x < 0 := by
  rw [integerProfile_eq_neg_of_not_mem a b (fun h => by linarith [h.2]), neg_lt_zero, kernelFun]
  have h1 : 0 < (1 - x) ^ (a - 1) := pow_pred_pos_of_odd ha (by linarith)
  have h2 : 0 < (1 + x) ^ (b - 1) := pow_pos (by linarith) _
  positivity

/-- If `b` is odd, the integer profile is negative on `(-∞, -1)`. -/
theorem integer_profile_neg_on_Iio_of_odd_right (a : ℕ) {b : ℕ} (hb : Odd b) {x : ℝ}
    (hx : x < -1) : integerProfile a b x < 0 := by
  rw [integerProfile_eq_neg_of_not_mem a b (fun h => by linarith [h.1]), neg_lt_zero, kernelFun]
  have h1 : 0 < (1 - x) ^ (a - 1) := pow_pos (by linarith) _
  have h2 : 0 < (1 + x) ^ (b - 1) := pow_pred_pos_of_odd hb (by linarith)
  positivity

theorem odd_pred_of_even {a : ℕ} (ha : Even a) (h1 : 1 ≤ a) : Odd (a - 1) := by
  obtain ⟨k, rfl⟩ := ha
  exact ⟨k - 1, by omega⟩

/-- **Sign classification on `ℕ₊²`.**  For integers `a, b ≥ 1` the renormalized profile is
nonnegative off `[-1,1]` if and only if both `a` and `b` are even. -/
theorem integer_profile_nonneg_outside_iff_even_even {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ x : ℝ, x ∉ Icc (-1 : ℝ) 1 → 0 ≤ integerProfile a b x) ↔ Even a ∧ Even b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases Nat.even_or_odd a with hae | hao
      · exact hae
      · exact absurd (h 2 (fun hm => by linarith [hm.2]))
          (not_le.2 (integer_profile_neg_on_Ioi_of_odd_left b hao (by norm_num)))
    · rcases Nat.even_or_odd b with hbe | hbo
      · exact hbe
      · exact absurd (h (-2) (fun hm => by linarith [hm.1]))
          (not_le.2 (integer_profile_neg_on_Iio_of_odd_right a hbo (by norm_num)))
  · rintro ⟨hae, hbe⟩ x hx
    rw [integerProfile_eq_neg_of_not_mem a b hx, kernelFun]
    have hpa := odd_pred_of_even hae ha
    have hpb := odd_pred_of_even hbe hb
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [show 1 + x = -(-1 - x) by ring, hpb.neg_pow]
      have : 0 ≤ (1 - x) ^ (a - 1) := pow_nonneg (by linarith) _
      have : 0 ≤ (-1 - x) ^ (b - 1) := pow_nonneg (by linarith) _
      nlinarith
    · rw [show 1 - x = -(x - 1) by ring, hpa.neg_pow]
      have : 0 ≤ (x - 1) ^ (a - 1) := pow_nonneg (by linarith) _
      have : 0 ≤ (1 + x) ^ (b - 1) := pow_nonneg (by linarith) _
      nlinarith

/-! ## Signed exterior representation in Feynman coordinates -/

/-- **Exterior representation for every parity.**  For `s ≠ t` and `Im z > 0` the Feynman
integrand over the two exterior rays `u ≤ 0` and `u > 1` represents `-(z+s)^{-(p+1)}
(z+t)^{-(q+1)}`.  (When `p, q` are odd the signs of the weights cancel the minus sign, which is
`CauchyProductAllEvenCorners.outer_param`.) -/
theorem signed_exterior_representation (p q : ℕ) {z : ℂ} (hz : 0 < z.im) {s t : ℝ}
    (hst : s ≠ t) :
    (∫ u in Iic (0 : ℝ), feynIntegrand p q z s t u) +
        (∫ u in Ioi (1 : ℝ), feynIntegrand p q z s t u) =
      -(((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹) := by
  have hint := integrable_feynIntegrand p q hz hst
  have h0 := integral_feynIntegrand_eq_zero p q hz hst
  have h01 := integral_feynIntegrand p q hz s t
  rw [intervalIntegral.integral_of_le zero_le_one] at h01
  have hsplit : ∫ u in Ioi (0 : ℝ), feynIntegrand p q z s t u =
      (∫ u in Ioc (0 : ℝ) 1, feynIntegrand p q z s t u) +
        ∫ u in Ioi (1 : ℝ), feynIntegrand p q z s t u := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn
      hint.integrableOn
  have htot := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [compl_Iic, hsplit, h0, h01] at htot
  linear_combination htot

/-- For `p` even the exterior weight `-c u^p (1-u)^q` is negative on the ray `u < 0`
(the ray `τ > t` when `s < t`). -/
theorem neg_betaDensity_neg_of_even_left (p q : ℕ) (hp : Even p) {u : ℝ} (hu : u < 0) :
    -betaDensity p q u < 0 := by
  unfold betaDensity
  have := betaConst_pos p q
  have h1 : 0 < u ^ p := hp.pow_pos hu.ne
  have h2 : 0 < (1 - u) ^ q := pow_pos (by linarith) _
  have : 0 < betaConst p q * u ^ p * (1 - u) ^ q := by positivity
  linarith

/-- For `q` even the exterior weight `-c u^p (1-u)^q` is negative on the ray `u > 1`
(the ray `τ < s` when `s < t`). -/
theorem neg_betaDensity_neg_of_even_right (p q : ℕ) (hq : Even q) {u : ℝ} (hu : 1 < u) :
    -betaDensity p q u < 0 := by
  unfold betaDensity
  have := betaConst_pos p q
  have h1 : 0 < u ^ p := pow_pos (by linarith) _
  have h2 : 0 < (1 - u) ^ q := hq.pow_pos (by linarith)
  have : 0 < betaConst p q * u ^ p * (1 - u) ^ q := by positivity
  linarith

/-- Lower bound for the diagonal exterior term of the lacunary construction: with
`s = -R`, `t = R`, atom weights `R^{p+1}`, `R^{q+1}` and `τ ∈ [2R, 3R]`,
`R^{p+q+2} (τ-R)^p (τ+R)^q (2R)^{-(p+q+1)} ≥ R^{p+q+1} / 2^{p+q+1}`. -/
theorem diagonal_exterior_lower_bound (p q : ℕ) {R τ : ℝ} (hR : 0 < R)
    (hτ : τ ∈ Icc (2 * R) (3 * R)) :
    R ^ (p + q + 1) / 2 ^ (p + q + 1) ≤
      R ^ (p + q + 2) * ((τ - R) ^ p * (τ + R) ^ q) / (2 * R) ^ (p + q + 1) := by
  have h1 : R ^ p ≤ (τ - R) ^ p := pow_le_pow_left₀ hR.le (by linarith [hτ.1]) _
  have h2 : R ^ q ≤ (τ + R) ^ q := pow_le_pow_left₀ hR.le (by linarith [hτ.1]) _
  have h3 : R ^ p * R ^ q ≤ (τ - R) ^ p * (τ + R) ^ q :=
    mul_le_mul h1 h2 (by positivity) (pow_nonneg (by linarith [hτ.1]) _)
  calc R ^ (p + q + 1) / 2 ^ (p + q + 1)
      = R ^ (p + q + 2) * (R ^ p * R ^ q) / (2 * R) ^ (p + q + 1) := by
        rw [mul_pow]
        field_simp
        ring
    _ ≤ R ^ (p + q + 2) * ((τ - R) ^ p * (τ + R) ^ q) / (2 * R) ^ (p + q + 1) := by
        gcongr

/-! ## The regularized Cauchy kernel -/

/-- The regularized Cauchy kernel `1/(t-w) - ∑_{k<m-1} w^k / t^{k+1}`. -/
noncomputable def regularizedCauchy (m : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  1 / ((t : ℂ) - w) - ∑ k ∈ Finset.range (m - 1), w ^ k / (t : ℂ) ^ (k + 1)

theorem one_div_sub_sub_geom_sum (n : ℕ) {t : ℝ} {w : ℂ} (ht : t ≠ 0) (htw : (t : ℂ) - w ≠ 0) :
    1 / ((t : ℂ) - w) - ∑ k ∈ Finset.range n, w ^ k / (t : ℂ) ^ (k + 1) =
      w ^ n / (((t : ℂ) - w) * (t : ℂ) ^ n) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    field_simp
    ring

/-- **Regularized subtraction identity.**  For real `t ≠ 0` and `w ≠ t`,
`1/(t-w) - ∑_{k=0}^{m-2} w^k/t^{k+1} = w^{m-1} / ((t-w) t^{m-1})`. -/
theorem regularizedCauchy_subtraction_identity (m : ℕ) {t : ℝ} {w : ℂ} (ht : t ≠ 0)
    (htw : (t : ℂ) - w ≠ 0) :
    regularizedCauchy m t w = w ^ (m - 1) / (((t : ℂ) - w) * (t : ℂ) ^ (m - 1)) :=
  one_div_sub_sub_geom_sum (m - 1) ht htw

theorem ofReal_sub_ne_zero_of_im_pos (t : ℝ) {w : ℂ} (hw : 0 < w.im) : (t : ℂ) - w ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- **Uniform tail bound.**  For `m ≥ 1`, `|Re w| ≤ A`, `0 < Im w ≤ 1` and `|t| ≥ 2A+1`,
`‖regularizedCauchy m t w‖ ≤ 2 (A+1)^{m-1} / |t|^m`. -/
theorem norm_regularizedCauchy_le {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 ≤ A) {t : ℝ} {w : ℂ}
    (hre : |w.re| ≤ A) (him0 : 0 < w.im) (him1 : w.im ≤ 1) (ht : 2 * A + 1 ≤ |t|) :
    ‖regularizedCauchy m t w‖ ≤ 2 * (A + 1) ^ (m - 1) / |t| ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
  have htpos : 0 < |t| := abs_pos.2 ht0
  rw [regularizedCauchy_subtraction_identity _ ht0 (ofReal_sub_ne_zero_of_im_pos t him0),
    Nat.add_sub_cancel, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  have hw : ‖w‖ ≤ A + 1 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos him0] at this
    linarith
  have htw : |t| / 2 ≤ ‖(t : ℂ) - w‖ := by
    have h1 := Complex.abs_re_le_norm ((t : ℂ) - w)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 : |t| - |w.re| ≤ |t - w.re| := by
      have := abs_sub_abs_le_abs_sub t w.re
      linarith
    linarith
  have hpow : ‖w‖ ^ n ≤ (A + 1) ^ n := pow_le_pow_left₀ (norm_nonneg _) hw _
  calc ‖w‖ ^ n / (‖(t : ℂ) - w‖ * |t| ^ n)
      ≤ (A + 1) ^ n / (|t| / 2 * |t| ^ n) := by
        apply div_le_div₀ (by positivity) hpow (by positivity)
        exact mul_le_mul_of_nonneg_right htw (by positivity)
    _ = 2 * (A + 1) ^ n / |t| ^ (n + 1) := by
        rw [pow_succ]
        field_simp

/-- **Vanishing of the imaginary part at the real axis.**  For real `x ≠ t`, `t ≠ 0`,
`Im ((x+iη)^{m-1} / ((t-x-iη) t^{m-1})) → 0` as `η → 0⁺`. -/
theorem tendsto_im_regularizedCauchy_tail_zero (m : ℕ) {x t : ℝ} (ht : t ≠ 0) (hxt : t ≠ x) :
    Tendsto (fun η : ℝ => (((x : ℂ) + η * I) ^ (m - 1) /
        (((t : ℂ) - ((x : ℂ) + η * I)) * (t : ℂ) ^ (m - 1))).im) (𝓝[>] 0) (𝓝 0) := by
  have hden : ((t : ℂ) - ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) * (t : ℂ) ^ (m - 1) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (by exact_mod_cast ht))
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact sub_ne_zero.2 (by exact_mod_cast hxt)
  have hnum : Continuous (fun η : ℝ => ((x : ℂ) + η * I) ^ (m - 1)) := by fun_prop
  have hden' : Continuous (fun η : ℝ => ((t : ℂ) - ((x : ℂ) + η * I)) * (t : ℂ) ^ (m - 1)) := by
    fun_prop
  have hc : ContinuousAt (fun η : ℝ => ((x : ℂ) + η * I) ^ (m - 1) /
      (((t : ℂ) - ((x : ℂ) + η * I)) * (t : ℂ) ^ (m - 1))) 0 :=
    hnum.continuousAt.div hden'.continuousAt hden
  have hval : (((x : ℂ) + ((0 : ℝ) : ℂ) * I) ^ (m - 1) /
      (((t : ℂ) - ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) * (t : ℂ) ^ (m - 1))).im = 0 := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have := (Complex.continuous_im.continuousAt.comp hc).tendsto
  rw [Function.comp_def] at this
  dsimp only at this
  rw [hval] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Tail of the regularized Cauchy integral.**  Let `m ≥ 1`, `|x| ≤ A` and let `ν` have finite
`|t|^{-m}`-mass on `{|t| ≥ 2A+1}`.  Then
`∫_{|t| ≥ 2A+1} Im regularizedCauchy m t (x + iη) dν(t) → 0` as `η → 0⁺`. -/
theorem tendsto_integral_im_regularizedCauchy_tail {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 ≤ A)
    {x : ℝ} (hx : |x| ≤ A) (ν : Measure ℝ)
    (hν : IntegrableOn (fun t : ℝ => (|t| ^ m)⁻¹) {t : ℝ | 2 * A + 1 ≤ |t|} ν) :
    Tendsto (fun η : ℝ => ∫ t in {t : ℝ | 2 * A + 1 ≤ |t|},
        (regularizedCauchy m t ((x : ℂ) + η * I)).im ∂ν) (𝓝[>] 0) (𝓝 0) := by
  set S : Set ℝ := {t : ℝ | 2 * A + 1 ≤ |t|} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hmem : ∀ t ∈ S, t ≠ 0 ∧ t ≠ x := by
    intro t ht
    have ht' : 2 * A + 1 ≤ |t| := ht
    refine ⟨fun h => by rw [h, abs_zero] at ht'; linarith, fun h => ?_⟩
    rw [h] at ht'
    linarith
  have hlim : ∀ t ∈ S, Tendsto (fun η : ℝ => (regularizedCauchy m t ((x : ℂ) + η * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    intro t ht
    obtain ⟨ht0, htx⟩ := hmem t ht
    refine (tendsto_im_regularizedCauchy_tail_zero m ht0 htx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have him : 0 < ((x : ℂ) + η * I).im := by simpa using hη
    rw [regularizedCauchy_subtraction_identity m ht0 (ofReal_sub_ne_zero_of_im_pos t him)]
  suffices key : Tendsto (fun η : ℝ => ∫ t in S,
      (regularizedCauchy m t ((x : ℂ) + η * I)).im ∂ν) (𝓝[>] 0) (𝓝 (∫ t in S, (0 : ℝ) ∂ν)) by
    simpa using key
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => 2 * (A + 1) ^ (m - 1) * (|t| ^ m)⁻¹) ?_ ?_ (hν.const_mul _) ?_
  · refine Eventually.of_forall fun η => ?_
    refine (Measurable.aestronglyMeasurable ?_)
    unfold regularizedCauchy
    fun_prop
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : 2 * A + 1 ≤ |t| := ht
    have hb := norm_regularizedCauchy_le hm hA (t := t) (w := (x : ℂ) + η * I)
      (by simpa using hx) (by simpa using hη.1) (by simpa using hη.2.le) ht'
    rw [Real.norm_eq_abs]
    calc |(regularizedCauchy m t ((x : ℂ) + η * I)).im|
        ≤ ‖regularizedCauchy m t ((x : ℂ) + η * I)‖ := Complex.abs_im_le_norm _
      _ ≤ 2 * (A + 1) ^ (m - 1) / |t| ^ m := hb
      _ = 2 * (A + 1) ^ (m - 1) * (|t| ^ m)⁻¹ := by rw [div_eq_mul_inv]
  · exact (ae_restrict_iff' hSm).2 (Eventually.of_forall hlim)

/-! ## Domination modulo polynomials of bounded degree -/

/-- `|P(τ)| ≤ (∑_{i ≤ D} |coeff_i|) (1+|τ|)^D` for `natDegree P ≤ D`. -/
theorem abs_eval_le_of_natDegree_le (P : ℝ[X]) {D : ℕ} (hP : P.natDegree ≤ D) (τ : ℝ) :
    |P.eval τ| ≤ (∑ i ∈ Finset.range (D + 1), |P.coeff i|) * (1 + |τ|) ^ D := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : |τ| ^ i ≤ (1 + |τ|) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  have h2 : (1 + |τ|) ^ i ≤ (1 + |τ|) ^ D :=
    pow_le_pow_right₀ (by linarith [abs_nonneg τ]) hi'
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)

/-- If `f ≤ -δₖ Rₖ^{D+1}` on `[2Rₖ, 3Rₖ]`, `Rₖ ≥ 1` and `δₖ Rₖ → ∞`, then for every polynomial
`P` of degree `≤ D`, eventually `f + P < 0` on the whole interval `[2Rₖ, 3Rₖ]`. -/
theorem eventually_neg_of_neg_profile_mod_poly {D : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ D)
    {f : ℝ → ℝ} {R δ : ℕ → ℝ} (hR : ∀ k, 1 ≤ R k)
    (hδR : Tendsto (fun k => δ k * R k) atTop atTop)
    (hf : ∀ k, ∀ τ ∈ Icc (2 * R k) (3 * R k), f τ ≤ -(δ k * R k ^ (D + 1))) :
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (2 * R k) (3 * R k), f τ + P.eval τ < 0 := by
  set C : ℝ := ∑ i ∈ Finset.range (D + 1), |P.coeff i| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  filter_upwards [hδR.eventually_gt_atTop (C * 4 ^ D)] with k hk τ hτ
  have hRk := hR k
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  have hP' := abs_eval_le_of_natDegree_le P hP τ
  rw [abs_of_nonneg hτ0] at hP'
  have h4 : (1 + τ) ^ D ≤ (4 * R k) ^ D := pow_le_pow_left₀ (by linarith) (by linarith [hτ.2]) _
  have hPle : P.eval τ ≤ C * 4 ^ D * R k ^ D := by
    have := (le_abs_self _).trans hP'
    calc P.eval τ ≤ C * (1 + τ) ^ D := this
      _ ≤ C * (4 * R k) ^ D := mul_le_mul_of_nonneg_left h4 hC0
      _ = C * 4 ^ D * R k ^ D := by rw [mul_pow]; ring
  have hRD : 0 < R k ^ D := pow_pos (by linarith) _
  have hfk := hf k τ hτ
  have : δ k * R k ^ (D + 1) = (δ k * R k) * R k ^ D := by rw [pow_succ]; ring
  rw [this] at hfk
  nlinarith

/-- **No nonnegative measure modulo polynomials.**  Under the hypotheses of
`eventually_neg_of_neg_profile_mod_poly`, the density `f + P` is not almost everywhere
nonnegative: the measure `(f + P) dτ` is not positive for any polynomial `P` of degree `≤ D`. -/
theorem no_nonneg_measure_of_neg_profile_mod_poly {D : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ D)
    {f : ℝ → ℝ} {R δ : ℕ → ℝ} (hR : ∀ k, 1 ≤ R k)
    (hδR : Tendsto (fun k => δ k * R k) atTop atTop)
    (hf : ∀ k, ∀ τ ∈ Icc (2 * R k) (3 * R k), f τ ≤ -(δ k * R k ^ (D + 1))) :
    ¬ (∀ᵐ τ ∂(volume : Measure ℝ), 0 ≤ f τ + P.eval τ) := by
  intro hae
  obtain ⟨k, hk⟩ := (eventually_neg_of_neg_profile_mod_poly P hP hR hδR hf).exists
  rw [ae_iff] at hae
  have hsub : Icc (2 * R k) (3 * R k) ⊆ {τ | ¬ 0 ≤ f τ + P.eval τ} :=
    fun τ hτ => not_le.2 (hk τ hτ)
  have hpos : 0 < volume (Icc (2 * R k) (3 * R k)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    linarith [hR k]
  have := measure_mono (μ := volume) hsub
  rw [hae] at this
  exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl 0)

/-- The lacunary scales `Rₖ = 2^{2^k}` dominate the squared weights `εₖ² = k^{-4}`:
`2^{2^k} / k^4 → ∞`. -/
theorem tendsto_lacunary_scale :
    Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 ^ k) / (k : ℝ) ^ 4) atTop atTop := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 4 / 2 ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    show 0 < (k : ℝ) ^ 4 / 2 ^ k
    positivity
  have h2 := h1.inv_tendsto_nhdsGT_zero
  refine tendsto_atTop_mono' atTop ?_ h2
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Pi.inv_apply, inv_div]
  have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  apply div_le_div_of_nonneg_right _ hk4.le
  exact pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self).le

end OperatorTheoryNotes.CauchyProductIntegerLatticeComplete
