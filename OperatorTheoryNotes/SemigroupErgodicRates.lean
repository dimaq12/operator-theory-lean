/-
Infinite-dimensional, unbounded-operator upgrade of the
scalar Gomilko mean-ergodic kernels (`KreissMeanErgodicRates.lean`), built on the
frac-lap-lean C0 contraction semigroup API (same Mathlib rev). 0 sorry, standard axioms only.

Paper: A. Gomilko, M. Haase, Yu. Tomilov, *Bernstein functions and rates in mean ergodic
theorems for operator semigroups*, J. Anal. Math. 118(2) (2012) 545–576,
doi:10.1007/s11854-012-0044-0 (arXiv:1112.0286) & arXiv:1311.5913.
-/
module

public import FracLap.Core.C0Semigroup

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.show false

open scoped NNReal
open FracLap Finset

namespace OperatorTheoryNotes

/-! ## Discrete infinite-dimensional Cesàro rate on `Ran(I - T)`

Operator (not scalar) upgrade: for a power-bounded bounded operator `T` on a Banach
space `E`, the Cesàro average of the orbit of `x - T x` decays like `(1 + M)/n`. -/

section Discrete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Telescoping identity** (operator form): for any `T : E →L[ℝ] E` and `y : E`,
`∑_{k < m} T^k (y - T y) = y - T^m y`. -/
theorem sum_range_operator_telescope (T : E →L[ℝ] E) (y : E) (m : ℕ) :
    ∑ k ∈ range m, (T ^ k) (y - T y) = y - (T ^ m) y := by
  calc ∑ k ∈ range m, (T ^ k) (y - T y)
      = ∑ k ∈ range m, ((T ^ k) y - (T ^ (k + 1)) y) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [map_sub, pow_succ]
        rfl
    _ = (T ^ 0) y - (T ^ m) y := Finset.sum_range_sub' (fun k => (T ^ k) y) m
    _ = y - (T ^ m) y := by simp

/-- **Discrete infinite-dimensional Cesàro rate on `Ran(I - T)`.**
For a power-bounded operator `T : E →L[ℝ] E` (`∀ k, ‖T ^ k‖ ≤ M`) the Cesàro average of
the orbit of `x - T x` obeys `‖(1/n) ∑_{k < n} T^k (x - T x)‖ ≤ ((1 + M)/n) ‖x‖`
for all `n ≥ 1` — the operator upgrade of `cesaro_ergodic_rate`. -/
public theorem discrete_cesaro_rate_on_range
    (T : E →L[ℝ] E) (M : ℝ) (hM : ∀ k, ‖(T ^ k : E →L[ℝ] E)‖ ≤ M)
    (x : E) (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ range n, (T ^ k) (x - T x)‖ ≤ ((1 + M) / n) * ‖x‖ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hTn : ‖(T ^ n) x‖ ≤ M * ‖x‖ :=
    le_trans ((T ^ n).le_opNorm x) (by gcongr; exact hM n)
  have hdiff : ‖x - (T ^ n) x‖ ≤ (1 + M) * ‖x‖ := by
    calc ‖x - (T ^ n) x‖ ≤ ‖x‖ + ‖(T ^ n) x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + M * ‖x‖ := by gcongr
      _ = (1 + M) * ‖x‖ := by ring
  rw [sum_range_operator_telescope, norm_smul,
      show ‖((n : ℝ))⁻¹‖ = (n : ℝ)⁻¹ from by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnpos.le)],
      show (1 + M) / (n : ℝ) * ‖x‖ = (n : ℝ)⁻¹ * ((1 + M) * ‖x‖) from by ring]
  exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hnpos.le)

/-! ## Krengel–Gomilko second-order range rate

Remark (scope). One might ask for `‖n⁻² ∑_{j<n} ∑_{k<j} T^k ((I-T)² x)‖ ≤ (C/n²)‖x‖`.
That literal bound is FALSE: the double sum telescopes EXACTLY to
`n • (x - T x) + (T^n x - x)` (`krengel_double_sum_identity` below), whose leading term is
`O(n)`, so after the `n⁻²` scaling the genuine rate is `O(1/n)`, not `O(1/n²)`.
Counterexample to `C/n²`: take `T = 0`; then `(I-T)² x = x`, the double sum equals
`(n-1) • x`, and `‖n⁻² • (n-1) • x‖ = ((n-1)/n²)‖x‖`, which is `Θ(1/n)` and cannot be bounded
by any `C/n²`. We therefore formalize the EXACT identity and the genuine `O(1/n)` bound.
-- TODO: a true `O(1/n²)` second-order ergodic rate requires a different quantity — e.g.
-- `‖(I - T) x - n⁻¹ ∑∑ T^k (I-T)² x‖ ≤ ((1+M)/n)‖x‖`, or the resolvent/Bernstein-function
-- smoothing of Gomilko–Haase–Tomilov (1112.0286, Thm. on `Ran((I-T)^θ)`), neither of which
-- is the plain double Cesàro mean stated above. -/

/-- **Exact Krengel double-sum identity.** The second Cesàro double sum of `(I - T)² x`
telescopes exactly: `∑_{j<n} ∑_{k<j} T^k ((I-T)² x) = n • (x - T x) - (x - T^n x)`. -/
theorem krengel_double_sum_identity (T : E →L[ℝ] E) (x : E) (n : ℕ) :
    ∑ j ∈ range n, ∑ k ∈ range j, (T ^ k) (((1 - T) ^ 2 : E →L[ℝ] E) x)
      = n • (x - T x) - (x - (T ^ n) x) := by
  have hone : ∀ z : E, (1 - T) z = z - T z := by
    intro z; simp
  have hsq : ((1 - T) ^ 2 : E →L[ℝ] E) x = (x - T x) - T (x - T x) := by
    have hexpand : ((1 - T) ^ 2 : E →L[ℝ] E) x = (1 - T) ((1 - T) x) := by
      rw [pow_two]; rfl
    rw [hexpand]; simp only [hone]
  have hinner : ∀ j, ∑ k ∈ range j, (T ^ k) (((1 - T) ^ 2 : E →L[ℝ] E) x)
      = (x - T x) - (T ^ j) (x - T x) := by
    intro j
    simp_rw [hsq]
    exact sum_range_operator_telescope T (x - T x) j
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      sum_range_operator_telescope T x n]

/-- **Krengel–Gomilko second-order range rate (genuine `O(1/n)` form).**
For a power-bounded operator `T` the second Cesàro double mean of `(I-T)² x` obeys
`‖n⁻² ∑_{j<n} ∑_{k<j} T^k ((I-T)² x)‖ ≤ (2(1 + M)/n) ‖x‖` for `n ≥ 1`. This is the exact
(honest) rate; see the note above on why the `O(1/n²)` form is unattainable
for this quantity. -/
public theorem krengel_second_order_range_rate
    (T : E →L[ℝ] E) (M : ℝ) (hM : ∀ k, ‖(T ^ k : E →L[ℝ] E)‖ ≤ M)
    (x : E) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n : ℝ) ^ 2)⁻¹ • ∑ j ∈ range n, ∑ k ∈ range j, (T ^ k) (((1 - T) ^ 2 : E →L[ℝ] E) x)‖
      ≤ (2 * (1 + M) / (n : ℝ)) * ‖x‖ := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hfac : (0 : ℝ) ≤ (1 + M) * ‖x‖ := mul_nonneg (by linarith) (norm_nonneg x)
  have hT1 : ‖T‖ ≤ M := by have h := hM 1; rwa [pow_one] at h
  have hTx : ‖T x‖ ≤ M * ‖x‖ := le_trans (T.le_opNorm x) (by gcongr)
  have hTn : ‖(T ^ n) x‖ ≤ M * ‖x‖ :=
    le_trans ((T ^ n).le_opNorm x) (by gcongr; exact hM n)
  have hxtx : ‖x - T x‖ ≤ (1 + M) * ‖x‖ := by
    calc ‖x - T x‖ ≤ ‖x‖ + ‖T x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + M * ‖x‖ := by gcongr
      _ = (1 + M) * ‖x‖ := by ring
  have hxTn : ‖x - (T ^ n) x‖ ≤ (1 + M) * ‖x‖ := by
    calc ‖x - (T ^ n) x‖ ≤ ‖x‖ + ‖(T ^ n) x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + M * ‖x‖ := by gcongr
      _ = (1 + M) * ‖x‖ := by ring
  have hnv : ‖(n : ℕ) • (x - T x)‖ = (n : ℝ) * ‖x - T x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  have hDnorm : ‖(n : ℕ) • (x - T x) - (x - (T ^ n) x)‖ ≤ ((n : ℝ) + 1) * ((1 + M) * ‖x‖) := by
    calc ‖(n : ℕ) • (x - T x) - (x - (T ^ n) x)‖
        ≤ ‖(n : ℕ) • (x - T x)‖ + ‖x - (T ^ n) x‖ := norm_sub_le _ _
      _ = (n : ℝ) * ‖x - T x‖ + ‖x - (T ^ n) x‖ := by rw [hnv]
      _ ≤ (n : ℝ) * ((1 + M) * ‖x‖) + (1 + M) * ‖x‖ := by gcongr
      _ = ((n : ℝ) + 1) * ((1 + M) * ‖x‖) := by ring
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  have key : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 1) ≤ 2 / (n : ℝ) := by
    have expand : 2 / (n : ℝ) - ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 1)
        = ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ 2 / (n : ℝ) - ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 1) := by
      rw [expand]
      apply div_nonneg
      · linarith
      · positivity
    linarith
  rw [krengel_double_sum_identity, norm_smul,
      show ‖((n : ℝ) ^ 2)⁻¹‖ = ((n : ℝ) ^ 2)⁻¹ from by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
  calc ((n : ℝ) ^ 2)⁻¹ * ‖(n : ℕ) • (x - T x) - (x - (T ^ n) x)‖
      ≤ ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + 1) * ((1 + M) * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hDnorm (by positivity)
    _ = (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) + 1)) * ((1 + M) * ‖x‖) := by ring
    _ ≤ (2 / (n : ℝ)) * ((1 + M) * ‖x‖) := mul_le_mul_of_nonneg_right key hfac
    _ = (2 * (1 + M) / (n : ℝ)) * ‖x‖ := by ring

end Discrete

/-! ## Continuous-time infinite-dimensional Cesàro rate on `Ran(L)`

The genuine unbounded-generator analogue: for a strongly continuous contraction semigroup
`S` with generator `L` on any complete normed space, the time-Cesàro average of the orbit
of `L f` decays like `2/t`. -/

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Continuous-time infinite-dimensional Cesàro rate on `Ran(L)`.**
For a strongly continuous contraction semigroup `S` with (unbounded) generator `L` and
`f ∈ D(L)`, the fundamental identity `S.operator_sub_eq_integral` gives
`t⁻¹ • ∫₀ᵗ S(s) (L f) ds = t⁻¹ • (S t f - f)`, hence the mean-ergodic rate
`‖t⁻¹ • ∫₀ᵗ S(s)(L f) ds‖ ≤ (2/t) ‖f‖` for `t > 0`. -/
public theorem continuous_cesaro_rate_on_range
    (S : StronglyContinuousContractionSemigroup E) (f : S.generatorDomain)
    (t : ℝ≥0) (ht : 0 < t) :
    ‖(t : ℝ)⁻¹ • S.orbitIntegral (S.generator f) (t : ℝ)‖ ≤ (2 / (t : ℝ)) * ‖(f : E)‖ := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hkey : S.orbitIntegral (S.generator f) (t : ℝ) = S t (f : E) - (f : E) := by
    rw [S.orbitIntegral_apply]
    exact (S.operator_sub_eq_integral f t).symm
  have hnorm : ‖S t (f : E) - (f : E)‖ ≤ 2 * ‖(f : E)‖ := by
    calc ‖S t (f : E) - (f : E)‖ ≤ ‖S t (f : E)‖ + ‖(f : E)‖ := norm_sub_le _ _
      _ ≤ ‖(f : E)‖ + ‖(f : E)‖ := by gcongr; exact S.norm_apply_le t (f : E)
      _ = 2 * ‖(f : E)‖ := by ring
  rw [hkey, norm_smul,
      show ‖((t : ℝ))⁻¹‖ = (t : ℝ)⁻¹ from by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htpos.le)]]
  calc (t : ℝ)⁻¹ * ‖S t (f : E) - (f : E)‖
      ≤ (t : ℝ)⁻¹ * (2 * ‖(f : E)‖) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr htpos.le)
    _ = 2 / (t : ℝ) * ‖(f : E)‖ := by ring

end Continuous

end OperatorTheoryNotes

#print axioms OperatorTheoryNotes.discrete_cesaro_rate_on_range
#print axioms OperatorTheoryNotes.krengel_second_order_range_rate
#print axioms OperatorTheoryNotes.continuous_cesaro_rate_on_range
