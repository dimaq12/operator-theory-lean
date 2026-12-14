import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

open NormedSpace
open scoped Nat

/-!
# More bounded-operator calculus for Gomilko/Chernoff semigroup theory

Companion to `BoundedGeneratorSemigroup.lean` / `BoundedOperatorSemigroups.lean`.
This file enriches the bounded-operator functional-calculus corpus with four
honest (0-sorry) facts that recur throughout semigroup approximation theory:

* the **Lie–Trotter kernel** for commuting bounded generators,
* **invertibility of the exponential** (`exp a * exp (-a) = 1`,
  `Ring.inverse (exp a) = exp (-a)`),
* the **semigroup growth bound** `‖exp a‖ ≤ Real.exp ‖a‖`,
* the **first resolvent identity** in a complex Banach algebra.
-/

section RealBanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Lie–Trotter / Chernoff kernel for commuting generators.** If `a` and `b`
commute in a Banach algebra, then `exp (a + b) = exp a * exp b`. -/
theorem lie_trotter_commute (a b : 𝔸) (hab : Commute a b) :
    exp (a + b) = exp a * exp b :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hab
    ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)

/-- **The exponential is invertible.** `exp a * exp (-a) = 1`. -/
theorem exp_neg_inv (a : 𝔸) : exp a * exp (-a) = 1 := by
  have hxy : Commute a (-a) := (Commute.refl a).neg_right
  rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
        ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
        ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _),
      add_neg_cancel, exp_zero]

/-- **Ring inverse of the exponential.** `Ring.inverse (exp a) = exp (-a)`. -/
theorem exp_neg_ring_inverse (a : 𝔸) :
    Ring.inverse (exp a) = exp (-a) := by
  have h1 : exp a * exp (-a) = 1 := exp_neg_inv a
  have hu : IsUnit (exp a) :=
    isUnit_exp_of_mem_ball (𝕂 := ℝ)
      ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
  calc Ring.inverse (exp a)
      = Ring.inverse (exp a) * (exp a * exp (-a)) := by rw [h1, mul_one]
    _ = Ring.inverse (exp a) * exp a * exp (-a) := by rw [mul_assoc]
    _ = exp (-a) := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

/-- **Semigroup growth bound.** `‖exp a‖ ≤ Real.exp ‖a‖`. -/
theorem norm_exp_le [NormOneClass 𝔸] (a : 𝔸) :
    ‖exp a‖ ≤ Real.exp ‖a‖ := by
  have hsummA : Summable (fun n : ℕ => ‖(n !⁻¹ : ℝ) • a ^ n‖) :=
    norm_expSeries_summable' a
  have hsummB : Summable (fun n : ℕ => (n !⁻¹ : ℝ) • ‖a‖ ^ n) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖).summable
  have hle : ∀ n : ℕ, ‖(n !⁻¹ : ℝ) • a ^ n‖ ≤ (n !⁻¹ : ℝ) • ‖a‖ ^ n := by
    intro n
    rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le a n) (by positivity)
  calc ‖exp a‖
      = ‖∑' n : ℕ, (n !⁻¹ : ℝ) • a ^ n‖ := by
        rw [(exp_series_hasSum_exp' (𝕂 := ℝ) a).tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(n !⁻¹ : ℝ) • a ^ n‖ := norm_tsum_le_tsum_norm hsummA
    _ ≤ ∑' n : ℕ, (n !⁻¹ : ℝ) • ‖a‖ ^ n := hsummA.tsum_le_tsum hle hsummB
    _ = Real.exp ‖a‖ := by
        rw [Real.exp_eq_exp_ℝ, (exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖).tsum_eq]

end RealBanachAlgebra

section ComplexBanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **First resolvent identity.** For `z w` in the resolvent set of `a`
(i.e. `z • 1 - a` and `w • 1 - a` are units), the resolvents satisfy
`R z - R w = (w - z) • (R z * R w)`, where `R ζ = (ζ • 1 - a)⁻¹`. -/
theorem first_resolvent_identity (a : 𝔸) (z w : ℂ)
    (hz : IsUnit (z • (1 : 𝔸) - a)) (hw : IsUnit (w • (1 : 𝔸) - a)) :
    Ring.inverse (z • (1 : 𝔸) - a) - Ring.inverse (w • (1 : 𝔸) - a)
      = (w - z) • (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a)) := by
  set u := z • (1 : 𝔸) - a with hu_def
  set v := w • (1 : 𝔸) - a with hv_def
  have hvu : v - u = (w - z) • (1 : 𝔸) := by
    rw [hv_def, hu_def, sub_sub_sub_cancel_right, sub_smul]
  have hvv : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hw
  have huu : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel u hz
  have key : Ring.inverse u * (v - u) * Ring.inverse v
      = Ring.inverse u - Ring.inverse v := by
    rw [mul_sub, sub_mul, mul_assoc (Ring.inverse u) v (Ring.inverse v), hvv, mul_one,
        huu, one_mul]
  rw [← key, hvu, mul_smul_comm, mul_one, smul_mul_assoc]

end ComplexBanachAlgebra

end OperatorTheoryNotes
