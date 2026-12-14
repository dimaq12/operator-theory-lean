import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.style.longLine false
namespace OperatorTheoryNotes

open scoped Ring

/-- **Operator-level Neumann resolvent bound.**
In a complete normed ring with `‖1‖ = 1`, for an element `x` with `‖x‖ < 1`, the element
`1 - x` is invertible and its inverse obeys the geometric-series estimate
`‖(1 - x)⁻¹‖ ≤ (1 - ‖x‖)⁻¹`.  This is the honest bounded-operator (not scalar) form of the
Neumann series bound. -/
theorem operator_neumann_resolvent_bound
    {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (x : R) (hx : ‖x‖ < 1) :
    IsUnit (1 - x) ∧ ‖Ring.inverse (1 - x)‖ ≤ (1 - ‖x‖)⁻¹ := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hx, ?_⟩
  rw [NormedRing.inverse_one_sub x hx]
  change ‖∑' n : ℕ, x ^ n‖ ≤ (1 - ‖x‖)⁻¹
  have hb := tsum_geometric_le_of_norm_lt_one x hx
  simpa [norm_one] using hb

/-- **Operator-level resolvent bound outside the disc of radius `‖A‖` (Neumann series).**
In a complete normed algebra `𝔸` over `ℂ` with `‖1‖ = 1`, for an operator `A : 𝔸` and a scalar
`z : ℂ` with `‖A‖ < ‖z‖` (so `z ≠ 0`), the resolvent `(z • 1 - A)⁻¹` exists and obeys
`‖(z • 1 - A)⁻¹‖ ≤ (‖z‖ - ‖A‖)⁻¹`.  This is the standard Neumann-series resolvent bound,
obtained from the Neumann bound applied to `x = z⁻¹ • A`; no Kreiss condition is used. -/
theorem operator_kreiss_resolvent_bound
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (z : ℂ) (hAz : ‖A‖ < ‖z‖) :
    IsUnit (z • (1 : 𝔸) - A) ∧ ‖Ring.inverse (z • (1 : 𝔸) - A)‖ ≤ (‖z‖ - ‖A‖)⁻¹ := by
  -- basic positivity facts
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg A) hAz
  have hz : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz0; exact lt_irrefl _ hz0
  have hd : 0 < ‖z‖ - ‖A‖ := by linarith
  -- the perturbation `x = z⁻¹ • A`
  set x : 𝔸 := z⁻¹ • A with hxdef
  have hxnorm : ‖x‖ = ‖A‖ / ‖z‖ := by
    rw [hxdef, norm_smul, norm_inv, div_eq_mul_inv, mul_comm]
  have hx1 : ‖x‖ < 1 := by
    rw [hxnorm, div_lt_one hz0]; exact hAz
  -- factor `z • 1 - A = z • (1 - x)`
  have hfact : z • (1 : 𝔸) - A = z • (1 - x) := by
    rw [hxdef, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  -- Neumann bound for `1 - x`
  obtain ⟨hunit, hbound⟩ := operator_neumann_resolvent_bound x hx1
  -- build the explicit inverse `z⁻¹ • (1 - x)⁻¹` of `z • (1 - x)`
  have hmul1 : (z • (1 - x)) * (z⁻¹ • Ring.inverse (1 - x)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, Ring.mul_inverse_cancel _ hunit, one_smul]
  have hmul2 : (z⁻¹ • Ring.inverse (1 - x)) * (z • (1 - x)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, Ring.inverse_mul_cancel _ hunit, one_smul]
  let v : 𝔸ˣ := ⟨z • (1 - x), z⁻¹ • Ring.inverse (1 - x), hmul1, hmul2⟩
  have hvval : (v : 𝔸) = z • (1 - x) := rfl
  refine ⟨?_, ?_⟩
  · -- `z • 1 - A` is a unit
    rw [hfact]; exact ⟨v, hvval.symm⟩
  · -- norm estimate
    have hinv : Ring.inverse (z • (1 - x)) = z⁻¹ • Ring.inverse (1 - x) := by
      rw [← hvval, Ring.inverse_unit]; rfl
    rw [hfact, hinv, norm_smul, norm_inv]
    have heq : ‖z‖⁻¹ * (1 - ‖x‖)⁻¹ = (‖z‖ - ‖A‖)⁻¹ := by
      have hrw : (1 : ℝ) - ‖x‖ = (‖z‖ - ‖A‖) / ‖z‖ := by
        rw [hxnorm]; field_simp
      rw [hrw, inv_div]
      field_simp
    calc ‖z‖⁻¹ * ‖Ring.inverse (1 - x)‖
        ≤ ‖z‖⁻¹ * (1 - ‖x‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (‖z‖ - ‖A‖)⁻¹ := heq

end OperatorTheoryNotes
