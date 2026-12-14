import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic
import OperatorTheoryNotes.BoundedOperatorSemigroups
import OperatorTheoryNotes.BoundedOperatorCalculus
import OperatorTheoryNotes.RieszDunfordCalculus

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes

open scoped Topology Ring
open Complex Metric

/-!
# Operator resolvent & spectrum theory toward Riesz–Dunford (A. Gomilko)

For a bounded operator / unital complex Banach-algebra element `a`, this module repackages
Mathlib's `spectrum` / `resolvent` / Neumann API into clean statements and
supplies the resolvent regularity (continuity + analyticity) that the Riesz–Dunford holomorphic
functional calculus (`rdCalculus`, see `RieszDunfordCalculus.lean`) needs on its contour.

All results are stated for `𝔸` a complete normed `ℂ`-algebra with `‖1‖ = 1`.
-/

section ResolventSpectrum

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-! ## 1. Topology of the spectrum / resolvent set

(`resolventSet_isOpen` and `spectrum_subset_closedBall` already live in
`SectorialResolventBounds.lean`; here we add the closedness, the pointwise norm bound and compactness.) -/

/-- **Spectrum is closed (Gomilko).** -/
theorem spectrum_isClosed (a : 𝔸) : IsClosed (spectrum ℂ a) :=
  spectrum.isClosed a

/-- **Spectral radius bound (Gomilko).** Every spectral value is bounded by `‖a‖`. -/
theorem spectrum_norm_le (a : 𝔸) {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ‖a‖ :=
  spectrum.norm_le_norm_of_mem hz

/-- **Spectrum is compact (Gomilko).** Closed and bounded in `ℂ`. -/
theorem spectrum_isCompact (a : 𝔸) : IsCompact (spectrum ℂ a) :=
  spectrum.isCompact a

/-! ## 2. Resolvent = `Ring.inverse (z•1 - a)`, Neumann series and bound -/

/-- **Bridge: Mathlib `resolvent` is the operator inverse `(z•1 - a)⁻¹`.** -/
theorem resolvent_eq_inverse (a : 𝔸) (z : ℂ) :
    resolvent a z = Ring.inverse (z • (1 : 𝔸) - a) := by
  simp only [resolvent, Algebra.algebraMap_eq_smul_one]

/-- **Gomilko resolvent bound via Neumann.** For `‖a‖ < ‖z‖`, `z` lies in the resolvent set and
the resolvent obeys the Kreiss/Neumann estimate `‖R(z)‖ ≤ (‖z‖ - ‖a‖)⁻¹`. -/
theorem resolvent_bound_of_norm_lt (a : 𝔸) (z : ℂ) (h : ‖a‖ < ‖z‖) :
    z ∈ resolventSet ℂ a ∧ ‖resolvent a z‖ ≤ (‖z‖ - ‖a‖)⁻¹ := by
  obtain ⟨hu, hb⟩ := operator_kreiss_resolvent_bound a z h
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]; exact hu
  · rw [resolvent_eq_inverse]; exact hb

/-- **Neumann series for the resolvent (Gomilko).** For `‖a‖ < ‖z‖`,
`(z•1 - a)⁻¹ = z⁻¹ • ∑ₙ (z⁻¹ • a)ⁿ`. -/
theorem resolvent_neumann_series (a : 𝔸) (z : ℂ) (h : ‖a‖ < ‖z‖) :
    Ring.inverse (z • (1 : 𝔸) - a) = z⁻¹ • ∑' n : ℕ, (z⁻¹ • a) ^ n := by
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) h
  have hz : z ≠ 0 := by
    intro hh; rw [hh, norm_zero] at hz0; exact lt_irrefl _ hz0
  set x : 𝔸 := z⁻¹ • a with hxdef
  have hxnorm : ‖x‖ = ‖a‖ / ‖z‖ := by
    rw [hxdef, norm_smul, norm_inv, div_eq_mul_inv, mul_comm]
  have hx1 : ‖x‖ < 1 := by rw [hxnorm, div_lt_one hz0]; exact h
  have hfact : z • (1 : 𝔸) - a = z • (1 - x) := by
    rw [hxdef, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  obtain ⟨hunit, _⟩ := operator_neumann_resolvent_bound x hx1
  have hmul1 : (z • (1 - x)) * (z⁻¹ • Ring.inverse (1 - x)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, Ring.mul_inverse_cancel _ hunit, one_smul]
  have hmul2 : (z⁻¹ • Ring.inverse (1 - x)) * (z • (1 - x)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, Ring.inverse_mul_cancel _ hunit, one_smul]
  let v : 𝔸ˣ := ⟨z • (1 - x), z⁻¹ • Ring.inverse (1 - x), hmul1, hmul2⟩
  have hvval : (v : 𝔸) = z • (1 - x) := rfl
  have hinv : Ring.inverse (z • (1 - x)) = z⁻¹ • Ring.inverse (1 - x) := by
    rw [← hvval, Ring.inverse_unit]; rfl
  rw [hfact, hinv, ← geom_series_eq_inverse x hx1]

/-! ## 3. First resolvent identity at operator level -/

/-- **First resolvent identity (Gomilko, operator level).** For `z, w` in the resolvent set,
`R(z) - R(w) = (w - z) • (R(z) · R(w))`, cross-checked against
`first_resolvent_identity` in `BoundedOperatorCalculus`. -/
theorem first_resolvent_identity_resolvent (a : 𝔸) (z w : ℂ)
    (hz : z ∈ resolventSet ℂ a) (hw : w ∈ resolventSet ℂ a) :
    resolvent a z - resolvent a w = (w - z) • (resolvent a z * resolvent a w) := by
  have hzu : IsUnit (z • (1 : 𝔸) - a) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hz
  have hwu : IsUnit (w • (1 : 𝔸) - a) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hw
  simp only [resolvent_eq_inverse]
  exact first_resolvent_identity a z w hzu hwu

/-! ## 4. Resolvent regularity: derivative, continuity, analyticity (Riesz–Dunford integrand) -/

/-- **Derivative of the resolvent in `Ring.inverse` form (Gomilko).** On the resolvent set,
`z ↦ Ring.inverse (z•1 - a)` is complex-differentiable with derivative `-(z•1 - a)⁻²`.
(Companion to `resolvent_hasDerivAt` in `SectorialResolventBounds.lean`, which is stated for
Mathlib's `resolvent a`; this one is in the exact integrand form the Riesz–Dunford contour uses.) -/
theorem inverse_smul_sub_hasDerivAt (a : 𝔸) (z : ℂ) (hz : z ∈ resolventSet ℂ a) :
    HasDerivAt (fun w => Ring.inverse (w • (1 : 𝔸) - a))
      (-(Ring.inverse (z • (1 : 𝔸) - a)) ^ 2) z := by
  have hfun : (fun w => Ring.inverse (w • (1 : 𝔸) - a)) = resolvent a :=
    (funext (resolvent_eq_inverse a)).symm
  rw [hfun, ← resolvent_eq_inverse]
  exact spectrum.hasDerivAt_resolvent_const_left hz

/-- **Resolvent is differentiable on the resolvent set (Gomilko).** -/
theorem resolvent_differentiableOn (a : 𝔸) :
    DifferentiableOn ℂ (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) := by
  intro z hz
  exact (inverse_smul_sub_hasDerivAt a z hz).differentiableAt.differentiableWithinAt

/-- **Resolvent is continuous on the resolvent set (Gomilko).** -/
theorem resolvent_continuousOn (a : 𝔸) :
    ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) :=
  (resolvent_differentiableOn a).continuousOn

/-- **Resolvent is analytic on the resolvent set (Gomilko).** Holomorphy of the Riesz–Dunford
integrand off the spectrum: `z ↦ (z•1 - a)⁻¹` is analytic on `ρ(a)`. -/
theorem resolvent_analyticOnNhd (a : 𝔸) :
    AnalyticOnNhd ℂ (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) :=
  (resolvent_differentiableOn a).analyticOnNhd (spectrum.isOpen_resolventSet a)

/-! ## 5. Linearity of `rdCalculus` in `f`: scalar homogeneity (toward the homomorphism) -/

/-- **Scalar homogeneity of the Riesz–Dunford calculus (Gomilko).**
`rdCalculus (c · f) a R = c • rdCalculus f a R`. Together with additivity
(`rd_linear`) this makes `f ↦ rdCalculus f a R` a `ℂ`-linear map for a fixed contour.
Holds unconditionally (no contour/continuity hypothesis needed) because `circleIntegral` is
scalar-homogeneous. The remaining step for the full algebra homomorphism is multiplicativity
`rdCalculus (f·g) = rdCalculus f · rdCalculus g`, which requires the two-contour resolvent-identity
argument (`first_resolvent_identity_resolvent`) and is NOT proved here. -/
theorem rd_smul (a : 𝔸) (R : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    rdCalculus (fun z => c * f z) a R = c • rdCalculus f a R := by
  unfold rdCalculus
  have hre : (fun z => (c * f z) • Ring.inverse (z • (1 : 𝔸) - a))
      = (fun z => c • (f z • Ring.inverse (z • (1 : 𝔸) - a))) := by
    funext z; rw [mul_smul]
  rw [hre, circleIntegral.integral_smul, smul_comm]

end ResolventSpectrum

end OperatorTheoryNotes
