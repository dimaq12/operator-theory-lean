import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Mul

set_option linter.style.header false
set_option linter.style.longLine false
namespace OperatorTheoryNotes.RieszDunfordMultiplicative

open scoped Ring

/-- **Operator-level Neumann resolvent bound.**
In a complete normed ring with `‖1‖ = 1`, for an element `x` with `‖x‖ < 1`, the element
`1 - x` is invertible and its inverse obeys the geometric-series estimate
`‖(1 - x)⁻¹‖ ≤ (1 - ‖x‖)⁻¹`.  This is the bounded-operator (not scalar) form of the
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

/-- **Operator-level Kreiss resolvent bound.**
In a complete normed algebra `𝔸` over `ℂ` with `‖1‖ = 1`, for an operator `A : 𝔸` and a scalar
`z : ℂ` with `‖A‖ < ‖z‖` (so `z ≠ 0`), the resolvent `(z • 1 - A)⁻¹` exists and obeys
`‖(z • 1 - A)⁻¹‖ ≤ (‖z‖ - ‖A‖)⁻¹`.  This is the bounded-operator form of the resolvent
estimate, obtained from the Neumann bound applied to `x = z⁻¹ • A`. -/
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

end OperatorTheoryNotes.RieszDunfordMultiplicative

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes.RieszDunfordMultiplicative

open NormedSpace
open scoped Nat

/-!
# More bounded-operator calculus for Gomilko/Chernoff semigroup theory

This file enriches the bounded-operator functional-calculus results with four
facts that recur throughout semigroup approximation theory:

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

end OperatorTheoryNotes.RieszDunfordMultiplicative

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes.RieszDunfordMultiplicative

open scoped Real Topology
open Complex Metric

/-- **Riesz-Dunford (contour) holomorphic functional calculus for a bounded algebra element.**
For `a` in a complex Banach algebra with unit, a radius `R` (intended `R > ‖a‖`, so the circle
`|z| = R` encloses the spectrum), and a scalar function `f : ℂ → ℂ`, we define
`f(a) := (2πi)⁻¹ ∮_{|z|=R} f(z) (z·1 - a)⁻¹ dz`,
the operator-valued Cauchy integral, using Mathlib`s `circleIntegral` and `Ring.inverse` for the
resolvent. -/
noncomputable def rdCalculus {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (f : ℂ → ℂ) (a : 𝔸) (R : ℝ) : 𝔸 :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), R), f z • Ring.inverse (z • (1 : 𝔸) - a)

/-- **Continuity of the Riesz-Dunford integrand on the contour.**
If `R > ‖a‖` and `f` is continuous on the circle `|z| = R`, then the integrand
`z ↦ f z • (z·1 - a)⁻¹` is continuous on that circle, so the contour integral defining
`rdCalculus f a R` is well defined.  The resolvent `(z·1 - a)⁻¹` exists at every point of the
circle by the Neumann bound (`‖a‖ < ‖z‖ = R`), and `Ring.inverse` is continuous at units. -/
theorem rd_integrand_continuousOn
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a : 𝔸) (R : ℝ) (f : ℂ → ℂ) (hR : ‖a‖ < R)
    (hf : ContinuousOn f (sphere (0 : ℂ) R)) :
    ContinuousOn (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) (sphere (0 : ℂ) R) := by
  intro z hz
  have hznorm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
  have haz : ‖a‖ < ‖z‖ := by rw [hznorm]; exact hR
  obtain ⟨hunit, _⟩ := operator_kreiss_resolvent_bound a z haz
  have hinv : ContinuousAt Ring.inverse (z • (1 : 𝔸) - a) := by
    have h := NormedRing.inverse_continuousAt hunit.unit
    rwa [hunit.unit_spec] at h
  have hg_cont : ContinuousWithinAt (fun w : ℂ => w • (1 : 𝔸) - a) (sphere (0 : ℂ) R) z :=
    ((continuous_id.smul continuous_const).continuousWithinAt).sub continuousWithinAt_const
  have hres : ContinuousWithinAt (fun w : ℂ => Ring.inverse (w • (1 : 𝔸) - a)) (sphere (0 : ℂ) R) z :=
    ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w • (1 : 𝔸) - a) (x := z) hinv hg_cont
  exact (hf z hz).smul hres

/-- **Additivity of the Riesz-Dunford calculus in `f`.**
For `R > ‖a‖` and `f`, `g` continuous on the contour `|z| = R`,
`rdCalculus (f + g) a R = rdCalculus f a R + rdCalculus g a R`.
Follows from linearity of the contour integral, whose integrability side conditions are
supplied by `rd_integrand_continuousOn`. -/
theorem rd_linear
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
    (a : 𝔸) (R : ℝ) (f g : ℂ → ℂ) (hR : ‖a‖ < R)
    (hf : ContinuousOn f (sphere (0 : ℂ) R)) (hg : ContinuousOn g (sphere (0 : ℂ) R)) :
    rdCalculus (fun z => f z + g z) a R = rdCalculus f a R + rdCalculus g a R := by
  have hRnn : (0 : ℝ) ≤ R := le_of_lt (lt_of_le_of_lt (norm_nonneg a) hR)
  have cf : CircleIntegrable (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R :=
    (rd_integrand_continuousOn a R f hR hf).circleIntegrable hRnn
  have cg : CircleIntegrable (fun z => g z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R :=
    (rd_integrand_continuousOn a R g hR hg).circleIntegrable hRnn
  unfold rdCalculus
  have hsplit : (fun z => (f z + g z) • Ring.inverse (z • (1 : 𝔸) - a))
      = (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)
          + g z • Ring.inverse (z • (1 : 𝔸) - a)) := by
    funext z; rw [add_smul]
  rw [hsplit, circleIntegral.integral_add cf cg, smul_add]

end OperatorTheoryNotes.RieszDunfordMultiplicative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes.RieszDunfordMultiplicative

open scoped Topology Ring
open Complex Metric

/-!
# Operator resolvent & spectrum theory toward Riesz–Dunford

For a bounded operator / unital complex Banach-algebra element `a`, this module repackages
Mathlib's `spectrum` / `resolvent` / Neumann API into clean convenient statements and
supplies the resolvent regularity (continuity + analyticity) that the Riesz–Dunford holomorphic
functional calculus (`rdCalculus`, defined above) needs on its contour.

All results are stated for `𝔸` a complete normed `ℂ`-algebra with `‖1‖ = 1`.
-/

section ResolventSpectrum

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-! ## 1. Topology of the spectrum / resolvent set

We record openness of the resolvent set, closedness, the pointwise norm bound and compactness
of the spectrum. -/

/-- **Spectrum is closed.** -/
theorem spectrum_isClosed (a : 𝔸) : IsClosed (spectrum ℂ a) :=
  spectrum.isClosed a

/-- **Spectral radius bound.** Every spectral value is bounded by `‖a‖`. -/
theorem spectrum_norm_le (a : 𝔸) {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ‖a‖ :=
  spectrum.norm_le_norm_of_mem hz

/-- **Spectrum is compact.** Closed and bounded in `ℂ`. -/
theorem spectrum_isCompact (a : 𝔸) : IsCompact (spectrum ℂ a) :=
  spectrum.isCompact a

/-! ## 2. Resolvent = `Ring.inverse (z•1 - a)`, Neumann series and bound -/

/-- **Bridge: Mathlib `resolvent` is the operator inverse `(z•1 - a)⁻¹`.** -/
theorem resolvent_eq_inverse (a : 𝔸) (z : ℂ) :
    resolvent a z = Ring.inverse (z • (1 : 𝔸) - a) := by
  simp only [resolvent, Algebra.algebraMap_eq_smul_one]

/-- **Resolvent bound via the Neumann series.** For `‖a‖ < ‖z‖`, `z` lies in the resolvent set and
the resolvent obeys the Kreiss/Neumann estimate `‖R(z)‖ ≤ (‖z‖ - ‖a‖)⁻¹`. -/
theorem resolvent_bound_of_norm_lt (a : 𝔸) (z : ℂ) (h : ‖a‖ < ‖z‖) :
    z ∈ resolventSet ℂ a ∧ ‖resolvent a z‖ ≤ (‖z‖ - ‖a‖)⁻¹ := by
  obtain ⟨hu, hb⟩ := operator_kreiss_resolvent_bound a z h
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]; exact hu
  · rw [resolvent_eq_inverse]; exact hb

/-- **Neumann series for the resolvent.** For `‖a‖ < ‖z‖`,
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

/-- **First resolvent identity (operator level).** For `z, w` in the resolvent set,
`R(z) - R(w) = (w - z) • (R(z) · R(w))`, deduced from the `Ring.inverse` form
`first_resolvent_identity` proved earlier in this file. -/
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

/-- **Derivative of the resolvent in `Ring.inverse` form.** On the resolvent set,
`z ↦ Ring.inverse (z•1 - a)` is complex-differentiable with derivative `-(z•1 - a)⁻²`.
(Mathlib's `spectrum.hasDerivAt_resolvent_const_left` is stated for `resolvent a`; this one is in
the exact integrand form the Riesz–Dunford contour uses.) -/
theorem inverse_smul_sub_hasDerivAt (a : 𝔸) (z : ℂ) (hz : z ∈ resolventSet ℂ a) :
    HasDerivAt (fun w => Ring.inverse (w • (1 : 𝔸) - a))
      (-(Ring.inverse (z • (1 : 𝔸) - a)) ^ 2) z := by
  have hfun : (fun w => Ring.inverse (w • (1 : 𝔸) - a)) = resolvent a :=
    (funext (resolvent_eq_inverse a)).symm
  rw [hfun, ← resolvent_eq_inverse]
  exact spectrum.hasDerivAt_resolvent_const_left hz

/-- **Resolvent is differentiable on the resolvent set.** -/
theorem resolvent_differentiableOn (a : 𝔸) :
    DifferentiableOn ℂ (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) := by
  intro z hz
  exact (inverse_smul_sub_hasDerivAt a z hz).differentiableAt.differentiableWithinAt

/-- **Resolvent is continuous on the resolvent set.** -/
theorem resolvent_continuousOn (a : 𝔸) :
    ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) :=
  (resolvent_differentiableOn a).continuousOn

/-- **Resolvent is analytic on the resolvent set.** Holomorphy of the Riesz–Dunford
integrand off the spectrum: `z ↦ (z•1 - a)⁻¹` is analytic on `ρ(a)`. -/
theorem resolvent_analyticOnNhd (a : 𝔸) :
    AnalyticOnNhd ℂ (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (resolventSet ℂ a) :=
  (resolvent_differentiableOn a).analyticOnNhd (spectrum.isOpen_resolventSet a)

/-! ## 5. Linearity of `rdCalculus` in `f`: scalar homogeneity (toward the homomorphism) -/

/-- **Scalar homogeneity of the Riesz–Dunford calculus.**
`rdCalculus (c · f) a R = c • rdCalculus f a R`. Together with additivity
(`rd_linear`) this makes `f ↦ rdCalculus f a R` a `ℂ`-linear map for a fixed contour.
Holds unconditionally (no contour/continuity hypothesis needed) because `circleIntegral` is
scalar-homogeneous. Multiplicativity `rdCalculus (f·g) = rdCalculus f · rdCalculus g` requires the
two-contour resolvent-identity argument (`first_resolvent_identity_resolvent`); it is proved below
(`rdCalculus_mul`). -/
theorem rd_smul (a : 𝔸) (R : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    rdCalculus (fun z => c * f z) a R = c • rdCalculus f a R := by
  unfold rdCalculus
  have hre : (fun z => (c * f z) • Ring.inverse (z • (1 : 𝔸) - a))
      = (fun z => c • (f z • Ring.inverse (z • (1 : 𝔸) - a))) := by
    funext z; rw [mul_smul]
  rw [hre, circleIntegral.integral_smul, smul_comm]

end ResolventSpectrum

end OperatorTheoryNotes.RieszDunfordMultiplicative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes.RieszDunfordMultiplicative

open scoped Real Topology
open Complex Metric MeasureTheory

/-!
# Multiplicativity of the Riesz–Dunford calculus

For an element `a` of a complex Banach algebra and holomorphic functions on a disc of radius
`R > ‖a‖`, the contour-integral calculus `rdCalculus` is multiplicative:
`rdCalculus (f * g) a R = rdCalculus f a R * rdCalculus g a R` (`rdCalculus_mul`).

The proof reduces to scalar statements by Hahn–Banach separation (`eq_of_forall_dual_eq`),
pushes continuous linear maps through the operator-valued circle integral, and combines the
first resolvent identity on two contours `‖a‖ < r < R` with a Fubini swap and two Cauchy
evaluations, followed by radius invariance.
-/

section Reduction

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-! ## 1. Hahn–Banach separation: equality of operators via dual functionals -/

/-- **Hahn–Banach reduction.** Two elements of a complex Banach algebra are equal iff
every continuous `ℂ`-linear functional `φ : 𝔸 →L[ℂ] ℂ` cannot tell them apart. This is the
separation step that reduces an operator identity to a family of scalar identities. -/
theorem eq_of_forall_dual_eq {x y : 𝔸}
    (h : ∀ φ : 𝔸 →L[ℂ] ℂ, φ x = φ y) : x = y :=
  SeparatingDual.eq_iff_forall_dual_eq.mpr (fun g => h g)

/-! ## 2. Continuous linear maps commute with the operator-valued contour integral -/

/-- **A continuous `ℂ`-linear map passes through the operator `circleIntegral`.**
For `L : 𝔸 →L[ℂ] F` and a circle-integrable operator path `G`,
`L (∮ G) = ∮ (L ∘ G)`. This is the mechanism that scalarizes `rdCalculus` (take `L = φ`) and the
one that pulls a fixed left/right multiplier under the contour (take `L = ContinuousLinearMap.mul`),
used in both halves of the two-contour argument. -/
theorem clm_circleIntegral_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : 𝔸 →L[ℂ] F) (G : ℂ → 𝔸) (c : ℂ) (R : ℝ)
    (hG : CircleIntegrable G c R) :
    L (∮ z in C(c, R), G z) = ∮ z in C(c, R), L (G z) := by
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hG.out]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  exact map_smul L _ _

/-! ## 3. Scalarization of `rdCalculus` through a dual functional -/

/-- **Scalar form of the Riesz–Dunford calculus under a dual functional.**
`φ (rdCalculus f a R)` is the scalar Cauchy integral `(2πi)⁻¹ ∮ f(z) · φ((z·1 - a)⁻¹) dz`.
This is the outcome of steps (1) and (2) of the proof outline: the operator calculus seen through a dual
functional is a `ℂ`-valued `circleIntegral`, to which the scalar Fubini/Cauchy machinery
applies. -/
theorem dual_rdCalculus (a : 𝔸) (R : ℝ) (f : ℂ → ℂ) (hR : ‖a‖ < R)
    (hf : ContinuousOn f (sphere (0 : ℂ) R)) (φ : 𝔸 →L[ℂ] ℂ) :
    φ (rdCalculus f a R)
      = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), R), f z • φ (Ring.inverse (z • (1 : 𝔸) - a)) := by
  have hRnn : (0 : ℝ) ≤ R := le_of_lt (lt_of_le_of_lt (norm_nonneg a) hR)
  have hci : CircleIntegrable (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R :=
    (rd_integrand_continuousOn a R f hR hf).circleIntegrable hRnn
  unfold rdCalculus
  rw [map_smul, clm_circleIntegral_comm φ
      (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R hci]
  congr 1
  exact circleIntegral.integral_congr hRnn
    (fun z _ => map_smul φ (f z) (Ring.inverse (z • (1 : 𝔸) - a)))

/-! ## 4. Pulling a fixed operator multiplier under the contour (two-contour setup) -/

/-- **Right multiplier under the Riesz–Dunford contour.**
`rdCalculus f a R * b = (2πi)⁻¹ ∮ f(z) · ((z·1 - a)⁻¹ * b) dz`. The proof uses this (with
`b = rdCalculus g a R`) to bring the operator product `rdCalculus f · rdCalculus g` under a single
contour before invoking the resolvent identity. Proved by passing `x ↦ x * b` (a continuous
`ℂ`-linear map) through the integral. -/
theorem rdCalculus_mul_right (a : 𝔸) (R : ℝ) (f : ℂ → ℂ) (b : 𝔸) (hR : ‖a‖ < R)
    (hf : ContinuousOn f (sphere (0 : ℂ) R)) :
    rdCalculus f a R * b
      = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), R), f z • (Ring.inverse (z • (1 : 𝔸) - a) * b) := by
  have hRnn : (0 : ℝ) ≤ R := le_of_lt (lt_of_le_of_lt (norm_nonneg a) hR)
  have hci : CircleIntegrable (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R :=
    (rd_integrand_continuousOn a R f hR hf).circleIntegrable hRnn
  set L : 𝔸 →L[ℂ] 𝔸 := (ContinuousLinearMap.mul ℂ 𝔸).flip b with hLdef
  have hLapply : ∀ x : 𝔸, L x = x * b := fun x => rfl
  have hcomm := clm_circleIntegral_comm L
      (fun z => f z • Ring.inverse (z • (1 : 𝔸) - a)) 0 R hci
  simp only [hLapply] at hcomm
  unfold rdCalculus
  rw [smul_mul_assoc, hcomm]
  congr 1
  refine circleIntegral.integral_congr hRnn (fun z _ => ?_)
  rw [smul_mul_assoc]

/-- **Left multiplier under the Riesz–Dunford contour.**
`b * rdCalculus g a R = (2πi)⁻¹ ∮ g(w) · (b * (w·1 - a)⁻¹) dw`. Companion to
`rdCalculus_mul_right`, obtained by passing `x ↦ b * x` through the contour. -/
theorem mul_rdCalculus_left (a : 𝔸) (R : ℝ) (g : ℂ → ℂ) (b : 𝔸) (hR : ‖a‖ < R)
    (hg : ContinuousOn g (sphere (0 : ℂ) R)) :
    b * rdCalculus g a R
      = (2 * π * I : ℂ)⁻¹ • ∮ w in C((0 : ℂ), R), g w • (b * Ring.inverse (w • (1 : 𝔸) - a)) := by
  have hRnn : (0 : ℝ) ≤ R := le_of_lt (lt_of_le_of_lt (norm_nonneg a) hR)
  have hci : CircleIntegrable (fun w => g w • Ring.inverse (w • (1 : 𝔸) - a)) 0 R :=
    (rd_integrand_continuousOn a R g hR hg).circleIntegrable hRnn
  set L : 𝔸 →L[ℂ] 𝔸 := ContinuousLinearMap.mul ℂ 𝔸 b with hLdef
  have hLapply : ∀ x : 𝔸, L x = b * x := fun x => rfl
  have hcomm := clm_circleIntegral_comm L
      (fun w => g w • Ring.inverse (w • (1 : 𝔸) - a)) 0 R hci
  simp only [hLapply] at hcomm
  unfold rdCalculus
  rw [mul_smul_comm, hcomm]
  congr 1
  refine circleIntegral.integral_congr hRnn (fun w _ => ?_)
  rw [mul_smul_comm]

/-! ## 5. Scalar Fubini swap on the parameter torus `[0, 2π]²` -/

/-- **Scalar two-contour Fubini swap.** For a jointly continuous scalar integrand the
order of the two circle parameters `[0, 2π] × [0, 2π]` may be exchanged. This is the scalar Fubini
step needed to turn the inner `|w| = R'` integral (a Cauchy formula giving `2πi·g(z)`)
into an outer one and the other inner `|z| = R` integral (vanishing by Cauchy–Goursat) after the
whole operator identity has been scalarized by `dual_rdCalculus`. -/
theorem double_intervalIntegral_swap (g : ℝ → ℝ → ℂ)
    (hg : Continuous (Function.uncurry g)) :
    (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), g x y)
      = ∫ y in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), g x y := by
  apply intervalIntegral_intervalIntegral_swap
  have hcompact : IsCompact (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π)) :=
    isCompact_uIcc.prod isCompact_uIcc
  have hio : IntegrableOn (Function.uncurry g)
      (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π)) :=
    hg.continuousOn.integrableOn_compact hcompact
  exact hio.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-! ## 6. Radius invariance of the Riesz–Dunford calculus (annulus Cauchy–Goursat) -/

/-- **Radius invariance of the Riesz–Dunford calculus.** For `‖a‖ < r ≤ R` and `f`
complex-differentiable on `closedBall 0 R`, the contour integral defining `rdCalculus f a` does not
depend on the radius: `rdCalculus f a R = rdCalculus f a r`. This is the operator-valued
Cauchy–Goursat theorem for the annulus `r ≤ |z| ≤ R` (where the integrand `z ↦ f z • (z·1 - a)⁻¹`
is holomorphic, since `|z| ≥ r > ‖a‖` keeps `z` in the resolvent set), obtained directly from
Mathlib's `circleIntegral_eq_of_differentiable_on_annulus_off_countable` applied to the
`𝔸`-valued integrand (no Neumann-series expansion needed). -/
theorem rdCalculus_radius_invariant (a : 𝔸) (r R : ℝ) (f : ℂ → ℂ)
    (har : ‖a‖ < r) (hrR : r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)) :
    rdCalculus f a R = rdCalculus f a r := by
  have h0 : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg a) har
  unfold rdCalculus
  congr 1
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hrR
    Set.countable_empty ?_ ?_
  · -- continuity on the closed annulus
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
    have hzr : r ≤ ‖z‖ := not_lt.mp (fun h => hz.2 (mem_ball_zero_iff.mpr h))
    have haz : ‖a‖ < ‖z‖ := lt_of_lt_of_le har hzr
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z haz
    have hunit : IsUnit (z • (1 : 𝔸) - a) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hzres
    have hinv : ContinuousAt Ring.inverse (z • (1 : 𝔸) - a) := by
      have h := NormedRing.inverse_continuousAt hunit.unit
      rwa [hunit.unit_spec] at h
    have hg_cont : ContinuousWithinAt (fun w : ℂ => w • (1 : 𝔸) - a)
        (closedBall (0 : ℂ) R \ ball (0 : ℂ) r) z :=
      ((continuous_id.smul continuous_const).continuousWithinAt).sub continuousWithinAt_const
    have hres : ContinuousWithinAt (fun w : ℂ => Ring.inverse (w • (1 : 𝔸) - a))
        (closedBall (0 : ℂ) R \ ball (0 : ℂ) r) z :=
      ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w • (1 : 𝔸) - a) (x := z)
        hinv hg_cont
    have hfz : ContinuousWithinAt f (closedBall (0 : ℂ) R \ ball (0 : ℂ) r) z :=
      ((hf.continuousOn).mono Set.sdiff_subset z hz)
    exact hfz.smul hres
  · -- differentiability on the open annulus
    intro z hz
    have hzmem := hz.1
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hzmem.1
    have hzr : r < ‖z‖ := by
      have := hzmem.2
      rw [mem_closedBall_zero_iff] at this
      exact not_le.mp this
    have haz : ‖a‖ < ‖z‖ := lt_trans har hzr
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z haz
    have hfz : DifferentiableAt ℂ f z :=
      hf.differentiableAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hzR))
    have hinv : DifferentiableAt ℂ (fun w => Ring.inverse (w • (1 : 𝔸) - a)) z :=
      (inverse_smul_sub_hasDerivAt a z hzres).differentiableAt
    exact hfz.smul hinv

/-! ## 7. Fubini swap for nested circle integrals -/

/-- **Fubini swap of two nested circle integrals.** For a scalar integrand `F z w` whose
pullback to the parameter torus is continuous, the order of integration of the `|z| = r` and
`|w| = R` contours may be exchanged. This lifts the parameter-level
`double_intervalIntegral_swap` to circle integrals by unfolding `circleIntegral`
and absorbing the two `deriv (circleMap ·) ·` Jacobian factors. -/
theorem circleIntegral_swap (r R : ℝ) (F : ℂ → ℂ → ℂ)
    (hF : Continuous (fun p : ℝ × ℝ => F (circleMap 0 r p.2) (circleMap 0 R p.1))) :
    (∮ w in C((0 : ℂ), R), ∮ z in C((0 : ℂ), r), F z w)
      = ∮ z in C((0 : ℂ), r), ∮ w in C((0 : ℂ), R), F z w := by
  have hdR : Continuous (fun θ : ℝ => deriv (circleMap 0 R) θ) := by
    simp only [deriv_circleMap]; exact (continuous_circleMap 0 R).mul continuous_const
  have hdr : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ) := by
    simp only [deriv_circleMap]; exact (continuous_circleMap 0 r).mul continuous_const
  have hG : Continuous (Function.uncurry (fun θw θz : ℝ =>
      deriv (circleMap 0 R) θw • deriv (circleMap 0 r) θz •
        F (circleMap 0 r θz) (circleMap 0 R θw))) := by
    have heq : (Function.uncurry (fun θw θz : ℝ =>
        deriv (circleMap 0 R) θw • deriv (circleMap 0 r) θz •
          F (circleMap 0 r θz) (circleMap 0 R θw)))
        = fun p : ℝ × ℝ => deriv (circleMap 0 R) p.1 • deriv (circleMap 0 r) p.2 •
            F (circleMap 0 r p.2) (circleMap 0 R p.1) := rfl
    rw [heq]
    exact (hdR.comp continuous_fst).smul ((hdr.comp continuous_snd).smul hF)
  have hLHS : (∮ w in C((0 : ℂ), R), ∮ z in C((0 : ℂ), r), F z w)
      = ∫ θw in (0 : ℝ)..(2 * π), ∫ θz in (0 : ℝ)..(2 * π),
          deriv (circleMap 0 R) θw • deriv (circleMap 0 r) θz •
            F (circleMap 0 r θz) (circleMap 0 R θw) := by
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr (fun θw _ => ?_)
    rw [← intervalIntegral.integral_smul]
  have hRHS : (∮ z in C((0 : ℂ), r), ∮ w in C((0 : ℂ), R), F z w)
      = ∫ θz in (0 : ℝ)..(2 * π), ∫ θw in (0 : ℝ)..(2 * π),
          deriv (circleMap 0 R) θw • deriv (circleMap 0 r) θz •
            F (circleMap 0 r θz) (circleMap 0 R θw) := by
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr (fun θz _ => ?_)
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr (fun θw _ => ?_)
    rw [smul_comm]
  rw [hLHS, hRHS]
  exact double_intervalIntegral_swap _ hG

/-! ## 8. Two-radius multiplicativity via resolvent identity + double Cauchy -/

set_option maxHeartbeats 1000000 in
/-- **Per-`w` reduction via the first resolvent identity.** Fix a point `w` of the outer
contour (`r < |w|`). Applying the first resolvent identity
`φ((z·1-a)⁻¹(w·1-a)⁻¹) = (w-z)⁻¹(φ(z·1-a)⁻¹ - φ(w·1-a)⁻¹)` to the inner integrand and discarding the
`φ(w·1-a)⁻¹` summand — whose `|z|=r` integral vanishes by Cauchy–Goursat because the pole `w` lies
outside the disc of radius `r` — turns the inner scalar integral into the surviving
`(z·1-a)⁻¹` term. -/
theorem two_radius_perw (a : 𝔸) (r : ℝ) (f g : ℂ → ℂ) (φ : 𝔸 →L[ℂ] ℂ) (w : ℂ)
    (har : ‖a‖ < r)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) r))
    (hwr : r < ‖w‖) (hwa : ‖a‖ < ‖w‖) :
    g w • ((2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
        f z • φ (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a)))
      = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
          g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))) := by
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg a) har
  have hf_sph : ContinuousOn f (sphere (0 : ℂ) r) := hf.continuousOn.mono sphere_subset_closedBall
  have hinv_cont : ∀ ρ : ℝ, ‖a‖ < ρ →
      ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (sphere (0 : ℂ) ρ) := by
    intro ρ hρ z hz
    have hznorm : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    have haz : ‖a‖ < ‖z‖ := by rw [hznorm]; exact hρ
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z haz
    have hunit : IsUnit (z • (1 : 𝔸) - a) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hzres
    have hinv : ContinuousAt Ring.inverse (z • (1 : 𝔸) - a) := by
      have h := NormedRing.inverse_continuousAt hunit.unit
      rwa [hunit.unit_spec] at h
    have hg_cont : ContinuousWithinAt (fun w : ℂ => w • (1 : 𝔸) - a) (sphere (0 : ℂ) ρ) z :=
      ((continuous_id.smul continuous_const).continuousWithinAt).sub continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w • (1 : 𝔸) - a) (x := z)
      hinv hg_cont
  have hsub_inv_cont : ContinuousOn (fun z => (w - z)⁻¹) (sphere (0 : ℂ) r) := by
    refine (continuousOn_const.sub continuousOn_id).inv₀ (fun z hz => ?_)
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    refine sub_ne_zero.mpr (fun h => ?_)
    rw [id_eq] at h
    rw [h, hzn] at hwr
    exact lt_irrefl _ hwr
  have hBvanish : (∮ z in C((0 : ℂ), r), f z • (w - z)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le Set.countable_empty
      ?_ ?_
    · refine ContinuousOn.smul (hf.continuousOn) ?_
      refine (continuousOn_const.sub continuousOn_id).inv₀ (fun z hz => ?_)
      have hzn : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      refine sub_ne_zero.mpr (fun h => ?_)
      rw [id_eq] at h
      rw [h] at hwr
      exact absurd hzn (not_le.mpr hwr)
    · intro z hz
      have hzb : z ∈ ball (0 : ℂ) r := hz.1
      have hzn : ‖z‖ < r := mem_ball_zero_iff.mp hzb
      have hfz : DifferentiableAt ℂ f z :=
        hf.differentiableAt (closedBall_mem_nhds_of_mem hzb)
      have hne : w - z ≠ 0 := by
        refine sub_ne_zero.mpr (fun h => ?_)
        rw [h] at hwr
        exact absurd (le_of_lt hzn) (not_le.mpr hwr)
      exact hfz.smul (((differentiableAt_const w).sub differentiableAt_id).inv hne)
  rw [smul_comm (g w) ((2 * π * I : ℂ)⁻¹), ← circleIntegral.integral_smul]
  congr 1
  have hPc_r : ContinuousOn (fun z => φ (Ring.inverse (z • (1 : 𝔸) - a))) (sphere (0 : ℂ) r) :=
    φ.continuous.comp_continuousOn (hinv_cont r har)
  have hUci : CircleIntegrable
      (fun z => g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a))))) 0 r :=
    ((hf_sph.smul (hsub_inv_cont.mul hPc_r)).const_smul (g w)).circleIntegrable hr0.le
  have hVci : CircleIntegrable
      (fun z => g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (w • (1 : 𝔸) - a))))) 0 r :=
    ((hf_sph.smul (hsub_inv_cont.mul continuousOn_const)).const_smul (g w)).circleIntegrable hr0.le
  have hsplit : (∮ z in C((0 : ℂ), r),
        g w • (f z • φ (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a))))
      = (∮ z in C((0 : ℂ), r), g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))))
        - ∮ z in C((0 : ℂ), r),
            g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (w • (1 : 𝔸) - a)))) := by
    rw [← circleIntegral.integral_sub hUci hVci]
    refine circleIntegral.integral_congr hr0.le (fun z hz => ?_)
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hza : ‖a‖ < ‖z‖ := by rw [hzn]; exact har
    have hzw : z ≠ w := by intro h; rw [h] at hzn; rw [hzn] at hwr; exact lt_irrefl _ hwr
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z hza
    obtain ⟨hwres, _⟩ := resolvent_bound_of_norm_lt a w hwa
    have hid := first_resolvent_identity_resolvent a z w hzres hwres
    simp only [resolvent_eq_inverse] at hid
    have hwz : (w - z) ≠ 0 := sub_ne_zero.mpr (fun h => hzw h.symm)
    have hprod : Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a)
        = (w - z)⁻¹ • (Ring.inverse (z • (1 : 𝔸) - a) - Ring.inverse (w • (1 : 𝔸) - a)) := by
      rw [hid, smul_smul, inv_mul_cancel₀ hwz, one_smul]
    rw [hprod, map_smul, map_sub, smul_eq_mul]
    simp only [smul_eq_mul]; ring
  have hVzero : (∮ z in C((0 : ℂ), r),
      g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (w • (1 : 𝔸) - a))))) = 0 := by
    have hreshape : (fun z => g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (w • (1 : 𝔸) - a)))))
        = (fun z => (g w * φ (Ring.inverse (w • (1 : 𝔸) - a))) • (f z • (w - z)⁻¹)) := by
      funext z; simp only [smul_eq_mul]; ring
    rw [hreshape, circleIntegral.integral_smul, hBvanish, smul_zero]
  rw [hsplit, hVzero, sub_zero]

/-- **Fubini swap for the two-contour Riesz–Dunford double integral.** The scalarized
double contour integrand `g w • (f z • ((w-z)⁻¹ • φ(z·1-a)⁻¹))` is jointly continuous on the two
parameter circles (the pole `w - z` never vanishes since `|w| = R ≠ r = |z|`), so the order of the
`|z|=r` and `|w|=R` integrations may be exchanged. -/
theorem two_radius_fubini (a : 𝔸) (r R : ℝ) (f g : ℂ → ℂ) (φ : 𝔸 →L[ℂ] ℂ)
    (har : ‖a‖ < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) R)) :
    (∮ w in C((0 : ℂ), R), ∮ z in C((0 : ℂ), r),
        g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))))
      = ∮ z in C((0 : ℂ), r), ∮ w in C((0 : ℂ), R),
          g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))) := by
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg a) har
  have hR0 : (0 : ℝ) < R := lt_trans hr0 hrR
  have hinv_cont : ∀ ρ : ℝ, ‖a‖ < ρ →
      ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (sphere (0 : ℂ) ρ) := by
    intro ρ hρ z hz
    have hznorm : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    have haz : ‖a‖ < ‖z‖ := by rw [hznorm]; exact hρ
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z haz
    have hunit : IsUnit (z • (1 : 𝔸) - a) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hzres
    have hinv : ContinuousAt Ring.inverse (z • (1 : 𝔸) - a) := by
      have h := NormedRing.inverse_continuousAt hunit.unit
      rwa [hunit.unit_spec] at h
    have hg_cont : ContinuousWithinAt (fun w : ℂ => w • (1 : 𝔸) - a) (sphere (0 : ℂ) ρ) z :=
      ((continuous_id.smul continuous_const).continuousWithinAt).sub continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w • (1 : 𝔸) - a) (x := z)
      hinv hg_cont
  have hFcont : Continuous (fun p : ℝ × ℝ =>
      (fun z w : ℂ => g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))))
        (circleMap 0 r p.2) (circleMap 0 R p.1)) := by
    have hcmR : Continuous (fun p : ℝ × ℝ => circleMap 0 R p.1) :=
      (continuous_circleMap 0 R).comp continuous_fst
    have hcmr : Continuous (fun p : ℝ × ℝ => circleMap 0 r p.2) :=
      (continuous_circleMap 0 r).comp continuous_snd
    have hgc : Continuous (fun p : ℝ × ℝ => g (circleMap 0 R p.1)) :=
      hg.continuousOn.comp_continuous hcmR (fun p => circleMap_mem_closedBall 0 hR0.le p.1)
    have hfc : Continuous (fun p : ℝ × ℝ => f (circleMap 0 r p.2)) :=
      hf.continuousOn.comp_continuous hcmr (fun p => circleMap_mem_closedBall 0 hr0.le p.2)
    have hPc : Continuous (fun p : ℝ × ℝ => φ (Ring.inverse (circleMap 0 r p.2 • (1 : 𝔸) - a))) :=
      φ.continuous.comp ((hinv_cont r har).comp_continuous hcmr
        (fun p => circleMap_mem_sphere 0 hr0.le p.2))
    have hsubc : Continuous (fun p : ℝ × ℝ => (circleMap 0 R p.1 - circleMap 0 r p.2)⁻¹) := by
      refine (hcmR.sub hcmr).inv₀ (fun p => sub_ne_zero.mpr (fun h => ?_))
      have h1 : ‖circleMap 0 R p.1‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR0]
      have h2 : ‖circleMap 0 r p.2‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
      rw [h, h2] at h1
      exact (ne_of_gt hrR) h1.symm
    exact hgc.smul (hfc.smul (hsubc.mul hPc))
  exact circleIntegral_swap r R
    (fun z w => g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a))))) hFcont

/-- **Inner Cauchy evaluation of the surviving two-contour term.** After the Fubini swap,
the inner `|w|=R` integral is the scalar Cauchy formula `∮ g(w)/(w-z) dw = 2πi·g(z)` (valid since
`|z|=r<R`), collapsing the double integral to a single `|z|=r` contour. -/
theorem two_radius_innerCauchy (a : 𝔸) (r R : ℝ) (f g : ℂ → ℂ) (φ : 𝔸 →L[ℂ] ℂ)
    (har : ‖a‖ < r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) R)) :
    (∮ z in C((0 : ℂ), r), ∮ w in C((0 : ℂ), R),
        g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))))
      = (2 * π * I : ℂ) • ∮ z in C((0 : ℂ), r),
          (f z * g z) • φ (Ring.inverse (z • (1 : 𝔸) - a)) := by
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg a) har
  have hR0 : (0 : ℝ) < R := lt_trans hr0 hrR
  have hACauchy : ∀ z : ℂ, z ∈ ball (0 : ℂ) R →
      (∮ w in C((0 : ℂ), R), (w - z)⁻¹ • g w) = (2 * π * I : ℂ) • g z :=
    fun z hz => hg.circleIntegral_sub_inv_smul hz
  rw [← circleIntegral.integral_smul]
  refine circleIntegral.integral_congr hr0.le (fun z hz => ?_)
  have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hzball : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hzn]; exact hrR)
  have hwint : (∮ w in C((0 : ℂ), R),
        g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))))
      = (f z * φ (Ring.inverse (z • (1 : 𝔸) - a))) • ∮ w in C((0 : ℂ), R), (w - z)⁻¹ • g w := by
    rw [← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hR0.le (fun w _ => ?_)
    simp only [smul_eq_mul]; ring
  rw [hwint, hACauchy z hzball]
  simp only [smul_eq_mul]; ring

set_option maxHeartbeats 4000000 in
/-- **Two-radius multiplicativity of the Riesz–Dunford calculus.** For `‖a‖ < r < R`,
`f` holomorphic on `closedBall 0 r` and `g` holomorphic on `closedBall 0 R`,
`rdCalculus f a r * rdCalculus g a R = rdCalculus (f·g) a r`. This is the analytic heart of the
algebra-homomorphism law: scalarize by a dual functional (`dual_rdCalculus`), pull each
operator product under its own contour (`mul_rdCalculus_left`,
`rdCalculus_mul_right`), apply the first resolvent identity
(`first_resolvent_identity_resolvent`), split off the `(w·1-a)⁻¹` term — which vanishes by
Cauchy–Goursat on `|z| = r` because `|w| = R > r` keeps the pole outside — and evaluate the
surviving `(z·1-a)⁻¹` term after a Fubini swap (`circleIntegral_swap`) by the scalar Cauchy
integral formula (`DifferentiableOn.circleIntegral_sub_inv_smul`). -/
theorem rdCalculus_two_radius_mul (a : 𝔸) (r R : ℝ) (f g : ℂ → ℂ)
    (har : ‖a‖ < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) R)) :
    rdCalculus f a r * rdCalculus g a R = rdCalculus (fun z => f z * g z) a r := by
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg a) har
  have hR0 : (0 : ℝ) < R := lt_trans hr0 hrR
  have haR : ‖a‖ < R := lt_trans har hrR
  have htwo : (2 * π * I : ℂ) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
    exact ⟨⟨two_ne_zero, Real.pi_ne_zero⟩, Complex.I_ne_zero⟩
  -- resolvent continuity on spheres
  have hinv_cont : ∀ ρ : ℝ, ‖a‖ < ρ →
      ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a)) (sphere (0 : ℂ) ρ) := by
    intro ρ hρ z hz
    have hznorm : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    have haz : ‖a‖ < ‖z‖ := by rw [hznorm]; exact hρ
    obtain ⟨hzres, _⟩ := resolvent_bound_of_norm_lt a z haz
    have hunit : IsUnit (z • (1 : 𝔸) - a) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact spectrum.mem_resolventSet_iff.mp hzres
    have hinv : ContinuousAt Ring.inverse (z • (1 : 𝔸) - a) := by
      have h := NormedRing.inverse_continuousAt hunit.unit
      rwa [hunit.unit_spec] at h
    have hg_cont : ContinuousWithinAt (fun w : ℂ => w • (1 : 𝔸) - a) (sphere (0 : ℂ) ρ) z :=
      ((continuous_id.smul continuous_const).continuousWithinAt).sub continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => w • (1 : 𝔸) - a) (x := z)
      hinv hg_cont
  have hf_sph : ContinuousOn f (sphere (0 : ℂ) r) := hf.continuousOn.mono sphere_subset_closedBall
  have hg_sph : ContinuousOn g (sphere (0 : ℂ) R) := hg.continuousOn.mono sphere_subset_closedBall
  have hg_sph_r : ContinuousOn g (sphere (0 : ℂ) r) :=
    hg.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hrR.le))
  -- scalarize and reduce
  apply eq_of_forall_dual_eq
  intro φ
  have hRHS : φ (rdCalculus (fun z => f z * g z) a r)
      = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
          (f z * g z) • φ (Ring.inverse (z • (1 : 𝔸) - a)) :=
    dual_rdCalculus a r (fun z => f z * g z) har (hf_sph.mul hg_sph_r) φ
  -- continuity of the two integrands needing circle-integrability
  have hinvw_cont : ∀ w : ℂ,
      ContinuousOn (fun z => Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a))
        (sphere (0 : ℂ) r) :=
    fun w => ((ContinuousLinearMap.mul ℂ 𝔸).flip (Ring.inverse (w • (1 : 𝔸) - a))).continuous
      |>.comp_continuousOn (hinv_cont r har)
  have hbig_w_cont : ContinuousOn
      (fun w => g w • (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a))) (sphere (0 : ℂ) R) :=
    hg_sph.smul ((ContinuousLinearMap.mul ℂ 𝔸 (rdCalculus f a r)).continuous.comp_continuousOn
      (hinv_cont R haR))
  -- push φ through the left/right multiplier integrals
  have hphiL : φ (rdCalculus f a r * rdCalculus g a R)
      = (2 * π * I : ℂ)⁻¹ • ∮ w in C((0 : ℂ), R),
          g w • φ (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a)) := by
    have hci : CircleIntegrable
        (fun w => g w • (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a))) 0 R :=
      hbig_w_cont.circleIntegrable hR0.le
    rw [mul_rdCalculus_left a R g (rdCalculus f a r) haR hg_sph, map_smul]
    congr 1
    rw [clm_circleIntegral_comm φ
        (fun w => g w • (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a))) 0 R hci]
    exact circleIntegral.integral_congr hR0.le (fun w _ => map_smul φ (g w) _)
  have hL2phi : ∀ w : ℂ, φ (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a))
      = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
          f z • φ (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a)) := by
    intro w
    have hci : CircleIntegrable
        (fun z => f z • (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a))) 0 r :=
      (hf_sph.smul (hinvw_cont w)).circleIntegrable hr0.le
    rw [rdCalculus_mul_right a r f (Ring.inverse (w • (1 : 𝔸) - a)) har hf_sph, map_smul]
    congr 1
    rw [clm_circleIntegral_comm φ
        (fun z => f z • (Ring.inverse (z • (1 : 𝔸) - a) * Ring.inverse (w • (1 : 𝔸) - a))) 0 r hci]
    exact circleIntegral.integral_congr hr0.le (fun z _ => map_smul φ (f z) _)
  -- main calc
  calc φ (rdCalculus f a r * rdCalculus g a R)
      = (2 * π * I : ℂ)⁻¹ • ∮ w in C((0 : ℂ), R),
          g w • φ (rdCalculus f a r * Ring.inverse (w • (1 : 𝔸) - a)) := hphiL
    _ = (2 * π * I : ℂ)⁻¹ • ∮ w in C((0 : ℂ), R),
          (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
            g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))) := by
        congr 1
        refine circleIntegral.integral_congr hR0.le (fun w hw => ?_)
        have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
        have hwr : r < ‖w‖ := by rw [hwn]; exact hrR
        have hwa : ‖a‖ < ‖w‖ := by rw [hwn]; exact haR
        rw [hL2phi w]
        exact two_radius_perw a r f g φ w har hf hwr hwa
    _ = (2 * π * I : ℂ)⁻¹ • (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r), ∮ w in C((0 : ℂ), R),
            g w • (f z • ((w - z)⁻¹ * φ (Ring.inverse (z • (1 : 𝔸) - a)))) := by
        rw [circleIntegral.integral_smul, two_radius_fubini a r R f g φ har hrR hf hg]
    _ = (2 * π * I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), r),
          (f z * g z) • φ (Ring.inverse (z • (1 : 𝔸) - a)) := by
        rw [two_radius_innerCauchy a r R f g φ har hrR hg,
          smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ htwo, mul_one]
    _ = φ (rdCalculus (fun z => f z * g z) a r) := hRHS.symm

/-! ## 9. The full Riesz–Dunford algebra-homomorphism law -/

/-- **Multiplicativity of the Riesz–Dunford calculus.** For `a` in a complex
unital Banach algebra with `‖a‖ < R < R'` and `f`, `g` holomorphic on the closed disc of radius
`R'` (a neighbourhood of the contour `|z| = R`),
`rdCalculus (f·g) a R = rdCalculus f a R * rdCalculus g a R`,
i.e. `f ↦ f(a)` is an algebra homomorphism on functions holomorphic near the disc. This is the
analytic core: it combines the two-radius law `rdCalculus_two_radius_mul`
(`f(a)·g(a)` over the radii `R < R'` equals `(f·g)(a)` over `R`) with radius invariance
`rdCalculus_radius_invariant` (`g(a)` over `R'` equals `g(a)` over `R`). -/
theorem rdCalculus_mul (a : 𝔸) (R R' : ℝ) (f g : ℂ → ℂ)
    (haR : ‖a‖ < R) (hRR' : R < R')
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R'))
    (hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) R')) :
    rdCalculus (fun z => f z * g z) a R = rdCalculus f a R * rdCalculus g a R := by
  have hfR : DifferentiableOn ℂ f (closedBall (0 : ℂ) R) :=
    hf.mono (closedBall_subset_closedBall hRR'.le)
  have h2 := rdCalculus_two_radius_mul a R R' f g haR hRR' hfR hg
  have hinv := rdCalculus_radius_invariant a R R' g haR hRR'.le hg
  rw [← h2, hinv]

end Reduction

end OperatorTheoryNotes.RieszDunfordMultiplicative
