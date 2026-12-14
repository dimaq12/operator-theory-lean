import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Ring.Units
import OperatorTheoryNotes.BoundedOperatorSemigroups

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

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
circle by the Gomilko/Neumann bound (`‖a‖ < ‖z‖ = R`), and `Ring.inverse` is continuous at units. -/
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

end OperatorTheoryNotes
