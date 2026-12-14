import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

open NormedSpace

/-!
# Bounded generators yield a genuine one-parameter operator semigroup

For a Banach algebra `𝔸` over `ℝ` and a bounded element `A : 𝔸`, the family
`t ↦ exp (t • A)` is a genuine one-parameter operator semigroup:
it satisfies the semigroup (functional) law, is the identity at `t = 0`,
and has infinitesimal generator `A`.  This is the standard bounded-operator
semigroup (Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
Springer 2000, Ch. I).
-/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Semigroup (functional) law.** For a bounded generator `A`, the family
`t ↦ exp (t • A)` obeys `exp ((s + t) • A) = exp (s • A) * exp (t • A)`. -/
theorem bounded_semigroup_law (A : 𝔸) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  have hxy : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  exact exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
    ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)

omit [CompleteSpace 𝔸] in
/-- **Identity at `t = 0`.** The semigroup `t ↦ exp (t • A)` equals the identity
operator `1` at `t = 0`. -/
theorem bounded_semigroup_id_at_zero (A : 𝔸) :
    exp ((0 : ℝ) • A) = 1 := by
  rw [zero_smul, exp_zero]

/-- **Infinitesimal generator.** The derivative of `t ↦ exp (t • A)` at `t = 0`
is `A`; i.e. `A` is the infinitesimal generator of the semigroup. -/
theorem bounded_semigroup_generator (A : 𝔸) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  simpa [zero_smul, exp_zero] using h

end OperatorTheoryNotes
