import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Operator-level bounded functional calculus via Mathlib's CFC

This module upgrades the SCALAR Gomilko kernels of
`RationalSemigroupApproximation.lean` (the Cayley map `(x-1)/(x+1)` sending the
right half-plane into the unit disc) and `KreissMeanErgodicRates.lean` (the Kreiss
resolvent bound `‖(z-μ)⁻¹‖ ≤ (‖z‖-1)⁻¹`) to genuine operator-level inequalities,
using Mathlib's Continuous Functional Calculus (`cfc`) for self-adjoint elements
of a C⋆-algebra `A` (which includes `H →L[ℂ] H` for a Hilbert space `H`, i.e.
bounded self-adjoint Hilbert-space operators).

All results are `0 sorry`, `0 axiom`, reusing the real Mathlib CFC API
(`cfc_one`, `cfc_mul`, `cfc_add`, `cfc_smul`, `norm_cfc_le`,
`spectrum.norm_le_norm_of_mem`). We work over the real scalar ring `ℝ`, whose CFC
is the genuine self-adjoint functional calculus (the spectrum of a self-adjoint
operator is real).

## Contents

1. **CFC is a (⋆-)algebra homomorphism** — `selfAdjoint_cfc_one`, `selfAdjoint_cfc_mul`,
   `selfAdjoint_cfc_add`, `selfAdjoint_cfc_smul`.
2. **Sharp operator norm bound** — `selfAdjoint_norm_cfc_le`:
   `‖cfc f a‖ ≤ c` whenever `‖f x‖ ≤ c` for every `x` in the spectrum. The least
   such `c` is `⨆ x ∈ spectrum, ‖f x‖`, so this is the operator-level bounded
   calculus estimate.
3. **Operator-level specializations:**
   * `operator_cayley_contraction`: for a positive self-adjoint `a`
     (spectrum `⊆ [0,∞)`), the operator Cayley transform is a contraction,
     `‖cfc (x ↦ (x-1)/(x+1)) a‖ ≤ 1` — the operator lift of
     `cayley_maps_rhp_to_disc`.
   * `operator_resolvent_bound`: for a self-adjoint `a` with `‖a‖ ≤ 1`
     and a real `z` with `1 < |z|`, the operator resolvent obeys
     `‖cfc (x ↦ (z-x)⁻¹) a‖ ≤ (|z|-1)⁻¹` — the operator lift of
     `kreiss_resolvent_bound`.
-/

namespace OperatorTheoryNotes

open scoped ContinuousFunctionalCalculus

variable {A : Type*} [CStarAlgebra A]

/-! ## 1. The CFC is a (⋆-)algebra homomorphism -/

/-- **Operator CFC is unital.** For a self-adjoint `a`, `cfc (1) a = 1`. -/
theorem selfAdjoint_cfc_one (a : A) (ha : IsSelfAdjoint a) :
    cfc (1 : ℝ → ℝ) a = 1 :=
  cfc_one ℝ a

/-- **Operator CFC is multiplicative.** For a self-adjoint `a` and functions
`f, g` continuous on the spectrum, `cfc (f·g) a = cfc f a * cfc g a`. -/
theorem selfAdjoint_cfc_mul (a : A) (ha : IsSelfAdjoint a) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ a)) (hg : ContinuousOn g (spectrum ℝ a)) :
    cfc (fun x => f x * g x) a = cfc f a * cfc g a :=
  cfc_mul f g a hf hg

/-- **Operator CFC is additive.** For a self-adjoint `a` and functions `f, g`
continuous on the spectrum, `cfc (f+g) a = cfc f a + cfc g a`. -/
theorem selfAdjoint_cfc_add (a : A) (ha : IsSelfAdjoint a) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ a)) (hg : ContinuousOn g (spectrum ℝ a)) :
    cfc (fun x => f x + g x) a = cfc f a + cfc g a :=
  cfc_add (a := a) f g hf hg

/-- **Operator CFC is `ℝ`-linear (homogeneous part).** For a self-adjoint `a`,
`r : ℝ` and `f` continuous on the spectrum, `cfc (r•f) a = r • cfc f a`. -/
theorem selfAdjoint_cfc_smul (a : A) (ha : IsSelfAdjoint a) (r : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ a)) :
    cfc (fun x => r • f x) a = r • cfc f a :=
  cfc_smul r f a hf

/-! ## 2. The sharp operator norm bound (bounded functional calculus) -/

/-- **Sharp operator-level bounded-calculus estimate.** If `‖f x‖ ≤ c` for every
`x` in the spectrum of the self-adjoint operator `a` (and `0 ≤ c`), then
`‖cfc f a‖ ≤ c`. Since the CFC is an isometry onto `C(spectrum, ℝ)`, the least
admissible `c` is `⨆ x ∈ spectrum, ‖f x‖`; this is the operator sup-norm bound
underlying every Gomilko "bounded calculus" estimate. -/
theorem selfAdjoint_norm_cfc_le (a : A) (f : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x ∈ spectrum ℝ a, ‖f x‖ ≤ c) :
    ‖cfc f a‖ ≤ c :=
  norm_cfc_le hc h

/-! ## 3. Operator-level Gomilko specializations -/

/-- **Operator Cayley contraction (operator lift of the scalar kernel
`cayley_maps_rhp_to_disc`).** For a positive self-adjoint operator `a`
(spectrum contained in `[0,∞)`), the operator Cayley transform
`c(a) = (a-1)(a+1)⁻¹`, realised via the CFC applied to the scalar Cayley map,
is a contraction: `‖cfc (x ↦ (x-1)/(x+1)) a‖ ≤ 1`. -/
theorem operator_cayley_contraction (a : A) (ha : IsSelfAdjoint a)
    (hspec : ∀ x ∈ spectrum ℝ a, 0 ≤ x) :
    ‖cfc (fun x : ℝ => (x - 1) / (x + 1)) a‖ ≤ 1 := by
  apply norm_cfc_le (by norm_num : (0 : ℝ) ≤ 1)
  intro x hx
  have hx0 := hspec x hx
  have hp : (0 : ℝ) < x + 1 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_one hp, abs_le]
  constructor <;> linarith

/-- **Operator Kreiss/resolvent bound (operator lift of the scalar kernel
`kreiss_resolvent_bound`).** For a self-adjoint operator `a` with
`‖a‖ ≤ 1` (power-bounded / spectrum in the unit ball) and a real parameter `z`
with `1 < |z|`, the operator resolvent obeys the Kreiss estimate
`‖cfc (x ↦ (z-x)⁻¹) a‖ ≤ (|z|-1)⁻¹`. -/
theorem operator_resolvent_bound [Nontrivial A] (a : A) (ha : IsSelfAdjoint a)
    (ha1 : ‖a‖ ≤ 1) (z : ℝ) (hz : 1 < |z|) :
    ‖cfc (fun x : ℝ => (z - x)⁻¹) a‖ ≤ (|z| - 1)⁻¹ := by
  have hzpos : (0 : ℝ) < |z| - 1 := by linarith
  apply norm_cfc_le (le_of_lt (by positivity : (0 : ℝ) < (|z| - 1)⁻¹))
  intro x hx
  have hxb : |x| ≤ 1 := by
    have hmem := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hmem
    linarith
  have hlb : |z| - 1 ≤ |z - x| := by
    have habs := abs_sub_abs_le_abs_sub z x
    linarith
  rw [Real.norm_eq_abs, abs_inv]
  simpa [one_div] using one_div_le_one_div_of_le hzpos hlb

end OperatorTheoryNotes
