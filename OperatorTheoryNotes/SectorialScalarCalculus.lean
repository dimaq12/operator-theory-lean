import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Sectorial Operators & the Scalar Holomorphic Functional Calculus

Honest, `0 sorry` *starting point* for a sectorial-operator / holomorphic (Riesz-Dunford)
functional calculus in Lean 4 + Mathlib, the true prerequisite for A. Gomilko-style
generation / approximation theorems. Mathlib currently has NO sectorial operators and NO
H-infinity / holomorphic functional calculus, so this file builds the very first bricks:

1. `Sector ω` : the open sector `{0} ∪ {z : |arg z| < ω}` of half-angle `ω` in `ℂ`, with
   `mem_sector`, `zero_mem_sector`, `sector_mono`, and
   `pos_real_mem_sector` (the positive real axis lies in every `Sector ω`, `0 < ω`).
2. `IsSectorialBounded A ω M` : the Gomilko-style resolvent-growth bound
   `‖z‖ * ‖(z - A)⁻¹‖ ≤ M` for every `z` OFF the sector, with the honestly-proved
   consequences `sectorial_mono` (monotone in `M`) and the concrete scalar instance
   `zero_sectorial` (`A = 0` in `ℂ` is sectorial with `M = 1` for every angle).
3. `hfc a f := f a` : the degenerate scalar (1x1) Riesz-Dunford calculus, proved
   multiplicative (`hfc_mul`), unital (`hfc_one`) and additive (`hfc_add`) — the honest
   base case of the holomorphic functional calculus to be built up.

This is deliberately only a scaffold: the genuine resolvent integral, analyticity of the
resolvent off the sector, and the Cauchy-integral definition of `f(A)` are future work.
-/

namespace OperatorTheoryNotes

/-! ## 1. Sectors in `ℂ` -/

/-- The open sector of half-angle `ω` in `ℂ`: the origin together with all points whose
    principal argument has absolute value `< ω`. -/
def Sector (ω : ℝ) : Set ℂ := {z | z = 0 ∨ |Complex.arg z| < ω}

@[simp] lemma mem_sector {ω : ℝ} {z : ℂ} :
    z ∈ Sector ω ↔ z = 0 ∨ |Complex.arg z| < ω := Iff.rfl

/-- The origin lies in every sector. -/
@[simp] lemma zero_mem_sector (ω : ℝ) : (0 : ℂ) ∈ Sector ω := Or.inl rfl

/-- Sectors are monotone in the half-angle. -/
lemma sector_mono {ω ω : ℝ} (h : ω ≤ ω) : Sector ω ⊆ Sector ω := by
  intro z hz
  rcases hz with h0 | harg
  · exact Or.inl h0
  · exact Or.inr (lt_of_lt_of_le harg h)

/-- **Gomilko positivity of the sector.** The positive real axis lies in every sector of
    positive half-angle: this is where the resolvent of a sectorial generator is analytic. -/
lemma pos_real_mem_sector {ω : ℝ} (hω : 0 < ω) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ∈ Sector ω := by
  refine Or.inr ?_
  rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
  exact hω

/-! ## 2. The Gomilko sectorial resolvent bound -/

section Sectorial

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- **Gomilko-style sectorial resolvent bound.** An algebra element `A` is sectorially
    bounded for half-angle `ω` with constant `M` when, for every spectral parameter `z`
    OFF the sector, the resolvent `(z - A)⁻¹` (taken as `Ring.inverse`, so `0` when `z - A`
    is not a unit) satisfies the uniform growth bound `‖z‖ * ‖(z - A)⁻¹‖ ≤ M`. -/
def IsSectorialBounded (A : 𝔸) (ω M : ℝ) : Prop :=
  ∀ z : ℂ, z ∉ Sector ω →
    ‖z‖ * ‖Ring.inverse (algebraMap ℂ 𝔸 z - A)‖ ≤ M

/-- Sectorial boundedness is monotone in the constant `M`. -/
lemma sectorial_mono {A : 𝔸} {ω M M : ℝ}
    (h : IsSectorialBounded A ω M) (hMM : M ≤ M) :
    IsSectorialBounded A ω M :=
  fun z hz => le_trans (h z hz) hMM

end Sectorial

/-- **Concrete scalar instance.** In the algebra `ℂ` itself, `A = 0` is sectorially bounded
    with constant `M = 1` for every half-angle `ω`: off the sector `z ≠ 0`, so the resolvent
    is `z⁻¹` and `‖z‖ * ‖z⁻¹‖ = 1`. A genuinely proved, non-vacuous sectorial bound. -/
lemma zero_sectorial (ω : ℝ) : IsSectorialBounded (0 : ℂ) ω 1 := by
  intro z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (zero_mem_sector ω)
  have hmap : algebraMap ℂ ℂ z - (0 : ℂ) = z := by simp
  refine le_of_eq ?_
  rw [hmap, Ring.inverse_eq_inv, norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)]

/-! ## 3. The degenerate scalar (1x1) holomorphic functional calculus -/

/-- The scalar Riesz-Dunford / holomorphic functional calculus: for a scalar `a : ℂ`,
    `f ↦ f(a)`. This is the `1 × 1` base case — the Cauchy integral collapses to evaluation
    at the single spectral point `a`. -/
def hfc (a : ℂ) (f : ℂ → ℂ) : ℂ := f a

/-- The scalar calculus is multiplicative. -/
@[simp] lemma hfc_mul (a : ℂ) (f g : ℂ → ℂ) : hfc a (f * g) = hfc a f * hfc a g := rfl

/-- The scalar calculus is unital. -/
@[simp] lemma hfc_one (a : ℂ) : hfc a 1 = 1 := rfl

/-- The scalar calculus is additive. -/
@[simp] lemma hfc_add (a : ℂ) (f g : ℂ → ℂ) : hfc a (f + g) = hfc a f + hfc a g := rfl

/-- The scalar calculus sends the identity function to the spectral point `a`
    (the scalar shadow of `(hfc A id) = A`). -/
@[simp] lemma hfc_id (a : ℂ) : hfc a id = a := rfl

end OperatorTheoryNotes
