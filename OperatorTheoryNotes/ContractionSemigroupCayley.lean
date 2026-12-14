/-
Cayley cogenerator `V(L) = (I + L)(I - L)⁻¹` of the generator `L` of a C₀ contraction
semigroup on a REAL Hilbert space (`InnerProductSpace ℝ H`), built on the frac-lap-lean
C0 semigroup / Hille-Yosida resolvent API (same Mathlib v4.36.0 revision).

The bound `‖Vⁿ‖ ≤ 1` for contraction semigroups is classical (dissipativity, Lumer–Phillips,
Pacific J. Math. 11 (1961) 679–698; cogenerators in Sz.-Nagy–Foias–Bercovici–Kérchy,
*Harmonic Analysis of Operators on Hilbert Space*, Springer 2010; cf. Batty–Gomilko–Tomilov,
Math. Ann. 379 (2021) 23–93, §5.5). Context for bounded, not necessarily contractive,
semigroups: A. M. Gomilko, *Cayley transform of the generator of a uniformly bounded
C₀-semigroup of operators*, Ukrainian Math. J. 56(8) (2004) 1212–1226; A. Gomilko, H. Zwart,
*The Cayley transform of the generator of a bounded C₀-semigroup*, Semigroup Forum 74 (2007)
140–148.

0 sorry, 0 custom axiom; standard axioms only.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false

open scoped NNReal RealInnerProductSpace
open FracLap Filter Topology

namespace OperatorTheoryNotes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The unit positive shift `μ = 1`, used to build the Cayley transform `(I + L)(I - L)⁻¹`. -/
@[expose] public def oneShift : PositiveShift := ⟨1, Set.mem_Ioi.mpr one_pos⟩

@[simp] public theorem oneShift_coe : (oneShift : ℝ) = 1 := rfl

/-- **Lumer–Phillips dissipativity.** The generator `L` of a `C₀` contraction semigroup on a
real Hilbert space is dissipative: `⟪L f, f⟫ ≤ 0` for every `f ∈ D(L)`. The proof divides
the contraction estimate `⟪S t f − f, f⟫ ≤ 0` by `t > 0` and passes to the limit
`t → 0⁺` using `S.tendsto_generator`. -/
public theorem lumer_phillips_dissipative
    (S : StronglyContinuousContractionSemigroup H) (f : S.generatorDomain) :
    ⟪S.generator f, (f : H)⟫ ≤ 0 := by
  -- Each difference quotient has nonpositive pairing with `f`.
  have hdq : ∀ t : ℝ≥0, 0 < t → ⟪S.differenceQuotient (f : H) t, (f : H)⟫ ≤ 0 := by
    intro t _
    rw [S.differenceQuotient_apply, real_inner_smul_left]
    have hle : ⟪S t (f : H) - (f : H), (f : H)⟫ ≤ 0 := by
      rw [inner_sub_left, real_inner_self_eq_norm_mul_norm]
      have h1 : ⟪S t (f : H), (f : H)⟫ ≤ ‖S t (f : H)‖ * ‖(f : H)‖ := real_inner_le_norm _ _
      have h2 : ‖S t (f : H)‖ * ‖(f : H)‖ ≤ ‖(f : H)‖ * ‖(f : H)‖ :=
        mul_le_mul_of_nonneg_right (S.norm_apply_le t (f : H)) (norm_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (t : ℝ)⁻¹)
    simpa using hmul
  -- Pass to the limit `t → 0⁺`.
  refine le_of_tendsto ((S.tendsto_generator f).inner tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using hdq t ht

/-- **The infinite-dimensional Cayley cogenerator** `V(L) = (I + L)(I − L)⁻¹`, realised as the
bounded operator `V = 2 R₁ − I` where `R₁ = (1 − L)⁻¹` is the resolvent at the unit shift. -/
public noncomputable def cayley (S : StronglyContinuousContractionSemigroup H) : H →L[ℝ] H :=
  (2 : ℝ) • S.resolvent oneShift - ContinuousLinearMap.id ℝ H

/-- **Cayley on the domain.** On `D(L)`, `V ((f) − L f) = (f) + L f`, i.e. `V = (I + L)(I − L)⁻¹`
(recall `(1 − L) : D(L) → H` is a bijection). -/
public theorem cayley_apply_sub_generator
    (S : StronglyContinuousContractionSemigroup H) (f : S.generatorDomain) :
    cayley S ((f : H) - S.generator f) = (f : H) + S.generator f := by
  have hr : S.resolvent oneShift ((f : H) - S.generator f) = (f : H) := by
    have h := S.resolvent_smul_sub_generator oneShift f
    rwa [oneShift_coe, one_smul] at h
  simp only [cayley, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [hr]
  module

/-- **Pointwise contraction of the Cayley cogenerator** on the whole Hilbert space:
`‖V x‖ ≤ ‖x‖` for all `x : H`. Proof: write `x = u − L u` with `u = R₁ x ∈ D(L)`, so that
`V x = u + L u`, and use the polarization identity
`‖u + L u‖² − ‖u − L u‖² = 4⟪u, L u⟫ ≤ 0` (dissipativity). -/
public theorem cayley_norm_apply_le
    (S : StronglyContinuousContractionSemigroup H) (x : H) :
    ‖cayley S x‖ ≤ ‖x‖ := by
  set u : S.generatorDomain :=
    ⟨S.resolvent oneShift x, S.resolvent_mem_generatorDomain oneShift x⟩ with hu
  -- `L u = u − x`, hence `u − L u = x`.
  have hLu : S.generator u = (u : H) - x := by
    have h := S.generator_resolvent oneShift x
    rw [oneShift_coe, one_smul] at h
    exact h
  have hx : (u : H) - S.generator u = x := by rw [hLu]; abel
  -- `V x = u + L u`.
  have hcx : cayley S x = (u : H) + S.generator u := by
    rw [← hx, cayley_apply_sub_generator]
  -- dissipativity in the symmetric slot
  have hdiss : ⟪(u : H), S.generator u⟫ ≤ 0 := by
    rw [real_inner_comm]; exact lumer_phillips_dissipative S u
  -- polarization gives `‖V x‖² ≤ ‖x‖²`
  have hsq : ‖(u : H) + S.generator u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpolar : ‖(u : H) + S.generator u‖ ^ 2
        = ‖(u : H) - S.generator u‖ ^ 2 + 4 * ⟪(u : H), S.generator u⟫ := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [hpolar, hx]; linarith
  rw [hcx]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Operator-norm contractivity** of the Cayley cogenerator: `‖V‖ ≤ 1`. -/
public theorem cayley_opNorm_le_one (S : StronglyContinuousContractionSemigroup H) :
    ‖cayley S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  exact cayley_norm_apply_le S x

/-- **All-power boundedness** of the Cayley cogenerator: `‖Vⁿ‖ ≤ 1` for every `n : ℕ`
(the cogenerator is power-bounded, uniformly in `n`). -/
public theorem cayley_pow_opNorm_le_one (S : StronglyContinuousContractionSemigroup H) (n : ℕ) :
    ‖cayley S ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    calc ‖cayley S ^ k * cayley S‖
          ≤ ‖cayley S ^ k‖ * ‖cayley S‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih (cayley_opNorm_le_one S) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

#print axioms lumer_phillips_dissipative
#print axioms cayley_apply_sub_generator
#print axioms cayley_norm_apply_le
#print axioms cayley_opNorm_le_one
#print axioms cayley_pow_opNorm_le_one

end OperatorTheoryNotes
