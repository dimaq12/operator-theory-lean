/-
Resolvent of the generator of a C₀ contraction semigroup (necessity part of the Hille–Yosida
theorem; cf. Pazy 1983, Engel–Nagel 2000), repackaged from the frac-lap-lean C0 contraction
semigroup / Hille-Yosida resolvent API (same Mathlib rev). 0 sorry, standard axioms only.
The full generation theorem is formalized elsewhere: frac-lap-lean
(`FracLap/Core/HilleYosidaGeneration.lean`) and LeanPool FastDynamo
(`FastDynamo/Dynamics/HilleYosida`).
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false

open scoped NNReal
open FracLap

namespace OperatorTheoryNotes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Resolvent of a `C₀` contraction semigroup generator (necessity part of Hille–Yosida).** For a `C₀` contraction semigroup with
generator `L`, every positive shift `μ` lies in the resolvent set: `μ - L` is a
bijection `D(L) → E` with unique preimage `R_μ x`, and `‖R(μ,L)‖ ≤ μ⁻¹`. -/
public theorem hille_yosida_generation
    (S : StronglyContinuousContractionSemigroup E) (μ : PositiveShift) :
    (∀ x : E, ∃! f : S.generatorDomain, (μ : ℝ) • (f : E) - S.generator f = x)
      ∧ ‖S.resolvent μ‖ ≤ (μ : ℝ)⁻¹ := by
  refine ⟨fun x => ?_, S.opNorm_resolvent_le μ⟩
  refine ⟨⟨S.resolvent μ x, S.resolvent_mem_generatorDomain μ x⟩, ?_, ?_⟩
  · show (μ : ℝ) • S.resolvent μ x
      - S.generator ⟨S.resolvent μ x, S.resolvent_mem_generatorDomain μ x⟩ = x
    rw [S.generator_resolvent μ x]; abel
  · intro g hg
    replace hg : (μ : ℝ) • (g : E) - S.generator g = x := hg
    apply Subtype.ext
    refine S.eq_of_smul_sub_generator_eq μ.2 g
      ⟨S.resolvent μ x, S.resolvent_mem_generatorDomain μ x⟩ ?_
    rw [hg, S.generator_resolvent μ x]; abel

end OperatorTheoryNotes
