/-
Module G-Formal-L5: Unbounded sectorial operators and their non-vacuous
infinite-dimensional instances, built on the frac-lap-lean C0 semigroup /
Hille-Yosida resolvent API (same Mathlib v4.36.0 revision).

Closes layer `L5` of `FRONTIER.md`:
  *unbounded sectorial operators: sectoriality, sectorial resolvent bound as an
   operator inequality.*

We formalize the structure `UnboundedSectorialOperator E` of a densely-defined,
closed, unbounded operator `A` on a complete real Banach space `E`, carrying:
  * a sectoriality angle `ω ∈ (0, π)`;
  * a dense domain `D(A)` and the linear operator `A : D(A) →ₗ[ℝ] E`;
  * a two-sided resolvent family `res μ = (μ + A)⁻¹ : E →L[ℝ] E` on the positive
    real axis `μ > 0` (the real trace of the resolvent set of a sectorial
    operator: the positive real axis `(0,∞)` lies in `ℂ ∖ Σ_ω` for every
    `ω ∈ (0,π)`, since `-μ` has strictly negative real part and is never in the
    spectrum `σ(A) ⊆ closure Σ_ω`);
  * the **operator-norm sectorial estimate** `‖res μ‖ ≤ M/μ`;
  * the **first resolvent identity** `res α − res β = (β − α) · res α ∘ res β`.

From these fields we PROVE, abstractly:
  * closedness of the graph of `A`  (`isClosed_graph`);
  * the higher-power resolvent bound `‖(res μ)ⁿ‖ ≤ (M/μ)ⁿ`  (`res_pow_opNorm_le`).

We also give a
non-vacuous infinite-dimensional instance:

  `ofContractionSemigroup S : UnboundedSectorialOperator E`

for an arbitrary strongly continuous contraction `C₀`-semigroup `S` on any
complete real Banach space `E`, whose negative generator `A = −L` satisfies the
positive-axis resolvent bound `‖(μ + A)⁻¹‖ ≤ M/μ` with `M = 1` (Hille–Yosida:
`‖(μ − L)⁻¹‖ ≤ 1/μ`). This bound is equivalent to sectoriality of some angle `< π`
(Haase 2006, §2.1); the angle field of the structure is not constrained.  All resolvent data and the first resolvent identity come
directly from FracLap's `HilleYosidaCorrespondence`.

TODO (sharper angle, out of the present budget):
  * extend `res` from the positive real axis to the full complex sector
    complement `ℂ ∖ Σ_ω` by holomorphic (Neumann-series) continuation on the
    complexification `ℂ ⊗_ℝ E`;
  * the `ω < π/2` analytic / fractional-Laplacian instance from
    `FracLap.Core.AnalyticSemigroup`.

0 sorry, 0 custom axiom; standard axioms only.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false

open Filter Topology
open FracLap

namespace OperatorTheoryNotes

/-- **Unbounded sectorial operator** on a complete real Banach space `E`.

The operator `A` is encoded by its dense domain `dom`, the linear map `op = A`,
and a two-sided resolvent family `res μ = (μ + A)⁻¹` on the positive real axis
`μ > 0`, satisfying the operator-norm sectorial estimate and the first resolvent
identity.  (See the module docstring for the geometric meaning of the angle `ω`
and the positive-real-axis restriction.) -/
public structure UnboundedSectorialOperator (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  /-- Sectoriality angle `ω`. -/
  angle : ℝ
  /-- `ω ∈ (0, π)`. -/
  angle_mem : angle ∈ Set.Ioo (0 : ℝ) Real.pi
  /-- The (dense) domain `D(A)`. -/
  dom : Submodule ℝ E
  /-- Density of the domain. -/
  dense_dom : Dense (dom : Set E)
  /-- The unbounded operator `A : D(A) →ₗ[ℝ] E`. -/
  op : dom →ₗ[ℝ] E
  /-- Sectorial constant `M`. -/
  M : ℝ
  /-- `0 < M`. -/
  M_pos : 0 < M
  /-- The resolvent family `res μ = (μ + A)⁻¹` on the positive real axis. -/
  res : Set.Ioi (0 : ℝ) → (E →L[ℝ] E)
  /-- **Operator-norm sectorial estimate** `‖(μ + A)⁻¹‖ ≤ M/μ`. -/
  res_bound : ∀ μ : Set.Ioi (0 : ℝ), ‖res μ‖ ≤ M / (μ : ℝ)
  /-- `res μ` is a left inverse of `μ + A` on the domain. -/
  res_inverse_dom : ∀ (μ : Set.Ioi (0 : ℝ)) (x : dom),
      res μ ((μ : ℝ) • (x : E) + op x) = (x : E)
  /-- `res μ` is a right inverse of `μ + A`: its range lies in the domain and
  `(μ + A) (res μ y) = y`. -/
  res_inverse_range : ∀ (μ : Set.Ioi (0 : ℝ)) (y : E),
      ∃ h : res μ y ∈ dom, (μ : ℝ) • res μ y + op ⟨res μ y, h⟩ = y
  /-- **First resolvent identity** `R_α − R_β = (β − α) R_α R_β`. -/
  res_identity : ∀ (α β : Set.Ioi (0 : ℝ)),
      res α - res β = ((β : ℝ) - (α : ℝ)) • (res α).comp (res β)

namespace UnboundedSectorialOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The graph of a sectorial operator is closed.**  If `xₙ ∈ D(A)`, `xₙ → x`
and `A xₙ → g`, then `x ∈ D(A)` and `A x = g`.  Proof: apply the bounded
resolvent `R₁ = (1 + A)⁻¹` to `xₙ + A xₙ → x + g`; continuity gives
`xₙ = R₁(xₙ + A xₙ) → R₁(x + g)`, hence `x = R₁(x + g) ∈ range R₁ ⊆ D(A)`, and
the right-inverse law identifies `A x = g`. -/
public theorem isClosed_graph (A : UnboundedSectorialOperator E) :
    IsClosed {p : E × E | ∃ h : p.1 ∈ A.dom, A.op ⟨p.1, h⟩ = p.2} := by
  apply IsSeqClosed.isClosed
  intro u p hu hconv
  set μ : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩ with hμ
  -- membership data for each `u n`
  have hmem : ∀ n, (u n).1 ∈ A.dom := fun n => (hu n).choose
  have hval : ∀ n, A.op ⟨(u n).1, hmem n⟩ = (u n).2 := fun n => (hu n).choose_spec
  -- componentwise convergence
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hconv
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hconv
  -- `R₁ (μ•xₙ + A xₙ) = xₙ`
  have hres : ∀ n, A.res μ ((μ : ℝ) • (u n).1 + (u n).2) = (u n).1 := by
    intro n
    have hd := A.res_inverse_dom μ ⟨(u n).1, hmem n⟩
    rw [hval n] at hd
    simpa using hd
  -- the argument converges
  have harg : Tendsto (fun n => (μ : ℝ) • (u n).1 + (u n).2) atTop
      (𝓝 ((μ : ℝ) • p.1 + p.2)) := (h1.const_smul (μ : ℝ)).add h2
  -- push through the continuous resolvent
  have hc : Tendsto (fun n => A.res μ ((μ : ℝ) • (u n).1 + (u n).2)) atTop
      (𝓝 (A.res μ ((μ : ℝ) • p.1 + p.2))) :=
    ((A.res μ).continuous.tendsto _).comp harg
  -- but this sequence is `xₙ → p.1`, so limits coincide
  have heq : A.res μ ((μ : ℝ) • p.1 + p.2) = p.1 :=
    tendsto_nhds_unique (hc.congr fun n => hres n) h1
  -- right-inverse law at `p.1`
  obtain ⟨hw, hwv⟩ := A.res_inverse_range μ ((μ : ℝ) • p.1 + p.2)
  have hp1 : p.1 ∈ A.dom := heq ▸ hw
  have hsub : (⟨A.res μ ((μ : ℝ) • p.1 + p.2), hw⟩ : A.dom) = ⟨p.1, hp1⟩ :=
    Subtype.ext heq
  rw [hsub, heq] at hwv
  exact ⟨hp1, add_left_cancel hwv⟩

/-- **Higher-power resolvent bound** `‖(μ + A)⁻ⁿ‖ ≤ (M/μ)ⁿ`, by submultiplicativity
of the operator norm and the sectorial estimate. -/
public theorem res_pow_opNorm_le (A : UnboundedSectorialOperator E) (μ : Set.Ioi (0 : ℝ))
    (n : ℕ) : ‖A.res μ ^ n‖ ≤ (A.M / (μ : ℝ)) ^ n := by
  have hμ : (0 : ℝ) < (μ : ℝ) := μ.2
  have hpos : (0 : ℝ) ≤ A.M / (μ : ℝ) := by
    have := A.M_pos; positivity
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc ‖A.res μ ^ k * A.res μ‖
        ≤ ‖A.res μ ^ k‖ * ‖A.res μ‖ := norm_mul_le _ _
      _ ≤ (A.M / (μ : ℝ)) ^ k * (A.M / (μ : ℝ)) :=
          mul_le_mul ih (A.res_bound μ) (norm_nonneg _) (by positivity)

/-- Restatement of the first resolvent identity as a named lemma. -/
public theorem resolvent_identity (A : UnboundedSectorialOperator E)
    (α β : Set.Ioi (0 : ℝ)) :
    A.res α - A.res β = ((β : ℝ) - (α : ℝ)) • (A.res α).comp (A.res β) :=
  A.res_identity α β

/-- Restatement of the operator-norm sectorial estimate as a named lemma. -/
public theorem sectorial_bound (A : UnboundedSectorialOperator E) (μ : Set.Ioi (0 : ℝ)) :
    ‖A.res μ‖ ≤ A.M / (μ : ℝ) :=
  A.res_bound μ

/-! ### Non-vacuous infinite-dimensional instance: contraction `C₀`-semigroups -/

/-- **The negative generator of a strongly continuous contraction `C₀`-semigroup
satisfies the positive-axis resolvent bound `‖(μ + A)⁻¹‖ ≤ 1/μ`** (structure
`UnboundedSectorialOperator`; its angle field is not constrained, cf. Haase 2006, §2.1).

This is a genuinely non-vacuous infinite-dimensional witness: `E` is an arbitrary
complete real Banach space, `A = −L` where `L` is the (unbounded) infinitesimal
generator, the domain `D(A) = D(L)` is dense, the resolvent `res μ = (μ − L)⁻¹`
is FracLap's `S.resolvent μ`, the sectorial estimate is Hille–Yosida's
`‖(μ − L)⁻¹‖ ≤ 1/μ`, and the first resolvent identity is
`S.resolvent_sub_resolvent`. -/
@[expose] public noncomputable def ofContractionSemigroup
    (S : StronglyContinuousContractionSemigroup E) :
    UnboundedSectorialOperator E where
  angle := Real.pi / 2
  angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
  dom := S.generatorDomain
  dense_dom := S.dense_generatorDomain
  op := -S.generator
  M := 1
  M_pos := one_pos
  res := S.resolvent
  res_bound := fun μ => by simpa [one_div] using S.opNorm_resolvent_le μ
  res_inverse_dom := fun μ x => by
    have h := S.resolvent_smul_sub_generator μ x
    simpa [LinearMap.neg_apply, sub_eq_add_neg] using h
  res_inverse_range := fun μ y => by
    refine ⟨S.resolvent_mem_generatorDomain μ y, ?_⟩
    simp only [LinearMap.neg_apply]
    rw [S.generator_resolvent μ y]
    abel
  res_identity := S.resolvent_sub_resolvent

@[simp] public theorem ofContractionSemigroup_angle
    (S : StronglyContinuousContractionSemigroup E) :
    (ofContractionSemigroup S).angle = Real.pi / 2 := rfl

@[simp] public theorem ofContractionSemigroup_M
    (S : StronglyContinuousContractionSemigroup E) :
    (ofContractionSemigroup S).M = 1 := rfl

@[simp] public theorem ofContractionSemigroup_res
    (S : StronglyContinuousContractionSemigroup E) (μ : Set.Ioi (0 : ℝ)) :
    (ofContractionSemigroup S).res μ = S.resolvent μ := rfl

/-- The instance's sectorial estimate is Hille–Yosida's sharp bound `‖res μ‖ ≤ 1/μ`. -/
public theorem ofContractionSemigroup_res_bound
    (S : StronglyContinuousContractionSemigroup E) (μ : Set.Ioi (0 : ℝ)) :
    ‖(ofContractionSemigroup S).res μ‖ ≤ 1 / (μ : ℝ) := by
  simpa using (ofContractionSemigroup S).res_bound μ

end UnboundedSectorialOperator

end OperatorTheoryNotes

#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.isClosed_graph
#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.res_pow_opNorm_le
#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.resolvent_identity
#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.sectorial_bound
#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.ofContractionSemigroup
#print axioms OperatorTheoryNotes.UnboundedSectorialOperator.ofContractionSemigroup_res_bound
