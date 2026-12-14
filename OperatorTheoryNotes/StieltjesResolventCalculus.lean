/-
Gomilko–Batty–Tomilov infinite-dimensional
Stieltjes-Resolvent functional calculus WITHOUT contour integrals, built on the
frac-lap-lean C0 contraction semigroup / Hille-Yosida resolvent API (same
Mathlib rev). Formalizes the discrete Stieltjes product mechanism of
arXiv:2210.03474 (J. Anal. Math. 155 (2025) 103–163) / arXiv:1602.00494 (Adv. Math. 308 (2017) 896–940) via the first
resolvent identity. 0 sorry,
standard axioms only.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false

open scoped NNReal
open FracLap

namespace OperatorTheoryNotes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (S : StronglyContinuousContractionSemigroup E)

/-- **Lipschitz norm continuity of the resolvent** via the first resolvent
identity `S.resolvent_sub_resolvent`. Since `R_α - R_β = (β - α) • (R_α ∘ R_β)`
and `‖R_μ‖ ≤ μ⁻¹`, the resolvent map `μ ↦ R_μ` satisfies the quantitative
Lipschitz estimate `‖R_α − R_β‖ ≤ |α − β| / (α β)`. -/
public theorem resolvent_lipschitz_bound (α β : PositiveShift) :
    ‖S.resolvent α - S.resolvent β‖ ≤ |(α : ℝ) - (β : ℝ)| / ((α : ℝ) * (β : ℝ)) := by
  have hα : (0 : ℝ) < (α : ℝ) := α.2
  rw [S.resolvent_sub_resolvent α β, norm_smul, Real.norm_eq_abs]
  have hcomp : ‖(S.resolvent α).comp (S.resolvent β)‖ ≤ (α : ℝ)⁻¹ * (β : ℝ)⁻¹ :=
    ((S.resolvent α).opNorm_comp_le (S.resolvent β)).trans
      (mul_le_mul (S.opNorm_resolvent_le α) (S.opNorm_resolvent_le β)
        (norm_nonneg _) (inv_nonneg.mpr hα.le))
  calc |(β : ℝ) - (α : ℝ)| * ‖(S.resolvent α).comp (S.resolvent β)‖
      ≤ |(β : ℝ) - (α : ℝ)| * ((α : ℝ)⁻¹ * (β : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
    _ = |(α : ℝ) - (β : ℝ)| / ((α : ℝ) * (β : ℝ)) := by
        rw [abs_sub_comm (β : ℝ) (α : ℝ), div_eq_mul_inv, mul_inv]

/-- **Finite discrete Stieltjes sum** `Φ_w(S) := ∑ i, w i • R_{μ i}`, the
contour-free building block of the Stieltjes-resolvent functional calculus. -/
public noncomputable def stieltjesSum
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (μ : ι → PositiveShift) : E →L[ℝ] E :=
  ∑ i ∈ s, w i • S.resolvent (μ i)

/-- **Operator-norm bound for the Stieltjes sum.** With nonnegative weights,
`‖Φ_w(S)‖ ≤ ∑ i, w i / μ i`, from `‖R_μ‖ ≤ μ⁻¹` and the triangle inequality. -/
public theorem norm_stieltjesSum_le
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (μ : ι → PositiveShift)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖stieltjesSum S s w μ‖ ≤ ∑ i ∈ s, w i / (μ i : ℝ) := by
  show ‖∑ i ∈ s, w i • S.resolvent (μ i)‖ ≤ ∑ i ∈ s, w i / (μ i : ℝ)
  refine (norm_sum_le s (fun i => w i • S.resolvent (μ i))).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (S.opNorm_resolvent_le (μ i)) (hw i hi)

/-- **Exact multiplicative product via partial fractions.** For distinct shifts
`α ≠ β`, the resolvent product splits as
`R_α * R_β = (β − α)⁻¹ • (R_α − R_β)` (directly from the first resolvent
identity `S.resolvent_sub_resolvent`). This is the Stieltjes product mechanism
of arXiv:2210.03474. -/
public theorem resolvent_mul_of_ne (α β : PositiveShift) (h : (α : ℝ) ≠ (β : ℝ)) :
    S.resolvent α * S.resolvent β
      = ((β : ℝ) - (α : ℝ))⁻¹ • (S.resolvent α - S.resolvent β) := by
  have hβα : (β : ℝ) - (α : ℝ) ≠ 0 := sub_ne_zero.mpr fun he => h he.symm
  rw [ContinuousLinearMap.mul_def, S.resolvent_sub_resolvent α β, smul_smul,
    inv_mul_cancel₀ hβα, one_smul]

/-- **Induced product law for two Stieltjes mixtures.** Bilinear expansion of
`Φ_w(S) * Φ_u(S)` into the double sum of resolvent products — the finite-sum
core of the Stieltjes functional calculus product. -/
public theorem stieltjesSum_mul
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (u : κ → ℝ) (μ : ι → PositiveShift) (ν : κ → PositiveShift) :
    stieltjesSum S s w μ * stieltjesSum S t u ν
      = ∑ i ∈ s, ∑ j ∈ t, (w i * u j) • (S.resolvent (μ i) * S.resolvent (ν j)) := by
  show (∑ i ∈ s, w i • S.resolvent (μ i)) * (∑ j ∈ t, u j • S.resolvent (ν j)) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm]

/-- **Commutation of resolvents.** Resolvents of the same generator at any two
shifts commute, from `resolvent_mul_of_ne` applied both ways (or trivially when
the shifts coincide). -/
public theorem resolvent_mul_comm (α β : PositiveShift) :
    S.resolvent α * S.resolvent β = S.resolvent β * S.resolvent α := by
  rcases eq_or_ne (α : ℝ) (β : ℝ) with h | h
  · obtain rfl : α = β := Subtype.ext h
    rfl
  · rw [resolvent_mul_of_ne S α β h, resolvent_mul_of_ne S β α (fun he => h he.symm),
      show (α : ℝ) - (β : ℝ) = -((β : ℝ) - (α : ℝ)) by ring,
      show S.resolvent β - S.resolvent α = -(S.resolvent α - S.resolvent β) by abel,
      inv_neg, neg_smul, smul_neg, neg_neg]

/-- **Commutation of two Stieltjes mixtures.** `Φ_w(S) * Φ_u(S) = Φ_u(S) * Φ_w(S)`,
from the bilinear product law and pairwise commutation of resolvents. -/
public theorem stieltjesSum_mul_comm
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (u : κ → ℝ) (μ : ι → PositiveShift) (ν : κ → PositiveShift) :
    stieltjesSum S s w μ * stieltjesSum S t u ν
      = stieltjesSum S t u ν * stieltjesSum S s w μ := by
  rw [stieltjesSum_mul S s t w u μ ν, stieltjesSum_mul S t s u w ν μ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (w i) (u j), resolvent_mul_comm S (μ i) (ν j)]

end OperatorTheoryNotes

#print axioms OperatorTheoryNotes.resolvent_lipschitz_bound
#print axioms OperatorTheoryNotes.norm_stieltjesSum_le
#print axioms OperatorTheoryNotes.resolvent_mul_of_ne
#print axioms OperatorTheoryNotes.stieltjesSum_mul
#print axioms OperatorTheoryNotes.resolvent_mul_comm
#print axioms OperatorTheoryNotes.stieltjesSum_mul_comm
