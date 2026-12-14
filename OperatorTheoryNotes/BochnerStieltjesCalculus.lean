/-
Bochner closure: upgrade of the finite-sum Stieltjes-resolvent
calculus of `StieltjesResolventCalculus.lean` to a genuine
measure-theoretic **Bochner operator integral**
`stieltjesBochner S ν = ∫ μ in (0,∞), R_μ ∂ν`
for a Borel measure `ν` on `(0,∞)` with the Stieltjes finiteness condition
`∫ (1/μ) ∂ν < ∞`, built on the frac-lap-lean C0 contraction semigroup /
Hille-Yosida resolvent API (same Mathlib v4.36.0 revision).

The key measurability obstruction is that `E →L[ℝ] E` is NOT separable in general,
so `AEStronglyMeasurable` cannot be obtained from a `SecondCountableTopology`
instance on the operator algebra.  It is obtained instead from the fact that the
*domain* `ℝ ⊇ (0,∞)` is second countable (`SecondCountableTopologyEither ℝ _`),
via the Lipschitz continuity of `μ ↦ R_μ` on `(0,∞)`
(`resolvent_lipschitz_bound`).  This works on ANY Banach space `E` with no
separability assumption whatsoever.

Proved: norm bound, semigroup commutation, Dirac-sum compatibility with the
existing finite `stieltjesSum`, and the (iterated) product law.
0 sorry, 0 custom axiom; standard axioms only.

Paper: arXiv:2210.03474 (Gomilko–Tomilov, J. Anal. Math. 155 (2025) 103–163) /
arXiv:1602.00494 (Batty–Gomilko–Tomilov, Adv. Math. 308 (2017) 896–940) (Stieltjes product calculus).
-/
module

public import FracLap.Core.HilleYosidaCorrespondence
public import OperatorTheoryNotes.StieltjesResolventCalculus
import all OperatorTheoryNotes.StieltjesResolventCalculus
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Group.Continuity

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open scoped NNReal ENNReal Topology
open MeasureTheory Filter FracLap

namespace OperatorTheoryNotes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (S : StronglyContinuousContractionSemigroup E)

/-- **The resolvent as a total function on `ℝ`.** On the positive half-line `(0,∞)` it is the
Hille–Yosida resolvent `R_μ = S.resolvent ⟨μ, _⟩`; off it, the zero operator. This total extension
is the integrand of the Bochner integral below. -/
public noncomputable def resolventFun (μ : ℝ) : E →L[ℝ] E :=
  if h : 0 < μ then S.resolvent ⟨μ, h⟩ else 0

public theorem resolventFun_pos {μ : ℝ} (h : 0 < μ) :
    resolventFun S μ = S.resolvent ⟨μ, h⟩ := dif_pos h

public theorem resolventFun_nonpos {μ : ℝ} (h : ¬ 0 < μ) :
    resolventFun S μ = 0 := dif_neg h

/-- **Continuity of the resolvent map on `(0,∞)`.** Directly from the quantitative Lipschitz
estimate `resolvent_lipschitz_bound : ‖R_α − R_β‖ ≤ |α−β|/(αβ)`, whose right-hand side tends to `0`
as `α → β` within `(0,∞)`. This is the only analytic input needed for measurability. -/
public theorem continuousOn_resolventFun :
    ContinuousOn (resolventFun S) (Set.Ioi (0 : ℝ)) := by
  intro a ha
  rw [Set.mem_Ioi] at ha
  -- Pointwise Lipschitz bound.
  have hbound : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖resolventFun S x - resolventFun S a‖ ≤ |x - a| / (x * a) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    rw [resolventFun_pos S hx, resolventFun_pos S ha]
    exact resolvent_lipschitz_bound S ⟨x, Set.mem_Ioi.mpr hx⟩ ⟨a, Set.mem_Ioi.mpr ha⟩
  -- The bound tends to 0.
  have htend_bound :
      Tendsto (fun x : ℝ => |x - a| / (x * a)) (𝓝[Set.Ioi 0] a) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun x : ℝ => |x - a| / (x * a)) (Set.Ioi 0) a := by
      apply ContinuousWithinAt.div
      · exact (continuous_abs.comp (continuous_id.sub continuous_const)).continuousWithinAt
      · exact (continuous_id.mul continuous_const).continuousWithinAt
      · simpa using mul_ne_zero ha.ne' ha.ne'
    have : Tendsto (fun x : ℝ => |x - a| / (x * a)) (𝓝[Set.Ioi 0] a)
        (𝓝 (|a - a| / (a * a))) := hcont
    simpa using this
  -- Squeeze: the difference tends to 0, hence the function is continuous within at `a`.
  have h0 : Tendsto (fun x : ℝ => resolventFun S x - resolventFun S a)
      (𝓝[Set.Ioi 0] a) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htend_bound
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hbound x hx
  have hadd := h0.add (tendsto_const_nhds (x := resolventFun S a))
  simp only [sub_add_cancel, zero_add] at hadd
  exact hadd

/-- **Almost-everywhere strong measurability of the resolvent integrand.** From continuity on the
second-countable domain `ℝ`, via `SecondCountableTopologyEither ℝ (E →L[ℝ] E)` — NO separability of
`E →L[ℝ] E` required. -/
public theorem aestronglyMeasurable_resolventFun (ν : Measure ℝ) :
    AEStronglyMeasurable (resolventFun S) (ν.restrict (Set.Ioi 0)) :=
  (continuousOn_resolventFun S).aestronglyMeasurable measurableSet_Ioi

/-- **Bochner-integrability of the resolvent integrand**, from `‖R_μ‖ ≤ 1/μ` and the Stieltjes
finiteness condition `∫ (1/μ) ∂ν < ∞`. -/
public theorem integrableOn_resolventFun {ν : Measure ℝ}
    (hν : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Ioi 0) ν) :
    IntegrableOn (resolventFun S) (Set.Ioi 0) ν := by
  refine hν.mono' (aestronglyMeasurable_resolventFun S ν) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  rw [resolventFun_pos S hx]
  calc ‖S.resolvent ⟨x, Set.mem_Ioi.mpr hx⟩‖ ≤ (x : ℝ)⁻¹ := S.opNorm_resolvent_le _
    _ = 1 / x := (one_div x).symm

/-- **The Stieltjes–Bochner operator integral.** The genuine measure-theoretic Bochner integral
`∫_{(0,∞)} R_μ dν(μ)` of the resolvent family against a Stieltjes measure `ν`, as a bounded operator
`E →L[ℝ] E`. This completes the finite-sum calculus: the discrete `stieltjesSum` is its special
case for a Dirac measure (`stieltjesBochner_dirac_eq_stieltjesSum`). -/
public noncomputable def stieltjesBochner (ν : Measure ℝ) : E →L[ℝ] E :=
  ∫ μ in Set.Ioi 0, resolventFun S μ ∂ν

/-- **Operator-norm bound for the Stieltjes–Bochner integral**:
`‖∫ R_μ dν‖ ≤ ∫ (1/μ) dν`, from `‖R_μ‖ ≤ 1/μ` and `norm_integral_le_integral_norm`. -/
public theorem norm_stieltjesBochner_le {ν : Measure ℝ}
    (hν : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Ioi 0) ν) :
    ‖stieltjesBochner S ν‖ ≤ ∫ μ in Set.Ioi 0, (1 / μ) ∂ν := by
  have hint := integrableOn_resolventFun S hν
  calc ‖stieltjesBochner S ν‖
      ≤ ∫ μ in Set.Ioi 0, ‖resolventFun S μ‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ μ in Set.Ioi 0, (1 / μ) ∂ν := by
        refine setIntegral_mono_on hint.norm hν measurableSet_Ioi (fun x hx => ?_)
        rw [Set.mem_Ioi] at hx
        rw [resolventFun_pos S hx]
        calc ‖S.resolvent ⟨x, Set.mem_Ioi.mpr hx⟩‖ ≤ (x : ℝ)⁻¹ := S.opNorm_resolvent_le _
          _ = 1 / x := (one_div x).symm

/-- **Pointwise commutation of the semigroup with the resolvent integrand**, for all `μ : ℝ`
(both sides vanish for `μ ≤ 0`). From `S.operator_resolvent`. -/
public theorem resolventFun_operator_comm (t : ℝ≥0) (μ : ℝ) :
    S.operator t * resolventFun S μ = resolventFun S μ * S.operator t := by
  by_cases hμ : 0 < μ
  · rw [resolventFun_pos S hμ]
    ext y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact S.operator_resolvent ⟨μ, hμ⟩ t y
  · rw [resolventFun_nonpos S hμ, mul_zero, zero_mul]

/-- **Commutation of the semigroup with the Stieltjes–Bochner integral**:
`S(t) · ∫ R_μ dν = ∫ R_μ dν · S(t)`. The fixed operator `S(t)` is pulled through the Bochner
integral on both sides (`integral_comp_comm` with left/right multiplication), then the integrands
agree pointwise by `resolventFun_operator_comm`. -/
public theorem operator_comm_stieltjesBochner (t : ℝ≥0) {ν : Measure ℝ}
    (hν : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Ioi 0) ν) :
    S.operator t * stieltjesBochner S ν = stieltjesBochner S ν * S.operator t := by
  have hint := integrableOn_resolventFun S hν
  have hL : S.operator t * stieltjesBochner S ν
      = ∫ μ in Set.Ioi 0, (S.operator t * resolventFun S μ) ∂ν := by
    have h := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (S.operator t)).integral_comp_comm hint
    simp only [ContinuousLinearMap.mul_apply'] at h
    exact h.symm
  have hR : stieltjesBochner S ν * S.operator t
      = ∫ μ in Set.Ioi 0, (resolventFun S μ * S.operator t) ∂ν := by
    have h := ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (S.operator t)).integral_comp_comm hint
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h
    exact h.symm
  rw [hL, hR]
  exact integral_congr_ae (ae_of_all _ fun μ => resolventFun_operator_comm S t μ)

/-- **Dirac-measure compatibility: the Bochner integral recovers the finite `stieltjesSum`.**
For a finite positive combination of Dirac masses `ν = ∑ i, ENNReal.ofReal (w i) • dirac (μ i)`
(with `μ i > 0` and `w i ≥ 0`), the genuine Bochner integral equals the discrete Stieltjes sum
`∑ i, w i • R_{μ i}` from `StieltjesResolventCalculus`. -/
public theorem stieltjesBochner_dirac_eq_stieltjesSum
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (μ : ι → PositiveShift)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    stieltjesBochner S (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (μ i : ℝ))
      = stieltjesSum S s w μ := by
  classical
  have hrestrict :
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (μ i : ℝ)).restrict (Set.Ioi 0)
        = ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (μ i : ℝ) := by
    rw [← Measure.restrictₗ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.restrictₗ_apply, Measure.restrict_smul, restrict_dirac,
      if_pos (μ i).2]
  show (∫ x, resolventFun S x
      ∂((∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (μ i : ℝ)).restrict (Set.Ioi 0)))
        = stieltjesSum S s w μ
  rw [hrestrict, integral_finsetSum_measure]
  · rw [show stieltjesSum S s w μ = ∑ i ∈ s, w i • S.resolvent (μ i) from rfl]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi),
      resolventFun_pos S (Set.mem_Ioi.mp (μ i).2)]
  · intro i _
    exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- **The (iterated) product law of the Stieltjes–Bochner calculus.** The product of two
Stieltjes–Bochner integrals is the iterated Bochner integral of the pointwise resolvent products:
`(∫ R_{μ₁} dν₁)·(∫ R_{μ₂} dν₂) = ∫∫ R_{μ₁} R_{μ₂} dν₂ dν₁`. Obtained by pulling the (bilinear)
multiplication through each integral in turn (`integral_comp_comm` with right- then left-
multiplication); no product-measure Fubini is required.

Off the diagonal `μ₁ ≠ μ₂` the inner integrand `R_{μ₁} R_{μ₂}` is the partial fraction
`(μ₂ − μ₁)⁻¹ • (R_{μ₁} − R_{μ₂})` of `resolvent_mul_of_ne`, the Stieltjes product mechanism of
arXiv:2210.03474.
-- TODO: the single-product-measure form `∫_{(0,∞)²} R_{μ₁} R_{μ₂} d(ν₁ ⊗ ν₂)` via `integral_prod`
-- plus the explicit diagonal term requires the product-measure Bochner–Fubini layer and is left
-- as an honest follow-up (the iterated form proved here is equal to it when Fubini applies). -/
public theorem stieltjesBochner_mul {ν₁ ν₂ : Measure ℝ}
    (hν₁ : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Ioi 0) ν₁)
    (hν₂ : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Ioi 0) ν₂) :
    stieltjesBochner S ν₁ * stieltjesBochner S ν₂
      = ∫ μ₁ in Set.Ioi 0,
          (∫ μ₂ in Set.Ioi 0, resolventFun S μ₁ * resolventFun S μ₂ ∂ν₂) ∂ν₁ := by
  have hint1 := integrableOn_resolventFun S hν₁
  have hint2 := integrableOn_resolventFun S hν₂
  have step1 : stieltjesBochner S ν₁ * stieltjesBochner S ν₂
      = ∫ μ₁ in Set.Ioi 0, (resolventFun S μ₁ * stieltjesBochner S ν₂) ∂ν₁ := by
    have h := ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (stieltjesBochner S ν₂)).integral_comp_comm hint1
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h
    exact h.symm
  have step2 : ∀ μ₁ : ℝ, resolventFun S μ₁ * stieltjesBochner S ν₂
      = ∫ μ₂ in Set.Ioi 0, resolventFun S μ₁ * resolventFun S μ₂ ∂ν₂ := by
    intro μ₁
    have h := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (resolventFun S μ₁)).integral_comp_comm hint2
    simp only [ContinuousLinearMap.mul_apply'] at h
    exact h.symm
  rw [step1]
  exact integral_congr_ae (ae_of_all _ step2)

end OperatorTheoryNotes

#print axioms OperatorTheoryNotes.continuousOn_resolventFun
#print axioms OperatorTheoryNotes.aestronglyMeasurable_resolventFun
#print axioms OperatorTheoryNotes.integrableOn_resolventFun
#print axioms OperatorTheoryNotes.norm_stieltjesBochner_le
#print axioms OperatorTheoryNotes.resolventFun_operator_comm
#print axioms OperatorTheoryNotes.operator_comm_stieltjesBochner
#print axioms OperatorTheoryNotes.stieltjesBochner_dirac_eq_stieltjesSum
#print axioms OperatorTheoryNotes.stieltjesBochner_mul
