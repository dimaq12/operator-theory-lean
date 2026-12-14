/-
Backward-Euler rate `O(t²/n)` on `D(L²)`
for an UNBOUNDED generator `L = S.generator` of a `C₀` contraction semigroup on
ANY complete real normed space `E`.  Built on the frac-lap-lean
`StronglyContinuousContractionSemigroup` / Hille-Yosida resolvent API
(same Mathlib v4.36.0 revision).  0 sorry, 0 custom axiom.

Attribution: the rate `O(t²/n)` on `D(L²)` for `C₀` contraction semigroups is classical:
P. Brenner, V. Thomée, *On rational approximations of semigroups*, SIAM J. Numer. Anal. 16 (1979)
683–694, Theorem 4. See also A. Gomilko, Yu. Tomilov, *On rates in Euler's formula for
C₀-semigroups*, Proc. Sympos. Pure Math. 87 (2013) 133–151, doi:10.1090/pspum/087/01453
(arXiv:1301.4406), Theorem 5.1 and (5.3) with `α = 2` (constant `12M`, bounded semigroups).
Here the semigroup is a contraction semigroup, the scalars are real, and the constant is the
explicit `3/2`. No optimality of `3/2` is claimed.

Backward-Euler step  `J_τ = (I - τ L)⁻¹ = τ⁻¹ • R(τ⁻¹, L)` (a contraction).
  * Single-step local defect on `D(L²)`:  `‖J_τ f - S τ f‖ ≤ (3/2) τ² ‖L² f‖`.
  * Global `O(1/n)` rate:  `‖J_{t/n}^n f - S t f‖ ≤ (3/2) t²/n ‖L² f‖`.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped NNReal
open FracLap

namespace OperatorTheoryNotes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The positive Hille-Yosida shift `μ = τ⁻¹` attached to a step size `τ > 0`. -/
noncomputable def posShift (τ : ℝ≥0) (hτ : 0 < τ) : PositiveShift :=
  ⟨(τ : ℝ)⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (NNReal.coe_pos.mpr hτ))⟩

@[simp] theorem posShift_coe (τ : ℝ≥0) (hτ : 0 < τ) :
    ((posShift τ hτ : PositiveShift) : ℝ) = (τ : ℝ)⁻¹ := rfl

/-- **Backward-Euler step operator** `J_τ = (I - τ L)⁻¹ = τ⁻¹ • R(τ⁻¹, L)`. -/
public noncomputable def eulerStep (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) : E →L[ℝ] E :=
  (τ : ℝ)⁻¹ • S.resolvent (posShift τ hτ)

theorem eulerStep_def (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    eulerStep S τ hτ = (τ : ℝ)⁻¹ • S.resolvent (posShift τ hτ) := rfl

theorem eulerStep_apply (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) (x : E) :
    eulerStep S τ hτ x = (τ : ℝ)⁻¹ • S.resolvent (posShift τ hτ) x := by
  rw [eulerStep_def]; rfl

/-- **Single-step local defect of Backward Euler on `D(L²)`.**
For `f ∈ D(L)` with `L f = g ∈ D(L)` and `L g = h` (so `h = L² f`),
`‖J_τ f - S τ f‖ ≤ (3/2) τ² ‖L² f‖`. -/
public theorem single_step_defect
    (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) (f g h : E)
    (hf : f ∈ S.generatorDomain) (hg_eq : S.generator ⟨f, hf⟩ = g)
    (hg : g ∈ S.generatorDomain) (hh_eq : S.generator ⟨g, hg⟩ = h) :
    ‖eulerStep S τ hτ f - S τ f‖ ≤ 3 / 2 * (τ : ℝ) ^ 2 * ‖h‖ := by
  have hτR : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  -- `J` is a contraction: `‖J x‖ ≤ ‖x‖`.
  have hJcontr : ∀ x : E, ‖eulerStep S τ hτ x‖ ≤ ‖x‖ := by
    intro x
    rw [eulerStep_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)]
    have hRx : ‖S.resolvent (posShift τ hτ) x‖ ≤ (τ : ℝ) * ‖x‖ := by
      have hop := S.opNorm_resolvent_le (posShift τ hτ)
      rw [posShift_coe, inv_inv] at hop
      calc ‖S.resolvent (posShift τ hτ) x‖ ≤ ‖S.resolvent (posShift τ hτ)‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (τ : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    calc (τ : ℝ)⁻¹ * ‖S.resolvent (posShift τ hτ) x‖
        ≤ (τ : ℝ)⁻¹ * ((τ : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hRx (by positivity)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hτR.ne', one_mul]
  -- Key resolvent identity: for `p ∈ D(L)` with `L p = q`, `J p - p = τ • J q`.
  have keyId : ∀ (p q : E) (hp : p ∈ S.generatorDomain)
      (hpq : S.generator ⟨p, hp⟩ = q),
      eulerStep S τ hτ p - p = (τ : ℝ) • eulerStep S τ hτ q := by
    intro p q hp hpq
    have h : (τ : ℝ)⁻¹ • S.resolvent (posShift τ hτ) p
        - S.resolvent (posShift τ hτ) q = p := by
      have h0 := S.resolvent_smul_sub_generator (posShift τ hτ) ⟨p, hp⟩
      rw [posShift_coe, hpq, map_sub, map_smul] at h0
      exact h0
    rw [eulerStep_apply S τ hτ p, eulerStep_apply S τ hτ q, smul_smul,
      mul_inv_cancel₀ hτR.ne', one_smul]
    rw [sub_eq_iff_eq_add] at h ⊢
    rw [h]; abel
  -- Resolvent Taylor remainder: `J f - f - τ•g = τ² • J h`.
  have hb : eulerStep S τ hτ f - f - (τ : ℝ) • g = ((τ : ℝ) ^ 2) • eulerStep S τ hτ h := by
    have e1 := keyId f g hf hg_eq
    have e2 := keyId g h hg hh_eq
    rw [e1, ← smul_sub, e2, smul_smul, ← pow_two]
  have hbnorm : ‖eulerStep S τ hτ f - f - (τ : ℝ) • g‖ ≤ (τ : ℝ) ^ 2 * ‖h‖ := by
    rw [hb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (hJcontr h) (by positivity)
  -- Semigroup Taylor remainder: `‖S τ f - f - τ•g‖ ≤ (τ²/2) ‖h‖` via the double integral.
  have haTaylor : ‖S τ f - f - (τ : ℝ) • g‖ ≤ (τ : ℝ) ^ 2 / 2 * ‖h‖ := by
    have hII_S : IntervalIntegrable (fun s => S (Real.toNNReal s) g)
        MeasureTheory.volume 0 (τ : ℝ) :=
      (S.continuous_operator_toNNReal g).intervalIntegrable _ _
    have hII_c : IntervalIntegrable (fun _ : ℝ => g) MeasureTheory.volume 0 (τ : ℝ) :=
      intervalIntegrable_const
    have hint1 : S τ f - f = ∫ s in (0 : ℝ)..(τ : ℝ), S (Real.toNNReal s) g := by
      have h0 := S.operator_sub_eq_integral ⟨f, hf⟩ τ
      rw [hg_eq] at h0
      exact h0
    have hint2 : ∫ _s in (0 : ℝ)..(τ : ℝ), (g : E) = (τ : ℝ) • g := by
      rw [intervalIntegral.integral_const, sub_zero]
    have hrw : S τ f - f - (τ : ℝ) • g
        = ∫ s in (0 : ℝ)..(τ : ℝ), (S (Real.toNNReal s) g - g) := by
      rw [intervalIntegral.integral_sub hII_S hII_c, ← hint1, hint2]
    rw [hrw]
    have hbound_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (τ : ℝ),
        ‖S (Real.toNNReal s) g - g‖ ≤ ‖h‖ * s := by
      intro s hs
      have hs0 : (0 : ℝ) ≤ s := hs.1.le
      have hsub : S (Real.toNNReal s) g - g = S.orbitIntegral h (Real.toNNReal s) := by
        have h0 := S.operator_sub_eq_integral ⟨g, hg⟩ (Real.toNNReal s)
        rw [hh_eq] at h0
        rw [S.orbitIntegral_apply]
        exact h0
      rw [hsub]
      calc ‖S.orbitIntegral h (Real.toNNReal s)‖
          ≤ ‖h‖ * ((Real.toNNReal s : ℝ≥0) : ℝ) := S.norm_orbitIntegral_le h (Real.toNNReal s)
        _ = ‖h‖ * s := by rw [Real.coe_toNNReal s hs0]
    have hbound_int : IntervalIntegrable (fun s => ‖h‖ * s) MeasureTheory.volume 0 (τ : ℝ) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s => S (Real.toNNReal s) g - g) (g := fun s => ‖h‖ * s)
      (a := 0) (b := (τ : ℝ)) (by positivity)
      (Filter.Eventually.of_forall hbound_pt) hbound_int
    have hcalc : ∫ s in (0 : ℝ)..(τ : ℝ), ‖h‖ * s = (τ : ℝ) ^ 2 / 2 * ‖h‖ := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hcalc] at hnorm_le
    exact hnorm_le
  -- Combine the two remainders.
  have hsplit : eulerStep S τ hτ f - S τ f
      = (eulerStep S τ hτ f - f - (τ : ℝ) • g) - (S τ f - f - (τ : ℝ) • g) := by abel
  rw [hsplit]
  calc ‖(eulerStep S τ hτ f - f - (τ : ℝ) • g) - (S τ f - f - (τ : ℝ) • g)‖
      ≤ ‖eulerStep S τ hτ f - f - (τ : ℝ) • g‖ + ‖S τ f - f - (τ : ℝ) • g‖ :=
        norm_sub_le _ _
    _ ≤ (τ : ℝ) ^ 2 * ‖h‖ + (τ : ℝ) ^ 2 / 2 * ‖h‖ := add_le_add hbnorm haTaylor
    _ = 3 / 2 * (τ : ℝ) ^ 2 * ‖h‖ := by ring

/-- **Telescoped Backward-Euler rate.** For `f ∈ D(L²)` and every `n`,
`‖J_τ^n f - S(nτ) f‖ ≤ (3/2) n τ² ‖L² f‖`. -/
public theorem backward_euler_telescope
    (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) (n : ℕ) (f g h : E)
    (hf : f ∈ S.generatorDomain) (hg_eq : S.generator ⟨f, hf⟩ = g)
    (hg : g ∈ S.generatorDomain) (hh_eq : S.generator ⟨g, hg⟩ = h) :
    ‖((eulerStep S τ hτ) ^ n) f - S (n • τ) f‖ ≤ 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖h‖ := by
  have hτR : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  set J := eulerStep S τ hτ with hJdef
  -- `‖J‖ ≤ 1`.
  have hJnorm : ‖J‖ ≤ 1 := by
    rw [hJdef, eulerStep_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)]
    have hop := S.opNorm_resolvent_le (posShift τ hτ)
    rw [posShift_coe, inv_inv] at hop
    calc (τ : ℝ)⁻¹ * ‖S.resolvent (posShift τ hτ)‖
        ≤ (τ : ℝ)⁻¹ * (τ : ℝ) := mul_le_mul_of_nonneg_left hop (by positivity)
      _ = 1 := inv_mul_cancel₀ hτR.ne'
  -- `‖J^m‖ ≤ 1`.
  have hJpow : ∀ m : ℕ, ‖J ^ m‖ ≤ 1 := by
    intro m
    induction m with
    | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
        rw [pow_succ]
        refine le_trans (norm_mul_le _ _) ?_
        nlinarith [ih, hJnorm, norm_nonneg (J ^ k), norm_nonneg J]
  have hJpow_apply : ∀ (m : ℕ) (x : E), ‖(J ^ m) x‖ ≤ ‖x‖ := by
    intro m x
    calc ‖(J ^ m) x‖ ≤ ‖J ^ m‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hJpow m) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  -- Per-term telescoping bound.
  have key : ∀ k, k < n →
      ‖(J ^ (n - k)) (S (k • τ) f) - (J ^ (n - (k + 1))) (S ((k + 1) • τ) f)‖
        ≤ 3 / 2 * (τ : ℝ) ^ 2 * ‖h‖ := by
    intro k hk
    set m := n - (k + 1) with hm
    have hnk : n - k = m + 1 := by omega
    rw [hnk, pow_succ, ContinuousLinearMap.mul_apply]
    have hssuc : S ((k + 1) • τ) f = S τ (S (k • τ) f) := by
      rw [succ_nsmul', S.add_apply]
    rw [hssuc, ← map_sub]
    refine le_trans (hJpow_apply m _) ?_
    have hstep := single_step_defect S τ hτ (S (k • τ) f) (S (k • τ) g) (S (k • τ) h)
      (S.operator_mem_generatorDomain ⟨f, hf⟩ (k • τ))
      (by have := S.generator_operator ⟨f, hf⟩ (k • τ); rw [hg_eq] at this; exact this)
      (S.operator_mem_generatorDomain ⟨g, hg⟩ (k • τ))
      (by have := S.generator_operator ⟨g, hg⟩ (k • τ); rw [hh_eq] at this; exact this)
    rw [← hJdef] at hstep
    refine le_trans hstep ?_
    exact mul_le_mul_of_nonneg_left (S.norm_apply_le (k • τ) h) (by positivity)
  -- Telescoping sum.
  set F : ℕ → E := fun k => (J ^ (n - k)) (S (k • τ) f) with hF
  have hF0 : F 0 = (J ^ n) f := by
    simp only [hF, Nat.sub_zero, zero_nsmul, S.zero_apply]
  have hFn : F n = S (n • τ) f := by
    simp only [hF, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
  have htele : (J ^ n) f - S (n • τ) f = ∑ k ∈ Finset.range n, (F k - F (k + 1)) := by
    rw [← hF0, ← hFn]; exact (Finset.sum_range_sub' F n).symm
  rw [htele]
  calc ‖∑ k ∈ Finset.range n, (F k - F (k + 1))‖
      ≤ ∑ k ∈ Finset.range n, ‖F k - F (k + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (3 / 2 * (τ : ℝ) ^ 2 * ‖h‖) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [hF]
        exact key k (Finset.mem_range.mp hk)
    _ = (n : ℝ) * (3 / 2 * (τ : ℝ) ^ 2 * ‖h‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖h‖ := by ring

/-- **Infinite-dimensional global `O(1/n)` Backward-Euler rate** (cf. Brenner–Thomée 1979, Thm 4;
Gomilko–Tomilov, PSPUM 87 (2013), Thm 5.1).
For an unbounded generator `L = S.generator` on any complete normed space `E`,
`f ∈ D(L²)` with `L f = g`, `L g = h = L² f`, step `τ = t/n`:
`‖J_{t/n}^n f - S t f‖ ≤ (3/2) t²/n ‖L² f‖`. -/
public theorem backward_euler_global
    (S : StronglyContinuousContractionSemigroup E)
    (t : ℝ≥0) (n : ℕ) (hn : 0 < n) (hτ : 0 < t / (n : ℝ≥0))
    (f g h : E) (hf : f ∈ S.generatorDomain) (hg_eq : S.generator ⟨f, hf⟩ = g)
    (hg : g ∈ S.generatorDomain) (hh_eq : S.generator ⟨g, hg⟩ = h) :
    ‖((eulerStep S (t / (n : ℝ≥0)) hτ) ^ n) f - S t f‖
      ≤ 3 / 2 * (t : ℝ) ^ 2 / (n : ℝ) * ‖h‖ := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : n • (t / (n : ℝ≥0)) = t := by
    rw [nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ t hn0
  have hSt : S t f = S (n • (t / (n : ℝ≥0))) f := by rw [hnt]
  rw [hSt]
  refine le_trans
    (backward_euler_telescope S (t / (n : ℝ≥0)) hτ n f g h hf hg_eq hg hh_eq) (le_of_eq ?_)
  rw [NNReal.coe_div, NNReal.coe_natCast]
  field_simp

#print axioms single_step_defect
#print axioms backward_euler_telescope
#print axioms backward_euler_global

end OperatorTheoryNotes
