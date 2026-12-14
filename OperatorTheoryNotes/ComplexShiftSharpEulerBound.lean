import Mathlib
import OperatorTheoryNotes.ComplexShiftAndUpperOnesComplete
import OperatorTheoryNotes.AndoDilationTheorem

/-!
# The constant `e · n^{|1/p-1/2|}` for all complex weighted shifts on `ℓ_p^n`

`ComplexShiftAndUpperOnesComplete.complexWeightedShift_growth_two_sided_unconditional` gives,
for every weighted shift `S_w e_j = w_j e_{j+1}` with complex weights on `ℂ^n` and `1 < p < ∞`,
`‖f(S_w)‖_{p→p} ≤ e (1 + √2) n^{|1/p-1/2|} sup_{W_p(S_w)} |f|`, the factor `1 + √2` coming from
the Crouzeix–Palencia theorem. Here the factor is removed:
`‖f(S_w)‖_{p→p} ≤ e n^{|1/p-1/2|} sup_{W_p(S_w)} |f|`, and every constant admissible for all
complex weighted shifts is at least `n^{|1/p-1/2|}/2`.

## Proof

* Phase gauge: `S_w = U S_{|w|} U^*` with a diagonal unitary `U`, and `W_p`, the `ℓ_p` norm and
  the bound are invariant under this conjugation
  (`ComplexShiftAndUpperOnesComplete.hasWBoundFor_of_unimodular`).
* Diagonal similarity: for `w ≥ 0` there is `R ≥ 0` with the circle `|z| = R` inside
  `W_p(S_w)` and window products `≤ e R^k`; the scaling `D = diag(simWeight w R)`,
  `1 ≤ d_j ≤ e`, gives `S_w D = D S_{w'}` with `0 ≤ w'_j ≤ R`. This calibration is the
  construction of M.-D. Choi (Linear Algebra Appl. 438 (2013), Thm 4) and of M. Crouzeix and
  A. Greenbaum (arXiv:2508.12768, Lemma 1).
* von Neumann instead of Crouzeix–Palencia: `‖S_{w'}‖_{2→2} ≤ R`, so for `R > 0` the matrix
  `R^{-1} S_{w'}` is a Hilbert-space contraction, and von Neumann's inequality (the one-variable
  case of Andô's inequality, `AndoDilationTheorem.andoPair`) gives
  `‖f(S_{w'})‖_{2→2} ≤ sup_{|z| = R} |f|` (`norm_aeval_le_of_opNorm_le`,
  `l2_vonNeumann_of_weights_le`); for `R = 0` the shift vanishes. Hence
  `‖f(S_w)‖_{2→2} ≤ e sup_{W_p(S_w)} |f|` (`weightedShift_l2_bound_euler`).
* `ℓ_p/ℓ_2` step: `‖B‖_{p→p} ≤ n^{|1/p-1/2|} ‖B‖_{2→2}`, as in the proof of
  V. Müller and Yu. Tomilov, arXiv:2606.22693, Prop. 4.16 (norm comparison (4.7) there), where
  the same argument is carried out for the truncated shift `S_n`.
* Lower bound: already for `w ≡ 1` (the truncated shift),
  `LpCrouzeixAndHermitianRigidity.truncShift_crouzeix_ge_half_n_pow_alpha`.

## Main results

* `norm_aeval_le_of_opNorm_le`: `‖A‖ ≤ R` on a complex Hilbert space and `|f| ≤ M` on
  `|z| = R` imply `‖f(A)‖ ≤ M`.
* `weightedShift_hasWBoundFor_euler`: `e n^{|1/p-1/2|}` for nonnegative weights.
* `complexWeightedShift_hasWBoundFor_euler`: `e n^{|1/p-1/2|}` for complex weights.
* `complexWeightedShift_growth_two_sided_euler`: the two-sided bound
  `n^{|1/p-1/2|}/2 ≤ K ≤ e n^{|1/p-1/2|}` on the class of complex weighted shifts.

This determines the order `n^{|1/p-1/2|}` on the class of weighted shifts only; Question 4.18 of
Müller–Tomilov (all operators on `ℓ_p^n`) remains open.
-/

open Real Complex Set Polynomial
open scoped ComplexConjugate

namespace OperatorTheoryNotes.ComplexShiftSharpEulerBound

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.WeightedShiftUniformBound
open OperatorTheoryNotes.WeightedShiftSharpGrowth
open OperatorTheoryNotes.ComplexShiftAndUpperOnesComplete

noncomputable section

/-! ## von Neumann's inequality on a disc of radius `R` -/

section VonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **von Neumann's inequality, scaled.** If `‖A‖ ≤ R` on a complex Hilbert space and
`|f| ≤ M` on the circle `|z| = R`, then `‖f(A)‖ ≤ M`. For `R > 0` this is von Neumann's
inequality for the contraction `R^{-1} A` (the one-variable case of `andoPair`); for `R = 0`,
`A = 0`. -/
theorem norm_aeval_le_of_opNorm_le {A : H →L[ℂ] H} {R : ℝ} (hR : 0 ≤ R) (hA : ‖A‖ ≤ R)
    (f : ℂ[X]) {M : ℝ} (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) :
    ‖aeval A f‖ ≤ M := by
  obtain ⟨B, hBn, hAB⟩ : ∃ B : H →L[ℂ] H, ‖B‖ ≤ 1 ∧ A = (R : ℂ) • B := by
    rcases eq_or_lt_of_le hR with h0 | h0
    · refine ⟨0, by simp, ?_⟩
      rw [← h0] at hA
      rw [smul_zero]
      exact norm_le_zero_iff.1 hA
    · have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      refine ⟨((R : ℂ)⁻¹) • A, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR,
          inv_mul_le_iff₀ h0, mul_one]
        exact hA
      · rw [smul_smul, mul_inv_cancel₀ hRC, one_smul]
  have hando := OperatorTheoryNotes.AndoDilationTheorem.andoPair (Commute.refl B) hBn hBn
  have key := hando (Finset.range (f.natDegree + 1) ×ˢ {0})
    (fun t => f.coeff t.1 * (R : ℂ) ^ t.1) (fun t => t.1) (fun t => t.2) M (by
      intro w₁ w₂ hw₁ _
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton, pow_zero, mul_one]
      have e : ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (R : ℂ) ^ k * w₁ ^ k
          = f.eval ((R : ℂ) * w₁) := by
        rw [eval_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_assoc]
      rw [e]
      refine norm_eval_le_of_norm_le hR hf ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
      exact mul_le_of_le_one_right hR hw₁)
  have e : aeval A f = ∑ t ∈ Finset.range (f.natDegree + 1) ×ˢ {0},
      (f.coeff t.1 * (R : ℂ) ^ t.1) • (B ^ t.1 * B ^ t.2) := by
    rw [aeval_eq_sum_range, Finset.sum_product]
    simp only [Finset.sum_singleton, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hAB, _root_.smul_pow, smul_smul]
  rw [e]
  exact key

end VonNeumann

/-! ## Shifts with weights `0 ≤ w_j ≤ R` on `ℓ_2^n` -/

/-- `‖S_w x‖_2 ≤ R ‖x‖_2` for `0 ≤ w_j ≤ R`. -/
theorem lpN_two_weightedShift_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ j, j + 1 < n → w j ≤ R) (x : Fin n → ℂ) :
    lpN 2 ((weightedShift n w).mulVec x) ≤ R * lpN 2 x := by
  have h := lpN_weightedShift_pow_le (p := 2) (by norm_num) n hw 1 hR0
    (fun j hj => by simpa [windowProd] using hR j hj) x
  rwa [pow_one] at h

/-- The Euclidean operator norm of a shift with weights `0 ≤ w_j ≤ R` is at most `R`. -/
theorem opNorm_toEuclideanCLM_weightedShift_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ j, j + 1 < n → w j ≤ R) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (weightedShift n w)‖ ≤ R := by
  refine ContinuousLinearMap.opNorm_le_bound _ hR0 fun v => ?_
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → ℂ, v = WithLp.toLp 2 x := ⟨WithLp.ofLp v, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp,
    ← OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm,
    ← OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm]
  exact lpN_two_weightedShift_le hw hR0 hR x

/-- **von Neumann for a shift with weights `0 ≤ w_j ≤ R`**: if `|f| ≤ M` on `|z| = R`, then
`‖f(S_w) y‖_2 ≤ M ‖y‖_2` (constant `1`, no Crouzeix factor). -/
theorem l2_vonNeumann_of_weights_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ j, j + 1 < n → w j ≤ R) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ M * lpN 2 y := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (weightedShift n w) with hA
  have hop : ‖aeval A f‖ ≤ M :=
    norm_aeval_le_of_opNorm_le hR0 (opNorm_toEuclideanCLM_weightedShift_le hw hR0 hR) f hf
  have hT : aeval A f = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (aeval (weightedShift n w) f) :=
    aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).toAlgEquiv _ f
  rw [OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm,
    OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm, ← Matrix.toEuclideanCLM_toLp,
    ← hT]
  calc _ ≤ ‖aeval A f‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr

/-! ## The bound `e n^{|1/p-1/2|}` -/

/-- `‖f(S_w) y‖_2 ≤ e M ‖y‖_2` for `w ≥ 0` and `|f| ≤ M` on `W_p(S_w)`. -/
theorem weightedShift_l2_bound_euler {p : ℝ} (hp : 0 < p) {n : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ Real.exp 1 * M * lpN 2 y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN 2 v = 0 := fun v => by simp [lpN]
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, hP⟩ := exists_flat_radius hp hn hw
  have hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M := fun z hz => hM z (hsph hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf (R : ℂ) (by simp [abs_of_nonneg hR0]))
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hy0 := lpN_nonneg 2 y
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · have hw0 : ∀ j, j + 1 < n → w j ≤ 0 := fun j hj => by
      have := hP j 1 hj
      rw [← h0] at this
      simpa [windowProd] using this
    have h := l2_vonNeumann_of_weights_le hw le_rfl hw0 f (by rw [h0]; exact hf) y
    calc _ ≤ M * lpN 2 y := h
      _ = 1 * M * lpN 2 y := by ring
      _ ≤ Real.exp 1 * M * lpN 2 y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hM0) hy0
  · set d : Fin n → ℂ := fun i => (simWeight w R i : ℂ) with hd
    set u : Fin n → ℂ := fun i => (d i)⁻¹ * y i with hu
    have hDu : (Matrix.diagonal d).mulVec u = y := by
      funext i
      rw [Matrix.mulVec_diagonal, hu, hd]
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (simWeight_pos w R i).ne'), one_mul]
    have hrep : (aeval (weightedShift n w) f).mulVec y
        = fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i := by
      rw [← hDu, Matrix.mulVec_mulVec, aeval_weightedShift_mul_diagonal, ← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
    have hd_le : ∀ i, ‖d i‖ ≤ Real.exp 1 := fun i => by
      rw [hd]; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
      exact simWeight_le_exp hP h0 i.isLt
    have hdinv_le : ∀ i, ‖(d i)⁻¹‖ ≤ 1 := fun i => by
      rw [hd]; dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
      exact inv_le_one_of_one_le₀ (one_le_simWeight w R i)
    have hVN := l2_vonNeumann_of_weights_le (simShiftWeight_nonneg hw R) hR0
      (fun j _ => simShiftWeight_le h0 j) f hf u
    have hu_le : lpN 2 u ≤ lpN 2 y := by
      have := lpN_mul_le (p := 2) (by norm_num) (fun i => (d i)⁻¹) y zero_le_one hdinv_le
      rw [one_mul] at this; exact this
    rw [hrep]
    calc lpN 2 (fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i)
        ≤ Real.exp 1 * lpN 2 ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) :=
          lpN_mul_le (by norm_num) d _ (Real.exp_pos 1).le hd_le
      _ ≤ Real.exp 1 * (M * lpN 2 u) :=
          mul_le_mul_of_nonneg_left hVN (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * (M * lpN 2 y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le hM0) (Real.exp_pos 1).le
      _ = Real.exp 1 * M * lpN 2 y := by ring

/-- `‖f(S_w)‖_{p→p} ≤ e n^{|1/p-1/2|} sup_{W_p(S_w)} |f|` for `w ≥ 0` and `1 < p`. -/
theorem weightedShift_hasWBoundFor_euler {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    HasWBoundFor p (weightedShift n w) (Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lp_l2_operator_norm_comparison hp.le (aeval (weightedShift n w) f)
    (K := Real.exp 1 * M) (by positivity)
    (weightedShift_l2_bound_euler hp0 w hw f hM) x
  rw [Fintype.card_fin] at h
  refine OperatorTheoryNotes.UpperOnesGrowthSharp.sum_rpow_le_of_lpN_le hp0 (by positivity) ?_
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **The constant `e n^{|1/p-1/2|}` for complex weighted shifts.** For every `w : ℕ → ℂ` and
`1 < p`, `‖f(S_w)‖_{p→p} ≤ e n^{|1/p-1/2|} sup_{W_p(S_w)} |f|`. -/
theorem complexWeightedShift_hasWBoundFor_euler {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℂ) :
    HasWBoundFor p (complexWeightedShift n w) (Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2|) :=
  hasWBoundFor_of_unimodular (u := fun i : Fin n => phaseGauge w i)
    (fun i => norm_phaseGauge w i) (complexWeightedShift_mul_gauge n w)
    (weightedShift_hasWBoundFor_euler hp n (fun j => ‖w j‖) (fun _ => norm_nonneg _))

/-- **Two-sided growth on the class of complex weighted shifts, constant `e`.** Let
`1 < p < ∞` and `n ≥ 1`. Then `e n^{|1/p-1/2|}` is admissible for every weighted shift with
complex weights, and every constant `K` admissible for all of them satisfies
`n^{|1/p-1/2|} / 2 ≤ K`. -/
theorem complexWeightedShift_growth_two_sided_euler {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∀ w : ℕ → ℂ,
      HasWBoundFor p (complexWeightedShift n w) (Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K : ℝ, 0 ≤ K → (∀ w : ℕ → ℂ, HasWBoundFor p (complexWeightedShift n w) K) →
      (n : ℝ) ^ |1 / p - 1 / 2| / 2 ≤ K := by
  refine ⟨fun w => complexWeightedShift_hasWBoundFor_euler hp n w, fun K hK h => ?_⟩
  have h1 := h (fun _ => 1)
  rw [complexWeightedShift_one_eq_truncShift] at h1
  have := truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h1
  linarith

/-- The new upper constant improves the Crouzeix–Palencia one: `e < e (1 + √2)`. -/
theorem exp_one_lt_exp_one_mul_one_add_sqrt_two : Real.exp 1 < Real.exp 1 * (1 + √2) := by
  have h2 : 0 < √2 := by positivity
  have he := Real.exp_pos 1
  nlinarith

end

end OperatorTheoryNotes.ComplexShiftSharpEulerBound
