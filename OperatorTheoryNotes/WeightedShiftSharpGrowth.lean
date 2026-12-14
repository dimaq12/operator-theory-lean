import Mathlib
import OperatorTheoryNotes.WeightedShiftUniformBound
import OperatorTheoryNotes.HilbertRangeInsideLpRange
import OperatorTheoryNotes.CrouzeixPalenciaGeneral

/-!
# Weighted shifts on `ℓ_p^n`: growth `n^{|1/p - 1/2|}` over the spatial numerical range

Let `S_w e_j = w_j e_{j+1}` (`weightedShift`) with weights `w_j ≥ 0`, acting on `ℓ_p^n`,
`1 ≤ p < ∞`, and let `α_p = |1/p - 1/2|`. We prove that for every polynomial `f`,
`‖f(S_w)‖_{p→p} ≤ e (1 + √2) n^{α_p} sup_{W_p(S_w)} |f|`, uniformly in the weights, and that the
exponent `α_p` cannot be lowered on this class.

## Proof

* `exists_flat_radius`: there is `R ≥ 0` (the largest flat-window value) with the circle
  `|z| = R` inside `W_p(S_w)` and all window products `w_j ⋯ w_{j+k-1} ≤ e R^k`
  (module `WeightedShiftUniformBound`).
* `simWeight` (the diagonal scaling of Choi, Linear Algebra Appl. 438 (2013), Thm 4, and of
  Crouzeix–Greenbaum, arXiv:2508.12768, Lemma 1): `d_0 = 1`, `d_{j+1} = max(1, w_j d_j / R)`; then `d_j` equals a window product
  divided by `R^k` (`simWeight_eq_windowProd_div`), so `1 ≤ d_j ≤ e` for `j < n`. The weights
  `w'_j = w_j d_j / d_{j+1}` satisfy `0 ≤ w'_j ≤ R` and `S_w D = D S_{w'}`, `D = diag(d)`
  (`weightedShift_mul_diagonal`), hence `f(S_w) D = D f(S_{w'})`.
* `norm_le_of_mem_spatialRangeN_two`: `W_2(S_{w'})` lies in the closed disc of radius `R`;
  by the maximum modulus principle (`norm_eval_le_of_norm_le`) `|f| ≤ M` there.
* The Crouzeix–Palencia theorem (`CrouzeixPalenciaGeneral.crouzeixPalenciaBound`) gives
  `‖f(S_{w'})‖_2 ≤ (1 + √2) M`, hence `‖f(S_w)‖_2 ≤ e (1 + √2) M` (`weightedShift_l2_bound`),
  and the `ℓ_p/ℓ_2` comparison (as in Müller–Tomilov, Proposition 4.16) gives
  `weightedShift_lp_sharp_bound`.
* `weightedShift_growth_two_sided`: the admissible constant `e (1 + √2) n^{α_p}` holds for all
  weights, and any constant `K` admissible for all weighted shifts satisfies `n^{α_p} ≤ 2K`
  (already for `w ≡ 1`, the truncated shift; Rudin–Shapiro polynomials).

Remark (paper level; the Lean statements keep `e (1 + √2)`): the factor `1 + √2` is not needed.
After the similarity `‖S_{w'}‖_2 ≤ R`, so von Neumann's inequality (Math. Nachr. 4 (1951)
258–281) gives `‖f(S_{w'})‖_2 ≤ M`, hence `‖f(S_w)‖_{p→p} ≤ e n^{α_p} sup_{W_p(S_w)} |f|`,
without the Crouzeix–Palencia theorem or the constant 2 from preprints.

The precise optimal constant (between `1/2` and `e (1 + √2)` times `n^{α_p}`) is not determined
here.
-/

open Real Complex Set Polynomial
open scoped ComplexConjugate

namespace OperatorTheoryNotes.WeightedShiftSharpGrowth

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.HilbertRangeInsideLpRange
open OperatorTheoryNotes.WeightedShiftUniformBound

noncomputable section

/-! ### The flat-window radius -/

theorem exists_flat_radius {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    ∃ R : ℝ, 0 ≤ R ∧ Metric.sphere (0 : ℂ) R ⊆ spatialRangeN p (weightedShift n w) ∧
      ∀ j k, j + k < n → windowProd w j k ≤ Real.exp 1 * R ^ k := by
  set T := (Finset.range n ×ˢ Finset.range n).filter (fun jk : ℕ × ℕ => jk.1 + jk.2 < n)
    with hT
  have hTne : T.Nonempty := ⟨(0, 0), by simp [hT]; omega⟩
  obtain ⟨jk, hjkT, hmax⟩ := Finset.exists_max_image T (fun jk => windowMean w jk.1 jk.2) hTne
  have hjk : jk.1 + jk.2 < n := (Finset.mem_filter.1 hjkT).2
  refine ⟨windowMean w jk.1 jk.2, windowMean_nonneg hw _ _,
    sphere_windowMean_subset_spatialRangeN hp n hw hjk, fun j k hjk' => ?_⟩
  have hmem : (j, k) ∈ T := by simp [hT]; omega
  have hjkR : windowMean w j k ≤ windowMean w jk.1 jk.2 := hmax (j, k) hmem
  calc windowProd w j k ≤ Real.exp 1 * windowMean w j k ^ k :=
        windowProd_le_exp_mul_windowMean_pow hw j k
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (windowMean_nonneg hw j k) hjkR k)
            (Real.exp_pos 1).le

/-- Maximum modulus on a closed disc centred at `0`. -/
theorem norm_eval_le_of_norm_le {f : ℂ[X]} {R M : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f.eval z‖ ≤ M := by
  rcases eq_or_lt_of_le hR with h0 | h0
  · have : z = 0 := norm_le_zero_iff.1 (h0 ▸ hz)
    exact hf z (by simp [this, ← h0])
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) R)
      (f := fun z => f.eval z) Metric.isBounded_ball (Polynomial.differentiable f).diffContOnCl
      (fun z hz => hf z ?_) ?_
    · rwa [frontier_ball _ h0.ne'] at hz
    · rw [closure_ball _ h0.ne']; simpa using hz

/-! ### The Hilbert-space numerical range of a shift with small weights -/

lemma lpN_two_eq_sqrt {n : ℕ} (v : Fin n → ℂ) : lpN 2 v = √(∑ j, ‖v j‖ ^ 2) := by
  rw [lpN, Real.sqrt_eq_rpow, one_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- If `0 ≤ w_j ≤ R` then `W_2(S_w)` lies in the closed disc of radius `R`. -/
theorem norm_le_of_mem_spatialRangeN_two {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ j, j + 1 < n → w j ≤ R) {z : ℂ}
    (hz : z ∈ spatialRangeN 2 (weightedShift n w)) : ‖z‖ ≤ R := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hS := lpN_weightedShift_pow_le (p := 2) (by norm_num) n hw 1 hR0
    (fun j hj => by simpa [windowProd] using hR j hj) x
  rw [pow_one] at hS
  have hx1 : lpN 2 x = 1 := by rw [lpN, hx, Real.one_rpow]
  rw [hx1, mul_one] at hS
  set y := (weightedShift n w).mulVec x with hy
  unfold pairingN
  rw [← hy]
  calc ‖∑ j, y j * conj (x j) * ((‖x j‖ ^ ((2 : ℝ) - 2) : ℝ) : ℂ)‖
      ≤ ∑ j, ‖y j‖ * ‖x j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        simp only [sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, norm_mul,
          Complex.norm_conj, le_refl]
    _ ≤ √(∑ j, ‖y j‖ ^ 2) * √(∑ j, ‖x j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = lpN 2 y * lpN 2 x := by rw [lpN_two_eq_sqrt, lpN_two_eq_sqrt]
    _ ≤ R := by rw [hx1, mul_one]; exact hS

/-- Crouzeix–Palencia for a shift with weights `0 ≤ w_j ≤ R`, with `|f| ≤ M` on `|z| = R`. -/
theorem l2_bound_of_weights_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ j, j + 1 < n → w j ≤ R) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ (1 + √2) * M * lpN 2 y :=
  OperatorTheoryNotes.CrouzeixPalenciaGeneral.crouzeixPalenciaBound _ f M
    (fun _ hz => norm_eval_le_of_norm_le hR0 hf (norm_le_of_mem_spatialRangeN_two hw hR0 hR hz)) y

/-! ### The diagonal similarity -/

/-- `d_0 = 1`, `d_{j+1} = max(1, w_j d_j / R)`. -/
def simWeight (w : ℕ → ℝ) (R : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => max 1 (w j * simWeight w R j / R)

lemma one_le_simWeight (w : ℕ → ℝ) (R : ℝ) (j : ℕ) : 1 ≤ simWeight w R j := by
  cases j with
  | zero => simp [simWeight]
  | succ j => exact le_max_left _ _

lemma simWeight_pos (w : ℕ → ℝ) (R : ℝ) (j : ℕ) : 0 < simWeight w R j :=
  lt_of_lt_of_le one_pos (one_le_simWeight w R j)

theorem simWeight_eq_windowProd_div (w : ℕ → ℝ) (R : ℝ) (j : ℕ) :
    ∃ k ≤ j, simWeight w R j = windowProd w (j - k) k / R ^ k := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp [simWeight, windowProd]⟩
  | succ j ih =>
    obtain ⟨k, hk, hd⟩ := ih
    rcases le_total (w j * simWeight w R j / R) 1 with h | h
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [simWeight, max_eq_left h]
      simp [windowProd]
    · refine ⟨k + 1, by omega, ?_⟩
      simp only [simWeight, max_eq_right h]
      rw [show j + 1 - (k + 1) = j - k by omega, windowProd, Finset.prod_range_succ,
        show j - k + k = j by omega, hd, windowProd, pow_succ]
      field_simp

theorem simWeight_le_exp {w : ℕ → ℝ} {R : ℝ} {n : ℕ}
    (hP : ∀ j k, j + k < n → windowProd w j k ≤ Real.exp 1 * R ^ k) (hR : 0 < R) {j : ℕ}
    (hj : j < n) : simWeight w R j ≤ Real.exp 1 := by
  obtain ⟨k, hk, hd⟩ := simWeight_eq_windowProd_div w R j
  rw [hd, div_le_iff₀ (pow_pos hR k)]
  exact hP (j - k) k (by omega)

/-- The similar weights `w'_j = w_j d_j / d_{j+1}`. -/
def simShiftWeight (w : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  w j * simWeight w R j / simWeight w R (j + 1)

lemma simShiftWeight_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (R : ℝ) (j : ℕ) :
    0 ≤ simShiftWeight w R j :=
  div_nonneg (mul_nonneg (hw j) (simWeight_pos w R j).le) (simWeight_pos w R _).le

lemma simShiftWeight_le {w : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (j : ℕ) : simShiftWeight w R j ≤ R := by
  unfold simShiftWeight
  rw [div_le_iff₀ (simWeight_pos w R _)]
  have : w j * simWeight w R j / R ≤ simWeight w R (j + 1) := le_max_right _ _
  rw [div_le_iff₀ hR] at this
  linarith

/-- `S_w D = D S_{w'}` with `D = diag(d_0, …, d_{n-1})`. -/
theorem weightedShift_mul_diagonal (n : ℕ) (w : ℕ → ℝ) (R : ℝ) :
    weightedShift n w * Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
      = Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
        * weightedShift n (simShiftWeight w R) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, weightedShift, Matrix.of_apply]
  split_ifs with h
  · rw [h, simShiftWeight]
    have hc : ((simWeight w R ((j : ℕ) + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (simWeight_pos w R ((j : ℕ) + 1)).ne'
    push_cast
    field_simp
  · simp

theorem aeval_weightedShift_mul_diagonal (n : ℕ) (w : ℕ → ℝ) (R : ℝ) (f : ℂ[X]) :
    aeval (weightedShift n w) f * Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
      = Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
        * aeval (weightedShift n (simShiftWeight w R)) f := by
  have hsc : SemiconjBy (Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ)))
      (weightedShift n (simShiftWeight w R)) (weightedShift n w) :=
    (weightedShift_mul_diagonal n w R).symm
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, add_mul, mul_add, hf, hg]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Matrix.mul_assoc, ← (hsc.pow_right k).eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Algebra.commutes]

lemma lpN_mul_le {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p) (c v : ι → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B) : lpN p (fun i => c i * v i) ≤ B * lpN p v := by
  unfold lpN
  have h1 : ∑ i, ‖c i * v i‖ ^ p ≤ B ^ p * ∑ i, ‖v i‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hc i) hp.le)
      (by positivity)
  calc _ ≤ (B ^ p * ∑ i, ‖v i‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h1 (by positivity)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity), one_div,
          Real.rpow_rpow_inv hB0 hp.ne']

/-! ### Main bounds -/

/-- **`ℓ_2` bound.** For `0 < p`, weights `w ≥ 0` and `|f| ≤ M` on `W_p(S_w)`,
`‖f(S_w) y‖_2 ≤ e (1 + √2) M ‖y‖_2`. -/
theorem weightedShift_l2_bound {p : ℝ} (hp : 0 < p) {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℂ[X]) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M)
    (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ Real.exp 1 * ((1 + √2) * M) * lpN 2 y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN 2 v = 0 := fun v => by simp [lpN]
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, hP⟩ := exists_flat_radius hp hn hw
  have hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M := fun z hz => hM z (hsph hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf (R : ℂ) (by simp [abs_of_nonneg hR0]))
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hy0 := lpN_nonneg 2 y
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · -- `R = 0`: all relevant weights vanish
    have hw0 : ∀ j, j + 1 < n → w j ≤ 0 := fun j hj => by
      have := hP j 1 hj
      rw [← h0] at this
      simpa [windowProd] using this
    have h := l2_bound_of_weights_le hw le_rfl hw0 f (by rw [h0]; exact hf) y
    calc _ ≤ (1 + √2) * M * lpN 2 y := h
      _ = 1 * ((1 + √2) * M) * lpN 2 y := by ring
      _ ≤ Real.exp 1 * ((1 + √2) * M) * lpN 2 y := by gcongr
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
    have hCP := l2_bound_of_weights_le (simShiftWeight_nonneg hw R) hR0
      (fun j _ => simShiftWeight_le h0 j) f hf u
    have hu_le : lpN 2 u ≤ lpN 2 y := by
      have := lpN_mul_le (p := 2) (by norm_num) (fun i => (d i)⁻¹) y zero_le_one hdinv_le
      rw [one_mul] at this; exact this
    rw [hrep]
    calc lpN 2 (fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i)
        ≤ Real.exp 1 * lpN 2 ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) :=
          lpN_mul_le (by norm_num) d _ (Real.exp_pos 1).le hd_le
      _ ≤ Real.exp 1 * ((1 + √2) * M * lpN 2 u) :=
          mul_le_mul_of_nonneg_left hCP (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * ((1 + √2) * M * lpN 2 y) := by gcongr
      _ = Real.exp 1 * ((1 + √2) * M) * lpN 2 y := by ring

/-- **Uniform `n^{|1/p - 1/2|}` bound for weighted shifts.** For `1 ≤ p`, weights `w ≥ 0` and
every polynomial `f` with `|f| ≤ M` on `W_p(S_w)`,
`‖f(S_w) x‖_p ≤ e (1 + √2) n^{|1/p - 1/2|} M ‖x‖_p`. -/
theorem weightedShift_lp_sharp_bound {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M) (x : Fin n → ℂ) :
    lpN p ((aeval (weightedShift n w) f).mulVec x)
      ≤ Real.exp 1 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN p v = 0 := fun v => by
      simp [lpN, Real.zero_rpow (inv_pos.2 hp0).ne']
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, -⟩ := exists_flat_radius hp0 hn hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hsph (show (R : ℂ) ∈ Metric.sphere 0 R by
    simp [abs_of_nonneg hR0])))
  have h := lp_l2_operator_norm_comparison hp (aeval (weightedShift n w) f)
    (K := Real.exp 1 * ((1 + √2) * M)) (by positivity)
    (weightedShift_l2_bound hp0 w hw f hM) x
  rw [Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The same bound in the `p`-th power form `HasWBoundFor`. -/
theorem weightedShift_hasWBoundFor {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    HasWBoundFor p (weightedShift n w)
      (Real.exp 1 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := weightedShift_lp_sharp_bound hp.le w hw f hM x
  have hK : 0 ≤ Real.exp 1 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2| * M := by positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le
  have hS : ∀ y : Fin n → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow
  exact hpow

/-- The constant-one weighted shift is the truncated shift. -/
theorem weightedShift_one_eq_truncShift (n : ℕ) :
    weightedShift n (fun _ => 1) = truncShift n := by
  ext i j
  simp [weightedShift, truncShift]

/-- **Two-sided growth on the class of weighted shifts.** For `1 < p < ∞` and `n ≥ 1`,
`e (1 + √2) n^{α_p}` is an admissible constant for every weighted shift with nonnegative
weights, and every constant `K` admissible for all of them satisfies `n^{α_p} ≤ 2K`. -/
theorem weightedShift_growth_two_sided {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) →
      HasWBoundFor p (weightedShift n w) (Real.exp 1 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K : ℝ, 0 ≤ K → (∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → HasWBoundFor p (weightedShift n w) K) →
      (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  refine ⟨fun w hw => weightedShift_hasWBoundFor hp n w hw, fun K hK h => ?_⟩
  have h1 := h (fun _ => 1) (fun _ => zero_le_one)
  rw [weightedShift_one_eq_truncShift] at h1
  exact truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h1

end

end OperatorTheoryNotes.WeightedShiftSharpGrowth
