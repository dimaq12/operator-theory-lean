import Mathlib
import OperatorTheoryNotes.WeightedShiftSharpGrowth
import OperatorTheoryNotes.UpperOnesGrowthSharp
import OperatorTheoryNotes.CrouzeixPalenciaCorollaries

/-!
# Weighted shifts with complex weights, and the `ℓ_p` Crouzeix constant of `U_n` for all `n`

This module removes two restrictions from earlier modules.

## Complex weighted shifts

`WeightedShiftSharpGrowth` treats `S_w e_j = w_j e_{j+1}` with real weights `w_j ≥ 0`. Here
`complexWeightedShift n w` has arbitrary weights `w : ℕ → ℂ`.

* `phaseGauge`: `u_0 = 1`, `u_{j+1} = u_j · phase(w_j)`, where `phase z = z/|z|` for `z ≠ 0` and
  `phase 0 = 1`; so `|u_j| = 1` for all `j`, also when some weights vanish.
* `complexWeightedShift_mul_gauge`: `S_w U = U S_{|w|}` with `U = diag(u_0, …, u_{n-1})`.
* `lpN_mul_unimodular`, `pairingN_mul_unimodular`, `spatialRangeN_eq_of_unimodular`: a diagonal
  unitary preserves `‖·‖_p` and the spatial pairing, hence `W_p(U T U^*) = W_p(T)` (for every real
  `p`; no positivity of `p` is needed).
* `hasWBoundFor_of_unimodular`: the inequality `‖f(T)‖_{p→p} ≤ K sup_{W_p(T)} |f|` is invariant
  under conjugation by diagonal unitaries.
* `complexWeightedShift_growth_two_sided`: if `K` is a Crouzeix constant for all complex matrices
  on `ℓ_2` (the predicate `MatrixCrouzeixConst K`), then for `1 < p < ∞` and `n ≥ 1` the constant
  `e K n^{|1/p-1/2|}` is admissible for every complex weighted shift, and every constant admissible
  for all of them is at least `n^{|1/p-1/2|}/2`. The Crouzeix–Palencia theorem supplies
  `K = 1 + √2` (`matrixCrouzeixConst_one_add_sqrt_two`,
  `complexWeightedShift_growth_two_sided_unconditional`).
  Remark (paper level, not formalized): for (complex) weighted shifts the upper constant
  `e (1 + √2) n^{α_p}` can be replaced by `e n^{α_p}`. After the diagonal similarity the shift has
  `ℓ_2`-norm at most `R`, and von Neumann's inequality applies. The diagonal unitary calibration
  used here is the first step of the proof of Lemma 1 in Crouzeix–Greenbaum, arXiv:2508.12768.

## `U_n` for all `n`

`UpperOnesGrowthSharp.upperOnes_even_hasWBoundFor` gives a bound for `U_{2N}` that does not depend
on `N`. The same circle argument works for two blocks of unequal lengths `N, N + 1`: with masses
`1 - 1/p` and `1/p` on the two blocks the circle has centre `A = (N - (1 - 1/p))/2 ≤ N/2` and
radius `R = κ_p N^{1/p} (N + 1)^{1 - 1/p} ≥ κ_p N`, so `R - A ≥ δ N`, `δ = κ_p - 1/2`, exactly
as for equal blocks (`upperOnes_odd_hasWBoundFor`, valid for every `N ≥ 1`). Together with the
case `n = 1` this gives `upperOnes_all_n_bounded`: for `1 < p < ∞`, `p ≠ 2`, there is `C_p > 0`
with `‖f(U_n)‖_{p→p} ≤ C_p sup_{W_p(U_n)} |f|` for all `n ≥ 1` and all polynomials `f`.

The setting (spatial numerical range on `ℓ_p^n`, the matrices `S_n`, `U_n`, weighted shifts) is
that of V. Müller and Yu. Tomilov, arXiv:2606.22693.
-/

open Real Complex Set Polynomial
open scoped ComplexConjugate

namespace OperatorTheoryNotes.ComplexShiftAndUpperOnesComplete

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.HilbertRangeInsideLpRange
open OperatorTheoryNotes.WeightedShiftUniformBound
open OperatorTheoryNotes.WeightedShiftSharpGrowth

noncomputable section

/-! ## Diagonal unitaries -/

section Unimodular

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A diagonal unitary preserves `∑ |x_j|^p`. -/
theorem sum_rpow_mul_unimodular (p : ℝ) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (x : ι → ℂ) :
    ∑ j, ‖u j * x j‖ ^ p = ∑ j, ‖x j‖ ^ p := by
  simp [hu]

omit [DecidableEq ι] in
/-- A diagonal unitary preserves the `ℓ_p` norm. -/
theorem lpN_mul_unimodular (p : ℝ) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (x : ι → ℂ) :
    lpN p (fun i => u i * x i) = lpN p x := by
  simp only [lpN, norm_mul, hu, one_mul]

theorem mulVec_mul_unimodular {T' T : Matrix ι ι ℂ} {u : ι → ℂ}
    (hT : T' * Matrix.diagonal u = Matrix.diagonal u * T) (x : ι → ℂ) :
    T'.mulVec (fun i => u i * x i) = fun i => u i * (T.mulVec x) i := by
  have h1 : (fun i => u i * x i) = (Matrix.diagonal u).mulVec x := by
    funext i; rw [Matrix.mulVec_diagonal]
  rw [h1, Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec]
  funext i; rw [Matrix.mulVec_diagonal]

/-- **The spatial pairing is invariant under a diagonal unitary.** If `T' U = U T` with
`U = diag(u)`, `|u_j| = 1`, then `⟨T'(U x), J(U x)⟩ = ⟨T x, J x⟩`. -/
theorem pairingN_mul_unimodular (p : ℝ) {T' T : Matrix ι ι ℂ} {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hT : T' * Matrix.diagonal u = Matrix.diagonal u * T) (x : ι → ℂ) :
    pairingN p T' (fun i => u i * x i) = pairingN p T x := by
  unfold pairingN
  rw [mulVec_mul_unimodular hT]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, norm_mul, hu, one_mul]
  have h := conj_mul_self_of_norm_one (hu j)
  linear_combination ((T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)) * h

omit [Fintype ι] [DecidableEq ι] in
theorem eq_mul_conj_mul_of_unimodular {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (y : ι → ℂ) :
    y = fun i => u i * (starRingEnd ℂ (u i) * y i) := by
  funext i
  rw [← mul_assoc, mul_comm (u i), conj_mul_self_of_norm_one (hu i), one_mul]

/-- **The spatial numerical range is invariant under a diagonal unitary**: if `T' U = U T` with
`U = diag(u)`, `|u_j| = 1`, then `W_p(T') = W_p(T)`. -/
theorem spatialRangeN_eq_of_unimodular (p : ℝ) {T' T : Matrix ι ι ℂ} {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hT : T' * Matrix.diagonal u = Matrix.diagonal u * T) :
    spatialRangeN p T' = spatialRangeN p T := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => starRingEnd ℂ (u i) * y i, ?_, ?_⟩
    · rw [← hy]; simp [hu]
    · calc pairingN p T' y
          = pairingN p T' (fun i => u i * (starRingEnd ℂ (u i) * y i)) := by
            rw [← eq_mul_conj_mul_of_unimodular hu y]
        _ = _ := pairingN_mul_unimodular p hu hT _
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => u i * x i, by rw [← hx]; exact sum_rpow_mul_unimodular p hu x,
      (pairingN_mul_unimodular p hu hT x).symm⟩

/-- Intertwining passes to polynomials: `T' D = D T` implies `f(T') D = D f(T)`. -/
theorem aeval_mul_of_intertwine {T' T D : Matrix ι ι ℂ} (hT : T' * D = D * T) (f : ℂ[X]) :
    aeval T' f * D = D * aeval T f := by
  have hsc : SemiconjBy D T T' := hT.symm
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, add_mul, mul_add, hf, hg]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Matrix.mul_assoc, ← (hsc.pow_right k).eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Algebra.commutes]

/-- **Crouzeix-type bounds are invariant under diagonal unitary conjugation.** If `T' U = U T`
with `U = diag(u)`, `|u_j| = 1`, and `‖f(T)‖_{p→p} ≤ K sup_{W_p(T)} |f|` for all `f`, then the
same holds for `T'`. -/
theorem hasWBoundFor_of_unimodular {p : ℝ} {T' T : Matrix ι ι ℂ} {u : ι → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hT : T' * Matrix.diagonal u = Matrix.diagonal u * T) {K : ℝ}
    (h : HasWBoundFor p T K) : HasWBoundFor p T' K := by
  intro f M hM0 hM x
  have hM' : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M := by
    rw [← spatialRangeN_eq_of_unimodular p hu hT]; exact hM
  obtain ⟨y, rfl⟩ : ∃ y : ι → ℂ, x = fun i => u i * y i :=
    ⟨_, eq_mul_conj_mul_of_unimodular hu x⟩
  rw [mulVec_mul_unimodular (aeval_mul_of_intertwine hT f) y]
  simpa only [norm_mul, hu, one_mul] using h f M hM0 hM' y

end Unimodular

/-! ## Complex weighted shifts and the phase gauge -/

/-- The weighted forward shift `S_w e_j = w_j e_{j+1}` on `ℂ^n` with complex weights. -/
def complexWeightedShift (n : ℕ) (w : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then w j else 0

/-- The phase gauge `u_0 = 1`, `u_{j+1} = u_j · phase(w_j)` (`phase 0 = 1`). -/
def phaseGauge (w : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => phaseGauge w j * phase (w j)

theorem norm_phaseGauge (w : ℕ → ℂ) (j : ℕ) : ‖phaseGauge w j‖ = 1 := by
  induction j with
  | zero => simp [phaseGauge]
  | succ j ih => rw [phaseGauge, norm_mul, ih, norm_phase, one_mul]

/-- **Phase gauge.** `S_w U = U S_{|w|}` for `U = diag(u_0, …, u_{n-1})`, `u = phaseGauge w`; this
holds for arbitrary complex weights, including vanishing ones. -/
theorem complexWeightedShift_mul_gauge (n : ℕ) (w : ℕ → ℂ) :
    complexWeightedShift n w * Matrix.diagonal (fun i : Fin n => phaseGauge w i)
      = Matrix.diagonal (fun i : Fin n => phaseGauge w i)
        * weightedShift n (fun j => ‖w j‖) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, complexWeightedShift, weightedShift,
    Matrix.of_apply]
  split_ifs with h
  · rw [h, phaseGauge]
    calc w j * phaseGauge w j = phaseGauge w j * (((‖w j‖ : ℝ) : ℂ) * phase (w j)) := by
          rw [norm_mul_phase]; ring
      _ = _ := by ring
  · simp

/-- The gauge as a conjugation: `S_w = U S_{|w|} U^*`. -/
theorem complexWeightedShift_eq_conj (n : ℕ) (w : ℕ → ℂ) :
    complexWeightedShift n w
      = Matrix.diagonal (fun i : Fin n => phaseGauge w i) * weightedShift n (fun j => ‖w j‖)
        * Matrix.diagonal (fun i : Fin n => starRingEnd ℂ (phaseGauge w i)) := by
  rw [← complexWeightedShift_mul_gauge, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin n => phaseGauge w i * starRingEnd ℂ (phaseGauge w i)) = fun _ => 1 := by
    funext i
    rw [mul_comm]; exact conj_mul_self_of_norm_one (norm_phaseGauge w i)
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- `W_p` of a complex weighted shift equals `W_p` of the shift with weights `|w_j|`. -/
theorem spatialRangeN_complexWeightedShift (p : ℝ) (n : ℕ) (w : ℕ → ℂ) :
    spatialRangeN p (complexWeightedShift n w) = spatialRangeN p (weightedShift n (fun j => ‖w j‖)) :=
  spatialRangeN_eq_of_unimodular p (u := fun i : Fin n => phaseGauge w i)
    (fun i => norm_phaseGauge w i)
    (complexWeightedShift_mul_gauge n w)

/-- The constant-one complex weighted shift is the truncated shift. -/
theorem complexWeightedShift_one_eq_truncShift (n : ℕ) :
    complexWeightedShift n (fun _ => 1) = truncShift n := by
  ext i j
  simp [complexWeightedShift, truncShift]

/-! ## A parametric Crouzeix constant -/

/-- `MatrixCrouzeixConst K`: `‖f(T)‖_{2→2} ≤ K sup_{W_2(T)} |f|` for every complex square matrix
`T` and every polynomial `f`. -/
def MatrixCrouzeixConst (K : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (f : ℂ[X]) (M : ℝ),
    (∀ z ∈ spatialRangeN 2 T, ‖f.eval z‖ ≤ M) →
      ∀ x : ι → ℂ, lpN 2 ((aeval T f).mulVec x) ≤ K * M * lpN 2 x

/-- The Crouzeix–Palencia theorem: `1 + √2` is a Crouzeix constant for matrices. -/
theorem matrixCrouzeixConst_one_add_sqrt_two : MatrixCrouzeixConst (1 + √2) :=
  fun T => OperatorTheoryNotes.CrouzeixPalenciaGeneral.crouzeixPalenciaBound T

theorem MatrixCrouzeixConst.mono {K K' : ℝ} (h : MatrixCrouzeixConst K) (hKK : K ≤ K') :
    MatrixCrouzeixConst K' := by
  intro ι _ _ T f M hM x
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : ∀ v : ι → ℂ, lpN 2 v = 0 := fun v => by simp [lpN]
    rw [h0, h0]; simp
  obtain ⟨z, hz⟩ : (spatialRangeN 2 T).Nonempty := by
    obtain ⟨i⟩ := hι
    refine ⟨_, Pi.single i 1, ?_, rfl⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  refine (h T f M hM x).trans ?_
  have := lpN_nonneg 2 x
  gcongr

/-! ## Weighted shifts with nonnegative weights, parametric constant -/

theorem l2_bound_of_weights_le_const {K : ℝ} (hC : MatrixCrouzeixConst K) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ j, j + 1 < n → w j ≤ R) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ K * M * lpN 2 y :=
  hC _ f M
    (fun _ hz => norm_eval_le_of_norm_le hR0 hf (norm_le_of_mem_spatialRangeN_two hw hR0 hR hz)) y

/-- `ℓ_2` bound `‖f(S_w) y‖_2 ≤ e K M ‖y‖_2` for `w ≥ 0`, `|f| ≤ M` on `W_p(S_w)`, given a
Crouzeix constant `K ≥ 0`. -/
theorem weightedShift_l2_bound_const {K : ℝ} (hK : 0 ≤ K) (hC : MatrixCrouzeixConst K) {p : ℝ}
    (hp : 0 < p) {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ Real.exp 1 * (K * M) * lpN 2 y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN 2 v = 0 := fun v => by simp [lpN]
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, hP⟩ := exists_flat_radius hp hn hw
  have hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M := fun z hz => hM z (hsph hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf (R : ℂ) (by simp [abs_of_nonneg hR0]))
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hy0 := lpN_nonneg 2 y
  have hKM : 0 ≤ K * M := mul_nonneg hK hM0
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · have hw0 : ∀ j, j + 1 < n → w j ≤ 0 := fun j hj => by
      have := hP j 1 hj
      rw [← h0] at this
      simpa [windowProd] using this
    have h := l2_bound_of_weights_le_const hC hw le_rfl hw0 f (by rw [h0]; exact hf) y
    calc _ ≤ K * M * lpN 2 y := h
      _ = 1 * (K * M) * lpN 2 y := by ring
      _ ≤ Real.exp 1 * (K * M) * lpN 2 y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hKM) hy0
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
    have hCP := l2_bound_of_weights_le_const hC (simShiftWeight_nonneg hw R) hR0
      (fun j _ => simShiftWeight_le h0 j) f hf u
    have hu_le : lpN 2 u ≤ lpN 2 y := by
      have := lpN_mul_le (p := 2) (by norm_num) (fun i => (d i)⁻¹) y zero_le_one hdinv_le
      rw [one_mul] at this; exact this
    rw [hrep]
    calc lpN 2 (fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i)
        ≤ Real.exp 1 * lpN 2 ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) :=
          lpN_mul_le (by norm_num) d _ (Real.exp_pos 1).le hd_le
      _ ≤ Real.exp 1 * (K * M * lpN 2 u) :=
          mul_le_mul_of_nonneg_left hCP (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * (K * M * lpN 2 y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le hKM) (Real.exp_pos 1).le
      _ = Real.exp 1 * (K * M) * lpN 2 y := by ring

/-- `‖f(S_w)‖_{p→p} ≤ e K n^{|1/p-1/2|} sup_{W_p(S_w)} |f|` for `w ≥ 0`, given a Crouzeix
constant `K ≥ 0` for matrices. -/
theorem weightedShift_hasWBoundFor_const {K : ℝ} (hK : 0 ≤ K) (hC : MatrixCrouzeixConst K)
    {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    HasWBoundFor p (weightedShift n w) (Real.exp 1 * K * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lp_l2_operator_norm_comparison hp.le (aeval (weightedShift n w) f)
    (K := Real.exp 1 * (K * M)) (by positivity)
    (weightedShift_l2_bound_const hK hC hp0 w hw f hM) x
  rw [Fintype.card_fin] at h
  refine OperatorTheoryNotes.UpperOnesGrowthSharp.sum_rpow_le_of_lpN_le hp0 (by positivity) ?_
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ## Two-sided growth for complex weighted shifts -/

/-- **Upper bound for complex weighted shifts.** For every `w : ℕ → ℂ`, `1 < p`, and a Crouzeix
constant `K ≥ 0` for matrices, `‖f(S_w)‖_{p→p} ≤ e K n^{|1/p-1/2|} sup_{W_p(S_w)} |f|`. -/
theorem complexWeightedShift_hasWBoundFor {K : ℝ} (hK : 0 ≤ K) (hC : MatrixCrouzeixConst K)
    {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℂ) :
    HasWBoundFor p (complexWeightedShift n w) (Real.exp 1 * K * (n : ℝ) ^ |1 / p - 1 / 2|) :=
  hasWBoundFor_of_unimodular (u := fun i : Fin n => phaseGauge w i)
    (fun i => norm_phaseGauge w i) (complexWeightedShift_mul_gauge n w)
    (weightedShift_hasWBoundFor_const hK hC hp n (fun j => ‖w j‖) (fun _ => norm_nonneg _))

/-- **Two-sided growth on the class of complex weighted shifts.** Let `1 < p < ∞`, `n ≥ 1`, and
let `K ≥ 0` be a Crouzeix constant for matrices. Then `e K n^{|1/p-1/2|}` is admissible for every
weighted shift with complex weights, and every constant `K'` admissible for all of them satisfies
`n^{|1/p-1/2|} / 2 ≤ K'`. -/
theorem complexWeightedShift_growth_two_sided {K : ℝ} (hK : 0 ≤ K) (hC : MatrixCrouzeixConst K)
    {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∀ w : ℕ → ℂ,
      HasWBoundFor p (complexWeightedShift n w) (Real.exp 1 * K * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K' : ℝ, 0 ≤ K' → (∀ w : ℕ → ℂ, HasWBoundFor p (complexWeightedShift n w) K') →
      (n : ℝ) ^ |1 / p - 1 / 2| / 2 ≤ K' := by
  refine ⟨fun w => complexWeightedShift_hasWBoundFor hK hC hp n w, fun K' hK' h => ?_⟩
  have h1 := h (fun _ => 1)
  rw [complexWeightedShift_one_eq_truncShift] at h1
  have := truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK' h1
  linarith

/-- The two-sided growth for complex weighted shifts with the Crouzeix–Palencia constant:
upper constant `e (1 + √2) n^{|1/p-1/2|}`, lower bound `n^{|1/p-1/2|}/2`. -/
theorem complexWeightedShift_growth_two_sided_unconditional {p : ℝ} (hp : 1 < p) {n : ℕ}
    (hn : 1 ≤ n) :
    (∀ w : ℕ → ℂ, HasWBoundFor p (complexWeightedShift n w)
      (Real.exp 1 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K' : ℝ, 0 ≤ K' → (∀ w : ℕ → ℂ, HasWBoundFor p (complexWeightedShift n w) K') →
      (n : ℝ) ^ |1 / p - 1 / 2| / 2 ≤ K' :=
  complexWeightedShift_growth_two_sided (by positivity) matrixCrouzeixConst_one_add_sqrt_two hp hn

/-! ## `U_n` for all `n` -/

/-- The elementary estimate behind the circle criterion: if `κ = δ + 1/2`, `δ > 0`,
`A ≤ N/2`, `N κ ≤ R` and `m ≤ 2N`, then `A < R` and
`R/(R - A) · (1 + 1/(R - A))^m ≤ κ/δ · e^{2/δ}`. -/
theorem circle_constant_le {R A κ δ N : ℝ} (hN : 1 ≤ N) (hδ : 0 < δ) (hκ : κ = δ + 1 / 2)
    (hA : A ≤ N / 2) (hR : N * κ ≤ R) (m : ℕ) (hm : (m : ℝ) ≤ 2 * N) :
    A < R ∧ 0 ≤ R / (R - A) * (1 + 1 / (R - A)) ^ m ∧
      R / (R - A) * (1 + 1 / (R - A)) ^ m ≤ κ / δ * Real.exp (2 / δ) := by
  have hNκ : N * κ = N * δ + N / 2 := by rw [hκ]; ring
  have hNδ : 0 < N * δ := mul_pos (by linarith) hδ
  have hρ : N * δ ≤ R - A := by linarith
  have hρ0 : 0 < R - A := lt_of_lt_of_le hNδ hρ
  have hR0 : 0 < R := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  refine ⟨by linarith, by positivity, ?_⟩
  have h1 : R / (R - A) ≤ κ / δ := by
    rw [div_le_div_iff₀ hρ0 hδ]
    have e1 : κ * A ≤ κ * (N / 2) := mul_le_mul_of_nonneg_left hA hκ0.le
    have e2 : κ * (R - A) = κ * R - κ * A := by ring
    have e3 : R * δ = R * κ - R / 2 := by rw [hκ]; ring
    nlinarith
  have h2 : (1 + 1 / (R - A)) ^ m ≤ Real.exp (2 / δ) := by
    have e1 : 1 + 1 / (R - A) ≤ Real.exp (1 / (R - A)) := by
      have := Real.add_one_le_exp (1 / (R - A)); linarith
    calc (1 + 1 / (R - A)) ^ m ≤ Real.exp (1 / (R - A)) ^ m :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = Real.exp (m * (1 / (R - A))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 / δ) := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_div_iff₀ hρ0 hδ]
          have := mul_le_mul_of_nonneg_right hm hδ.le
          nlinarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

open OperatorTheoryNotes.UpperOnesGrowthSharp in
/-- **Uniform bound for `U_{2N+1}`** (two blocks of lengths `N` and `N + 1`). For `1 < p < ∞`
with `κ_p > 1/2` (i.e. `p ≠ 2`) and all `N ≥ 1`,
`‖f(U_{2N+1})‖_{p→p} ≤ κ_p/δ · e^{2/δ} · sup_{W_p(U_{2N+1})} |f|`, `δ = κ_p - 1/2`; this is the
constant of `upperOnes_even_hasWBoundFor`. Masses `1 - 1/p` and `1/p` on the blocks give a circle
of centre `(N - 1 + 1/p)/2 ≤ N/2` and radius `κ_p N^{1/p} (N+1)^{1-1/p} ≥ κ_p N` in
`W_p(U_{2N+1})`. -/
theorem upperOnes_odd_hasWBoundFor {p : ℝ} (hp : 1 < p) (hκ : 1 / 2 < kappa p) (N : ℕ)
    (hN : 1 ≤ N) :
    HasWBoundFor p (upperOnes (N + (N + 1)))
      (kappa p / (kappa p - 1 / 2) * Real.exp (2 / (kappa p - 1 / 2))) := by
  have hp0 : 0 < p := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN10 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / p := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - v := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv1 : v < 1 := by rw [hv, div_lt_one hp0]; exact hp
  have hu0 : 0 < u := by rw [hu]; linarith
  have huv : u + v = 1 := by rw [hu]; ring
  have hvp : v * p = 1 := by rw [hv]; field_simp
  have hk : kappa p = u ^ u * v ^ v := by
    unfold kappa; rw [← hv, ← hu]
  have hκ0 : 0 < kappa p := by linarith
  set c₁ : ℝ := (u / N) ^ v with hc₁
  set c₂ : ℝ := (v / ((N : ℝ) + 1)) ^ v with hc₂
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hu0 hN0) _
  have hc₂0 : 0 < c₂ := Real.rpow_pos_of_pos (div_pos hv0 hN10) _
  have hc₁p : c₁ ^ p = u / N := by
    rw [hc₁, ← Real.rpow_mul (div_pos hu0 hN0).le, hvp, Real.rpow_one]
  have hc₂p : c₂ ^ p = v / ((N : ℝ) + 1) := by
    rw [hc₂, ← Real.rpow_mul (div_pos hv0 hN10).le, hvp, Real.rpow_one]
  have hcast : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
  have hnorm : (N : ℝ) * c₁ ^ p + ((N + 1 : ℕ) : ℝ) * c₂ ^ p = 1 := by
    rw [hcast, hc₁p, hc₂p]
    have e1 : (N : ℝ) * (u / N) = u := by field_simp
    have e2 : ((N : ℝ) + 1) * (v / ((N : ℝ) + 1)) = v := by field_simp
    rw [e1, e2, huv]
  have hA : c₁ ^ p * (N.choose 2 : ℝ) + c₂ ^ p * (((N + 1).choose 2 : ℕ) : ℝ) = (N - u) / 2 := by
    rw [hc₁p, hc₂p, Nat.cast_choose_two, Nat.cast_choose_two, hcast,
      show v = 1 - u by linarith]
    field_simp
    ring
  have hc₁pow : c₁ ^ (p - 1) = u ^ u / (N : ℝ) ^ u := by
    rw [hc₁, ← Real.rpow_mul (div_pos hu0 hN0).le,
      show v * (p - 1) = u by rw [hu]; linear_combination hvp, Real.div_rpow hu0.le hN0.le]
  have hc₂eq : c₂ = v ^ v / ((N : ℝ) + 1) ^ v := by
    rw [hc₂, Real.div_rpow hv0.le hN10.le]
  have hNu0 : 0 < (N : ℝ) ^ u := Real.rpow_pos_of_pos hN0 _
  have hN1v0 : 0 < ((N : ℝ) + 1) ^ v := Real.rpow_pos_of_pos hN10 _
  have hb : (N : ℝ) / (N : ℝ) ^ u = (N : ℝ) ^ v := by
    rw [div_eq_iff hNu0.ne', ← Real.rpow_add hN0, add_comm, huv, Real.rpow_one]
  have hb' : ((N : ℝ) + 1) / ((N : ℝ) + 1) ^ v = ((N : ℝ) + 1) ^ u := by
    rw [div_eq_iff hN1v0.ne', ← Real.rpow_add hN10, huv, Real.rpow_one]
  have hNu : (N : ℝ) ^ u ≤ ((N : ℝ) + 1) ^ u :=
    Real.rpow_le_rpow hN0.le (by linarith) hu0.le
  have hRge : (N : ℝ) * kappa p ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) * c₁ ^ (p - 1) * c₂ := by
    have key : (N : ℝ) * ((N : ℝ) + 1) * (u ^ u / (N : ℝ) ^ u) * (v ^ v / ((N : ℝ) + 1) ^ v)
        = (u ^ u * v ^ v) * ((N : ℝ) / (N : ℝ) ^ u) * (((N : ℝ) + 1) / ((N : ℝ) + 1) ^ v) := by
      ring
    rw [hcast, hc₁pow, hc₂eq, key, hb, hb', ← hk]
    calc (N : ℝ) * kappa p = kappa p * ((N : ℝ) ^ v * (N : ℝ) ^ u) := by
          rw [← Real.rpow_add hN0, add_comm, huv, Real.rpow_one]; ring
      _ ≤ kappa p * ((N : ℝ) ^ v * ((N : ℝ) + 1) ^ u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNu (by positivity)) hκ0.le
      _ = _ := by ring
  have hδ : 0 < kappa p - 1 / 2 := by linarith
  have hm : ((N + (N + 1) - 1 : ℕ) : ℝ) ≤ 2 * N := by
    rw [show N + (N + 1) - 1 = 2 * N by omega]; push_cast; exact le_rfl
  obtain ⟨hAR, hK0, hle⟩ := circle_constant_le
    (A := c₁ ^ p * (N.choose 2 : ℝ) + c₂ ^ p * (((N + 1).choose 2 : ℕ) : ℝ))
    (R := (N : ℝ) * ((N + 1 : ℕ) : ℝ) * c₁ ^ (p - 1) * c₂) hNr hδ (by ring)
    (by rw [hA]; linarith) hRge _ hm
  have h := upperOnes_hasWBoundFor_of_blocks hp N (N + 1) hc₁0 hc₂0 hnorm hAR
  exact hasWBoundFor_mono hp0 hK0 hle h

open OperatorTheoryNotes.UpperOnesGrowthSharp in
/-- The bound `‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p-1/2|} sup_{W_p(U_n)} |f|` in the form
`HasWBoundFor` (Crouzeix–Palencia and `W_2(U_n) ⊆ W_p(U_n)`); used here for `n = 1`. -/
theorem upperOnes_hasWBoundFor_crouzeixPalencia {p : ℝ} (hp : 1 < p) (n : ℕ) :
    HasWBoundFor p (upperOnes n) ((1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  refine sum_rpow_le_of_lpN_le hp0 (by positivity) ?_
  have := OperatorTheoryNotes.CrouzeixPalenciaCorollaries.upperOnes_lp_bound_unconditional
    hp n f hM0 hM x
  calc _ ≤ _ := this
    _ = _ := by ring

open OperatorTheoryNotes.UpperOnesGrowthSharp in
/-- **The `ℓ_p` Crouzeix constant of `U_n` is bounded uniformly in all `n ≥ 1`** (`1 < p < ∞`,
`p ≠ 2`), with the explicit constant `max(κ_p/δ · e^{2/δ}, 1 + √2)`, `δ = κ_p - 1/2`. -/
theorem upperOnes_hasWBoundFor_uniform {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    HasWBoundFor p (upperOnes n)
      (max (kappa p / (kappa p - 1 / 2) * Real.exp (2 / (kappa p - 1 / 2))) (1 + √2)) := by
  have hp0 : 0 < p := by linarith
  have hκ := half_lt_kappa hp hp2
  have hδ : 0 < kappa p - 1 / 2 := by linarith
  have hκ0 : 0 < kappa p := by linarith
  have hC₀ : 0 ≤ kappa p / (kappa p - 1 / 2) * Real.exp (2 / (kappa p - 1 / 2)) := by positivity
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hN : 1 ≤ N := by omega
    rw [two_mul]
    exact hasWBoundFor_mono hp0 hC₀ (le_max_left _ _) (upperOnes_even_hasWBoundFor hp hκ N hN)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 := upperOnes_hasWBoundFor_crouzeixPalencia hp 1
      rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
      exact hasWBoundFor_mono hp0 (by positivity) (le_max_right _ _) h1
    · rw [show 2 * N + 1 = N + (N + 1) by ring]
      exact hasWBoundFor_mono hp0 hC₀ (le_max_left _ _) (upperOnes_odd_hasWBoundFor hp hκ N hN)

/-- **`upperOnes_all_n_bounded`.** For `1 < p < ∞`, `p ≠ 2`, there is `C_p > 0` such that
`‖f(U_n)‖_{p→p} ≤ C_p sup_{W_p(U_n)} |f|` for all `n ≥ 1` and all polynomials `f`. -/
theorem upperOnes_all_n_bounded {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → HasWBoundFor p (upperOnes n) C :=
  ⟨_, lt_max_of_lt_right (by positivity), upperOnes_hasWBoundFor_uniform hp hp2⟩

end

end OperatorTheoryNotes.ComplexShiftAndUpperOnesComplete
