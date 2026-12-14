import Mathlib
import OperatorTheoryNotes.WeightedShiftSharpGrowth

/-!
# Bidiagonal matrices `diag(d) + S_w` on `ℓ_p^n`: growth `n^{|1/p - 1/2|}` under a diagonal
oscillation condition

Let `S_w e_j = w_j e_{j+1}` be the weighted shift with weights `w_j ≥ 0`
(`WeightedShiftUniformBound.weightedShift`, a subdiagonal matrix), let `d : ℕ → ℂ`, and put
`T = diag(d_0, …, d_{n-1}) + S_w` (`bidiag n d w`). For a window `j, …, j + k` (`j + k < n`) let
`ρ_{j,k} = (w_j + ⋯ + w_{j+k-1}) / (k + 1)` (`windowMean`).

## Main results

* `pairingN_rotate_diagonal`, `pairingN_rotate_weightedShift`: the phase change
  `x_m ↦ u^m x_m` (`|u| = 1`) keeps the diagonal part of the spatial pairing and multiplies the
  shift part by `ū`. Hence (`circle_subset_spatialRangeN_bidiag`) for every unit vector `x` of
  `ℓ_p^n` the whole circle with centre `⟨diag(d) x, J x⟩` and radius `|⟨S_w x, J x⟩|` lies in
  `W_p(T)`.
* `bidiag_l2_bound`: if `|d_i - d_l| ≤ δ` for all `i, l < n` and `n δ ≤ ρ_{j,k}` for some window,
  then `‖f(T)‖_{2→2} ≤ e² (1 + √2) sup_{W_p(T)} |f|` for every polynomial `f`.
  Proof: take the window of largest `ρ_{j,k} =: R`; its flat vector gives a circle of radius `R`
  in `W_p(T)` centred at a convex combination `c` of the `d_i`, so `|f| ≤ M` on the closed disc
  `|z - c| ≤ R` (maximum modulus). The diagonal similarity `D = diag(simWeight w R')`,
  `R' = R (1 - 1/n)`, satisfies `1 ≤ D ≤ e (n/(n-1))^{n-1} ≤ e²`, commutes with `diag(d)` and
  turns `S_w` into a shift with weights `≤ R'`; so `W_2(D⁻¹ T D)` lies in `|z - c| ≤ δ + R' ≤ R`
  and the Crouzeix–Palencia theorem (`CrouzeixPalenciaGeneral.crouzeixPalenciaBound`) applies.
  Remark (paper level, not formalized): because `W_2(D⁻¹ T D)` lies in a disc, the factor `1 + √2`
  can be replaced by `2` using the Okubo–Ando theorem (Manuscripta Math. 16 (1975) 385–394),
  without Crouzeix–Palencia or the preprint constant `2`. The same applies to
  `LpGrowthClassClosures.truncShift_hasWBoundFor` (`W_2(S_n)` is a disc).
* `bidiag_lp_bound`, `bidiag_hasWBoundFor`: the same with `e² (1 + √2) n^{|1/p - 1/2|}` on
  `ℓ_p^n`, `1 ≤ p` (resp. `1 < p`).
* `bidiag_growth_two_sided`: on the class of these bidiagonal matrices the constant
  `e² (1 + √2) n^{α_p}` is admissible and every admissible constant `K` satisfies
  `n^{α_p} ≤ 2 K`. Its window condition allows one-point windows `k = 0`.
* `bidiag_growth_two_sided_pos_window`: the same two-sided statement for `n ≥ 2` on the
  subclass with a window of positive length (`PosWindow`: `1 ≤ k`, `j + k < n`); the lower
  bound is again witnessed by the truncated shift `S_n` (window `j = 0`, `k = 1`).
* Corollaries: `bidiag_hasWBoundFor_const` (constant diagonal, all weights),
  `bidiag_hasWBoundFor_of_weight` (`2 n |d_i - d_l| ≤ w_j` for one weight `w_j`),
  `bidiag_hasWBoundFor_unit_weights` (unit weights, `|d_i - d_l| ≤ 1/(2n)`) and the concrete
  instance `example_bidiag_three` with a non-constant diagonal.

## Scope

The oscillation condition `n · max |d_i - d_l| ≤ max ρ_{j,k}` is a genuine restriction: for a
non-constant diagonal and weights that are small compared with `max |d_i - d_l| · n` the theorem
says nothing. Whether `‖f(T)‖_{p→p} ≤ C_p n^{α_p} sup_{W_p(T)} |f|` holds for all bidiagonal
matrices (and, more generally, Question 4.18 of Müller–Tomilov) is not addressed here.
-/

open Real Complex Set Polynomial
open scoped ComplexConjugate

namespace OperatorTheoryNotes.BidiagonalLpGrowth

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.WeightedShiftUniformBound
open OperatorTheoryNotes.WeightedShiftSharpGrowth

noncomputable section

/-- The bidiagonal matrix `diag(d_0, …, d_{n-1}) + S_w`. -/
def bidiag (n : ℕ) (d : ℕ → ℂ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => d i) + weightedShift n w

/-! ### The spatial pairing of `diag(d) + S_w` -/

theorem pairingN_add {ι : Type} [Fintype ι] (p : ℝ) (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN p (A + B) x = pairingN p A x + pairingN p B x := by
  unfold pairingN
  rw [Matrix.add_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

theorem pairingN_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 0 < p)
    (d : ι → ℂ) (x : ι → ℂ) :
    pairingN p (Matrix.diagonal d) x = ∑ j, d j * ((‖x j‖ ^ p : ℝ) : ℂ) := by
  unfold pairingN
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal, ← mul_dualC hp (x j)]
  unfold dualC
  ring

/-- The phase change `x_m ↦ u^m x_m`. -/
def rotate {n : ℕ} (u : ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun m => x m * u ^ (m : ℕ)

lemma norm_rotate {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (x : Fin n → ℂ) (m : Fin n) :
    ‖rotate u x m‖ = ‖x m‖ := by
  simp [rotate, norm_pow, hu]

theorem pairingN_rotate_diagonal {n : ℕ} {p : ℝ} (hp : 0 < p) {u : ℂ} (hu : ‖u‖ = 1)
    (d : Fin n → ℂ) (x : Fin n → ℂ) :
    pairingN p (Matrix.diagonal d) (rotate u x) = pairingN p (Matrix.diagonal d) x := by
  rw [pairingN_diagonal hp, pairingN_diagonal hp]
  simp_rw [norm_rotate hu]

theorem pairingN_rotate_weightedShift {n : ℕ} (p : ℝ) (w : ℕ → ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    (x : Fin n → ℂ) :
    pairingN p (weightedShift n w) (rotate u x) = conj u * pairingN p (weightedShift n w) x := by
  have huu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  unfold pairingN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_rotate hu]
  simp only [weightedShift, Matrix.of_apply, rotate, map_mul, map_pow]
  split_ifs with h
  · have hj : (j : ℕ) = k + 1 := h
    rw [hj, pow_succ (conj u)]
    have hk : u ^ (k : ℕ) * conj u ^ (k : ℕ) = 1 := by rw [← mul_pow, huu, one_pow]
    linear_combination ((w k : ℂ) * x k * conj (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ) * conj u) * hk
  · ring

lemma sum_rotate_rpow {n : ℕ} {p : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (x : Fin n → ℂ) :
    ∑ j, ‖rotate u x j‖ ^ p = ∑ j, ‖x j‖ ^ p := by
  simp_rw [norm_rotate hu]

/-- **Circles in `W_p(diag(d) + S_w)`.** For every unit vector `x` of `ℓ_p^n` and `|v| = 1`,
`⟨diag(d) x, J x⟩ + v ⟨S_w x, J x⟩ ∈ W_p(T)`. -/
theorem circle_subset_spatialRangeN_bidiag {n : ℕ} {p : ℝ} (hp : 0 < p) (d : ℕ → ℂ)
    (w : ℕ → ℝ) {x : Fin n → ℂ} (hx : ∑ j, ‖x j‖ ^ p = 1) {v : ℂ} (hv : ‖v‖ = 1) :
    pairingN p (Matrix.diagonal (fun i : Fin n => d i)) x + v * pairingN p (weightedShift n w) x
      ∈ spatialRangeN p (bidiag n d w) := by
  have hcv : ‖conj v‖ = 1 := by rw [Complex.norm_conj, hv]
  refine ⟨rotate (conj v) x, by rw [sum_rotate_rpow hcv]; exact hx, ?_⟩
  rw [bidiag, pairingN_add, pairingN_rotate_diagonal hp hcv, pairingN_rotate_weightedShift p w hcv,
    Complex.conj_conj]

/-! ### Convex combinations of the diagonal -/

lemma norm_sum_mul_sub_le {ι : Type} [Fintype ι] (d : ι → ℂ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hμ1 : ∑ i, μ i = 1) (c : ℂ) {δ : ℝ} (hd : ∀ i, ‖d i - c‖ ≤ δ) :
    ‖∑ i, d i * (μ i : ℂ) - c‖ ≤ δ := by
  have hc : c = ∑ i, c * (μ i : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hμ1, Complex.ofReal_one, mul_one]
  rw [hc, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (d i * (μ i : ℂ) - c * (μ i : ℂ))‖ ≤ ∑ i, ‖d i * (μ i : ℂ) - c * (μ i : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ i, ‖d i - c‖ * μ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ i)]
    _ ≤ ∑ i, δ * μ i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (hμ i)
    _ = δ := by rw [← Finset.mul_sum, hμ1, mul_one]

/-! ### Maximum modulus on a disc with arbitrary centre -/

theorem norm_eval_le_of_sphere {f : ℂ[X]} {c : ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ Metric.sphere c R, ‖f.eval z‖ ≤ M) {z : ℂ} (hz : ‖z - c‖ ≤ R) :
    ‖f.eval z‖ ≤ M := by
  have h := norm_eval_le_of_norm_le (f := f.comp (X + C c)) hR (fun u hu => by
      rw [eval_comp]
      refine hf _ ?_
      simpa [mem_sphere_iff_norm] using hu) hz
  rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] at h

/-! ### The `ℓ_2` estimate for a similar matrix with small weights -/

/-- If `|d_i - c| ≤ ρ` and `0 ≤ w'_j ≤ R'`, then `W_2(diag(d) + S_{w'})` lies in the closed disc
`|z - c| ≤ ρ + R'`. -/
theorem norm_sub_le_of_mem_spatialRangeN_two_bidiag {n : ℕ} (d : ℕ → ℂ) {w' : ℕ → ℝ}
    (hw' : ∀ i, 0 ≤ w' i) {R' : ℝ} (hR'0 : 0 ≤ R') (hR' : ∀ j, j + 1 < n → w' j ≤ R') {c : ℂ}
    {ρ : ℝ} (hdc : ∀ i : Fin n, ‖d i - c‖ ≤ ρ) {z : ℂ}
    (hz : z ∈ spatialRangeN 2 (bidiag n d w')) : ‖z - c‖ ≤ ρ + R' := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [bidiag, pairingN_add, pairingN_diagonal (by norm_num)]
  have h1 : ‖(∑ j : Fin n, d j * ((‖x j‖ ^ (2 : ℝ) : ℝ) : ℂ)) - c‖ ≤ ρ :=
    norm_sum_mul_sub_le (fun i : Fin n => d i) (fun i => ‖x i‖ ^ (2 : ℝ))
      (fun i => by positivity) hx c hdc
  have h2 := norm_le_of_mem_spatialRangeN_two hw' hR'0 hR' ⟨x, hx, rfl⟩
  set s := ∑ j : Fin n, d j * ((‖x j‖ ^ (2 : ℝ) : ℝ) : ℂ) with hs
  have hsplit : s + pairingN 2 (weightedShift n w') x - c
      = (s - c) + pairingN 2 (weightedShift n w') x := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Crouzeix–Palencia for `diag(d) + S_{w'}` with `|d_i - c| ≤ ρ`, `0 ≤ w'_j ≤ R'` and
`|f| ≤ M` on the disc `|z - c| ≤ ρ + R'`. -/
theorem l2_bound_of_small_bidiag {n : ℕ} (d : ℕ → ℂ) {w' : ℕ → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    {R' : ℝ} (hR'0 : 0 ≤ R') (hR' : ∀ j, j + 1 < n → w' j ≤ R') {c : ℂ} {ρ : ℝ}
    (hdc : ∀ i : Fin n, ‖d i - c‖ ≤ ρ) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z, ‖z - c‖ ≤ ρ + R' → ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (bidiag n d w') f).mulVec y) ≤ (1 + √2) * M * lpN 2 y :=
  OperatorTheoryNotes.CrouzeixPalenciaGeneral.crouzeixPalenciaBound _ f M
    (fun _ hz => hf _ (norm_sub_le_of_mem_spatialRangeN_two_bidiag d hw' hR'0 hR' hdc hz)) y

/-! ### The diagonal similarity -/

theorem bidiag_mul_diagonal (n : ℕ) (d : ℕ → ℂ) (w : ℕ → ℝ) (R : ℝ) :
    bidiag n d w * Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
      = Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
        * bidiag n d (simShiftWeight w R) := by
  rw [bidiag, bidiag, Matrix.add_mul, Matrix.mul_add, weightedShift_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  ring

theorem aeval_bidiag_mul_diagonal (n : ℕ) (d : ℕ → ℂ) (w : ℕ → ℝ) (R : ℝ) (f : ℂ[X]) :
    aeval (bidiag n d w) f * Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
      = Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ))
        * aeval (bidiag n d (simShiftWeight w R)) f := by
  have hsc : SemiconjBy (Matrix.diagonal (fun i : Fin n => (simWeight w R i : ℂ)))
      (bidiag n d (simShiftWeight w R)) (bidiag n d w) :=
    (bidiag_mul_diagonal n d w R).symm
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, add_mul, mul_add, hf, hg]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Matrix.mul_assoc, ← (hsc.pow_right k).eq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Algebra.commutes]

/-! ### The window of largest mean -/

theorem exists_max_window {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℝ) :
    ∃ j₀ k₀, j₀ + k₀ < n ∧ ∀ j k, j + k < n → windowMean w j k ≤ windowMean w j₀ k₀ := by
  set T := (Finset.range n ×ˢ Finset.range n).filter (fun jk : ℕ × ℕ => jk.1 + jk.2 < n)
    with hT
  have hTne : T.Nonempty := ⟨(0, 0), by simp [hT]; omega⟩
  obtain ⟨jk, hjkT, hmax⟩ := Finset.exists_max_image T (fun jk => windowMean w jk.1 jk.2) hTne
  refine ⟨jk.1, jk.2, (Finset.mem_filter.1 hjkT).2, fun j k hjk => hmax (j, k) ?_⟩
  simp [hT]; omega

/-- `(n/(n-1))^k ≤ e` for `k < n`, written as `R^k ≤ e R'^k` with `R' = R (1 - 1/n)`. -/
lemma pow_le_exp_mul_pow_shrink {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {R : ℝ} (hR : 0 ≤ R) :
    R ^ k ≤ Real.exp 1 * (R * (1 - 1 / (n : ℝ))) ^ k := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hnR : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb := OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth.one_add_inv_pow_le_exp_one
    hn1 (j := k) (by omega)
  rw [hnR, show (n : ℝ) - 1 + 1 = n by ring] at hb
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : R * (1 - 1 / (n : ℝ)) = R * (((n : ℝ) - 1) / n) := by field_simp
  rw [hfac, mul_pow, div_pow]
  have hq : (0 : ℝ) < ((n : ℝ) - 1) ^ k := pow_pos hpos k
  have hq' : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn0 k
  rw [div_pow] at hb
  rw [div_le_iff₀ (pow_pos hpos k)] at hb
  calc R ^ k = R ^ k * ((n : ℝ) ^ k / (n : ℝ) ^ k) := by rw [div_self hq'.ne', mul_one]
    _ ≤ R ^ k * (Real.exp 1 * ((n : ℝ) - 1) ^ k / (n : ℝ) ^ k) := by
        gcongr
    _ = Real.exp 1 * (R ^ k * (((n : ℝ) - 1) ^ k / (n : ℝ) ^ k)) := by ring

/-! ### Main bounds -/

/-- **`ℓ_2` bound for `diag(d) + S_w`.** Let `w ≥ 0`, `|d_i - d_l| ≤ δ` for `i, l < n`, and
`n δ ≤ ρ_{j,k}` for some window `j + k < n`. If `|f| ≤ M` on `W_p(T)` (`0 < p`), then
`‖f(T) y‖_2 ≤ e² (1 + √2) M ‖y‖_2`. -/
theorem bidiag_l2_bound {p : ℝ} (hp : 0 < p) {n : ℕ} (d : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i l : Fin n, ‖d i - d l‖ ≤ δ)
    (hwin : ∃ j k, j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k)
    (f : ℂ[X]) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p (bidiag n d w), ‖f.eval z‖ ≤ M)
    (y : Fin n → ℂ) :
    lpN 2 ((aeval (bidiag n d w) f).mulVec y) ≤ Real.exp 1 ^ 2 * ((1 + √2) * M) * lpN 2 y := by
  obtain ⟨j₁, k₁, hjk₁, hδw⟩ := hwin
  have hn : 1 ≤ n := by omega
  obtain ⟨j₀, k₀, hjk₀, hmax⟩ := exists_max_window hn w
  set R := windowMean w j₀ k₀ with hRdef
  have hR0 : 0 ≤ R := windowMean_nonneg hw _ _
  -- the flat vector of the best window
  obtain ⟨x, hx, hxR⟩ := windowMean_smul_mem_spatialRangeN hp n w hjk₀ (v := 1) (by simp)
  rw [mul_one, ← hRdef] at hxR
  set c := pairingN p (Matrix.diagonal (fun i : Fin n => d i)) x with hc
  have hcirc : ∀ z ∈ Metric.sphere c R, ‖f.eval z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    rcases eq_or_lt_of_le hR0 with h0 | h0
    · have hzc : z = c := by
        rw [← sub_eq_zero, ← norm_eq_zero, hz, ← h0]
      have hmem := circle_subset_spatialRangeN_bidiag hp d w hx (v := 1) (by simp)
      rw [← hxR, ← h0] at hmem
      simpa [hzc, hc] using hM _ hmem
    · have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have hv : ‖(z - c) / R‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0, hz, div_self h0.ne']
      have hmem := circle_subset_spatialRangeN_bidiag hp d w hx hv
      rw [← hxR, div_mul_cancel₀ _ hRc, ← hc, add_sub_cancel] at hmem
      exact hM _ hmem
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hcirc (c + R) (by simp [abs_of_nonneg hR0]))
  -- the diagonal entries are within `δ` of the centre
  have hcen : c = ∑ i : Fin n, d i * ((‖x i‖ ^ p : ℝ) : ℂ) := by
    rw [hc, pairingN_diagonal hp]
  have hdc : ∀ i : Fin n, ‖d i - c‖ ≤ δ := by
    intro i
    have h := norm_sum_mul_sub_le (fun l : Fin n => d l) (fun l => ‖x l‖ ^ p)
      (fun l => by positivity) hx (d i) (fun l => hδ l i)
    rw [← hcen, norm_sub_rev] at h
    exact h
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hnδ : (n : ℝ) * δ ≤ R := hδw.trans (hmax j₁ k₁ hjk₁)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hy0 := lpN_nonneg 2 y
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · -- `R = 0`: the weights vanish and the diagonal is constant
    have hw0 : ∀ j, j + 1 < n → w j ≤ 0 := fun j hj => by
      have h1 := hmax j 1 hj
      rw [← h0] at h1
      have : windowMean w j 1 = w j / 2 := by simp [windowMean]; ring
      linarith [hw j]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ' : δ ≤ 0 := by
      rw [← h0] at hnδ
      nlinarith
    have h := l2_bound_of_small_bidiag d hw le_rfl hw0 hdc f
      (fun z hz => norm_eval_le_of_sphere hR0 hcirc (by linarith)) y
    calc _ ≤ (1 + √2) * M * lpN 2 y := h
      _ = 1 * ((1 + √2) * M) * lpN 2 y := by ring
      _ ≤ Real.exp 1 ^ 2 * ((1 + √2) * M) * lpN 2 y := by
          gcongr; nlinarith
  · -- `R > 0`: then `n ≥ 2`
    have hk₀ : k₀ ≠ 0 := by
      intro hk
      rw [hRdef, hk] at h0
      simp [windowMean] at h0
    have hn2 : 2 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set R' := R * (1 - 1 / (n : ℝ)) with hR'def
    have hR'pos : 0 < R' := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
      exact mul_pos h0 (by linarith)
    have hR'R : δ + R' ≤ R := by
      have : δ ≤ R / n := by rw [le_div_iff₀ hnpos]; linarith
      rw [hR'def]
      have : R * (1 - 1 / (n : ℝ)) = R - R / n := by ring
      linarith
    -- window products versus `R'`
    have hP : ∀ j k, j + k < n → windowProd w j k ≤ Real.exp 1 * (Real.exp 1 * R' ^ k) := by
      intro j k hjk
      calc windowProd w j k ≤ Real.exp 1 * windowMean w j k ^ k :=
            windowProd_le_exp_mul_windowMean_pow hw j k
        _ ≤ Real.exp 1 * R ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (windowMean_nonneg hw j k) (hmax j k hjk) k)
              (Real.exp_pos 1).le
        _ ≤ Real.exp 1 * (Real.exp 1 * R' ^ k) :=
            mul_le_mul_of_nonneg_left (pow_le_exp_mul_pow_shrink hn2 (by omega) hR0)
              (Real.exp_pos 1).le
    have hsim_le : ∀ i : Fin n, simWeight w R' i ≤ Real.exp 1 ^ 2 := by
      intro i
      obtain ⟨k, hk, hd⟩ := simWeight_eq_windowProd_div w R' i
      rw [hd, div_le_iff₀ (pow_pos hR'pos k)]
      have := hP ((i : ℕ) - k) k (by omega)
      nlinarith [pow_pos hR'pos k]
    set D : Fin n → ℂ := fun i => (simWeight w R' i : ℂ) with hD
    set u : Fin n → ℂ := fun i => (D i)⁻¹ * y i with hu
    have hDu : (Matrix.diagonal D).mulVec u = y := by
      funext i
      rw [Matrix.mulVec_diagonal, hu, hD]
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (simWeight_pos w R' i).ne'), one_mul]
    have hrep : (aeval (bidiag n d w) f).mulVec y
        = fun i => D i * ((aeval (bidiag n d (simShiftWeight w R')) f).mulVec u) i := by
      rw [← hDu, Matrix.mulVec_mulVec, aeval_bidiag_mul_diagonal, ← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
    have hd_le : ∀ i, ‖D i‖ ≤ Real.exp 1 ^ 2 := fun i => by
      rw [hD]; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R' i).le]
      exact hsim_le i
    have hdinv_le : ∀ i, ‖(D i)⁻¹‖ ≤ 1 := fun i => by
      rw [hD]; dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R' i).le]
      exact inv_le_one_of_one_le₀ (one_le_simWeight w R' i)
    have hCP := l2_bound_of_small_bidiag d (simShiftWeight_nonneg hw R') hR'pos.le
      (fun j _ => simShiftWeight_le hR'pos j) hdc f
      (fun z hz => norm_eval_le_of_sphere hR0 hcirc (hz.trans hR'R)) u
    have hu_le : lpN 2 u ≤ lpN 2 y := by
      have := lpN_mul_le (p := 2) (by norm_num) (fun i => (D i)⁻¹) y zero_le_one hdinv_le
      rw [one_mul] at this; exact this
    rw [hrep]
    calc lpN 2 (fun i => D i * ((aeval (bidiag n d (simShiftWeight w R')) f).mulVec u) i)
        ≤ Real.exp 1 ^ 2 * lpN 2 ((aeval (bidiag n d (simShiftWeight w R')) f).mulVec u) :=
          lpN_mul_le (by norm_num) D _ (by positivity) hd_le
      _ ≤ Real.exp 1 ^ 2 * ((1 + √2) * M * lpN 2 u) :=
          mul_le_mul_of_nonneg_left hCP (by positivity)
      _ ≤ Real.exp 1 ^ 2 * ((1 + √2) * M * lpN 2 y) := by gcongr
      _ = Real.exp 1 ^ 2 * ((1 + √2) * M) * lpN 2 y := by ring

/-- **`ℓ_p` bound with growth `n^{|1/p - 1/2|}`** under the oscillation condition. -/
theorem bidiag_lp_bound {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (d : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i l : Fin n, ‖d i - d l‖ ≤ δ)
    (hwin : ∃ j k, j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p (bidiag n d w), ‖f.eval z‖ ≤ M)
    (x : Fin n → ℂ) :
    lpN p ((aeval (bidiag n d w) f).mulVec x)
      ≤ Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  have h := lp_l2_operator_norm_comparison hp (aeval (bidiag n d w) f)
    (K := Real.exp 1 ^ 2 * ((1 + √2) * M)) (by positivity)
    (bidiag_l2_bound hp0 d w hw hδ hwin f hM) x
  rw [Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The same bound in the `p`-th power form `HasWBoundFor`. -/
theorem bidiag_hasWBoundFor {p : ℝ} (hp : 1 < p) {n : ℕ} (d : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : ∀ i l : Fin n, ‖d i - d l‖ ≤ δ)
    (hwin : ∃ j k, j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k) :
    HasWBoundFor p (bidiag n d w) (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := bidiag_lp_bound hp.le d w hw hδ hwin f hM0 hM x
  have hK : 0 ≤ Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2| * M := by positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le
  have hS : ∀ y : Fin n → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow
  exact hpow

/-! ### Corollaries -/

/-- Constant diagonal, arbitrary nonnegative weights. -/
theorem bidiag_hasWBoundFor_const {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) (a : ℂ)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    HasWBoundFor p (bidiag n (fun _ => a) w)
      (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) :=
  bidiag_hasWBoundFor hp _ w hw (δ := 0) (fun i l => by simp)
    ⟨0, 0, by omega, by rw [mul_zero]; exact windowMean_nonneg hw 0 0⟩

/-- A single weight controls the oscillation: `2 n |d_i - d_l| ≤ w_j` for some `j + 1 < n`. -/
theorem bidiag_hasWBoundFor_of_weight {p : ℝ} (hp : 1 < p) {n : ℕ} (d : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) {j : ℕ} (hj : j + 1 < n)
    (hδ : ∀ i l : Fin n, 2 * (n : ℝ) * ‖d i - d l‖ ≤ w j) :
    HasWBoundFor p (bidiag n d w) (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine bidiag_hasWBoundFor hp d w hw (δ := w j / (2 * n)) (fun i l => ?_) ⟨j, 1, hj, ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_comm]; exact hδ i l
  · have : windowMean w j 1 = w j / 2 := by simp [windowMean]; ring
    rw [this]
    field_simp
    rfl

/-- Unit weights and diagonal oscillation at most `1 / (2n)`. -/
theorem bidiag_hasWBoundFor_unit_weights {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n)
    (d : ℕ → ℂ) (hδ : ∀ i l : Fin n, ‖d i - d l‖ ≤ 1 / (2 * n)) :
    HasWBoundFor p (bidiag n d (fun _ => 1))
      (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine bidiag_hasWBoundFor_of_weight hp d _ (fun _ => zero_le_one) (j := 0) (by omega)
    (fun i l => ?_)
  have h := hδ i l
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- **Two-sided growth on the class.** For `1 < p` and `n ≥ 1`, the constant
`e² (1 + √2) n^{α_p}` is admissible for every `diag(d) + S_w` with `w ≥ 0` satisfying the
oscillation condition, and any constant admissible for all of them satisfies
`n^{α_p} ≤ 2 K`. -/
theorem bidiag_growth_two_sided {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (∀ (d : ℕ → ℂ) (w : ℕ → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∀ i l : Fin n, ‖d i - d l‖ ≤ δ) →
      (∃ j k, j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k) →
      HasWBoundFor p (bidiag n d w) (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K : ℝ, 0 ≤ K →
      (∀ (d : ℕ → ℂ) (w : ℕ → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∀ i l : Fin n, ‖d i - d l‖ ≤ δ) →
        (∃ j k, j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k) → HasWBoundFor p (bidiag n d w) K) →
      (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  refine ⟨fun d w δ hw hδ hwin => bidiag_hasWBoundFor hp d w hw hδ hwin, fun K hK h => ?_⟩
  have h1 := h (fun _ => 0) (fun _ => 1) 0 (fun _ => zero_le_one) (fun i l => by simp)
    ⟨0, 0, by omega, by rw [mul_zero]; exact windowMean_nonneg (fun _ => zero_le_one) 0 0⟩
  have hT : bidiag n (fun _ => 0) (fun _ => 1) = truncShift n := by
    rw [bidiag, ← weightedShift_one_eq_truncShift]
    simp
  rw [hT] at h1
  exact truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h1

/-- The **positive-length window condition** for `diag(d) + S_w` on `ℓ_p^n`: some window
`j, …, j + k` of positive length (`1 ≤ k`, `j + k < n`, so it contains at least one weight)
has mean `ρ_{j,k} ≥ n δ`. It can only hold for `n ≥ 2`, and it excludes the degenerate
one-point windows `k = 0` (with `ρ_{j,0} = 0`) used in `bidiag_growth_two_sided`. -/
def PosWindow (n : ℕ) (w : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ j k, 1 ≤ k ∧ j + k < n ∧ (n : ℝ) * δ ≤ windowMean w j k

/-- A positive-length window forces `n ≥ 2`. -/
theorem two_le_of_posWindow {n : ℕ} {w : ℕ → ℝ} {δ : ℝ} (h : PosWindow n w δ) : 2 ≤ n := by
  obtain ⟨j, k, hk, hjk, -⟩ := h
  omega

/-- **Two-sided growth on the class with a positive-length window.** For `1 < p` and `n ≥ 2`,
the constant `e² (1 + √2) n^{α_p}` is admissible for every `diag(d) + S_w` with `w ≥ 0`,
`|d_i - d_l| ≤ δ` and a window of positive length `1 ≤ k`, `j + k < n`, with `n δ ≤ ρ_{j,k}`;
and every constant `K ≥ 0` admissible for all of them satisfies `n^{α_p} ≤ 2 K`. The lower
bound is witnessed by the truncated shift `S_n` itself (`d = 0`, `w = 1`, window `j = 0`,
`k = 1`, `ρ_{0,1} = 1/2 ≥ n · 0`). -/
theorem bidiag_growth_two_sided_pos_window {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (∀ (d : ℕ → ℂ) (w : ℕ → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∀ i l : Fin n, ‖d i - d l‖ ≤ δ) →
      PosWindow n w δ →
      HasWBoundFor p (bidiag n d w) (Real.exp 1 ^ 2 * (1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|)) ∧
    ∀ K : ℝ, 0 ≤ K →
      (∀ (d : ℕ → ℂ) (w : ℕ → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∀ i l : Fin n, ‖d i - d l‖ ≤ δ) →
        PosWindow n w δ → HasWBoundFor p (bidiag n d w) K) →
      (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  refine ⟨fun d w δ hw hδ hwin => ?_, fun K hK h => ?_⟩
  · obtain ⟨j, k, -, hjk, hρ⟩ := hwin
    exact bidiag_hasWBoundFor hp d w hw hδ ⟨j, k, hjk, hρ⟩
  · have hwin : PosWindow n (fun _ => 1) 0 := by
      refine ⟨0, 1, le_rfl, by omega, ?_⟩
      rw [mul_zero]
      exact windowMean_nonneg (fun _ => zero_le_one) 0 1
    have h1 := h (fun _ => 0) (fun _ => 1) 0 (fun _ => zero_le_one) (fun i l => by simp) hwin
    have hT : bidiag n (fun _ => 0) (fun _ => 1) = truncShift n := by
      rw [bidiag, ← weightedShift_one_eq_truncShift]
      simp
    rw [hT] at h1
    exact truncShift_crouzeix_ge_half_n_pow_alpha hp (by omega) hK h1

/-- A concrete instance with a non-constant diagonal: `n = 3`, unit weights,
`d = (0, 1/6, 0)`. -/
theorem example_bidiag_three {p : ℝ} (hp : 1 < p) :
    HasWBoundFor p (bidiag 3 (fun i => if i = 1 then (1 / 6 : ℂ) else 0) (fun _ => 1))
      (Real.exp 1 ^ 2 * (1 + √2) * (3 : ℝ) ^ |1 / p - 1 / 2|) := by
  have h := bidiag_hasWBoundFor_unit_weights hp (n := 3) (by norm_num)
    (fun i => if i = 1 then (1 / 6 : ℂ) else 0) (fun i l => by
      fin_cases i <;> fin_cases l <;> norm_num)
  simpa using h

end

end OperatorTheoryNotes.BidiagonalLpGrowth
