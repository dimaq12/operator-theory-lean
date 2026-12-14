import Mathlib
import OperatorTheoryNotes.LpTwoCrouzeixFiniteness

/-!
# Hilbert-space transfer and structural classes for the `ℓ_p^n` Crouzeix problem

Let `1 < p < ∞`, `α_p = |1/p - 1/2|`, and let `W_p(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` be the spatial
numerical range of `T ∈ M_n(ℂ)` acting on `ℓ_p^n` (`spatialRangeN`). V. Müller and Y. Tomilov
(arXiv:2606.22693, Question 4.18) ask whether
`C^W_{n,p} = sup_T sup_f ‖f(T)‖_{p→p} / sup_{W_p(T)} |f| ≤ C'_p n^{α_p}` for all `n`
(and the weaker version with the algebra numerical range `V(T) ⊇ W_p(T)`). Here the supremum is
over *all* matrices `T`; by Proposition 4.17 of that paper `C^W_{n,p} ≥ c n^{α_p}`.

This module proves bounds of the form `‖f(T)‖_{p→p} ≤ K sup_{W_p(T)} |f|` for restricted classes
of matrices. None of them bounds `C^W_{n,p}` itself, so Question 4.18 remains open.

Main statements (all machine-checked):

* `spectrum_subset_spatialRangeN`: `σ(T) ⊆ W_p(T)` for every square matrix and `p > 0`.
* `l2_opNorm_aeval_le_of_normal`, `normal_crouzeix_upper`: if `T` is normal (`T* T = T T*`)
  then `‖f(T)‖_{p→p} ≤ n^{α_p} sup_{W_p(T)} |f|`, `n = card ι`;
  `circulant_crouzeix_upper`: the same for every circulant matrix on `ℓ_p(G)`, `G` a finite
  abelian group (this generalises Proposition 4.17, upper half, from the cyclic shift).
  The constant grows with `n`; for the shift it is sharp up to a factor `2`
  (`cyclicShift_crouzeix_ge_half_n_pow_alpha`).
* `aeval_conj`, `diagonalizable_crouzeix_upper`: if `T = S diag(d) S⁻¹` with
  `‖S‖_{p→p} ≤ a`, `‖S⁻¹‖_{p→p} ≤ b`, then `‖f(T)‖_{p→p} ≤ a b sup_{W_p(T)} |f|`
  (eigenvalues lie in `W_p(T)`); the constant `a b ≥ κ_p(S)` is not uniform.
* `l2wN`, `l2wN_sq`: the weighted Hilbert norm `‖y‖_{2,w} = (∑ w_j |y_j|²)^{1/2}`;
  `weighted_l2_transfer`: if `lo ≤ w_j ≤ hi` and `‖B y‖_{2,w} ≤ K ‖y‖_{2,w}`, then
  `‖B‖_{p→p} ≤ (hi/lo)^{1/2} n^{α_p} K`;
  `weighted_crouzeix_transfer`: a Crouzeix-type estimate in `ℓ_2(w)` against `sup_{W_p(T)} |f|`
  transfers to `ℓ_p` with the factor `(hi/lo)^{1/2} n^{α_p}`;
  `weighted_normal_crouzeix`: if `D_w T D_w⁻¹` is normal (`D_w = diag(w^{1/2})`), then
  `‖f(T)‖_{p→p} ≤ (hi/lo)^{1/2} n^{α_p} sup_{W_p(T)} |f|`.
  `lpN_const_one`: `‖𝟙‖_u = n^{1/u}`; with `‖e_j‖_u = 1` this shows that the factor
  `n^{α_p}` in the uniform-weight case cannot be improved for the identity maps.
* `spatialRangeN_block_subset`: for a block-diagonal matrix `⊕_k T_k` on
  `ℓ_p(Σ_k ι_k)` one has `W_p(T_k) ⊆ W_p(⊕_k T_k)`;
  `blockDiagonal'_hasWBoundFor`: a Crouzeix-type estimate with constant `C` for every block
  passes to the block sum with the same `C`;
  `blockSum_one_two_crouzeix`: every block-diagonal matrix with blocks of size `1` and `2`
  satisfies `‖f(T)‖_{p→p} ≤ 65 sup_{W_p(T)} |f|`, uniformly in the number of blocks and in `p`
  (from `hasWBound_two`).

Open: Question 4.18 itself (the growth of `C^W_{n,p}` or `C^V_{n,p}` over all `T`). Finiteness of
`C^W_{n,p}` for every `n` is proved in `LpSpatialRangeAllDimComplete`. The weighted transfer would settle Question 4.18
for a class only under the additional hypothesis that a Hilbert-space estimate in `ℓ_2(w)` with
`hi/lo` bounded is available against `sup_{W_p(T)} |f|`; the inclusion
`W_2(D_w T D_w⁻¹) ⊆ W_p(T)` needed to use the Crouzeix–Palencia theorem this way fails in
general and is not claimed here.
-/

open Real Complex Set Polynomial

namespace OperatorTheoryNotes.LpWeightedCrouzeixTransfer

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.LpTwoCrouzeixFiniteness

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-! ## Norm bookkeeping -/

lemma sum_rpow_eq_lpN_rpow {p : ℝ} (hp : 0 < p) (y : ι → ℂ) :
    ∑ j, ‖y j‖ ^ p = lpN p y ^ p := by
  unfold lpN
  rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The operator-norm inequality `‖y‖_p ≤ K ‖x‖_p` in `p`-th power form. -/
theorem lpN_le_iff_sum_rpow {p : ℝ} (hp : 0 < p) {y x : ι → ℂ} {K : ℝ} (hK : 0 ≤ K) :
    lpN p y ≤ K * lpN p x ↔ ∑ j, ‖y j‖ ^ p ≤ K ^ p * ∑ j, ‖x j‖ ^ p := by
  rw [sum_rpow_eq_lpN_rpow hp, sum_rpow_eq_lpN_rpow hp, ← Real.mul_rpow hK (lpN_nonneg _ _)]
  exact (Real.rpow_le_rpow_iff (lpN_nonneg _ _) (mul_nonneg hK (lpN_nonneg _ _)) hp).symm

/-- `‖diag(c) y‖_p ≤ max_j |c_j| ‖y‖_p`. -/
theorem lpN_diagonal_mulVec_le {p : ℝ} (hp : 0 < p) (c : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hc : ∀ j, ‖c j‖ ≤ C) (y : ι → ℂ) :
    lpN p ((Matrix.diagonal c).mulVec y) ≤ C * lpN p y := by
  rw [lpN_le_iff_sum_rpow hp hC0, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hc j) hp.le)
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖𝟙‖_u = n^{1/u}` for the constant vector `𝟙`. -/
theorem lpN_const_one (u : ℝ) :
    lpN u (fun _ : ι => (1 : ℂ)) = (Fintype.card ι : ℝ) ^ (1 / u) := by
  simp [lpN, Finset.card_univ]

theorem HasWBoundFor.mono {p : ℝ} (hp : 0 < p) {T : Matrix ι ι ℂ} {C C' : ℝ}
    (h : HasWBoundFor p T C) (hC : 0 ≤ C) (hCC : C ≤ C') : HasWBoundFor p T C' := by
  intro f M hM0 hM x
  refine (h f M hM0 hM x).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _))
  exact Real.rpow_le_rpow (mul_nonneg hC hM0) (mul_le_mul_of_nonneg_right hCC hM0) hp.le

theorem HasWBound.mono {p : ℝ} (hp : 0 < p) {C C' : ℝ} (h : HasWBound p ι C) (hC : 0 ≤ C)
    (hCC : C ≤ C') : HasWBound p ι C' :=
  fun T => HasWBoundFor.mono hp (h T) hC hCC

/-! ## Eigenvalues lie in the spatial numerical range -/

/-- `σ(T) ⊆ W_p(T)` for every square matrix `T` on `ℓ_p^ι`. -/
theorem spectrum_subset_spatialRangeN {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) :
    spectrum ℂ T ⊆ spatialRangeN p T := by
  intro l hl
  rw [← Matrix.spectrum_toLin'] at hl
  obtain ⟨x, hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hl).exists_hasEigenvector
  have hTx : T.mulVec x = l • x := by
    have := hx.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  exact eigenvalue_mem_spatialRangeN hp T hx.2 hTx

/-! ## Normal matrices -/

section Normal

open scoped Matrix.Norms.L2Operator

theorem isStarNormal_aeval (T : Matrix ι ι ℂ) [IsStarNormal T] (f : ℂ[X]) :
    IsStarNormal (aeval T f) := by
  have h1 : Commute (star T) (aeval T f) :=
    commute_aeval_of_commute (IsStarNormal.star_comm_self (x := T)) f
  have h2 : Commute T (star (aeval T f)) := by
    have := h1.star_star
    rwa [star_star] at this
  exact ⟨commute_aeval_of_commute h2.symm f⟩

/-- For a normal matrix `T`, `‖f(T)‖_{ℓ_2 → ℓ_2} ≤ sup_{σ(T)} |f|`. -/
theorem l2_opNorm_aeval_le_of_normal [Nonempty ι] (T : Matrix ι ι ℂ) [IsStarNormal T]
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l ∈ spectrum ℂ T, ‖f.eval l‖ ≤ M) :
    ‖aeval T f‖ ≤ M := by
  have := isStarNormal_aeval T f
  have hspec : ∀ k ∈ spectrum ℂ (aeval T f), ‖k‖ ≤ M := by
    intro k hk
    rw [spectrum.map_polynomial_aeval] at hk
    obtain ⟨l, hl, rfl⟩ := hk
    exact hM l hl
  have hr := IsStarNormal.spectralRadius_eq_nnNorm (aeval T f)
  have : spectralRadius ℂ (aeval T f) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun k hk => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    rw [quasispectrum_eq_spectrum_union_zero] at hk
    rcases hk with hk | hk
    · exact ENNReal.ofReal_le_ofReal (hspec k hk)
    · rw [Set.mem_singleton_iff] at hk
      subst hk
      simp
  rw [hr, ← ENNReal.ofReal_coe_nnreal] at this
  have := (ENNReal.ofReal_le_ofReal_iff hM0).1 this
  simpa using this

theorem lpN_two_mulVec_le_of_opNorm_le (B : Matrix ι ι ℂ) {M : ℝ} (hB : ‖B‖ ≤ M) (y : ι → ℂ) :
    lpN 2 (B.mulVec y) ≤ M * lpN 2 y := by
  have h := Matrix.l2_opNorm_mulVec B ((EuclideanSpace.equiv ι ℂ).symm y)
  rw [lpN_two_eq_norm, lpN_two_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  convert h using 2
  rfl

/-- **Normal matrices.** For `1 ≤ p` and a normal matrix `T` on `ℓ_p^ι`,
`‖f(T)‖_{p→p} ≤ n^{|1/p - 1/2|} sup_{W_p(T)} |f|`, `n = card ι`. -/
theorem normal_crouzeix_upper [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (T : Matrix ι ι ℂ)
    [IsStarNormal T] (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hl2 := l2_opNorm_aeval_le_of_normal T f hM0
    (fun l hl => hM l (spectrum_subset_spatialRangeN (by linarith) T hl))
  exact lp_l2_operator_norm_comparison hp _ hM0 (lpN_two_mulVec_le_of_opNorm_le _ hl2) x

/-- Circulant matrices over a finite abelian group are normal. -/
theorem isStarNormal_circulant {G : Type} [AddCommGroup G] [Fintype G] (v : G → ℂ) :
    IsStarNormal (Matrix.circulant v) := by
  refine ⟨?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_circulant]
  exact Matrix.circulant_mul_comm _ _

/-- **Circulant matrices.** For every circulant (group-convolution) matrix `T` on `ℓ_p(G)`,
`G` a finite abelian group of order `n`, `‖f(T)‖_{p→p} ≤ n^{|1/p - 1/2|} sup_{W_p(T)} |f|`. -/
theorem circulant_crouzeix_upper {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℝ} (hp : 1 ≤ p) (v : G → ℂ) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ spatialRangeN p (Matrix.circulant v), ‖f.eval z‖ ≤ M) (x : G → ℂ) :
    lpN p ((aeval (Matrix.circulant v) f).mulVec x)
      ≤ (Fintype.card G : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have : Nonempty G := ⟨0⟩
  have := isStarNormal_circulant v
  exact normal_crouzeix_upper hp _ f hM0 hM x

end Normal

/-! ## Diagonalizable matrices -/

theorem conj_pow (S Sinv A : Matrix ι ι ℂ) (hS : S * Sinv = 1) (hS' : Sinv * S = 1) (k : ℕ) :
    (S * A * Sinv) ^ k = S * A ^ k * Sinv := by
  induction k with
  | zero => simp [hS]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc S * A ^ k * Sinv * (S * A * Sinv) = S * A ^ k * (Sinv * S) * A * Sinv := by
          simp only [Matrix.mul_assoc]
      _ = S * (A ^ k * A) * Sinv := by rw [hS', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- `f(S A S⁻¹) = S f(A) S⁻¹`. -/
theorem aeval_conj (S Sinv A : Matrix ι ι ℂ) (hS : S * Sinv = 1) (hS' : Sinv * S = 1)
    (f : ℂ[X]) : aeval (S * A * Sinv) f = S * aeval A f * Sinv := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, conj_pow S Sinv A hS hS', ← Algebra.smul_def,
      ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul]

/-- **Diagonalizable matrices.** If `T = S diag(d) S⁻¹`, `‖S y‖_p ≤ a ‖y‖_p` and
`‖S⁻¹ y‖_p ≤ b ‖y‖_p`, then `‖f(T)‖_{p→p} ≤ a b sup_{W_p(T)} |f|`. -/
theorem diagonalizable_crouzeix_upper {p : ℝ} (hp : 0 < p) (T S Sinv : Matrix ι ι ℂ)
    (d : ι → ℂ) (hS : S * Sinv = 1) (hS' : Sinv * S = 1)
    (hT : T = S * Matrix.diagonal d * Sinv) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ y, lpN p (S.mulVec y) ≤ a * lpN p y) (hb : ∀ y, lpN p (Sinv.mulVec y) ≤ b * lpN p y)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ a * b * M * lpN p x := by
  have heig : ∀ j, d j ∈ spatialRangeN p T := by
    intro j
    refine eigenvalue_mem_spatialRangeN hp T (x := S.mulVec (Pi.single j 1)) ?_ ?_
    · intro h0
      have := congrArg Sinv.mulVec h0
      rw [Matrix.mulVec_mulVec, hS', Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact one_ne_zero (congrFun this j |>.symm.trans (by simp) |>.symm)
    · have hTS : T * S = S * Matrix.diagonal d := by
        rw [hT, Matrix.mul_assoc, hS', Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hTS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      congr 1
      funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have hfd : aeval T f = S * Matrix.diagonal (fun j => f.eval (d j)) * Sinv := by
    rw [hT, aeval_conj S Sinv _ hS hS', aeval_diagonal]
  rw [hfd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc lpN p (S.mulVec ((Matrix.diagonal fun j => f.eval (d j)).mulVec (Sinv.mulVec x)))
      ≤ a * lpN p ((Matrix.diagonal fun j => f.eval (d j)).mulVec (Sinv.mulVec x)) := ha _
    _ ≤ a * (M * lpN p (Sinv.mulVec x)) :=
        mul_le_mul_of_nonneg_left
          (lpN_diagonal_mulVec_le hp _ hM0 (fun j => hM _ (heig j)) _) ha0
    _ ≤ a * (M * (b * lpN p x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb x) hM0) ha0
    _ = a * b * M * lpN p x := by ring

/-! ## Weighted Hilbert norms and transfer -/

/-- The diagonal matrix `D_w = diag(w_j^{1/2})`. -/
def sqrtDiag (w : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal fun j => ((Real.sqrt (w j) : ℝ) : ℂ)

/-- The weighted Hilbert norm `‖y‖_{2,w} = ‖D_w y‖_2 = (∑ w_j |y_j|²)^{1/2}`. -/
def l2wN (w : ι → ℝ) (y : ι → ℂ) : ℝ := lpN 2 ((sqrtDiag w).mulVec y)

theorem l2wN_sq {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (y : ι → ℂ) :
    l2wN w y ^ 2 = ∑ j, w j * ‖y j‖ ^ 2 := by
  have h := sum_rpow_eq_lpN_rpow (p := 2) (by norm_num) ((sqrtDiag w).mulVec y)
  rw [l2wN, ← Real.rpow_two, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sqrtDiag, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, mul_pow, Real.sq_sqrt (hw j)]

/-- **Weighted transfer.** If `lo ≤ w_j ≤ hi` (`lo > 0`) and `B` satisfies
`‖B y‖_{2,w} ≤ K ‖y‖_{2,w}`, then `‖B x‖_p ≤ (hi/lo)^{1/2} n^{|1/p - 1/2|} K ‖x‖_p`. -/
theorem weighted_l2_transfer {p : ℝ} (hp : 1 ≤ p) {w : ι → ℝ} {lo hi : ℝ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hw : ∀ j, lo ≤ w j ∧ w j ≤ hi) (B : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ y, l2wN w (B.mulVec y) ≤ K * l2wN w y) (x : ι → ℂ) :
    lpN p (B.mulVec x)
      ≤ Real.sqrt (hi / lo) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * K * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hwpos : ∀ j, 0 < w j := fun j => lt_of_lt_of_le hlo (hw j).1
  set D := sqrtDiag w with hDdef
  set E : Matrix ι ι ℂ := Matrix.diagonal fun j => (((Real.sqrt (w j))⁻¹ : ℝ) : ℂ) with hEdef
  have hDE : D * E = 1 := by
    rw [hDdef, sqrtDiag, hEdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hwpos j)).ne', Complex.ofReal_one]
  have hED : E * D = 1 := by
    rw [hDdef, sqrtDiag, hEdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hwpos j)).ne', Complex.ofReal_one]
  have hB' : ∀ y, lpN 2 ((D * B * E).mulVec y) ≤ K * lpN 2 y := by
    intro y
    have h := hB (E.mulVec y)
    unfold l2wN at h
    have h1 : (D * B * E).mulVec y = D.mulVec (B.mulVec (E.mulVec y)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : D.mulVec (E.mulVec y) = y := by rw [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec]
    rw [h1]; rw [h2] at h; exact h
  have hx : B.mulVec x = E.mulVec ((D * B * E).mulVec (D.mulVec x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc B = (E * D) * B * (E * D) := by rw [hED, Matrix.one_mul, Matrix.mul_one]
      _ = E * (D * B * E) * D := by simp only [Matrix.mul_assoc]
  have hsl : 0 < Real.sqrt lo := Real.sqrt_pos.2 hlo
  have hEn : ∀ j, ‖(((Real.sqrt (w j))⁻¹ : ℝ) : ℂ)‖ ≤ (Real.sqrt lo)⁻¹ := by
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact inv_anti₀ hsl (Real.sqrt_le_sqrt (hw j).1)
  have hDn : ∀ j, ‖((Real.sqrt (w j) : ℝ) : ℂ)‖ ≤ Real.sqrt hi := by
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hw j).2
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [hx]
  calc lpN p (E.mulVec ((D * B * E).mulVec (D.mulVec x)))
      ≤ (Real.sqrt lo)⁻¹ * lpN p ((D * B * E).mulVec (D.mulVec x)) :=
        lpN_diagonal_mulVec_le hp0 _ (inv_nonneg.2 hsl.le) hEn _
    _ ≤ (Real.sqrt lo)⁻¹ * ((Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * K * lpN p (D.mulVec x)) :=
        mul_le_mul_of_nonneg_left (lp_l2_operator_norm_comparison hp _ hK hB' _)
          (inv_nonneg.2 hsl.le)
    _ ≤ (Real.sqrt lo)⁻¹ * ((Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * K
          * (Real.sqrt hi * lpN p x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hN hK))
          (inv_nonneg.2 hsl.le)
        exact lpN_diagonal_mulVec_le hp0 _ (Real.sqrt_nonneg _) hDn _
    _ = Real.sqrt (hi / lo) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * K * lpN p x := by
        rw [Real.sqrt_div (by linarith) lo]
        field_simp

/-- **Weighted Crouzeix transfer.** If, for every polynomial `f` with `|f| ≤ M` on `W_p(T)`,
`‖f(T) y‖_{2,w} ≤ C M ‖y‖_{2,w}`, then `T` satisfies the `ℓ_p` Crouzeix-type estimate with
constant `(hi/lo)^{1/2} n^{|1/p - 1/2|} C`. -/
theorem weighted_crouzeix_transfer {p : ℝ} (hp : 1 ≤ p) {w : ι → ℝ} {lo hi : ℝ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hw : ∀ j, lo ≤ w j ∧ w j ≤ hi) (T : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ (f : ℂ[X]) (M : ℝ), 0 ≤ M → (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
      ∀ y, l2wN w ((aeval T f).mulVec y) ≤ C * M * l2wN w y) :
    HasWBoundFor p T (Real.sqrt (hi / lo) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * C) := by
  intro f M hM0 hM x
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := weighted_l2_transfer hp hlo hlohi hw (aeval T f) (mul_nonneg hC hM0)
    (hH f M hM0 hM) x
  rw [← lpN_le_iff_sum_rpow (by linarith)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN) hC) hM0)]
  calc _ ≤ _ := h
    _ = _ := by ring

section WeightedNormal

open scoped Matrix.Norms.L2Operator

/-- **Diagonally symmetrizable-to-normal matrices.** If `D_w T D_w⁻¹` is normal with
`lo ≤ w_j ≤ hi`, then `‖f(T)‖_{p→p} ≤ (hi/lo)^{1/2} n^{|1/p - 1/2|} sup_{W_p(T)} |f|`. -/
theorem weighted_normal_crouzeix [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) {w : ι → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hlohi : lo ≤ hi) (hw : ∀ j, lo ≤ w j ∧ w j ≤ hi) (T : Matrix ι ι ℂ)
    (hN : IsStarNormal (sqrtDiag w * T *
      Matrix.diagonal fun j => (((Real.sqrt (w j))⁻¹ : ℝ) : ℂ))) :
    HasWBoundFor p T (Real.sqrt (hi / lo) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * 1) := by
  have hp0 : 0 < p := by linarith
  have hwpos : ∀ j, 0 < w j := fun j => lt_of_lt_of_le hlo (hw j).1
  set D := sqrtDiag w with hDdef
  set E : Matrix ι ι ℂ := Matrix.diagonal fun j => (((Real.sqrt (w j))⁻¹ : ℝ) : ℂ) with hEdef
  have hDE : D * E = 1 := by
    rw [hDdef, sqrtDiag, hEdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hwpos j)).ne', Complex.ofReal_one]
  have hED : E * D = 1 := by
    rw [hDdef, sqrtDiag, hEdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hwpos j)).ne', Complex.ofReal_one]
  -- the spectrum of `D T E` lies in `W_p(T)`
  have hspec : spectrum ℂ (D * T * E) ⊆ spatialRangeN p T := by
    intro l hl
    rw [← Matrix.spectrum_toLin'] at hl
    obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hl).exists_hasEigenvector
    have hTv : (D * T * E).mulVec v = l • v := by
      have := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply, Matrix.mul_assoc] using this
    refine eigenvalue_mem_spatialRangeN hp0 T (x := E.mulVec v) ?_ ?_
    · intro h0
      apply hv.2
      have := congrArg D.mulVec h0
      rwa [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    · have : T = E * (D * T * E) * D := by
        calc T = (E * D) * T * (E * D) := by rw [hED, Matrix.one_mul, Matrix.mul_one]
          _ = E * (D * T * E) * D := by simp only [Matrix.mul_assoc]
      calc T.mulVec (E.mulVec v) = (E * (D * T * E) * D).mulVec (E.mulVec v) := by
            rw [← this]
        _ = E.mulVec ((D * T * E).mulVec v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hDE, Matrix.mul_one]
        _ = l • E.mulVec v := by rw [hTv, Matrix.mulVec_smul]
  refine weighted_crouzeix_transfer hp hlo hlohi hw T zero_le_one ?_
  intro f M hM0 hM y
  have hconj : D * aeval T f * E = aeval (D * T * E) f := (aeval_conj D E T hDE hED f).symm
  have hl2 := l2_opNorm_aeval_le_of_normal (D * T * E) f hM0 (fun l hl => hM l (hspec hl))
  have h := lpN_two_mulVec_le_of_opNorm_le _ hl2 (D.mulVec y)
  have hy : E.mulVec (D.mulVec y) = y := by rw [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec]
  rw [← hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy] at h
  unfold l2wN
  rw [one_mul]
  exact h

end WeightedNormal

/-! ## Block-diagonal matrices -/

section Blocks

variable {K : Type} [Fintype K] [DecidableEq K] {κ : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)]

theorem blockDiagonal'_mulVec_apply (T : ∀ k, Matrix (κ k) (κ k) ℂ) (x : (Σ k, κ k) → ℂ)
    (k : K) (i : κ k) :
    (Matrix.blockDiagonal' T).mulVec x ⟨k, i⟩ = (T k).mulVec (fun j => x ⟨k, j⟩) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]
  · simp

theorem pairingN_blockDiagonal' (p : ℝ) (T : ∀ k, Matrix (κ k) (κ k) ℂ)
    (x : (Σ k, κ k) → ℂ) :
    pairingN p (Matrix.blockDiagonal' T) x = ∑ k, pairingN p (T k) (fun i => x ⟨k, i⟩) := by
  unfold pairingN
  rw [Fintype.sum_sigma]
  simp only [blockDiagonal'_mulVec_apply]

theorem pairingN_zero (p : ℝ) {ι' : Type} [Fintype ι'] (A : Matrix ι' ι' ℂ) :
    pairingN p A 0 = 0 := by
  simp [pairingN]

/-- `W_p(T_k) ⊆ W_p(⊕_m T_m)` for the `ℓ_p`-direct sum of square blocks. -/
theorem spatialRangeN_block_subset {p : ℝ} (hp : 0 < p) (T : ∀ k, Matrix (κ k) (κ k) ℂ)
    (k : K) : spatialRangeN p (T k) ⊆ spatialRangeN p (Matrix.blockDiagonal' T) := by
  rintro z ⟨y, hy, rfl⟩
  set x : (Σ m, κ m) → ℂ := fun ji => if h : ji.1 = k then y (cast (congrArg κ h) ji.2) else 0
    with hxdef
  have hxk : (fun i => x ⟨k, i⟩) = y := by
    funext i; simp [hxdef]
  have hxl : ∀ l, l ≠ k → (fun i => x ⟨l, i⟩) = 0 := by
    intro l hl; funext i; simp [hxdef, hl]
  refine ⟨x, ?_, ?_⟩
  · rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · rw [← hy]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hxk i]
    · intro l _ hl
      exact Finset.sum_eq_zero fun i _ => by
        rw [show x ⟨l, i⟩ = 0 from congrFun (hxl l hl) i, norm_zero, Real.zero_rpow hp.ne']
    · simp
  · rw [pairingN_blockDiagonal', Finset.sum_eq_single k]
    · rw [hxk]
    · intro l _ hl
      rw [hxl l hl, pairingN_zero]
    · simp

theorem aeval_blockDiagonal' (T : ∀ k, Matrix (κ k) (κ k) ℂ) (f : ℂ[X]) :
    aeval (Matrix.blockDiagonal' T) f = Matrix.blockDiagonal' fun k => aeval (T k) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, ← Matrix.blockDiagonal'_add]
    congr 1; funext k; rw [Pi.add_apply, map_add]
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    rw [← Matrix.blockDiagonal'_pow, ← Matrix.blockDiagonal'_smul]
    rfl

/-- A Crouzeix-type estimate with constant `C` for every block passes to the `ℓ_p`-direct sum
with the same constant. -/
theorem blockDiagonal'_hasWBoundFor {p : ℝ} (hp : 0 < p) (T : ∀ k, Matrix (κ k) (κ k) ℂ)
    {C : ℝ} (hC : ∀ k, HasWBoundFor p (T k) C) :
    HasWBoundFor p (Matrix.blockDiagonal' T) C := by
  intro f M hM0 hM x
  rw [aeval_blockDiagonal', Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hC k f M hM0 (fun z hz => hM z (spatialRangeN_block_subset hp T k hz))
    (fun i => x ⟨k, i⟩)
  simpa only [blockDiagonal'_mulVec_apply] using this

end Blocks

/-- On `ℓ_p^1` the Crouzeix-type inequality holds with constant `1`. -/
theorem hasWBound_one {p : ℝ} (hp : 0 < p) : HasWBound p (Fin 1) 1 := by
  intro T f M hM0 hM x
  have hT : T = Matrix.diagonal fun i => T i i := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hT] at hM ⊢
  rw [one_mul]
  exact diagonal_polynomial_bound hp _ f hM x

/-- **Block sums of `1 × 1` and `2 × 2` matrices.** For `1 < p < ∞`, any family of blocks
`T_k ∈ M_{s_k}(ℂ)` with `s_k ∈ {1, 2}`, and every polynomial `f`,
`‖f(⊕_k T_k)‖_{p→p} ≤ 65 sup_{W_p(⊕_k T_k)} |f|` on `ℓ_p(Σ_k Fin s_k)`. The constant does not
depend on the number of blocks, the dimension, or `p`. -/
theorem blockSum_one_two_crouzeix {p : ℝ} (hp : 1 < p) {K : Type} [Fintype K] [DecidableEq K]
    (s : K → ℕ) (hs : ∀ k, s k = 1 ∨ s k = 2) (T : ∀ k, Matrix (Fin (s k)) (Fin (s k)) ℂ) :
    HasWBoundFor p (Matrix.blockDiagonal' T) 65 := by
  have hp0 : 0 < p := by linarith
  apply blockDiagonal'_hasWBoundFor hp0 T
  intro k
  have : HasWBound p (Fin (s k)) 65 := by
    rcases hs k with h | h <;> rw [h]
    · exact HasWBound.mono hp0 (hasWBound_one hp0) zero_le_one (by norm_num)
    · exact hasWBound_two hp
  exact this (T k)

end

end OperatorTheoryNotes.LpWeightedCrouzeixTransfer
