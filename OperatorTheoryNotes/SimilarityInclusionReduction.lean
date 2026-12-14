import Mathlib
import OperatorTheoryNotes.CrouzeixPalenciaGeneral
import OperatorTheoryNotes.HilbertRangeInsideLpRange

/-!
# Similarity–inclusion reduction for the `ℓ_p` Crouzeix bound

Let `T` be a matrix on `ℓ_p^n`, `1 ≤ p < ∞`, and let `S` be invertible with inverse `S'` and
`‖S‖_{2→2} ≤ a`, `‖S'‖_{2→2} ≤ b`. If the Hilbert numerical range of `S' T S` lies in a set `K`
on which `|f| ≤ M`, then
`‖f(T)‖_{p→p} ≤ (1 + √2) a b n^{|1/p - 1/2|} M`.
The proof is `f(T) = S f(S' T S) S'`, the Crouzeix–Palencia theorem for `S' T S`
(`CrouzeixPalenciaGeneral.crouzeixPalenciaBound`) and the comparison of the `ℓ_2` and `ℓ_p`
norms on `ℂ^n`.

Main statements:

* `aeval_conj_eq`: `f(S' T S) = S' f(T) S` when `S S' = S' S = 1`;
* `l2_bound_of_similarity`: the `ℓ_2` bound `‖f(T)‖_2 ≤ (1 + √2) a b M`;
* `lp_bound_of_similarity_inclusion`: the `ℓ_p` bound for an arbitrary set `K ⊇ W_2(S' T S)`;
* `lp_bound_of_similarity_spatialRange`: the case `K = W_p(T)`, in the form `HasWBoundFor`.

With `S = 1` this recovers `HilbertRangeInsideLpRange.hasWBoundFor_of_crouzeixPalencia`
without the Crouzeix–Palencia hypothesis (`lp_bound_of_hilbert_subset`).

The similarity cannot be chosen with a condition number bounded independently of `n`:

* `norm_apply_le_two_of_inner_le`, `lpN_two_mulVec_le_of_range_le`: `‖A‖_2 ≤ 2 w_2(A)`;
* `lpN_two_le_of_similarity_range_le`: `W_2(S' T S) ⊆ D(0, R)` forces `‖T‖_2 ≤ 2 a b R`;
* `sqrt_card_le_of_similarity_inclusion_colOnes`: for the column-of-ones matrix,
  `W_2(S' T S) ⊆ W_p(T)` forces `n^{1/2} ≤ 2 a b n^{1/p}`;
* `card_le_of_similarity_inclusion_rowOnes`: for the row-of-ones matrix it forces
  `n ≤ 2 a b n^{1 - 1/p} n^{1/2}`.

Hence `a b ≥ n^{|1/p - 1/2|} / 2` in the worst case, and the reduction alone yields at best the
exponent `2 |1/p - 1/2|`. Since `W_p(T)` lies in the disc of radius `w_p(T)`, the same holds with
the polynomial hull of `W_p(T)` in place of `W_p(T)` (not formalized). Whether a similarity
with `a b ≤ C_p n^{|1/p - 1/2|}`, or with `‖S‖_{2→p} ‖S'‖_{p→2} ≤ C_p n^{|1/p - 1/2|}`, together
with `W_2(S' T S) ⊆ Ŵ_p(T)`, always exists is open. Bounded mixed norms are impossible for every
`S`: `‖S‖_{2→p} ‖S⁻¹‖_{p→2} ≥ n^{|1/p - 1/2|}` (Gurariĭ–Kadec–Macaev, Amer. Math. Soc. Transl.
(2) 76 (1968) 207–216).
-/

open Polynomial

namespace OperatorTheoryNotes.SimilarityInclusionReduction

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.HilbertRangeInsideLpRange OperatorTheoryNotes.CrouzeixPalenciaGeneral

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Polynomial functional calculus commutes with similarity. -/
theorem aeval_conj_eq (T S S' : Matrix ι ι ℂ) (h : S * S' = 1) (h' : S' * S = 1) (f : ℂ[X]) :
    aeval (S' * T * S) f = S' * aeval T f * S := by
  induction f using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, h']
  | add f g hf hg => simp only [map_add, hf, hg, Matrix.mul_add, Matrix.add_mul]
  | monomial k c hk =>
    have e1 : aeval (S' * T * S) (C c * X ^ (k + 1)) = aeval (S' * T * S) (C c * X ^ k) *
        (S' * T * S) := by simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    have e2 : aeval T (C c * X ^ (k + 1)) = aeval T (C c * X ^ k) * T := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e1, e2, hk]
    simp only [mul_assoc]
    rw [← mul_assoc S S', h, Matrix.one_mul]

/-- `f(T) = S f(S' T S) S'`. -/
theorem aeval_eq_conj (T S S' : Matrix ι ι ℂ) (h : S * S' = 1) (h' : S' * S = 1) (f : ℂ[X]) :
    aeval T f = S * aeval (S' * T * S) f * S' := by
  have hT : S * (S' * T * S) * S' = T := by
    simp only [← mul_assoc, h, Matrix.one_mul]
    rw [mul_assoc, h, Matrix.mul_one]
  conv_lhs => rw [← hT]
  exact aeval_conj_eq (S' * T * S) S' S h' h f

/-- **`ℓ_2` bound through a similarity.** If `W_2(S' T S) ⊆ K` and `|f| ≤ M` on `K`, then
`‖f(T)‖_{2→2} ≤ (1 + √2) a b M` with `a ≥ ‖S‖_{2→2}`, `b ≥ ‖S'‖_{2→2}`. -/
theorem l2_bound_of_similarity (T S S' : Matrix ι ι ℂ) (h : S * S' = 1) (h' : S' * S = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x)
    (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x) {K : Set ℂ}
    (hincl : spatialRangeN 2 (S' * T * S) ⊆ K) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ K, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    lpN 2 ((aeval T f).mulVec x) ≤ (1 + √2) * a * b * M * lpN 2 x := by
  have hCP := crouzeixPalenciaBound (S' * T * S) f M (fun z hz => hM z (hincl hz))
  rw [aeval_eq_conj T S S' h h' f, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hc : 0 ≤ 1 + √2 := by positivity
  calc lpN 2 (S.mulVec ((aeval (S' * T * S) f).mulVec (S'.mulVec x)))
      ≤ a * lpN 2 ((aeval (S' * T * S) f).mulVec (S'.mulVec x)) := hS _
    _ ≤ a * ((1 + √2) * M * lpN 2 (S'.mulVec x)) := by gcongr; exact hCP _
    _ ≤ a * ((1 + √2) * M * (b * lpN 2 x)) := by gcongr; exact hS' x
    _ = (1 + √2) * a * b * M * lpN 2 x := by ring

/-- **Similarity–inclusion reduction.** If `W_2(S' T S) ⊆ K` and `|f| ≤ M` on `K`, then
`‖f(T)‖_{p→p} ≤ n^{|1/p - 1/2|} (1 + √2) a b M`, `n = card ι`. -/
theorem lp_bound_of_similarity_inclusion {p : ℝ} (hp : 1 ≤ p) (T S S' : Matrix ι ι ℂ)
    (h : S * S' = 1) (h' : S' * S = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x)
    {K : Set ℂ} (hincl : spatialRangeN 2 (S' * T * S) ⊆ K) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ K, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x)
      ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * a * b * M) * lpN p x :=
  lp_l2_operator_norm_comparison hp _ (by positivity)
    (l2_bound_of_similarity T S S' h h' ha hS hS' hincl f hM0 hM) x

/-- The case `K = W_p(T)`: a similarity with `W_2(S' T S) ⊆ W_p(T)` gives the `ℓ_p` Crouzeix
bound with constant `(1 + √2) a b n^{|1/p - 1/2|}`. -/
theorem lp_bound_of_similarity_spatialRange {p : ℝ} (hp : 1 < p) (T S S' : Matrix ι ι ℂ)
    (h : S * S' = 1) (h' : S' * S = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x)
    (hincl : spatialRangeN 2 (S' * T * S) ⊆ spatialRangeN p T) :
    HasWBoundFor p T ((1 + √2) * a * b * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have hb' := lp_bound_of_similarity_inclusion hp.le T S S' h h' ha hb hS hS' hincl f hM0 hM x
  have hK : 0 ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * a * b * M) := by
    positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) hb' hp0.le
  have hsum : ∀ y : ι → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hsum, hsum] at hpow
  convert hpow using 2
  ring_nf

/-- With `S = 1` the reduction recovers the unconditional bound under `W_2(T) ⊆ W_p(T)`. -/
theorem lp_bound_of_hilbert_subset {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ)
    (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T) :
    HasWBoundFor p T ((1 + √2) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  have h1 : ∀ x : ι → ℂ, lpN 2 ((1 : Matrix ι ι ℂ).mulVec x) ≤ 1 * lpN 2 x := fun x => by
    simp
  have := lp_bound_of_similarity_spatialRange hp T 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    zero_le_one zero_le_one h1 h1 (by simpa using hincl)
  simpa using this

/-! ## An obstruction: the similarity cannot be uniformly conditioned -/

section Obstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped InnerProductSpace

/-- Numerical radius `≤ 1` implies norm `≤ 2` (polarization). -/
theorem norm_apply_le_two_of_inner_le (B : E →L[ℂ] E)
    (hw : ∀ x : E, ‖⟪x, B x⟫_ℂ‖ ≤ ‖x‖ ^ 2) (y : E) : ‖B y‖ ≤ 2 * ‖y‖ := by
  have hw' : ∀ v : E, ‖⟪B v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 := by
    intro v; rw [← inner_conj_symm, RCLike.norm_conj]; exact hw v
  have pol : ∀ x : E, ‖⟪B y, x⟫_ℂ‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x
    have hp := inner_map_polarization (B : E →ₗ[ℂ] E) x y
    simp only [ContinuousLinearMap.coe_coe] at hp
    rw [hp, norm_div]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have e1 := hw' (x + y); have e2 := hw' (x - y)
    have e3 := hw' (x + Complex.I • y); have e4 := hw' (x - Complex.I • y)
    have p1 := parallelogram_law_with_norm ℂ x y
    have p2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
    have hIy : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [hIy] at p2
    have t := norm_sub_le (⟪B (x + y), x + y⟫_ℂ - ⟪B (x - y), x - y⟫_ℂ +
        Complex.I * ⟪B (x + Complex.I • y), x + Complex.I • y⟫_ℂ)
        (Complex.I * ⟪B (x - Complex.I • y), x - Complex.I • y⟫_ℂ)
    have t2 := norm_add_le (⟪B (x + y), x + y⟫_ℂ - ⟪B (x - y), x - y⟫_ℂ)
        (Complex.I * ⟪B (x + Complex.I • y), x + Complex.I • y⟫_ℂ)
    have t3 := norm_sub_le (⟪B (x + y), x + y⟫_ℂ) (⟪B (x - y), x - y⟫_ℂ)
    rw [norm_mul, Complex.norm_I, one_mul] at t t2
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    nlinarith
  rcases eq_or_lt_of_le (norm_nonneg (B y)) with h0 | hpos
  · rw [← h0]; positivity
  set x : E := ((‖y‖ / ‖B y‖ : ℝ) : ℂ) • B y
  have hxn : ‖x‖ = ‖y‖ := by
    simp only [x, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hin : ‖⟪B y, x⟫_ℂ‖ = ‖y‖ * ‖B y‖ := by
    simp only [x, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    norm_cast
    rw [abs_of_nonneg (by positivity)]
    field_simp
  have := pol x
  rw [hin, hxn] at this
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · have := B.le_opNorm y
    rw [← hy, mul_zero] at this; linarith
  nlinarith

end Obstruction

section MatrixObstruction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped InnerProductSpace

omit [DecidableEq ι] in
lemma lpN_two_sq (x : ι → ℂ) : lpN 2 x ^ 2 = ∑ j, ‖x j‖ ^ (2 : ℝ) := by
  rw [lpN, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num

omit [DecidableEq ι] in
/-- `|⟨A x, x⟩| ≤ R ‖x‖²` when the Hilbert numerical range of `A` lies in the disc of radius `R`. -/
theorem norm_pairingN_two_le (A : Matrix ι ι ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hW : ∀ z ∈ spatialRangeN 2 A, ‖z‖ ≤ R) (x : ι → ℂ) :
    ‖pairingN 2 A x‖ ≤ R * lpN 2 x ^ 2 := by
  set L := lpN 2 x
  rcases eq_or_lt_of_le (lpN_nonneg 2 x) with h0 | hL
  · have hs : ∑ j, ‖x j‖ ^ (2 : ℝ) = 0 := by rw [← lpN_two_sq, ← h0]; norm_num
    have hx : ∀ j, x j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) 2)).1 hs j (Finset.mem_univ _)
      rw [Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at this
      exact this
    have : x = 0 := funext hx
    subst this
    rw [show pairingN 2 A 0 = 0 by simp [pairingN], norm_zero]
    positivity
  have hc : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
  have hmem : pairingN 2 A (((L⁻¹ : ℝ) : ℂ) • x) ∈ spatialRangeN 2 A := by
    refine ⟨_, ?_, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc]
    simp_rw [Real.mul_rpow hc (norm_nonneg _)]
    rw [← Finset.mul_sum, ← lpN_two_sq, Real.rpow_two]
    field_simp
    exact div_self (pow_pos hL 2).ne'
  have h1 := hW _ hmem
  rw [pairingN_smul (by norm_num) A x hc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.rpow_two, inv_pow] at h1
  have hL2 : 0 < L ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hL2] at h1
  linarith

/-- **Numerical radius bound for matrices.** If `W_2(A)` lies in the closed disc of radius
`R > 0`, then `‖A‖_{2→2} ≤ 2 R`. -/
theorem lpN_two_mulVec_le_of_range_le (A : Matrix ι ι ℂ) {R : ℝ} (hR : 0 < R)
    (hW : ∀ z ∈ spatialRangeN 2 A, ‖z‖ ≤ R) (x : ι → ℂ) :
    lpN 2 (A.mulVec x) ≤ 2 * R * lpN 2 x := by
  set B := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (((R⁻¹ : ℝ) : ℂ) • A)
  have hB : ∀ v : EuclideanSpace ℂ ι, ‖⟪v, B v⟫_ℂ‖ ≤ ‖v‖ ^ 2 := by
    intro v
    obtain ⟨y, rfl⟩ : ∃ y, v = WithLp.toLp 2 y := ⟨WithLp.ofLp v, rfl⟩
    have he : ⟪WithLp.toLp 2 y, B (WithLp.toLp 2 y)⟫_ℂ = ((R⁻¹ : ℝ) : ℂ) * pairingN 2 A y := by
      simp only [B, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, pairingN_two, Finset.mul_sum,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
      ← CrouzeixPalenciaTheorem.lpN_two_eq_norm]
    have := norm_pairingN_two_le A hR.le hW y
    rw [inv_mul_le_iff₀ hR]
    linarith
  have h2 := norm_apply_le_two_of_inner_le B hB (WithLp.toLp 2 x)
  have hBx : B (WithLp.toLp 2 x) = ((R⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (A.mulVec x) := by
    simp only [B, Matrix.toEuclideanCLM_toLp, Matrix.smul_mulVec]
    rfl
  rw [hBx, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
    ← CrouzeixPalenciaTheorem.lpN_two_eq_norm, ← CrouzeixPalenciaTheorem.lpN_two_eq_norm,
    inv_mul_le_iff₀ hR] at h2
  linarith

/-- If `W_2(S' T S)` lies in the disc of radius `R > 0` then `‖T‖_{2→2} ≤ 2 a b R`. -/
theorem lpN_two_le_of_similarity_range_le (T S S' : Matrix ι ι ℂ) (h : S * S' = 1)
    {a b R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x)
    (hW : ∀ z ∈ spatialRangeN 2 (S' * T * S), ‖z‖ ≤ R) (x : ι → ℂ) :
    lpN 2 (T.mulVec x) ≤ 2 * a * b * R * lpN 2 x := by
  have hT : S * (S' * T * S) * S' = T := by
    simp only [← mul_assoc, h, Matrix.one_mul]
    rw [mul_assoc, h, Matrix.mul_one]
  rw [← hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc _ ≤ a * lpN 2 ((S' * T * S).mulVec (S'.mulVec x)) := hS _
    _ ≤ a * (2 * R * lpN 2 (S'.mulVec x)) := by
        gcongr; exact lpN_two_mulVec_le_of_range_le _ hR hW _
    _ ≤ a * (2 * R * (b * lpN 2 x)) := by gcongr; exact hS' x
    _ = 2 * a * b * R * lpN 2 x := by ring

/-- The rank-one matrix whose column `i₀` consists of ones. -/
def colOnes (i₀ : ι) : Matrix ι ι ℂ := Matrix.of fun _ k => if k = i₀ then 1 else 0

lemma colOnes_mulVec (i₀ : ι) (x : ι → ℂ) : (colOnes i₀).mulVec x = fun _ => x i₀ := by
  funext j
  simp [colOnes, Matrix.mulVec, dotProduct]

/-- `W_p` of the column-of-ones matrix lies in the disc of radius `n^{1/p}` (Hölder). -/
theorem norm_le_of_mem_spatialRange_colOnes {p : ℝ} (hp : 1 < p) (i₀ : ι) {z : ℂ}
    (hz : z ∈ spatialRangeN p (colOnes i₀)) : ‖z‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p) := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hp0 : 0 < p := by linarith
  have hx0 : ‖x i₀‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have h1 : 1 < ‖x i₀‖ ^ p := Real.one_lt_rpow hc hp0
    have h2 : ‖x i₀‖ ^ p ≤ ∑ j, ‖x j‖ ^ p :=
      Finset.single_le_sum (f := fun j => ‖x j‖ ^ p)
        (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀)
    linarith
  have hterm : ∀ j, ‖x i₀ * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)‖
      ≤ ‖x j‖ ^ (p - 1) := by
    intro j
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have : ‖x j‖ * ‖x j‖ ^ (p - 2) = ‖x j‖ ^ (p - 1) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add' (norm_nonneg _) (by linarith),
        Real.rpow_one]
    rw [mul_assoc, this]
    calc ‖x i₀‖ * ‖x j‖ ^ (p - 1) ≤ 1 * ‖x j‖ ^ (p - 1) := by
          gcongr
      _ = _ := one_mul _
  have hsum : ‖pairingN p (colOnes i₀) x‖ ≤ ∑ j, ‖x j‖ ^ (p - 1) := by
    unfold pairingN
    rw [colOnes_mulVec]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
  have hpq := Real.HolderConjugate.conjExponent hp
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun _ => (1 : ℝ))
    (g := fun j => ‖x j‖ ^ (p - 1)) hpq (fun _ _ => zero_le_one)
    (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hq : ∀ j, (‖x j‖ ^ (p - 1)) ^ (p.conjExponent) = ‖x j‖ ^ p := by
    intro j
    rw [← Real.rpow_mul (norm_nonneg _), Real.conjExponent]
    congr 1
    field_simp [show p - 1 ≠ 0 by linarith]
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hq, hx, Real.one_rpow] at hH
  linarith

/-- **Obstruction.** If `W_2(S' T S) ⊆ W_p(T)` for the column-of-ones matrix `T` on `ℂ^n`, then
`a b ≥ n^{1/2 - 1/p} / 2`, where `a ≥ ‖S‖_{2→2}`, `b ≥ ‖S'‖_{2→2}`. For `p > 2` the
similarity-inclusion property therefore cannot hold with a condition number bounded
independently of `n`. -/
theorem sqrt_card_le_of_similarity_inclusion_colOnes {p : ℝ} (hp : 1 < p) (i₀ : ι)
    (S S' : Matrix ι ι ℂ) (h : S * S' = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x)
    (hincl : spatialRangeN 2 (S' * colOnes i₀ * S) ⊆ spatialRangeN p (colOnes i₀)) :
    (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * a * b * (Fintype.card ι : ℝ) ^ (1 / p) := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hR : 0 < (Fintype.card ι : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn _
  have key := lpN_two_le_of_similarity_range_le (colOnes i₀) S S' h ha hR hS hS'
    (fun z hz => norm_le_of_mem_spatialRange_colOnes hp i₀ (hincl hz)) (Pi.single i₀ 1)
  rw [colOnes_mulVec] at key
  have h1 : lpN 2 (Pi.single i₀ (1 : ℂ)) = 1 := by
    rw [lpN, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have h2 : lpN 2 (fun _ : ι => (Pi.single i₀ (1 : ℂ) : ι → ℂ) i₀) =
      (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
    simp [lpN]
  rw [h1, h2, mul_one] at key
  exact key

/-- The rank-one matrix whose row `i₀` consists of ones. -/
def rowOnes (i₀ : ι) : Matrix ι ι ℂ := Matrix.of fun j _ => if j = i₀ then 1 else 0

lemma rowOnes_mulVec (i₀ : ι) (x : ι → ℂ) :
    (rowOnes i₀).mulVec x = fun j => if j = i₀ then ∑ k, x k else 0 := by
  funext j
  by_cases hj : j = i₀ <;> simp [rowOnes, Matrix.mulVec, dotProduct, hj]

/-- `W_p` of the row-of-ones matrix lies in the disc of radius `n^{1 - 1/p}` (Hölder). -/
theorem norm_le_of_mem_spatialRange_rowOnes {p : ℝ} (hp : 1 < p) (i₀ : ι) {z : ℂ}
    (hz : z ∈ spatialRangeN p (rowOnes i₀)) :
    ‖z‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p.conjExponent) := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hp0 : 0 < p := by linarith
  have hx0 : ‖x i₀‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have h1 : 1 < ‖x i₀‖ ^ p := Real.one_lt_rpow hc hp0
    have h2 : ‖x i₀‖ ^ p ≤ ∑ j, ‖x j‖ ^ p :=
      Finset.single_le_sum (f := fun j => ‖x j‖ ^ p)
        (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i₀)
    linarith
  have hval : pairingN p (rowOnes i₀) x =
      (∑ k, x k) * starRingEnd ℂ (x i₀) * ((‖x i₀‖ ^ (p - 2) : ℝ) : ℂ) := by
    unfold pairingN
    rw [rowOnes_mulVec, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hpow : ‖x i₀‖ * ‖x i₀‖ ^ (p - 2) ≤ 1 := by
    rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith)]
    exact Real.rpow_le_one (norm_nonneg _) hx0 (by linarith)
  have hsum : ‖pairingN p (rowOnes i₀) x‖ ≤ ∑ k, ‖x k‖ := by
    rw [hval, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
    calc ‖∑ k, x k‖ * (‖x i₀‖ * ‖x i₀‖ ^ (p - 2)) ≤ (∑ k, ‖x k‖) * 1 := by
          gcongr
          · exact norm_sum_le _ _
      _ = _ := mul_one _
  have hpq := (Real.HolderConjugate.conjExponent hp).symm
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun _ => (1 : ℝ))
    (g := fun j => ‖x j‖) hpq (fun _ _ => zero_le_one) (fun j _ => norm_nonneg _)
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hx] at hH
  linarith

/-- **Obstruction for `p < 2`.** If `W_2(S' T S) ⊆ W_p(T)` for the row-of-ones matrix `T` on
`ℂ^n`, then `n ≤ 2 a b n^{1 - 1/p} n^{1/2}`, i.e. `a b ≥ n^{1/p - 1/2} / 2`. -/
theorem card_le_of_similarity_inclusion_rowOnes {p : ℝ} (hp : 1 < p) (i₀ : ι)
    (S S' : Matrix ι ι ℂ) (h : S * S' = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hS : ∀ x, lpN 2 (S.mulVec x) ≤ a * lpN 2 x) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN 2 x)
    (hincl : spatialRangeN 2 (S' * rowOnes i₀ * S) ⊆ spatialRangeN p (rowOnes i₀)) :
    (Fintype.card ι : ℝ) ≤
      2 * a * b * (Fintype.card ι : ℝ) ^ (1 / p.conjExponent) * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have hR : 0 < (Fintype.card ι : ℝ) ^ (1 / p.conjExponent) := Real.rpow_pos_of_pos hn _
  have key := lpN_two_le_of_similarity_range_le (rowOnes i₀) S S' h ha hR hS hS'
    (fun z hz => norm_le_of_mem_spatialRange_rowOnes hp i₀ (hincl hz)) (fun _ => 1)
  rw [rowOnes_mulVec] at key
  have h1 : lpN 2 (fun _ : ι => (1 : ℂ)) = (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
    simp [lpN]
  have h2 : lpN 2 (fun j : ι => if j = i₀ then ∑ _k : ι, (1 : ℂ) else 0) =
      (Fintype.card ι : ℝ) := by
    rw [lpN, Finset.sum_eq_single i₀]
    · simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    · intro j _ hj; simp [hj]
    · simp
  rw [h1, h2] at key
  exact key

end MatrixObstruction

end

end OperatorTheoryNotes.SimilarityInclusionReduction
