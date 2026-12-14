import Mathlib
import OperatorTheoryNotes.HilbertRangeInsideLpRange
import OperatorTheoryNotes.LpWeightedCrouzeixTransfer

/-!
# Diagonal similarity and the inclusion `W_2(D T D⁻¹) ⊆ W_p(T)`

Let `W_p(T) = {⟨T y, J y⟩ : ‖y‖_p = 1}` be the spatial numerical range of `T ∈ M_n(ℂ)` on
`ℓ_p^n` (`spatialRangeN`). The inclusion `W_2(T) ⊆ W_p(T)` turns the Crouzeix–Palencia theorem
into an `ℓ_p` bound with growth `n^{α_p}`, `α_p = |1/p - 1/2|` (`HilbertRangeInsideLpRange`), but
it fails for the weighted shift `[[0,1,0],[0,0,1/2],[0,0,0]]` (`not_hilbert_subset_wshift`).
For a positive diagonal `D = diag(d)` one has `f(T) = D⁻¹ f(D T D⁻¹) D`, so the weaker inclusion
`W_2(D T D⁻¹) ⊆ W_p(T)` suffices, at the price of the factor `‖D⁻¹‖_{2→p} ‖D‖_{p→2}`.

Main statements (all machine-checked):

* `diagR`, `diagSim`: `D = diag(d)` and `D T D⁻¹`; `aeval_eq_diagSim`: `f(T) = D⁻¹ f(D T D⁻¹) D`;
* `lp_bound_of_diagSim`: if `‖D⁻¹ y‖_p ≤ A ‖y‖_2`, `‖D x‖_2 ≤ B ‖x‖_p`,
  `W_2(D T D⁻¹) ⊆ W_p(T)` and the Crouzeix–Palencia inequality holds for `D T D⁻¹`, then
  `‖f(T) x‖_p ≤ (1 + √2) A B sup_{W_p(T)} |f| ‖x‖_p`;
* lower bound of the factor: `card_rpow_le_factor_of_two_le`, `card_rpow_le_factor_of_le_two`,
  `card_rpow_alpha_le_factor`: every admissible pair `(A, B)` has `A B ≥ n^{α_p}`; the transfer
  can never improve on the growth `n^{α_p}`;
* upper bound of the factor: `factor_bounds_of_two_le`, `factor_bounds_of_le_two`: if
  `lo ≤ d_j ≤ hi`, the pair `A = 1/lo`, `B = hi n^{1/2-1/p}` (`p ≥ 2`), respectively
  `A = n^{1/p-1/2}/lo`, `B = hi` (`p ≤ 2`) is admissible, so the optimal factor lies in
  `[n^{α_p}, (hi/lo) n^{α_p}]`;
* sharp Hölder values: `lpN_two_diagR_le_holder` (`p > 2`: `‖D‖_{p→2} ≤ ‖d‖_r`,
  `1/r = 1/2 - 1/p`) and `lpN_diagR_inv_le_holder` (`p < 2`: `‖D⁻¹‖_{2→p} ≤ ‖d⁻¹‖_s`,
  `1/s = 1/p - 1/2`); `lpN_two_diagR_holder_attained` shows the first is attained, so
  `‖D‖_{p→2} = ‖d‖_r` exactly for `p > 2`;
* `hasWBoundFor_of_diagSim`: if `lo ≤ d_j ≤ hi`, `W_2(D T D⁻¹) ⊆ W_p(T)` and Crouzeix–Palencia
  holds for `D T D⁻¹`, then `‖f(T)‖_{p→p} ≤ (1 + √2) (hi/lo) n^{α_p} sup_{W_p(T)} |f|`.
* graded nonnegative matrices with zero diagonal (e.g. weighted shifts `S_w`):
  `closedBall_subset_of_graded`, `spatialRangeN_eq_closedBall_of_graded`: `W_p(t)` is the closed
  disc of radius `max_m R_p(t, m)`, `R_p(t, m) = ∑ t_{jk} m_k^{1/p} m_j^{1-1/p}`;
  `diagSim_ofRealMatrix`, `hilbert_diagSim_subset_of_graded`: the inclusion
  `W_2(D t D⁻¹) ⊆ W_p(t)` follows from the scalar inequality
  `max_m R_2(D t D⁻¹, m) ≤ R_p(t, m')` (for weighted shifts: `r_2(S_{w'}) ≤ r_p(S_w)`,
  `w'_k = w_k d_k / d_{k+1}`).

The Crouzeix–Palencia inequality is used only as the named hypothesis `CrouzeixPalenciaBound`.

A uniform diagonal similarity does not exist in general: for `p ≠ 2` there is no `C_p` such
that every `T` admits a positive diagonal `d` with `W_2(D T D⁻¹) ⊆ W_p(T)` and
`max d / min d ≤ C_p` for all `n`. Indeed, with `S = D⁻¹`, `S' = D`, the obstructions
`SimilarityInclusionReduction.sqrt_card_le_of_similarity_inclusion_colOnes` (`p > 2`, column of
ones) and `SimilarityInclusionReduction.card_le_of_similarity_inclusion_rowOnes` (`p < 2`, row of
ones) force `max d / min d ≥ n^{α_p} / 2`. Müller–Tomilov, Question 4.18, is not decided here.
-/

open Real Complex Set Polynomial

namespace OperatorTheoryNotes.DiagonalSimilarityRangeInclusion

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.HilbertRangeInsideLpRange OperatorTheoryNotes.LpWeightedCrouzeixTransfer

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Diagonal similarity -/

/-- The diagonal matrix `diag(d)` with real entries. -/
def diagR (d : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal fun j => ((d j : ℝ) : ℂ)

/-- The diagonal similarity `D T D⁻¹`, `D = diag(d)`. -/
def diagSim (d : ι → ℝ) (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagR d * T * diagR fun j => (d j)⁻¹

theorem diagSim_apply (d : ι → ℝ) (T : Matrix ι ι ℂ) (j k : ι) :
    diagSim d T j k = ((d j : ℝ) : ℂ) * T j k * (((d k)⁻¹ : ℝ) : ℂ) := by
  simp [diagSim, diagR, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem diagR_mul_inv {d : ι → ℝ} (hd : ∀ j, d j ≠ 0) :
    diagR d * diagR (fun j => (d j)⁻¹) = 1 := by
  rw [diagR, diagR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hd j), Complex.ofReal_one]

theorem diagR_inv_mul {d : ι → ℝ} (hd : ∀ j, d j ≠ 0) :
    diagR (fun j => (d j)⁻¹) * diagR d = 1 := by
  rw [diagR, diagR, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hd j), Complex.ofReal_one]

/-- `f(T) = D⁻¹ f(D T D⁻¹) D`. -/
theorem aeval_eq_diagSim {d : ι → ℝ} (hd : ∀ j, d j ≠ 0) (T : Matrix ι ι ℂ) (f : ℂ[X]) :
    aeval T f = diagR (fun j => (d j)⁻¹) * aeval (diagSim d T) f * diagR d := by
  rw [diagSim, aeval_conj _ _ T (diagR_mul_inv hd) (diagR_inv_mul hd) f]
  calc aeval T f = (diagR (fun j => (d j)⁻¹) * diagR d) * aeval T f
          * (diagR (fun j => (d j)⁻¹) * diagR d) := by
        rw [diagR_inv_mul hd, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ## The transfer theorem -/

/-- **Transfer through a diagonal similarity.** If `‖D⁻¹ y‖_p ≤ A ‖y‖_2`, `‖D x‖_2 ≤ B ‖x‖_p`,
`W_2(D T D⁻¹) ⊆ W_p(T)` and `D T D⁻¹` satisfies the Crouzeix–Palencia inequality, then
`‖f(T) x‖_p ≤ (1 + √2) A B M ‖x‖_p` whenever `|f| ≤ M` on `W_p(T)`. -/
theorem lp_bound_of_diagSim {p : ℝ} (T : Matrix ι ι ℂ) {d : ι → ℝ} (hd : ∀ j, d j ≠ 0)
    (hCP : CrouzeixPalenciaBound (diagSim d T))
    (hincl : spatialRangeN 2 (diagSim d T) ⊆ spatialRangeN p T) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y) ≤ A * lpN 2 y)
    (hB : ∀ x, lpN 2 ((diagR d).mulVec x) ≤ B * lpN p x)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ (1 + √2) * (A * B) * M * lpN p x := by
  have hx : (aeval T f).mulVec x = (diagR fun j => (d j)⁻¹).mulVec
      ((aeval (diagSim d T) f).mulVec ((diagR d).mulVec x)) := by
    rw [aeval_eq_diagSim hd T f, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hC : 0 ≤ (1 + √2) * M := by positivity
  rw [hx]
  calc _ ≤ A * lpN 2 ((aeval (diagSim d T) f).mulVec ((diagR d).mulVec x)) := hA _
    _ ≤ A * ((1 + √2) * M * lpN 2 ((diagR d).mulVec x)) :=
        mul_le_mul_of_nonneg_left (hCP f M (fun z hz => hM z (hincl hz)) _) hA0
    _ ≤ A * ((1 + √2) * M * (B * lpN p x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB x) hC) hA0
    _ = _ := by ring

/-! ## Norm lemmas -/

theorem lpN_single {u : ℝ} (hu : 0 < u) (j : ι) (c : ℂ) : lpN u (Pi.single j c) = ‖c‖ := by
  unfold lpN
  rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [Pi.single_eq_of_ne hk, norm_zero, Real.zero_rpow hu.ne'])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hu.ne', Real.rpow_one]

omit [DecidableEq ι] in
theorem lpN_mono {u : ℝ} (hu : 0 ≤ u) {y z : ι → ℂ} (h : ∀ j, ‖y j‖ ≤ ‖z j‖) :
    lpN u y ≤ lpN u z := by
  unfold lpN
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (h j) hu) (by positivity)

theorem diagR_mulVec_apply (d : ι → ℝ) (x : ι → ℂ) (j : ι) :
    (diagR d).mulVec x j = ((d j : ℝ) : ℂ) * x j := by
  simp [diagR, Matrix.mulVec_diagonal]

theorem diagR_mulVec_single (d : ι → ℝ) (j : ι) :
    (diagR d).mulVec (Pi.single j 1) = Pi.single j ((d j : ℝ) : ℂ) := by
  funext i
  rw [diagR_mulVec_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem lpN_diagR_const {u : ℝ} (hu : 1 ≤ u) {d : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hdc : ∀ j, c ≤ |d j|) :
    c * (Fintype.card ι : ℝ) ^ (1 / u) ≤ lpN u ((diagR d).mulVec fun _ => 1) := by
  have h1 : lpN u (((c : ℝ) : ℂ) • fun _ : ι => (1 : ℂ)) = c * (Fintype.card ι : ℝ) ^ (1 / u) := by
    rw [lpN_smul hu, lpN_const_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [← h1]
  refine lpN_mono (by linarith) fun j => ?_
  rw [diagR_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc]
  exact hdc j

theorem lpN_diagR_const_le {u : ℝ} (hu : 1 ≤ u) {d : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hdc : ∀ j, |d j| ≤ c) :
    lpN u ((diagR d).mulVec fun _ => 1) ≤ c * (Fintype.card ι : ℝ) ^ (1 / u) := by
  have h1 : lpN u (((c : ℝ) : ℂ) • fun _ : ι => (1 : ℂ)) = c * (Fintype.card ι : ℝ) ^ (1 / u) := by
    rw [lpN_smul hu, lpN_const_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [← h1]
  refine lpN_mono (by linarith) fun j => ?_
  rw [diagR_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc]
  exact hdc j

theorem lpN_diagR_le {u : ℝ} (hu : 0 < u) {d : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hdc : ∀ j, |d j| ≤ c) (x : ι → ℂ) :
    lpN u ((diagR d).mulVec x) ≤ c * lpN u x :=
  lpN_diagonal_mulVec_le hu _ hc (fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hdc j) x

/-! ## The factor `‖D⁻¹‖_{2→p} ‖D‖_{p→2}` is at least `n^{α_p}` -/

/-- **Lower bound, `p ≥ 2`.** For every admissible pair `‖D⁻¹ y‖_p ≤ A ‖y‖_2`,
`‖D x‖_2 ≤ B ‖x‖_p` one has `A B ≥ n^{1/2 - 1/p}`. -/
theorem card_rpow_le_factor_of_two_le [Nonempty ι] {p : ℝ} (hp : 2 ≤ p) {d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {A B : ℝ}
    (hA : ∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y) ≤ A * lpN 2 y)
    (hB : ∀ x, lpN 2 ((diagR d).mulVec x) ≤ B * lpN p x) :
    (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) ≤ A * B := by
  have hp0 : 0 < p := by linarith
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hd0 := hd j0
  -- `A ≥ 1 / d_{j0}`
  have hA1 : (d j0)⁻¹ ≤ A := by
    have h := hA (Pi.single j0 1)
    rw [diagR_mulVec_single, lpN_single hp0, lpN_single (by norm_num), norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd0)] at h
    exact h
  -- `B n^{1/p} ≥ d_{j0} n^{1/2}`
  have hB1 : d j0 * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) ≤ B * (Fintype.card ι : ℝ) ^ (1 / p) := by
    have h := hB fun _ => 1
    rw [lpN_const_one] at h
    refine le_trans ?_ h
    have := lpN_diagR_const (u := 2) (by norm_num) hd0.le
      (fun j => by rw [abs_of_pos (hd j)]; exact hj0 j (Finset.mem_univ _)) (d := d)
    simpa using this
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsplit : (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ)
      = (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) * (Fintype.card ι : ℝ) ^ (1 / p) := by
    rw [← Real.rpow_add hn]; ring_nf
  have hq : 0 < (Fintype.card ι : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn _
  rw [hsplit] at hB1
  have hB2 : d j0 * (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) ≤ B := by
    have := hB1
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hq
  have hB0 : 0 ≤ B := le_trans (by positivity) hB2
  calc (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p)
      = (d j0)⁻¹ * (d j0 * (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p)) := by
        field_simp
    _ ≤ A * B := mul_le_mul hA1 hB2 (by positivity) (le_trans (by positivity) hA1)

/-- **Lower bound, `p ≤ 2`.** For every admissible pair one has `A B ≥ n^{1/p - 1/2}` (the proof
does not use `p ≤ 2`; for `p > 2` the statement is weaker than the previous one). -/
theorem card_rpow_le_factor_of_le_two [Nonempty ι] {p : ℝ} (hp1 : 1 ≤ p)
    {d : ι → ℝ} (hd : ∀ j, 0 < d j) {A B : ℝ}
    (hA : ∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y) ≤ A * lpN 2 y)
    (hB : ∀ x, lpN 2 ((diagR d).mulVec x) ≤ B * lpN p x) :
    (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) ≤ A * B := by
  have hp0 : 0 < p := by linarith
  obtain ⟨j1, -, hj1⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hd1 := hd j1
  have hdne : ∀ j, d j ≠ 0 := fun j => (hd j).ne'
  -- `B ≥ d_{j1}`
  have hB1 : d j1 ≤ B := by
    have h := hB (Pi.single j1 1)
    rw [diagR_mulVec_single, lpN_single (by norm_num), lpN_single hp0, norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd1] at h
    exact h
  -- `n^{1/p} ≤ A ‖D 𝟙‖_2 ≤ A d_{j1} n^{1/2}`
  have hA1 : (Fintype.card ι : ℝ) ^ (1 / p) ≤ A * (d j1 * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ)) := by
    have h := hA ((diagR d).mulVec fun _ => 1)
    rw [Matrix.mulVec_mulVec, diagR_inv_mul hdne, Matrix.one_mulVec, lpN_const_one] at h
    refine le_trans h ?_
    have hA0 : 0 ≤ A := by
      by_contra hneg
      push Not at hneg
      have : A * lpN 2 ((diagR d).mulVec fun _ => (1 : ℂ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (lpN_nonneg _ _)
      have hpos : 0 < (Fintype.card ι : ℝ) ^ (1 / p) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hA0
    have := lpN_diagR_const_le (u := 2) (by norm_num) hd1.le
      (fun j => by rw [abs_of_pos (hd j)]; exact hj1 j (Finset.mem_univ _)) (d := d)
    simpa using this
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsplit : (Fintype.card ι : ℝ) ^ (1 / p)
      = (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn]; ring_nf
  have hq : 0 < (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
  rw [hsplit] at hA1
  have hA2 : (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) ≤ A * d j1 := by
    have := hA1
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hq
  have hA0 : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    have : A * d j1 < 0 := mul_neg_of_neg_of_pos hneg hd1
    have : 0 < (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) := Real.rpow_pos_of_pos hn _
    linarith
  exact le_trans hA2 (mul_le_mul_of_nonneg_left hB1 hA0)

/-- **The transfer factor is at least `n^{α_p}`**, `α_p = |1/p - 1/2|`, for every admissible
pair `(A, B)` and every positive diagonal `d`. -/
theorem card_rpow_alpha_le_factor [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) {d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {A B : ℝ}
    (hA : ∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y) ≤ A * lpN 2 y)
    (hB : ∀ x, lpN 2 ((diagR d).mulVec x) ≤ B * lpN p x) :
    (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| ≤ A * B := by
  have hp0 : 0 < p := by linarith
  rcases le_total p 2 with h2 | h2
  · rw [abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hp0 h2))]
    exact card_rpow_le_factor_of_le_two hp hd hA hB
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) h2))]
    exact card_rpow_le_factor_of_two_le h2 hd hA hB

/-! ## The factor is at most `(max d / min d) n^{α_p}` -/

/-- **Upper bound, `p ≥ 2`.** If `0 < lo ≤ d_j ≤ hi`, then `A = 1/lo`, `B = hi n^{1/2 - 1/p}`
is an admissible pair. -/
theorem factor_bounds_of_two_le {p : ℝ} (hp : 2 ≤ p) {d : ι → ℝ} {lo hi : ℝ} (hlo : 0 < lo)
    (hlohi : lo ≤ hi) (hd : ∀ j, lo ≤ d j ∧ d j ≤ hi) :
    (∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y) ≤ lo⁻¹ * lpN 2 y) ∧
    (∀ x, lpN 2 ((diagR d).mulVec x)
      ≤ (hi * (Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p)) * lpN p x) := by
  have hp0 : 0 < p := by linarith
  have hpos : ∀ j, 0 < d j := fun j => lt_of_lt_of_le hlo (hd j).1
  have hhi : 0 ≤ hi := le_trans hlo.le hlohi
  constructor
  · intro y
    calc _ ≤ lo⁻¹ * lpN p y := lpN_diagR_le hp0 (inv_nonneg.2 hlo.le) (fun j => by
            rw [abs_of_pos (inv_pos.2 (hpos j))]; exact inv_anti₀ hlo (hd j).1) y
      _ ≤ lo⁻¹ * lpN 2 y :=
          mul_le_mul_of_nonneg_left (lpN_anti (by norm_num) hp y) (inv_nonneg.2 hlo.le)
  · intro x
    calc _ ≤ hi * lpN 2 x := lpN_diagR_le (by norm_num) hhi
            (fun j => by rw [abs_of_pos (hpos j)]; exact (hd j).2) x
      _ ≤ hi * ((Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) * lpN p x) :=
          mul_le_mul_of_nonneg_left (lpN_le_card_rpow_mul (by norm_num) hp x) hhi
      _ = _ := by ring

/-- **Upper bound, `p ≤ 2`.** If `0 < lo ≤ d_j ≤ hi`, then `A = n^{1/p - 1/2}/lo`, `B = hi` is
an admissible pair. -/
theorem factor_bounds_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp : p ≤ 2) {d : ι → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hlohi : lo ≤ hi) (hd : ∀ j, lo ≤ d j ∧ d j ≤ hi) :
    (∀ y, lpN p ((diagR fun j => (d j)⁻¹).mulVec y)
      ≤ (lo⁻¹ * (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2)) * lpN 2 y) ∧
    (∀ x, lpN 2 ((diagR d).mulVec x) ≤ hi * lpN p x) := by
  have hp0 : 0 < p := by linarith
  have hpos : ∀ j, 0 < d j := fun j => lt_of_lt_of_le hlo (hd j).1
  constructor
  · intro y
    have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2)
            * lpN 2 ((diagR fun j => (d j)⁻¹).mulVec y) := lpN_le_card_rpow_mul hp0 hp _
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (lo⁻¹ * lpN 2 y) :=
          mul_le_mul_of_nonneg_left (lpN_diagR_le (by norm_num) (inv_nonneg.2 hlo.le)
            (fun j => by rw [abs_of_pos (inv_pos.2 (hpos j))]; exact inv_anti₀ hlo (hd j).1) y)
            hN
      _ = _ := by ring
  · intro x
    have hhi : 0 ≤ hi := le_trans hlo.le hlohi
    calc _ ≤ hi * lpN 2 x := lpN_diagR_le (by norm_num) hhi
            (fun j => by rw [abs_of_pos (hpos j)]; exact (hd j).2) x
      _ ≤ hi * lpN p x := mul_le_mul_of_nonneg_left (lpN_anti hp0 hp x) hhi

/-! ## Sharp Hölder values -/

/-- Weighted Hölder inequality: `‖c ⊙ x‖_u ≤ ‖c‖_s ‖x‖_v` for `1/s + 1/v = 1/u`. -/
theorem lpN_diagR_le_holder {s v u : ℝ} (h : s.HolderTriple v u) {c : ι → ℝ}
    (hc : ∀ j, 0 ≤ c j) (x : ι → ℂ) :
    lpN u ((diagR c).mulVec x) ≤ (∑ j, c j ^ s) ^ (1 / s) * lpN v x := by
  have hu : 0 < u := h.pos'
  have hs := h.left_pos
  have hv := h.right_pos
  have hH := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ h (f := c) (g := fun j => ‖x j‖)
    (fun j _ => hc j) (fun j _ => norm_nonneg _)
  have hS1 : 0 ≤ ∑ j, c j ^ s := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hc j) _
  have hS2 : 0 ≤ ∑ j, ‖x j‖ ^ v := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hL : ∑ j, ‖(diagR c).mulVec x j‖ ^ u = ∑ j, (c j * ‖x j‖) ^ u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagR_mulVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc j)]
  unfold lpN
  rw [hL]
  have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (mul_nonneg (hc j) (norm_nonneg _)) _) hH (by positivity : (0 : ℝ) ≤ 1 / u)
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _), ← Real.rpow_mul hS1,
    ← Real.rpow_mul hS2]
  congr 2 <;> field_simp

/-- **`‖D‖_{p→2} ≤ ‖d‖_r`** for `p > 2`, `1/r = 1/2 - 1/p`. -/
theorem lpN_two_diagR_le_holder {p : ℝ} (hp : 2 < p) {d : ι → ℝ} (hd : ∀ j, 0 ≤ d j)
    (x : ι → ℂ) :
    lpN 2 ((diagR d).mulVec x) ≤ (∑ j, d j ^ (1 / 2 - 1 / p)⁻¹) ^ (1 / (1 / 2 - 1 / p)⁻¹)
      * lpN p x := by
  have hr : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp
  refine lpN_diagR_le_holder ⟨?_, inv_pos.2 hr, by linarith⟩ hd x
  rw [inv_inv]; ring

/-- **`‖D⁻¹‖_{2→p} ≤ ‖d⁻¹‖_s`** for `1 ≤ p < 2`, `1/s = 1/p - 1/2`. -/
theorem lpN_diagR_inv_le_holder {p : ℝ} (hp1 : 1 ≤ p) (hp : p < 2) {d : ι → ℝ}
    (hd : ∀ j, 0 ≤ d j) (y : ι → ℂ) :
    lpN p ((diagR fun j => (d j)⁻¹).mulVec y)
      ≤ (∑ j, (d j)⁻¹ ^ (1 / p - 1 / 2)⁻¹) ^ (1 / (1 / p - 1 / 2)⁻¹) * lpN 2 y := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < 1 / p - 1 / 2 := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hp0 hp
  refine lpN_diagR_le_holder ⟨?_, inv_pos.2 hs, by norm_num⟩ (fun j => inv_nonneg.2 (hd j)) y
  rw [inv_inv, one_div, one_div]; ring

/-- **Attainment for `p > 2`.** The vector `x_j = d_j^{r/p}` gives equality
`‖D x‖_2 = ‖d‖_r ‖x‖_p`, `1/r = 1/2 - 1/p`; hence `‖D‖_{p→2} = ‖d‖_r`. -/
theorem lpN_two_diagR_holder_attained {p : ℝ} (hp : 2 < p) {d : ι → ℝ} (hd : ∀ j, 0 < d j) :
    lpN 2 ((diagR d).mulVec fun j => ((d j ^ ((1 / 2 - 1 / p)⁻¹ / p) : ℝ) : ℂ))
      = (∑ j, d j ^ (1 / 2 - 1 / p)⁻¹) ^ (1 / (1 / 2 - 1 / p)⁻¹)
        * lpN p (fun j => ((d j ^ ((1 / 2 - 1 / p)⁻¹ / p) : ℝ) : ℂ)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp
  set r := (1 / 2 - 1 / p)⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 hr0
  set S := ∑ j, d j ^ r with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (hd j) _).le
  have hL : ∑ j, ‖(diagR d).mulVec (fun j => ((d j ^ (r / p) : ℝ) : ℂ)) j‖ ^ (2 : ℝ) = S := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdj := hd j
    rw [diagR_mulVec_apply, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hdj (Real.rpow_pos_of_pos hdj _))]
    rw [show d j * d j ^ (r / p) = d j ^ (1 + r / p) by
      rw [Real.rpow_add hdj, Real.rpow_one], ← Real.rpow_mul hdj.le]
    congr 1
    field_simp
    rw [hr]; field_simp; ring
  have hR : ∑ j, ‖((d j ^ (r / p) : ℝ) : ℂ)‖ ^ p = S := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdj := hd j
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hdj _),
      ← Real.rpow_mul hdj.le, div_mul_cancel₀ _ hp0.ne']
  unfold lpN
  rw [hL, hR, ← Real.rpow_add' hS0]
  · congr 1
    rw [hr]; field_simp; ring
  · rw [hr]; field_simp; positivity

/-! ## The conditional `ℓ_p` bound with bounded spread -/

/-- **Conditional bound with bounded spread.** If `0 < lo ≤ d_j ≤ hi`, `W_2(D T D⁻¹) ⊆ W_p(T)`
and `D T D⁻¹` satisfies the Crouzeix–Palencia inequality, then
`‖f(T)‖_{p→p} ≤ (1 + √2) (hi/lo) n^{α_p} sup_{W_p(T)} |f|`, `α_p = |1/p - 1/2|`. -/
theorem lp_bound_of_diagSim_spread {p : ℝ} (hp : 1 ≤ p) (T : Matrix ι ι ℂ) {d : ι → ℝ}
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hd : ∀ j, lo ≤ d j ∧ d j ≤ hi)
    (hCP : CrouzeixPalenciaBound (diagSim d T))
    (hincl : spatialRangeN 2 (diagSim d T) ⊆ spatialRangeN p T)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x)
      ≤ (1 + √2) * (hi / lo * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hdne : ∀ j, d j ≠ 0 := fun j => (lt_of_lt_of_le hlo (hd j).1).ne'
  rcases le_total p 2 with h2 | h2
  · obtain ⟨hA, hB⟩ := factor_bounds_of_le_two hp h2 hlo hlohi hd
    have := lp_bound_of_diagSim T hdne hCP hincl
      (by positivity) hA hB f hM0 hM x
    rw [abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hp0 h2))]
    convert this using 3
    field_simp
  · obtain ⟨hA, hB⟩ := factor_bounds_of_two_le h2 hlo hlohi hd
    have := lp_bound_of_diagSim T hdne hCP hincl (inv_nonneg.2 hlo.le) hA hB f hM0 hM x
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) h2))]
    convert this using 3
    field_simp

/-- The same bound in the `p`-th power form `HasWBoundFor`. -/
theorem hasWBoundFor_of_diagSim {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {d : ι → ℝ}
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hd : ∀ j, lo ≤ d j ∧ d j ≤ hi)
    (hCP : CrouzeixPalenciaBound (diagSim d T))
    (hincl : spatialRangeN 2 (diagSim d T) ⊆ spatialRangeN p T) :
    HasWBoundFor p T ((1 + √2) * (hi / lo * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|)) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have hK : 0 ≤ (1 + √2) * (hi / lo * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
    have : 0 ≤ hi / lo := div_nonneg (le_trans hlo.le hlohi) hlo.le
    positivity
  rw [← lpN_le_iff_sum_rpow hp0 (mul_nonneg hK hM0)]
  have h := lp_bound_of_diagSim_spread hp.le T hlo hlohi hd hCP hincl f hM0 hM x
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ## Graded nonnegative matrices: the spatial range is a disc -/

section GradedDisc

variable {n : ℕ}

/-- **Intermediate values of the real pairing.** For real `t` with zero diagonal, every
`ρ ∈ [0, R_p(t, m')]` is a value `R_p(t, μ)` on the simplex. -/
theorem exists_mass_realMassPairing_eq {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (hdiag : ∀ j, t j j = 0) {m' : Fin n → ℝ} (hm' : ∀ j, 0 ≤ m' j) (hs' : ∑ j, m' j = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ realMassPairing p t m') :
    ∃ μ : Fin n → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ realMassPairing p t μ = ρ := by
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs'
  obtain ⟨i₀⟩ := hne
  set e : Fin n → ℝ := fun j => if j = i₀ then 1 else 0 with he
  set F : ℝ → ℝ := fun s => realMassPairing p t (fun j => (1 - s) * e j + s * m' j) with hF
  have hFc : Continuous F := continuous_realMassPairing_path p hp t e m'
  have hF0 : F 0 = 0 := by
    simp only [hF, sub_zero, one_mul, zero_mul, add_zero]
    exact realMassPairing_vertex p hp hdiag i₀
  have hF1 : F 1 = realMassPairing p t m' := by simp [hF]
  have hmem : ρ ∈ Icc (F 0) (F 1) := ⟨by rw [hF0]; exact hρ0, by rw [hF1]; exact hρ⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hFs⟩ := intermediate_value_Icc zero_le_one hFc.continuousOn hmem
  set μ : Fin n → ℝ := fun j => (1 - s) * e j + s * m' j with hμ
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => by
    have : 0 ≤ e j := by simp only [he]; split_ifs <;> norm_num
    have := hm' j
    simp only [hμ]; nlinarith
  have hμs : ∑ j, μ j = 1 := by
    simp only [hμ, Finset.sum_add_distrib, ← Finset.mul_sum, hs', he, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  exact ⟨μ, hμ0, hμs, hFs⟩

/-- **Discs inside `W_p` of a graded matrix.** For real `t` with zero diagonal, graded
(`t j k ≠ 0 → g k - g j = 1`), the closed disc of radius `R_p(t, m')` is contained in
`W_p(t)` for every probability vector `m'`. -/
theorem closedBall_subset_of_graded {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (hdiag : ∀ j, t j j = 0) {g : Fin n → ℝ} (hg : ∀ j k, t j k ≠ 0 → g k - g j = 1)
    {m' : Fin n → ℝ} (hm' : ∀ j, 0 ≤ m' j) (hs' : ∑ j, m' j = 1) :
    Metric.closedBall (0 : ℂ) (realMassPairing p t m') ⊆ spatialRangeN p (ofRealMatrix t) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  obtain ⟨μ, hμ0, hμs, hFs⟩ :=
    exists_mass_realMassPairing_eq hp t hdiag hm' hs' (norm_nonneg z) hz
  have hpt := massPairing_mem hp (ofRealMatrix t) hμ0 hμs (fun j => arg z * g j)
  rw [massPairing_graded p t μ hg, hFs, mul_comm] at hpt
  rwa [Complex.norm_mul_exp_arg_mul_I] at hpt

/-- Points of `W_p(t)`, `t ≥ 0`, are bounded by the real pairing of their mass. -/
theorem exists_mass_norm_le_of_mem {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) {z : ℂ} (hz : z ∈ spatialRangeN p (ofRealMatrix t)) :
    ∃ m : Fin n → ℝ, (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1 ∧ ‖z‖ ≤ realMassPairing p t m := by
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem hp _ hz
  exact ⟨m, hm, hs, norm_massPairing_le_real p ht hm θ⟩

/-- **The spatial range of a graded nonnegative matrix is a disc.** If `t ≥ 0` has zero
diagonal, is graded, and `m'` maximises `R_p(t, ·)` on the simplex, then
`W_p(t) = {|z| ≤ R_p(t, m')}`. (For weighted shifts: `W_p(S_w)` is the disc of radius
`r_p = max_m ∑ w_k m_k^{1-1/p} m_{k+1}^{1/p}`.) -/
theorem spatialRangeN_eq_closedBall_of_graded {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hdiag : ∀ j, t j j = 0) {g : Fin n → ℝ}
    (hg : ∀ j k, t j k ≠ 0 → g k - g j = 1) {m' : Fin n → ℝ} (hm' : ∀ j, 0 ≤ m' j)
    (hs' : ∑ j, m' j = 1)
    (hmax : ∀ m : Fin n → ℝ, (∀ j, 0 ≤ m j) → ∑ j, m j = 1 →
      realMassPairing p t m ≤ realMassPairing p t m') :
    spatialRangeN p (ofRealMatrix t) = Metric.closedBall (0 : ℂ) (realMassPairing p t m') := by
  refine Set.Subset.antisymm (fun z hz => ?_) (closedBall_subset_of_graded hp t hdiag hg hm' hs')
  obtain ⟨m, hm, hs, hle⟩ := exists_mass_norm_le_of_mem hp t ht hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hle.trans (hmax m hm hs)

/-- `D t D⁻¹` for a real matrix `t` is the real matrix `t_{jk} d_j / d_k`. -/
theorem diagSim_ofRealMatrix (d : Fin n → ℝ) (t : Fin n → Fin n → ℝ) :
    diagSim d (ofRealMatrix t) = ofRealMatrix fun j k => d j * t j k * (d k)⁻¹ := by
  ext j k
  rw [diagSim_apply]
  simp [ofRealMatrix]

/-- **Scalar inclusion criterion for graded nonnegative matrices.** Let `t ≥ 0` be graded with
zero diagonal, `d > 0`, and `m'` a probability vector. If
`R_2(D t D⁻¹, m) ≤ R_p(t, m')` for every probability vector `m`, then
`W_2(D t D⁻¹) ⊆ W_p(t)`. -/
theorem hilbert_diagSim_subset_of_graded {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hdiag : ∀ j, t j j = 0) {g : Fin n → ℝ}
    (hg : ∀ j k, t j k ≠ 0 → g k - g j = 1) {d : Fin n → ℝ} (hd : ∀ j, 0 < d j)
    {m' : Fin n → ℝ} (hm' : ∀ j, 0 ≤ m' j) (hs' : ∑ j, m' j = 1)
    (hrad : ∀ m : Fin n → ℝ, (∀ j, 0 ≤ m j) → ∑ j, m j = 1 →
      realMassPairing 2 (fun j k => d j * t j k * (d k)⁻¹) m ≤ realMassPairing p t m') :
    spatialRangeN 2 (diagSim d (ofRealMatrix t)) ⊆ spatialRangeN p (ofRealMatrix t) := by
  intro z hz
  rw [diagSim_ofRealMatrix] at hz
  have ht' : ∀ j k, 0 ≤ d j * t j k * (d k)⁻¹ := fun j k =>
    mul_nonneg (mul_nonneg (hd j).le (ht j k)) (inv_nonneg.2 (hd k).le)
  obtain ⟨m, hm, hs, hle⟩ := exists_mass_norm_le_of_mem (by norm_num) _ ht' hz
  refine closedBall_subset_of_graded hp t hdiag hg hm' hs' ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hle.trans (hrad m hm hs)

end GradedDisc

end

end OperatorTheoryNotes.DiagonalSimilarityRangeInclusion
