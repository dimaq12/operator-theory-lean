import Mathlib

/-!
# Incomplete tensor products: a norm model, and slow diffusive modes

Part G concerns the question raised by Oliva-Maza and Tomilov (arXiv:2606.02807, Section 5.2,
after Remark 5.2) on incomplete infinite tensor products `⨂^y A_n`. That question is answered
in the same preprint (arXiv:2606.02807, Theorem 6.2); the statements below only formalize the
norm mechanism in a model, and no infinite tensor product is constructed.

* `guichardet_automatic_bound` (with `pos_of_tendsto_prod`, `tendsto_tail_prod`,
  `prod_bounded_of_tail_bound`, `exists_unit_almost_norming`): assuming the norm of the image
  of an elementary tensor is the product of the factor norms, a nonzero bounded image forces
  `sup_N ∏_{n<N} ‖A_n‖ < ∞`;
* `guichardet_degenerate_counterexample` (`norm_D`, `norm_D_e0`, `degenerate_truncated_bound`):
  for `A_n = diag(1/2, 2)` and `y_n = e_0` all image norms tend to `0` while `∏ ‖A_n‖` is unbounded.

Part D concerns Król, Latushkin and Tomilov (arXiv:2611.14951):

* `commuting_pencil_bound`: `‖b/(isb + a)‖ ≤ 1/|s|` (exponent `θ = 1` in commuting models);
* `slowRoot_is_root`, `slowRoot_le`, `le_slowRoot`, `slow_mode_gap`, `slow_mode_gap_uniform`,
  `slow_mode_gap_uniform_range`, `pow_mul_exp_neg_le`: the `1/t` and `1/t²` gaps between the
  slow hyperbolic mode and the parabolic mode.

The authors' question for `θ ∈ (0,1)` (arXiv:2611.14951, Theorem 1.4 and Section 5.2) remains
open.
-/

open Finset Filter Topology

namespace OperatorTheoryNotes.IncompleteTensorProducts

/-! ## Part G1: scalar core -/

/-- If a product of non-negative reals converges to a positive limit, every factor is positive. -/
theorem pos_of_tendsto_prod (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (P : ℝ) (hP : 0 < P)
    (hlim : Tendsto (fun N => ∏ n ∈ range N, b n) atTop (𝓝 P)) : ∀ n, 0 < b n := by
  intro m
  rcases (hb m).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : Tendsto (fun N => ∏ n ∈ range N, b n) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop m] with N hN
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) h.symm).symm
    exact hP.ne' (tendsto_nhds_unique hlim hz)

/-- Tail products: `∏_{N ≤ n < K} b_n → P / ∏_{n<N} b_n`. -/
theorem tendsto_tail_prod (b : ℕ → ℝ) (hpos : ∀ n, 0 < b n) (P : ℝ)
    (hlim : Tendsto (fun N => ∏ n ∈ range N, b n) atTop (𝓝 P)) (N : ℕ) :
    Tendsto (fun K => ∏ n ∈ Ico N K, b n) atTop (𝓝 (P / ∏ n ∈ range N, b n)) := by
  have hne : (∏ n ∈ range N, b n) ≠ 0 :=
    (Finset.prod_pos fun n _ => hpos n).ne'
  have h := hlim.div_const (∏ n ∈ range N, b n)
  apply h.congr'
  filter_upwards [eventually_ge_atTop N] with K hK
  rw [← Finset.prod_range_mul_prod_Ico b hK]
  field_simp

/-- Scalar core of the automatic bound. -/
theorem prod_bounded_of_tail_bound (a b : ℕ → ℝ) (P M : ℝ) (hP : 0 < P)
    (hpos : ∀ n, 0 < b n)
    (hlim : Tendsto (fun N => ∏ n ∈ range N, b n) atTop (𝓝 P))
    (hbound : ∀ N, (∏ n ∈ range N, a n) * (P / ∏ n ∈ range N, b n) ≤ M) :
    ∃ C, ∀ N, ∏ n ∈ range N, a n ≤ C := by
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  refine ⟨|M| * B / P, fun N => ?_⟩
  have hbN : 0 < ∏ n ∈ range N, b n := Finset.prod_pos fun n _ => hpos n
  have hBN : ∏ n ∈ range N, b n ≤ B := hB ⟨N, rfl⟩
  have h1 := hbound N
  have key : ∏ n ∈ range N, a n
      = ((∏ n ∈ range N, a n) * (P / ∏ n ∈ range N, b n)) * (∏ n ∈ range N, b n) / P := by
    field_simp
  rw [key]
  apply div_le_div_of_nonneg_right _ hP.le
  calc ((∏ n ∈ range N, a n) * (P / ∏ n ∈ range N, b n)) * (∏ n ∈ range N, b n)
      ≤ M * (∏ n ∈ range N, b n) := mul_le_mul_of_nonneg_right h1 hbN.le
    _ ≤ |M| * (∏ n ∈ range N, b n) := mul_le_mul_of_nonneg_right (le_abs_self M) hbN.le
    _ ≤ |M| * B := mul_le_mul_of_nonneg_left hBN (abs_nonneg M)

/-! ## Part G1: operator form -/

section Operators

variable {𝕜 : Type*} [RCLike 𝕜] {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, NormedSpace 𝕜 (H n)]

/-- For `t < 1` every operator almost attains its norm on the closed unit ball. -/
theorem exists_unit_almost_norming (n : ℕ) (A : H n →L[𝕜] H n) {t : ℝ}
    (ht1 : t < 1) : ∃ u : H n, ‖u‖ ≤ 1 ∧ t * ‖A‖ ≤ ‖A u‖ := by
  rcases (norm_nonneg A).lt_or_eq with h | h
  · obtain ⟨x, hx, hlt⟩ := A.exists_lt_apply_of_lt_opNorm
      (show t * ‖A‖ < ‖A‖ by nlinarith)
    exact ⟨x, hx.le, hlt.le⟩
  · exact ⟨0, by simp, by rw [← h]; simp⟩

/-- **Automatic boundedness in the non-vanishing regime.**
`T N` is the tail value `lim_K ∏_{N ≤ n < K} ‖A_n y_n‖`; the hypothesis `hM` says that the
factorwise images of the elementary tensors `u_0 ⊗ … ⊗ u_{N-1} ⊗ y_N ⊗ …` with `‖u_n‖ ≤ 1`
have norm at most `M`.  If `∏ ‖A_n y_n‖ → P > 0`, then the partial products of the operator
norms are uniformly bounded. -/
theorem guichardet_automatic_bound (A : ∀ n, H n →L[𝕜] H n) (y : ∀ n, H n)
    (P M : ℝ) (hP : 0 < P)
    (hlim : Tendsto (fun N => ∏ n ∈ range N, ‖A n (y n)‖) atTop (𝓝 P))
    (T : ℕ → ℝ) (hT : ∀ N, Tendsto (fun K => ∏ n ∈ Ico N K, ‖A n (y n)‖) atTop (𝓝 (T N)))
    (hM : ∀ N (u : ∀ n, H n), (∀ n, ‖u n‖ ≤ 1) → (∏ n ∈ range N, ‖A n (u n)‖) * T N ≤ M) :
    ∃ C, ∀ N, ∏ n ∈ range N, ‖A n‖ ≤ C := by
  have hpos := pos_of_tendsto_prod (fun n => ‖A n (y n)‖) (fun n => norm_nonneg _) P hP hlim
  have hTN : ∀ N, T N = P / ∏ n ∈ range N, ‖A n (y n)‖ := fun N =>
    tendsto_nhds_unique (hT N) (tendsto_tail_prod (fun n => ‖A n (y n)‖) hpos P hlim N)
  apply prod_bounded_of_tail_bound (fun n => ‖A n‖) (fun n => ‖A n (y n)‖) P M hP hpos hlim
  intro N
  rw [← hTN N]
  set c := ∏ n ∈ range N, ‖A n‖ with hc
  have hTpos : 0 ≤ T N := by
    rw [hTN N]; exact div_nonneg hP.le (Finset.prod_nonneg fun n _ => norm_nonneg _)
  have hstep : ∀ t : ℝ, 0 ≤ t → t < 1 → t ^ N * c * T N ≤ M := by
    intro t ht0 ht1
    choose u hu1 hu2 using fun n => exists_unit_almost_norming (𝕜 := 𝕜) n (A n) ht1
    have hprod : t ^ N * c ≤ ∏ n ∈ range N, ‖A n (u n)‖ := by
      have : t ^ N * c = ∏ n ∈ range N, (t * ‖A n‖) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [this]
      exact Finset.prod_le_prod₀ (fun n _ => mul_nonneg ht0 (norm_nonneg _)) fun n _ => hu2 n
    exact (mul_le_mul_of_nonneg_right hprod hTpos).trans (hM N u hu1)
  have hcont : Tendsto (fun t : ℝ => t ^ N * c * T N) (𝓝[<] 1) (𝓝 (1 ^ N * c * T N)) :=
    ((Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ^ N * c * T N ≤ M := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hstep t ht.1.le ht.2
  have := le_of_tendsto hcont hev
  simpa using this

end Operators

/-! ## Part G2: the degenerate example `diag(1/2, 2)` -/

/-- Diagonal operator on Euclidean `ℝ²`. -/
noncomputable def diagLin (d : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i => d i * x.ofLp i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

/-- `D = diag(1/2, 2)`. -/
noncomputable def D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (diagLin ![1/2, 2])

theorem D_apply_ofLp (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (D x).ofLp i = ![1/2, 2] i * x.ofLp i := rfl

theorem norm_sq_D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ‖D x‖ ^ 2 = (x.ofLp 0 / 2) ^ 2 + (2 * x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, D_apply_ofLp, D_apply_ofLp]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

theorem norm_D_apply_le (x : EuclideanSpace ℝ (Fin 2)) : ‖D x‖ ≤ 2 * ‖x‖ := by
  have h1 := norm_sq_D_apply x
  have h2 := norm_sq_euclid2 x
  have hsq : ‖D x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    have h4 : (2 * ‖x‖) ^ 2 = 4 * ‖x‖ ^ 2 := by ring
    rw [h1, h4, h2]; nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Reference vector `y_n = e_0`. -/
noncomputable def e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Sector vector `z_n = e_1`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem norm_D_e0 : ‖D e0‖ = 1 / 2 := by
  have h' : ‖D e0‖ ^ 2 = (1 / 2) ^ 2 := by rw [norm_sq_D_apply]; norm_num [e0]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h'

theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

theorem norm_D_e1 : ‖D e1‖ = 2 := by
  have h' : ‖D e1‖ ^ 2 = 2 ^ 2 := by rw [norm_sq_D_apply]; simp [e1]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h'

theorem norm_D : ‖D‖ = 2 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_D_apply_le
  · have := D.le_opNorm e1
    rw [norm_D_e1, norm_e1, mul_one] at this
    exact this

/-- `∏_{n<N} ‖A_n‖ = 2^N` for `A_n = D`: the partial products are unbounded. -/
theorem degenerate_prod_norm (N : ℕ) : ∏ _n ∈ range N, ‖D‖ = 2 ^ N := by
  simp [norm_D]

theorem degenerate_prod_norm_unbounded : ¬ ∃ C : ℝ, ∀ N, ∏ _n ∈ range N, ‖D‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have := hC N
  rw [degenerate_prod_norm] at this
  linarith

/-- The reference products `∏_{n<N} ‖D y_n‖` tend to `0`, so `P = 0`. -/
theorem degenerate_ref_prod_tendsto_zero :
    Tendsto (fun N => ∏ _n ∈ range N, ‖D e0‖) atTop (𝓝 0) := by
  simp only [norm_D_e0, Finset.prod_const, Finset.card_range]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Every tail value of the degenerate example is `0`. -/
theorem degenerate_tail_tendsto_zero (N : ℕ) :
    Tendsto (fun K => ∏ _n ∈ Ico N K, ‖D e0‖) atTop (𝓝 0) := by
  simp only [norm_D_e0, Finset.prod_const, Nat.card_Ico]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_sub_atTop_nat N)

/-- **Degenerate regime.** For `A_n = diag(1/2,2)`, `y_n = e_0`: the factorwise image of every
elementary tensor `u_0 ⊗ … ⊗ u_{N-1} ⊗ e_0 ⊗ e_0 ⊗ …` has norm `0` (so the factorwise incomplete
product is the zero operator and in particular bounded), while `∏_{n<N} ‖A_n‖ = 2^N` is unbounded
and the reference product tends to `0`. -/
theorem guichardet_degenerate_counterexample :
    (∀ N (u : ℕ → EuclideanSpace ℝ (Fin 2)),
        Tendsto (fun K => (∏ n ∈ range N, ‖D (u n)‖) * ∏ _n ∈ Ico N K, ‖D e0‖) atTop (𝓝 0)) ∧
    Tendsto (fun N => ∏ _n ∈ range N, ‖D e0‖) atTop (𝓝 0) ∧
    ¬ ∃ C : ℝ, ∀ N, ∏ _n ∈ range N, ‖D‖ ≤ C := by
  refine ⟨fun N u => ?_, degenerate_ref_prod_tendsto_zero, degenerate_prod_norm_unbounded⟩
  simpa using (degenerate_tail_tendsto_zero N).const_mul (∏ n ∈ range N, ‖D (u n)‖)

/-- Quantitative form: with `‖u_n‖ ≤ 1`, the truncated image norm is at most `2^N (1/2)^(K-N)`. -/
theorem degenerate_truncated_bound (N K : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    (∏ n ∈ range N, ‖D (u n)‖) * ∏ _n ∈ Ico N K, ‖D e0‖ ≤ 2 ^ N * (1 / 2) ^ (K - N) := by
  have h1 : ∏ n ∈ range N, ‖D (u n)‖ ≤ 2 ^ N := by
    calc ∏ n ∈ range N, ‖D (u n)‖ ≤ ∏ _n ∈ range N, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun n _ => norm_nonneg _)
            fun n _ => (norm_D_apply_le (u n)).trans (by linarith [hu n])
      _ = 2 ^ N := by simp
  have h2 : ∏ _n ∈ Ico N K, ‖D e0‖ = (1 / 2) ^ (K - N) := by
    simp [norm_D_e0, Nat.card_Ico]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## Part D1: commuting pencils have `θ = 1` -/

/-- In a commuting model with multipliers `a` real, `b ≥ 0`: `|b / (i s b + a)| ≤ 1/|s|`. -/
theorem commuting_pencil_bound (a b s : ℝ) (hb : 0 ≤ b) (hs : s ≠ 0) :
    ‖(b : ℂ) / (Complex.I * s * b + a)‖ ≤ 1 / |s| := by
  rcases hb.lt_or_eq with hb' | hb'
  · have hden : |s| * b ≤ ‖Complex.I * s * b + a‖ := by
      have hz : Complex.I * s * b + a = ⟨a, s * b⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.norm_def, Complex.normSq_mk]
      rw [show |s| * b = √((s * b) ^ 2) by
        rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hb']]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg a]
    have hpos : 0 < |s| * b := mul_pos (abs_pos.mpr hs) hb'
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb']
    rw [div_le_div_iff₀ (hpos.trans_le hden) (abs_pos.mpr hs)]
    nlinarith
  · subst hb'
    simp

/-! ## Part D2: slow root and the `1/t`, `1/t²` hierarchy -/

/-- Slow characteristic root of `r² + b r + a = 0`. -/
noncomputable def slowRoot (a b : ℝ) : ℝ := (-b + √(b ^ 2 - 4 * a)) / 2

theorem slowRoot_is_root (a b : ℝ) (h : 4 * a ≤ b ^ 2) :
    slowRoot a b ^ 2 + b * slowRoot a b + a = 0 := by
  unfold slowRoot
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 - 4 * a by linarith)
  nlinarith

theorem slowRoot_le (a b : ℝ) (hb : 0 < b) (h : 4 * a ≤ b ^ 2) :
    slowRoot a b ≤ -a / b := by
  unfold slowRoot
  have hc : 0 ≤ b - 2 * a / b := by
    rw [sub_nonneg, div_le_iff₀ hb]; nlinarith
  have hsq : √(b ^ 2 - 4 * a) ≤ b - 2 * a / b := by
    rw [Real.sqrt_le_left hc]
    have : (b - 2 * a / b) ^ 2 = b ^ 2 - 4 * a + (2 * a / b) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (2 * a / b)]
  have : -a / b = (-b + (b - 2 * a / b)) / 2 := by field_simp; ring
  rw [this]; linarith

theorem le_slowRoot (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : 4 * a ≤ b ^ 2) :
    -a / b - 4 * a ^ 2 / b ^ 3 ≤ slowRoot a b := by
  unfold slowRoot
  set s := √(b ^ 2 - 4 * a) with hsdef
  have hD : 0 ≤ b ^ 2 - 4 * a := by linarith
  have hs2 : s ^ 2 = b ^ 2 - 4 * a := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlow : b - 4 * a / b ≤ s := by
    have hc : 0 ≤ b - 4 * a / b := by
      rw [sub_nonneg, div_le_iff₀ hb]; nlinarith
    rw [Real.le_sqrt hc hD]
    have : (b - 4 * a / b) ^ 2 = b ^ 2 - 8 * a + 16 * a ^ 2 / b ^ 2 := by
      field_simp; ring
    rw [this]
    have : 16 * a ^ 2 / b ^ 2 ≤ 4 * a := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- (s - b) (s + b) = -4a, and s + b ≥ 2b - 4a/b > 0
  have hsum : 0 < s + b := by linarith
  have hroot : (-b + s) / 2 = -2 * a / (s + b) := by
    field_simp; nlinarith
  rw [hroot]
  have hb3 : 0 < b ^ 3 := by positivity
  have hden : 2 * b - 4 * a / b ≤ s + b := by linarith
  have hden' : 0 < 2 * b - 4 * a / b := by
    have : 4 * a / b ≤ b := by rw [div_le_iff₀ hb]; nlinarith
    rcases (show 0 ≤ a from ha).lt_or_eq with ha' | ha'
    · have : 4 * a / b < 2 * b := by
        rw [div_lt_iff₀ hb]; nlinarith
      linarith
    · subst ha'; simp; linarith
  -- 2a/(s+b) ≤ 2a/(2b - 4a/b) = a b/(b² - 2a) ≤ a/b + 4a²/b³
  have h1 : 2 * a / (s + b) ≤ 2 * a / (2 * b - 4 * a / b) :=
    div_le_div_of_nonneg_left (by linarith) hden' hden
  have h2 : 2 * a / (2 * b - 4 * a / b) ≤ a / b + 4 * a ^ 2 / b ^ 3 := by
    have hq : 2 * b - 4 * a / b = 2 * (b ^ 2 - 2 * a) / b := by field_simp; ring
    have hpos : 0 < b ^ 2 - 2 * a := by
      have := hden'; rw [hq] at this
      have h2b : 0 < 2 * (b ^ 2 - 2 * a) := by
        by_contra hcon; replace hcon := not_lt.mp hcon
        have : 2 * (b ^ 2 - 2 * a) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcon hb.le
        linarith
      linarith
    rw [hq, div_div_eq_mul_div, div_add_div _ _ hb.ne' hb3.ne', div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg ha (mul_nonneg ha (sq_nonneg b)), mul_nonneg (mul_nonneg ha ha)
      (sub_nonneg.mpr h), pow_pos hb 4, pow_pos hb 5]
  have : -2 * a / (s + b) = -(2 * a / (s + b)) := by ring
  rw [this]
  have : -a / b - 4 * a ^ 2 / b ^ 3 = -(a / b + 4 * a ^ 2 / b ^ 3) := by ring
  rw [this]
  linarith

/-- Gap between the slow hyperbolic mode and the parabolic mode. -/
theorem slow_mode_gap (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : 4 * a ≤ b ^ 2)
    (ht : 0 ≤ t) :
    |Real.exp (slowRoot a b * t) - Real.exp (-a / b * t)|
      ≤ 4 * a ^ 2 / b ^ 3 * t * Real.exp (-a / b * t) := by
  set δ := slowRoot a b + a / b with hδ
  have hδ0 : δ ≤ 0 := by have := slowRoot_le a b hb h; rw [hδ]; rw [neg_div] at this; linarith
  have hδ1 : -(4 * a ^ 2 / b ^ 3) ≤ δ := by
    have := le_slowRoot a b ha hb h; rw [hδ]; rw [neg_div] at this; linarith
  have hsplit : Real.exp (slowRoot a b * t) = Real.exp (-a / b * t) * Real.exp (δ * t) := by
    rw [← Real.exp_add]; congr 1; rw [hδ]; ring
  rw [hsplit]
  have he : Real.exp (δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hδ0 ht)
  have he2 : 1 + δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
  have hE : 0 < Real.exp (-a / b * t) := Real.exp_pos _
  rw [abs_of_nonpos (by nlinarith)]
  have : -(δ * t) ≤ 4 * a ^ 2 / b ^ 3 * t := by nlinarith
  nlinarith

/-- `x^k e^{-x} ≤ k^k e^{-k}` for `x ≥ 0`. -/
theorem pow_mul_exp_neg_le (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-x) ≤ (k : ℝ) ^ k * Real.exp (-k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : x / k ≤ Real.exp (x / k - 1) := by linarith [Real.add_one_le_exp (x / k - 1)]
  have h2 : (x / k) ^ k ≤ Real.exp (x / k - 1) ^ k :=
    pow_le_pow_left₀ (div_nonneg hx hkpos.le) h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : (k : ℝ) * (x / k - 1) = x - k := by field_simp
  rw [h3, div_pow] at h2
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkpos k
  rw [div_le_iff₀ hkk] at h2
  have : Real.exp (x - k) = Real.exp x * Real.exp (-k) := by
    rw [← Real.exp_add]; ring_nf
  rw [this] at h2
  have hex : 0 < Real.exp x := Real.exp_pos x
  have : x ^ k * Real.exp (-x) = x ^ k / Real.exp x := by rw [Real.exp_neg, div_eq_mul_inv]
  rw [this, div_le_iff₀ hex]
  nlinarith

/-- **Uniform `1/t` gap.** For `0 ≤ a ≤ b²/4` and `t > 0`:
`|e^{r(a) t} - e^{-a t / b}| ≤ 16 e^{-2} / (b t)`. -/
theorem slow_mode_gap_uniform (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : 4 * a ≤ b ^ 2)
    (ht : 0 < t) :
    |Real.exp (slowRoot a b * t) - Real.exp (-a / b * t)| ≤ 16 * Real.exp (-2) / (b * t) := by
  refine (slow_mode_gap a b t ha hb h ht.le).trans ?_
  set x := a * t / b with hx
  have hx0 : 0 ≤ x := by positivity
  have hk := pow_mul_exp_neg_le 2 (by norm_num) x hx0
  have hrw : 4 * a ^ 2 / b ^ 3 * t * Real.exp (-a / b * t) = 4 / (b * t) * (x ^ 2 * Real.exp (-x)) := by
    rw [hx]
    have : -a / b * t = -(a * t / b) := by ring
    rw [this]; field_simp
  rw [hrw]
  have : (16 : ℝ) * Real.exp (-2) / (b * t) = 4 / (b * t) * ((2 : ℕ) ^ 2 * Real.exp (-(2 : ℕ))) := by
    push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- **Uniform `1/t²` gap for data weighted by `a`** (initial data in the range of `A`). -/
theorem slow_mode_gap_uniform_range (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (h : 4 * a ≤ b ^ 2) (ht : 0 < t) :
    a * |Real.exp (slowRoot a b * t) - Real.exp (-a / b * t)| ≤ 108 * Real.exp (-3) / t ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (slow_mode_gap a b t ha hb h ht.le) ha).trans ?_
  set x := a * t / b with hx
  have hx0 : 0 ≤ x := by positivity
  have hk := pow_mul_exp_neg_le 3 (by norm_num) x hx0
  have hrw : a * (4 * a ^ 2 / b ^ 3 * t * Real.exp (-a / b * t))
      = 4 / t ^ 2 * (x ^ 3 * Real.exp (-x)) := by
    rw [hx]
    have : -a / b * t = -(a * t / b) := by ring
    rw [this]; field_simp
  rw [hrw]
  have : (108 : ℝ) * Real.exp (-3) / t ^ 2 = 4 / t ^ 2 * ((3 : ℕ) ^ 3 * Real.exp (-(3 : ℕ))) := by
    push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

end OperatorTheoryNotes.IncompleteTensorProducts
