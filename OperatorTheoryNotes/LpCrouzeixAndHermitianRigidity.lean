import Mathlib
import OperatorTheoryNotes.LpSpatialNumericalRange

/-!
# Hermitian rigidity and Crouzeix-type constants on `ℓ_p^n`

Let `1 < p < ∞`, `α_p = |1/p - 1/2|`, and let `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` be the spatial
numerical range of a matrix `T` acting on `ℓ_p^n` (`spatialRangeN` of
`OperatorTheoryNotes.LpSpatialNumericalRange`). Following V. Müller and Y. Tomilov
(arXiv:2606.22693, §4.6) we study the finite-dimensional constants
`C^W_{n,p} = sup_T sup_f ‖f(T)‖ / ‖f‖_{W(T)}` (here with `f` ranging over polynomials).

Main statements (all machine-checked):

* `hermitian_rigidity_two`, `lp_hermitian_iff_real_diagonal`: for `p ≠ 2`, `W(T) ⊂ ℝ` if and only
  if `T` is diagonal with real diagonal (Hermitian rigidity on `ℓ_p^n`, a classical result:
  G. Lumer, Ann. Inst. Fourier 13 (1963) 99–109; E. Berkson, Proc. London Math. Soc. (3) 24 (1972)
  101–118; Hermitian ⇔ `W ⊂ ℝ` since `V = co W`, J. P. Williams, J. Math. Anal. Appl. 17 (1967)
  214–220; a machine-checked proof is given here). The proof compresses `T` to the coordinate planes (`spatialRange_compression_subset`)
  and uses two slices of the Müller–Tomilov parametrisation: `W(T) ⊂ ℝ` forces
  `b β(r) = c̄ γ(r)` for all `r` (`off_diag_balance`); `β(1/2) = γ(1/2)` while
  `β(1/3) ≠ γ(1/3)` for `p ≠ 2`.
* `lp_collinear_iff_affine_real_diagonal`: for `p ≠ 2`, `W(T)` lies on a line `z₀ + uℝ` if and
  only if `T = u D + z₀ I` with `D` real diagonal;
  `collinear_polynomial_bound`, `hermitian_polynomial_bound`: in that case
  `‖f(T)‖ ≤ sup_{W(T)} |f|` (constant one).
* `kappa_mul_ge_one_of_hasWBound`: every admissible constant on `ℓ_p^2` is at least
  `1/κ_p = p^{1/p} q^{1/q}` (witness `J₂`, `f(z) = z`; `= 2` for `p = 2`);
  `jordanTwo_polynomial_bound`: `‖f(J₂)‖ ≤ 3 sup_{W(J₂)} |f|` (Cauchy estimate on the circle
  of radius `1/2` contained in `W(J₂)`).
* `rudinShapiro`, `rudinShapiro_parallelogram`, `rudinShapiro_fst_norm_le_disc`,
  `rudinShapiro_coeff`: the Rudin–Shapiro pair, `|P_s|² + |Q_s|² = 2^{s+1}` on the circle,
  `‖P_s‖_{D̄} ≤ 2^{(s+1)/2}`, coefficients `±1` in degrees `< 2^s`.
* `truncShift_crouzeix_ge_half_n_pow_alpha`, `crouzeix_constant_ge_half_n_pow_alpha`
  (Proposition 4.16, lower half) and `cyclicShift_crouzeix_ge_half_n_pow_alpha`
  (Proposition 4.17, lower half): for the truncated and the cyclic shift,
  `sup_f ‖f(T)‖ / ‖f‖_{W(T)} ≥ n^{α_p} / 2`; hence `C^W_{n,p} ≥ n^{α_p} / 2`.
* `lp_l2_operator_norm_comparison`: `‖B‖_{p→p} ≤ n^{α_p} ‖B‖_{2→2}` (eq. (4.7) of arXiv:2606.22693v1);
  `l2_opNorm_aeval_cyclicShift_le`: `‖f(U_{n,2})‖ ≤ max_{ωⁿ=1} |f(ω)|` (normality and spectral
  mapping); `root_of_unity_mem_spatialRangeN`: the `n`-th roots of unity lie in `W(U_{n,p})`;
  `cyclicShift_crouzeix_upper` (Proposition 4.17, upper half):
  `‖f(U_{n,p})‖ ≤ n^{α_p} sup_{W(U_{n,p})} |f|`.

The algebra numerical range `V(T)` is not used in this file. It is defined in
`BoundarySemisimplicityAndAlgebraRange` (`algebraNumericalRange`, for operators on a Banach space),
and finiteness of `C^V_{n,p}` for every fixed `n` (Kania's theorem) is formalized in
`LpAlgebraRangeAllDimComplete` (`crouzeix_algebraRange_lp_finite_all_dim`). The question
of Müller and Tomilov (Question 4.18) whether `C^V_{n,p} ≤ C_p n^{α_p}`, or
`C^W_{n,p} ≤ C'_p n^{α_p}`, for all `n` remains open. Finiteness of `C^W_{n,p}` for every fixed `n`
was proved later in `LpSpatialRangeAllDimComplete` (`crouzeix_spatialRange_lp_finite_all_dim`);
only the growth in `n` (Question 4.18) is open.
-/

open Real Complex Set

namespace OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

open OperatorTheoryNotes.LpSpatialNumericalRange

noncomputable section

/-! ## The `2 × 2` core -/

theorem wpt_mem_spatialRange {p : ℝ} (hp : 1 < p) (a b c d : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (θ : ℝ) : wpt p a b c d r θ ∈ spatialRange p a b c d := by
  have hp0 : 0 < p := by linarith
  refine ⟨((r ^ (1 / p) : ℝ) : ℂ), exp (θ * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ), ?_,
    (pairing2_param hp hr0 hr1 a b c d θ).symm⟩
  have h1 : ‖((r ^ (1 / p) : ℝ) : ℂ)‖ = r ^ (1 / p) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  have h2 : ‖exp (θ * I) * (((1 - r) ^ (1 / p) : ℝ) : ℂ)‖ = (1 - r) ^ (1 / p) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [h1, h2]
  exact unit_sphere_param hp0 hr0.le hr1.le

theorem left_mem_spatialRange {p : ℝ} (hp : 1 < p) (a b c d : ℂ) :
    a ∈ spatialRange p a b c d :=
  ⟨1, 0, by simp [Real.zero_rpow (by linarith : p ≠ 0)], by simp [pairing2]⟩

theorem right_mem_spatialRange {p : ℝ} (hp : 1 < p) (a b c d : ℂ) :
    d ∈ spatialRange p a b c d :=
  ⟨0, 1, by simp [Real.zero_rpow (by linarith : p ≠ 0)], by simp [pairing2]⟩

/-- If `W(T) ⊂ ℝ` for `T = [[a, b], [c, d]]` on `ℓ_p^2`, then on every slice `r ∈ (0, 1)`
the off-diagonal entries balance: `b β(r) = c̄ γ(r)`. -/
theorem off_diag_balance {p : ℝ} (hp : 1 < p) {a b c d : ℂ}
    (hW : ∀ z ∈ spatialRange p a b c d, z.im = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    b * (betaF p r : ℂ) = starRingEnd ℂ c * (gammaF p r : ℂ) := by
  have ha := hW _ (left_mem_spatialRange hp a b c d)
  have hd := hW _ (right_mem_spatialRange hp a b c d)
  have h0 := hW _ (wpt_mem_spatialRange hp a b c d hr0 hr1 0)
  have h1 := hW _ (wpt_mem_spatialRange hp a b c d hr0 hr1 (π / 2))
  have e1 : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = (π / 2 : ℂ) * I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have e1' : exp (-(((π / 2 : ℝ) : ℂ) * I)) = -I := by
    rw [Complex.exp_neg, e1, Complex.inv_I]
  unfold wpt at h0 h1
  rw [e1, e1'] at h1
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h0 h1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith

lemma betaF_half (p : ℝ) : betaF p (1 / 2) = gammaF p (1 / 2) := by
  unfold betaF gammaF
  norm_num
  ring

lemma betaF_third_ne {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    betaF p (1 / 3) ≠ gammaF p (1 / 3) := by
  have hp0 : 0 < p := by linarith
  rw [betaF_eq_gammaF_mul hp0 (by norm_num) (by norm_num)]
  have hg := gammaF_pos (p := p) (r := 1 / 3) (by norm_num) (by norm_num)
  intro h
  have hk : ((1 / 3 : ℝ) / (1 - 1 / 3)) ^ ((p - 2) / p) = 1 := by
    have := mul_left_cancel₀ hg.ne' (h.trans (mul_one _).symm)
    exact this
  rw [show (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 by norm_num] at hk
  have hl := congrArg Real.log hk
  rw [Real.log_rpow (by norm_num), Real.log_one] at hl
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  have he : (p - 2) / p ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp2) hp0.ne'
  exact mul_ne_zero he hlog hl

/-- **Hermitian rigidity on `ℓ_p^2`** (`1 < p < ∞`, `p ≠ 2`). If the spatial numerical range of
`T = [[a, b], [c, d]]` on `ℓ_p^2` is real, then `T` is diagonal with real diagonal. -/
theorem hermitian_rigidity_two {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {a b c d : ℂ}
    (hW : ∀ z ∈ spatialRange p a b c d, z.im = 0) :
    b = 0 ∧ c = 0 ∧ a.im = 0 ∧ d.im = 0 := by
  have hhalf := off_diag_balance hp hW (r := 1 / 2) (by norm_num) (by norm_num)
  have hthird := off_diag_balance hp hW (r := 1 / 3) (by norm_num) (by norm_num)
  have hg2 := gammaF_pos (p := p) (r := 1 / 2) (by norm_num) (by norm_num)
  rw [betaF_half] at hhalf
  have hbc : b = starRingEnd ℂ c :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hg2.ne') hhalf
  rw [← hbc] at hthird
  have hne : ((betaF p (1 / 3) : ℝ) : ℂ) - (gammaF p (1 / 3) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr (betaF_third_ne hp hp2)
  have hb : b = 0 := by
    have : b * (((betaF p (1 / 3) : ℝ) : ℂ) - (gammaF p (1 / 3) : ℂ)) = 0 := by
      rw [mul_sub, hthird, sub_self]
    exact (mul_eq_zero.mp this).resolve_right hne
  refine ⟨hb, ?_, hW _ (left_mem_spatialRange hp a b c d),
    hW _ (right_mem_spatialRange hp a b c d)⟩
  rw [hb] at hbc
  have := congrArg (starRingEnd ℂ) hbc
  simpa using this.symm


/-! ## Reduction to coordinate planes on `ℓ_p^ι` -/

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two-sparse vector `u e_j + v e_k`. -/
def vec2 (j k : ι) (u v : ℂ) : ι → ℂ := fun i => if i = j then u else if i = k then v else 0

theorem pairingN_vec2 (p : ℝ) (T : Matrix ι ι ℂ) {j k : ι} (hjk : j ≠ k) (u v : ℂ) :
    pairingN p T (vec2 j k u v) = pairing2 p (T j j) (T j k) (T k j) (T k k) u v := by
  have hmv : ∀ i, (T.mulVec (vec2 j k u v)) i = T i j * u + T i k * v := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_add j k hjk]
    · simp [vec2, hjk.symm]
    · intro c _ hc; simp [vec2, hc.1, hc.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold pairingN
  rw [Finset.sum_eq_add j k hjk]
  · simp [hmv, vec2, hjk.symm, pairing2]
  · intro c _ hc; simp [vec2, hc.1, hc.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_rpow_sum_vec2 {p : ℝ} (hp : 0 < p) {j k : ι} (hjk : j ≠ k) (u v : ℂ) :
    ∑ i, ‖vec2 j k u v i‖ ^ p = ‖u‖ ^ p + ‖v‖ ^ p := by
  rw [Finset.sum_eq_add j k hjk]
  · simp [vec2, hjk.symm]
  · intro c _ hc; simp [vec2, hc.1, hc.2, Real.zero_rpow hp.ne']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The spatial numerical range of the compression of `T` to the coordinate plane `{j, k}` is
contained in the spatial numerical range of `T`. This is the block compression (2.3) of
Müller–Tomilov (arXiv:2606.22693). -/
theorem spatialRange_compression_subset {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) {j k : ι}
    (hjk : j ≠ k) :
    spatialRange p (T j j) (T j k) (T k j) (T k k) ⊆ spatialRangeN p T := by
  rintro z ⟨u, v, huv, rfl⟩
  exact ⟨vec2 j k u v, by rw [norm_rpow_sum_vec2 hp hjk]; exact huv,
    (pairingN_vec2 p T hjk u v).symm⟩

theorem diag_mem_spatialRangeN {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) (j : ι) :
    T j j ∈ spatialRangeN p T := by
  refine ⟨Pi.single j 1, ?_, ?_⟩
  · rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [hc, Real.zero_rpow hp.ne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold pairingN
    rw [Finset.sum_eq_single j]
    · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem pairingN_diagonal_im {p : ℝ} (d : ι → ℝ) (x : ι → ℂ) :
    (pairingN p (Matrix.diagonal fun i => (d i : ℂ)) x).im = 0 := by
  unfold pairingN
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_diagonal, mul_assoc (d j : ℂ), Complex.mul_conj]
  simp [Complex.mul_im]

/-- **Berkson–Lumer Hermitian rigidity on `ℓ_p^n`** (`1 < p < ∞`, `p ≠ 2`). A matrix on `ℓ_p^ι`
has real spatial numerical range if and only if it is diagonal with real diagonal. Classical
(Lumer 1963; Berkson 1972; cf. Williams 1967). -/
theorem lp_hermitian_iff_real_diagonal {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (T : Matrix ι ι ℂ) :
    (∀ z ∈ spatialRangeN p T, z.im = 0) ↔
      ∃ d : ι → ℝ, T = Matrix.diagonal fun i => (d i : ℂ) := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro hW
    refine ⟨fun i => (T i i).re, ?_⟩
    ext j k
    by_cases hjk : j = k
    · subst hjk
      have := hW _ (diag_mem_spatialRangeN hp0 T j)
      apply Complex.ext <;> simp [this]
    · have h2 := hermitian_rigidity_two hp hp2
        (fun z hz => hW z (spatialRange_compression_subset hp0 T hjk hz))
      simp [Matrix.diagonal_apply_ne _ hjk, h2.1]
  · rintro ⟨d, rfl⟩ z ⟨x, _, rfl⟩
    exact pairingN_diagonal_im d x

/-- Affine behaviour of the spatial pairing: `⟨(cT + w I) x, J x⟩ = c ⟨T x, J x⟩ + w ‖x‖_p^p`. -/
theorem pairingN_smul_add_smul_one {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) (c w : ℂ)
    (x : ι → ℂ) :
    pairingN p (c • T + w • (1 : Matrix ι ι ℂ)) x
      = c * pairingN p T x + w * ((∑ j, ‖x j‖ ^ p : ℝ) : ℂ) := by
  unfold pairingN
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm := mul_dualC hp (x j)
  unfold dualC at hm
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hm]
  ring

/-- **Collinear version.** For `p ≠ 2`, the spatial numerical range of `T` lies on a line
`z₀ + u ℝ` (`|u| = 1`) if and only if `T = u D + z₀ I` with `D` real diagonal; in particular
`T` is diagonal. -/
theorem lp_collinear_iff_affine_real_diagonal {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2)
    (T : Matrix ι ι ℂ) (z₀ u : ℂ) (hu : ‖u‖ = 1) :
    (∀ z ∈ spatialRangeN p T, ((z - z₀) * starRingEnd ℂ u).im = 0) ↔
      ∃ d : ι → ℝ, T = u • Matrix.diagonal (fun i => (d i : ℂ)) + z₀ • (1 : Matrix ι ι ℂ) := by
  have hp0 : 0 < p := by linarith
  have huu : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hunit : ∀ x : ι → ℂ, ∑ j, ‖x j‖ ^ p = 1 → ∀ (c w : ℂ) (S : Matrix ι ι ℂ),
      pairingN p (c • S + w • (1 : Matrix ι ι ℂ)) x = c * pairingN p S x + w := by
    intro x hx c w S
    rw [pairingN_smul_add_smul_one hp0, hx]; simp
  constructor
  · intro hW
    set S : Matrix ι ι ℂ := starRingEnd ℂ u • T + (-(starRingEnd ℂ u * z₀)) • 1 with hS
    have hSW : ∀ z ∈ spatialRangeN p S, z.im = 0 := by
      rintro z ⟨x, hx, rfl⟩
      rw [hS, hunit x hx]
      have := hW _ ⟨x, hx, rfl⟩
      rw [← this]; ring_nf
    obtain ⟨d, hd⟩ := (lp_hermitian_iff_real_diagonal hp hp2 S).1 hSW
    refine ⟨d, ?_⟩
    rw [← hd, hS, smul_add, smul_smul, smul_smul, mul_comm u, huu, one_smul,
      add_assoc, ← add_smul]
    have : u * -(starRingEnd ℂ u * z₀) + z₀ = 0 := by
      linear_combination (-z₀) * huu
    rw [this, zero_smul, add_zero]
  · rintro ⟨d, rfl⟩ z ⟨x, hx, rfl⟩
    rw [hunit x hx]
    have hD := pairingN_diagonal_im (p := p) d x
    have : (u * pairingN p (Matrix.diagonal fun i => (d i : ℂ)) x + z₀ - z₀)
        * starRingEnd ℂ u = (starRingEnd ℂ u * u) *
          pairingN p (Matrix.diagonal fun i => (d i : ℂ)) x := by ring
    rw [this, huu, one_mul, hD]

/-! ## Constant one in the functional calculus -/

theorem aeval_diagonal (D : ι → ℂ) (f : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal D) f = Matrix.diagonal fun i => f.eval (D i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Matrix.diagonal_pow, Polynomial.eval_monomial,
      Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul_diagonal]
    rfl

/-- For a diagonal matrix, `‖f(T)‖_{ℓ_p → ℓ_p} ≤ sup_{W(T)} |f|`: if `|f| ≤ M` on the spatial
numerical range, then `‖f(T) x‖_p^p ≤ M^p ‖x‖_p^p`. -/
theorem diagonal_polynomial_bound {p : ℝ} (hp : 0 < p) (D : ι → ℂ) (f : Polynomial ℂ) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p (Matrix.diagonal D), ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    ∑ j, ‖((Polynomial.aeval (Matrix.diagonal D) f).mulVec x) j‖ ^ p
      ≤ M ^ p * ∑ j, ‖x j‖ ^ p := by
  rw [aeval_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hj : ‖f.eval (D j)‖ ≤ M := by
    have := hM _ (diag_mem_spatialRangeN hp (Matrix.diagonal D) j)
    simpa using this
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) hj hp.le) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Consequence of rigidity: constant one.** For `1 < p < ∞`, `p ≠ 2`, if the spatial numerical
range of `T` on `ℓ_p^ι` lies on a line, then `‖f(T)‖ ≤ sup_{W(T)} |f|` for every polynomial `f`. -/
theorem collinear_polynomial_bound {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (T : Matrix ι ι ℂ)
    (z₀ u : ℂ) (hu : ‖u‖ = 1) (hW : ∀ z ∈ spatialRangeN p T, ((z - z₀) * starRingEnd ℂ u).im = 0)
    (f : Polynomial ℂ) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    ∑ j, ‖((Polynomial.aeval T f).mulVec x) j‖ ^ p ≤ M ^ p * ∑ j, ‖x j‖ ^ p := by
  obtain ⟨d, hd⟩ := (lp_collinear_iff_affine_real_diagonal hp hp2 T z₀ u hu).1 hW
  have hdiag : T = Matrix.diagonal fun i => u * (d i : ℂ) + z₀ := by
    rw [hd, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    simp
  rw [hdiag] at hM ⊢
  exact diagonal_polynomial_bound (by linarith) _ f hM x

/-- The Hermitian case of `collinear_polynomial_bound`. -/
theorem hermitian_polynomial_bound {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (T : Matrix ι ι ℂ)
    (hW : ∀ z ∈ spatialRangeN p T, z.im = 0)
    (f : Polynomial ℂ) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    ∑ j, ‖((Polynomial.aeval T f).mulVec x) j‖ ^ p ≤ M ^ p * ∑ j, ‖x j‖ ^ p :=
  collinear_polynomial_bound hp hp2 T 0 1 (by simp) (fun z hz => by simpa using hW z hz) f hM x

end General

/-! ## Crouzeix-type constants on `ℓ_p^ι` -/

section Crouzeix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `HasWBound p ι K`: the `ℓ_p^ι` Crouzeix-type inequality `‖f(T)‖ ≤ K sup_{W(T)} |f|` holds for
all matrices `T` and all polynomials `f` (stated with `p`-th powers of `ℓ_p` norms). The
polynomial version of the constant `C^W_{n,p}` of Müller–Tomilov is the infimum of such `K`
for `ι = Fin n`. -/
def HasWBound (p : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) : Prop :=
  ∀ (T : Matrix ι ι ℂ) (f : Polynomial ℂ) (M : ℝ), 0 ≤ M →
    (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
    ∀ x : ι → ℂ, ∑ j, ‖((Polynomial.aeval T f).mulVec x) j‖ ^ p ≤ (K * M) ^ p * ∑ j, ‖x j‖ ^ p

/-- `HasWBoundFor p T K`: the inequality `‖f(T)‖ ≤ K sup_{W(T)} |f|` for one fixed matrix `T` and
all polynomials `f`, i.e. `sup_f ‖f(T)‖ / ‖f‖_{W(T)} ≤ K`. -/
def HasWBoundFor (p : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (K : ℝ) :
    Prop :=
  ∀ (f : Polynomial ℂ) (M : ℝ), 0 ≤ M →
    (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
    ∀ x : ι → ℂ, ∑ j, ‖((Polynomial.aeval T f).mulVec x) j‖ ^ p ≤ (K * M) ^ p * ∑ j, ‖x j‖ ^ p

theorem HasWBound.forMatrix {p : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℝ}
    (h : HasWBound p ι K) (T : Matrix ι ι ℂ) : HasWBoundFor p T K := h T

/-- The norming constant `κ_p = (1/q)^{1/q} (1/p)^{1/p}`, `1/q = 1 - 1/p`; `1/κ_p = p^{1/p} q^{1/q}`. -/
def kappa (p : ℝ) : ℝ := (1 - 1 / p) ^ (1 - 1 / p) * (1 / p) ^ (1 / p)

lemma kappa_pos {p : ℝ} (hp : 1 < p) : 0 < kappa p := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Weighted AM–GM: `β(r) = r^{1-1/p} (1-r)^{1/p} ≤ κ_p` on `[0, 1]`. -/
theorem betaF_le_kappa {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    betaF p r ≤ kappa p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have hw2 : 0 < 1 / p := by positivity
  have hs : 0 ≤ 1 - r := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le (div_nonneg hr0 hw1.le)
    (div_nonneg hs hw2.le) (by ring)
  rw [mul_div_cancel₀ _ hw1.ne', mul_div_cancel₀ _ hw2.ne',
    Real.div_rpow hr0 hw1.le, Real.div_rpow hs hw2.le] at h
  have hk1 := Real.rpow_pos_of_pos hw1 (1 - 1 / p)
  have hk2 := Real.rpow_pos_of_pos hw2 (1 / p)
  unfold betaF kappa
  have : r ^ (1 - 1 / p) / (1 - 1 / p) ^ (1 - 1 / p) * ((1 - r) ^ (1 / p) / (1 / p) ^ (1 / p))
      = r ^ (1 - 1 / p) * (1 - r) ^ (1 / p) / ((1 - 1 / p) ^ (1 - 1 / p) * (1 / p) ^ (1 / p)) := by
    field_simp
  rw [this, div_le_iff₀ (mul_pos hk1 hk2)] at h
  linarith

/-- The nilpotent Jordan block `J₂ = [[0, 1], [0, 0]]`. -/
def jordanTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `w_p(J₂) ≤ κ_p`: the spatial numerical range of `J₂` on `ℓ_p^2` lies in the closed disc of
radius `κ_p`. -/
theorem norm_le_kappa_of_mem_jordanTwo {p : ℝ} (hp : 1 < p) {z : ℂ}
    (hz : z ∈ spatialRangeN p jordanTwo) : ‖z‖ ≤ kappa p := by
  rw [spatialRangeN_two, mem_spatialRange_iff hp] at hz
  obtain ⟨r, ⟨hr0, hr1⟩, θ, rfl⟩ := hz
  have hb := betaF_le_kappa hp hr0 hr1
  have hb0 : 0 ≤ betaF p r := betaF_nonneg hr0 hr1
  simp only [jordanTwo, wpt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_mul, zero_add, one_mul, add_zero]
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hb0, hb]

/-- `κ_p` is attained: `β(1 - 1/p) = κ_p`. -/
theorem betaF_eq_kappa (p : ℝ) : betaF p (1 - 1 / p) = kappa p := by
  unfold betaF kappa; congr 2; ring

/-- **Lower bound for the `2 × 2` Crouzeix-type constant on `ℓ_p^2`:** every admissible `K`
satisfies `K ≥ 1/κ_p = p^{1/p} q^{1/q}` (`= 2` for `p = 2`). Witness: `T = J₂`, `f(z) = z`.
That `W_p(J₂)` is the disc of radius `κ_p` is due to Mandal–Bhanja–Bag–Paul (J. Convex Anal. 29
(2022) 371–380, Theorem 2.2). -/
theorem kappa_mul_ge_one_of_hasWBound {p : ℝ} (hp : 1 < p) {K : ℝ} (hK : 0 ≤ K)
    (h : HasWBound p (Fin 2) K) : 1 ≤ K * kappa p := by
  have hp0 : 0 < p := by linarith
  have hk := kappa_pos hp
  have := h jordanTwo Polynomial.X (kappa p) hk.le
    (fun z hz => by simpa using norm_le_kappa_of_mem_jordanTwo hp hz) ![0, 1]
  simp only [Polynomial.aeval_X, Fin.sum_univ_two] at this
  simp [jordanTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.zero_rpow hp0.ne'] at this
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ K * kappa p := mul_nonneg hK hk.le
  have : (K * kappa p) ^ p < 1 := by
    calc (K * kappa p) ^ p < 1 ^ p := Real.rpow_lt_rpow h0 hlt hp0
      _ = 1 := Real.one_rpow _
  linarith

end Crouzeix

/-! ## Rudin–Shapiro polynomials -/

open Polynomial in
/-- The Rudin–Shapiro pair: `P₀ = Q₀ = 1`, `P_{s+1} = P_s + z^{2^s} Q_s`,
`Q_{s+1} = P_s - z^{2^s} Q_s`. -/
def rudinShapiro : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 1)
  | s + 1 => ((rudinShapiro s).1 + X ^ (2 ^ s) * (rudinShapiro s).2,
      (rudinShapiro s).1 - X ^ (2 ^ s) * (rudinShapiro s).2)

/-- **Parallelogram identity:** `|P_s(z)|² + |Q_s(z)|² = 2^{s+1}` on the unit circle. -/
theorem rudinShapiro_parallelogram (s : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiro s).1.eval z‖ ^ 2 + ‖(rudinShapiro s).2.eval z‖ ^ 2 = 2 ^ (s + 1) := by
  induction s with
  | zero => simp [rudinShapiro]; norm_num
  | succ s ih =>
    simp only [rudinShapiro, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz, one_pow, one_mul, ih]
    ring

theorem rudinShapiro_fst_norm_le (s : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiro s).1.eval z‖ ≤ Real.sqrt (2 ^ (s + 1)) := by
  rw [← rudinShapiro_parallelogram s hz]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖(rudinShapiro s).2.eval z‖])

/-- **Flatness on the closed disc** (maximum modulus): `‖P_s‖_{D̄} ≤ 2^{(s+1)/2}`. -/
theorem rudinShapiro_fst_norm_le_disc (s : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rudinShapiro s).1.eval z‖ ≤ Real.sqrt (2 ^ (s + 1)) := by
  have hd : DiffContOnCl ℂ (fun w => (rudinShapiro s).1.eval w) (Metric.ball (0 : ℂ) 1) :=
    (Polynomial.differentiable _).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    exact rudinShapiro_fst_norm_le s hw
  · rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]; exact hz

/-- The coefficients of `P_s, Q_s` are `±1` in degrees `< 2^s` and vanish from degree `2^s` on. -/
theorem rudinShapiro_coeff (s : ℕ) (k : ℕ) :
    (k < 2 ^ s → ((rudinShapiro s).1.coeff k = 1 ∨ (rudinShapiro s).1.coeff k = -1) ∧
      ((rudinShapiro s).2.coeff k = 1 ∨ (rudinShapiro s).2.coeff k = -1)) ∧
    (2 ^ s ≤ k → (rudinShapiro s).1.coeff k = 0 ∧ (rudinShapiro s).2.coeff k = 0) := by
  induction s generalizing k with
  | zero =>
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have : k = 0 := by omega
      subst this; simp [rudinShapiro]
    · simp [rudinShapiro, Polynomial.coeff_one, show k ≠ 0 by omega]
  | succ s ih =>
    simp only [rudinShapiro, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul']
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · by_cases h : 2 ^ s ≤ k
      · have h1 := (ih k).2 h
        have h2 := (ih (k - 2 ^ s)).1 (by rw [pow_succ] at hk; omega)
        rw [ite_eq_left h, h1.1]
        rcases h2.2 with h3 | h3 <;> simp [h3]
      · push Not at h
        have h1 := (ih k).1 h
        rw [ite_eq_right (by omega)]
        simpa using h1.1
    · have h1 := (ih k).2 (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) hk)
      have h2 := (ih (k - 2 ^ s)).2 (by rw [pow_succ] at hk; omega)
      rw [ite_eq_left (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) hk), h1.1, h2.2]
      simp

/-! ## The truncated shift and the Rudin–Shapiro lower bound -/

section Shift

/-- `W(T)` lies in the closed unit disc for every `ℓ_p`-contraction `T` (Young's inequality). -/
theorem norm_le_one_of_contraction {ι : Type} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (T : Matrix ι ι ℂ) (hT : ∀ x : ι → ℂ, ∑ j, ‖(T.mulVec x) j‖ ^ p ≤ ∑ j, ‖x j‖ ^ p) {z : ℂ}
    (hz : z ∈ spatialRangeN p T) : ‖z‖ ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hterm : ∀ j, ‖(T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)‖
      ≤ ‖(T.mulVec x) j‖ ^ p / p + ‖x j‖ ^ p / q := by
    intro j
    have h1 : ‖(T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)‖
        = ‖(T.mulVec x) j‖ * ‖x j‖ ^ (p - 1) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc,
        rpow_mul_self_sub_two hp (norm_nonneg _)]
    have h2 : (‖x j‖ ^ (p - 1)) ^ q = ‖x j‖ ^ p := by
      rw [← Real.rpow_mul (norm_nonneg _), hq, Real.conjExponent]
      congr 1
      have : p - 1 ≠ 0 := by linarith
      field_simp
    rw [h1, ← h2]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) hpq
  unfold pairingN
  calc _ ≤ ∑ j, ‖(T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, (‖(T.mulVec x) j‖ ^ p / p + ‖x j‖ ^ p / q) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j, ‖(T.mulVec x) j‖ ^ p) / p + (∑ j, ‖x j‖ ^ p) / q := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ 1 / p + 1 / q := by
        have := hT x
        rw [hx] at this ⊢
        gcongr
    _ = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one

/-- The truncated forward shift `S e_j = e_{j+1}` (`S e_{n-1} = 0`) on `ℓ_p^n`. -/
def truncShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem truncShift_pow_apply (n k : ℕ) (i j : Fin n) :
    (truncShift n ^ k) i j = if (i : ℕ) = j + k then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    simp only [truncShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : (i : ℕ) = j + (k + 1)
    · rw [ite_eq_left h]
      have hl : (j : ℕ) + k < n := by omega
      rw [Finset.sum_eq_single ⟨j + k, hl⟩]
      · simp; omega
      · intro l _ hl'
        have : (l : ℕ) ≠ j + k := fun e => hl' (Fin.ext e)
        simp [this]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h1 h2 <;> first | rfl | omega

theorem aeval_truncShift_apply (n : ℕ) (f : Polynomial ℂ) (i j : Fin n) :
    (Polynomial.aeval (truncShift n) f) i j = if (j : ℕ) ≤ i then f.coeff (i - j) else 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  simp only [Matrix.smul_apply, truncShift_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · have hc : ∀ k ∈ Finset.range (f.natDegree + 1),
        (if (i : ℕ) = j + k then f.coeff k else 0) = if (i : ℕ) - j = k then f.coeff k else 0 := by
      intro k _
      by_cases hk : (i : ℕ) = j + k
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with h'
    · rfl
    · rw [Finset.mem_range, not_lt] at h'
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (by omega)]

theorem truncShift_mulVec_norm_rpow {p : ℝ} (hp : 0 < p) (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    ‖((truncShift n).mulVec x) i‖ ^ p
      = ∑ l : Fin n, if (i : ℕ) = l + 1 then ‖x l‖ ^ p else 0 := by
  simp only [Matrix.mulVec, dotProduct, truncShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : (i : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun l _ => by rw [ite_eq_right (by omega)]),
      Finset.sum_eq_zero (fun l _ => by rw [ite_eq_right (by omega)])]
    simp [Real.zero_rpow hp.ne']
  · have hl : (i : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, hl⟩, Finset.sum_eq_single ⟨(i : ℕ) - 1, hl⟩]
    · simp only [ite_eq_left (show (i : ℕ) = (i : ℕ) - 1 + 1 by omega)]
    · intro l _ hl'
      have : (l : ℕ) ≠ (i : ℕ) - 1 := fun e => hl' (Fin.ext e)
      rw [ite_eq_right (by omega)]
    · simp
    · intro l _ hl'
      have : (l : ℕ) ≠ (i : ℕ) - 1 := fun e => hl' (Fin.ext e)
      rw [ite_eq_right (by omega)]
    · simp

/-- The truncated shift is an `ℓ_p` contraction. -/
theorem truncShift_contraction {p : ℝ} (hp : 0 < p) (n : ℕ) (x : Fin n → ℂ) :
    ∑ i, ‖((truncShift n).mulVec x) i‖ ^ p ≤ ∑ l, ‖x l‖ ^ p := by
  simp_rw [truncShift_mulVec_norm_rpow hp]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  have hc := Real.rpow_nonneg (norm_nonneg (x l)) p
  by_cases hl : (l : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨l + 1, hl⟩]
    · simp
    · intro i _ hi'
      have : (i : ℕ) ≠ l + 1 := fun e => hi' (Fin.ext e)
      rw [ite_eq_right this]
    · simp
  · rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega)])]
    exact hc

theorem sum_fin_indicator {R : Type*} [AddCommMonoidWithOne R] {n m : ℕ} (hmn : m ≤ n)
    (g : ℕ → R) (h1 : ∀ i < m, g i = 1)
    (h0 : ∀ i, m ≤ i → i < n → g i = 0) : ∑ i : Fin n, g i = m := by
  rw [Fin.sum_univ_eq_sum_range g n, ← Finset.sum_range_add_sum_Ico g hmn,
    Finset.sum_congr rfl (fun i hi => h1 i (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i hi => h0 i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)]
  simp

/-- **Rudin–Shapiro lower bound on `ℓ_p^n`** (Müller–Tomilov, Proposition 4.16, lower half).
If the Crouzeix-type inequality holds on `ℓ_p^n` with constant `K` and `m = 2^s ≤ n`, then
`m ≤ (K √(2m))^p` and `m^p ≤ (K √(2m))^p m`, i.e. `K √(2m) ≥ m^{max(1/p, 1/q)}`. -/
theorem rudinShapiro_shift_lower {p : ℝ} (hp : 1 < p) {K : ℝ} (s n : ℕ) (hn : 2 ^ s ≤ n)
    (h : HasWBoundFor p (truncShift n) K) :
    ((2 ^ s : ℕ) : ℝ) ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p ∧
      ((2 ^ s : ℕ) : ℝ) ^ p ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p * ((2 ^ s : ℕ) : ℝ) := by
  have hp0 : 0 < p := by linarith
  set m := 2 ^ s with hm
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  set f := (rudinShapiro s).1 with hf
  have hW : ∀ z ∈ spatialRangeN p (truncShift n), ‖f.eval z‖ ≤ Real.sqrt (2 ^ (s + 1)) :=
    fun z hz => rudinShapiro_fst_norm_le_disc s
      (norm_le_one_of_contraction hp _ (truncShift_contraction hp0 n) hz)
  have hB := h f _ (Real.sqrt_nonneg _) hW
  have hcoeff1 : ∀ k < m, ‖f.coeff k‖ = 1 := by
    intro k hk
    rcases ((rudinShapiro_coeff s k).1 hk).1 with e | e <;> simp [hf, e]
  have hcoeff0 : ∀ k, m ≤ k → f.coeff k = 0 := fun k hk => ((rudinShapiro_coeff s k).2 hk).1
  have hcsq : ∀ k < m, f.coeff k * f.coeff k = 1 := by
    intro k hk
    rcases ((rudinShapiro_coeff s k).1 hk).1 with e | e <;> simp [hf, e]
  constructor
  · -- the column `f(S) e₀`
    set x : Fin n → ℂ := fun j => if (j : ℕ) = 0 then 1 else 0 with hx
    have hxn : ∑ j, ‖x j‖ ^ p = 1 := by
      have := sum_fin_indicator (R := ℝ) (m := 1) (n := n) (by omega)
        (fun i => ‖(if i = 0 then (1 : ℂ) else 0)‖ ^ p) (fun i hi => by simp [show i = 0 by omega])
        (fun i hi _ => by simp [show i ≠ 0 by omega, Real.zero_rpow hp0.ne'])
      rw [Nat.cast_one] at this
      exact this
    have hcol : ∀ i : Fin n, ((Polynomial.aeval (truncShift n) f).mulVec x) i = f.coeff i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, aeval_truncShift_apply, hx, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
        simp [this]
      · simp
    have hsum : ∑ i : Fin n, ‖((Polynomial.aeval (truncShift n) f).mulVec x) i‖ ^ p = m := by
      simp_rw [hcol]
      exact sum_fin_indicator hn (fun i => ‖f.coeff i‖ ^ p)
        (fun i hi => by simp [hcoeff1 i hi]) (fun i hi _ => by
          simp [hcoeff0 i hi, Real.zero_rpow hp0.ne'])
    have hB0 := hB x
    rw [hxn, hsum, mul_one] at hB0
    exact hB0
  · -- the row `m - 1` against the reversed coefficient vector
    set x : Fin n → ℂ := fun j => if (j : ℕ) < m then f.coeff (m - 1 - j) else 0 with hx
    have hxn : ∑ j, ‖x j‖ ^ p = m :=
      sum_fin_indicator hn (fun i => ‖(if i < m then f.coeff (m - 1 - i) else 0)‖ ^ p)
        (fun i hi => by simp [hi, hcoeff1 _ (show m - 1 - i < m by omega)])
        (fun i hi _ => by simp [show ¬ i < m by omega, Real.zero_rpow hp0.ne'])
    have hrow : ((Polynomial.aeval (truncShift n) f).mulVec x) ⟨m - 1, by omega⟩ = m := by
      simp only [Matrix.mulVec, dotProduct, aeval_truncShift_apply]
      exact sum_fin_indicator hn (fun i => (if i ≤ m - 1 then f.coeff (m - 1 - i) else 0) *
          (if i < m then f.coeff (m - 1 - i) else 0))
        (fun i hi => by simp [show i ≤ m - 1 by omega, hi, hcsq _ (show m - 1 - i < m by omega)])
        (fun i hi _ => by simp [show ¬ i < m by omega])
    have hge : (m : ℝ) ^ p ≤ ∑ i, ‖((Polynomial.aeval (truncShift n) f).mulVec x) i‖ ^ p := by
      have := Finset.single_le_sum
        (f := fun i => ‖((Polynomial.aeval (truncShift n) f).mulVec x) i‖ ^ p)
        (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ ⟨m - 1, by omega⟩)
      simpa [hrow] using this
    have hB0 := hB x
    rw [hxn] at hB0
    exact hge.trans hB0

/-- **Growth of the `ℓ_p^n` Crouzeix-type constant** (Müller–Tomilov, Proposition 4.16, lower
half, with the explicit constant `1/2`): if `‖f(T)‖ ≤ K sup_{W(T)} |f|` holds for all `T` on
`ℓ_p^n` and all polynomials `f`, then `K ≥ n^{|1/p - 1/2|} / 2`. -/
theorem n_pow_alpha_le_of_flat_bounds {p : ℝ} (hp : 1 < p) {n s : ℕ}
    (hnm : n < 2 ^ (s + 1)) {K : ℝ} (hK : 0 ≤ K)
    (ha : ((2 ^ s : ℕ) : ℝ) ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p)
    (hb : ((2 ^ s : ℕ) : ℝ) ^ p ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p * ((2 ^ s : ℕ) : ℝ)) :
    (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  have hp0 : 0 < p := by linarith
  set m : ℝ := ((2 ^ s : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Nat.two_pow_pos s
  set A := K * Real.sqrt (2 ^ (s + 1)) with hA
  have hA0 : 0 ≤ A := mul_nonneg hK (Real.sqrt_nonneg _)
  set α := |1 / p - 1 / 2| with hα
  have hinvp : 0 < 1 / p := by positivity
  have hinvp1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  -- `m^{1/p} ≤ A`
  have h1 : m ^ (1 / p) ≤ A := by
    have := Real.rpow_le_rpow hm0.le ha hinvp.le
    rwa [one_div, Real.rpow_rpow_inv hA0 hp0.ne', ← one_div] at this
  -- `m^{1 - 1/p} ≤ A`
  have h2 : m ^ (1 - 1 / p) ≤ A := by
    have hb' : m ^ (p - 1) ≤ A ^ p := by
      rw [Real.rpow_sub_one hm0.ne', div_le_iff₀ hm0]; exact hb
    have := Real.rpow_le_rpow (Real.rpow_nonneg hm0.le _) hb' hinvp.le
    rwa [one_div, Real.rpow_rpow_inv hA0 hp0.ne', ← Real.rpow_mul hm0.le,
      show (p - 1) * p⁻¹ = 1 - 1 / p by field_simp] at this
  have h3 : m ^ (1 / 2 + α) ≤ A := by
    rcases le_total (1 / 2 : ℝ) (1 / p) with hle | hle
    · rw [hα, abs_of_nonneg (by linarith), show 1 / 2 + (1 / p - 1 / 2) = 1 / p by ring]
      exact h1
    · rw [hα, abs_of_nonpos (by linarith), show 1 / 2 + -(1 / p - 1 / 2) = 1 - 1 / p by ring]
      exact h2
  have hsq : Real.sqrt (2 ^ (s + 1)) = Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num), hm]; push_cast; ring_nf
  rw [Real.rpow_add hm0, ← Real.sqrt_eq_rpow, hA, hsq] at h3
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have h4 : m ^ α ≤ K * Real.sqrt 2 := by nlinarith
  have hα2 : α ≤ 1 / 2 := by
    rw [hα, abs_le]; constructor <;> linarith
  have hα0 : 0 ≤ α := abs_nonneg _
  have h5 : (n : ℝ) ^ α ≤ Real.sqrt 2 * m ^ α := by
    have hn2 : (n : ℝ) ≤ 2 * m := by
      rw [hm]; push_cast
      have : (n : ℝ) < 2 ^ (s + 1) := by exact_mod_cast hnm
      rw [pow_succ] at this; linarith
    calc (n : ℝ) ^ α ≤ (2 * m) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hn2 hα0
      _ = 2 ^ α * m ^ α := Real.mul_rpow (by norm_num) hm0.le
      _ ≤ 2 ^ (1 / 2 : ℝ) * m ^ α := by
          gcongr
          · norm_num
      _ = Real.sqrt 2 * m ^ α := by rw [Real.sqrt_eq_rpow]
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (n : ℝ) ^ α ≤ Real.sqrt 2 * m ^ α := h5
    _ ≤ Real.sqrt 2 * (K * Real.sqrt 2) := by gcongr
    _ = 2 * K := by rw [mul_comm K, ← mul_assoc, h22]

/-- **Growth of the `ℓ_p^n` Crouzeix-type constant** (Müller–Tomilov, Proposition 4.16, lower
half, with the explicit constant `1/2`, truncated shift): if
`‖f(S_n)‖ ≤ K sup_{W(S_n)} |f|` for all polynomials `f`, then `K ≥ n^{|1/p - 1/2|} / 2`.
In particular this holds whenever the inequality holds for all `T` on `ℓ_p^n`. -/
theorem truncShift_crouzeix_ge_half_n_pow_alpha {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    {K : ℝ} (hK : 0 ≤ K) (h : HasWBoundFor p (truncShift n) K) :
    (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  have hmn : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnm : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨ha, hb⟩ := rudinShapiro_shift_lower hp _ n hmn h
  exact n_pow_alpha_le_of_flat_bounds hp hnm hK ha hb

theorem crouzeix_constant_ge_half_n_pow_alpha {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    {K : ℝ} (hK : 0 ≤ K) (h : HasWBound p (Fin n) K) :
    (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K :=
  truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK (h.forMatrix _)

/-! ### The cyclic shift `U_{n,p}` -/

/-- The cyclic shift `U e_j = e_{j+1 mod n}` on `ℓ_p^n`. -/
def cyclicShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % n then 1 else 0

theorem cyclicShift_pow_apply (n k : ℕ) (i j : Fin n) :
    (cyclicShift n ^ k) i j = if (i : ℕ) = ((j : ℕ) + k) % n then 1 else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    simp only [cyclicShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨((j : ℕ) + k) % n, Nat.mod_lt _ hn⟩]
    · simp only [ite_true]
      rw [Nat.mod_add_mod, add_assoc]
    · intro l _ hl'
      have : (l : ℕ) ≠ ((j : ℕ) + k) % n := fun e => hl' (Fin.ext e)
      simp [this]
    · simp

lemma succ_mod_of_lt {l n : ℕ} (hl : l < n) : (l + 1) % n = if l + 1 < n then l + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : l + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem cyclicShift_mulVec_norm_rpow (p : ℝ) (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    ‖((cyclicShift n).mulVec x) i‖ ^ p
      = ∑ l : Fin n, if (i : ℕ) = ((l : ℕ) + 1) % n then ‖x l‖ ^ p else 0 := by
  simp only [Matrix.mulVec, dotProduct, cyclicShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have hl0 : (if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1) < n := by split_ifs <;> omega
  have key : ∀ l : Fin n, ((i : ℕ) = ((l : ℕ) + 1) % n ↔
      l = ⟨if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1, hl0⟩) := by
    intro l
    rw [succ_mod_of_lt l.isLt, Fin.ext_iff]
    have := i.isLt
    have := l.isLt
    simp only
    split_ifs <;> omega
  simp_rw [key]
  simp

/-- The cyclic shift is an `ℓ_p` contraction (indeed an isometry). -/
theorem cyclicShift_contraction (p : ℝ) (n : ℕ) (x : Fin n → ℂ) :
    ∑ i, ‖((cyclicShift n).mulVec x) i‖ ^ p ≤ ∑ l, ‖x l‖ ^ p := by
  simp_rw [cyclicShift_mulVec_norm_rpow p]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  have hn : 0 < n := Nat.zero_lt_of_lt l.isLt
  rw [Finset.sum_eq_single ⟨((l : ℕ) + 1) % n, Nat.mod_lt _ hn⟩]
  · simp
  · intro i _ hi'
    have : (i : ℕ) ≠ ((l : ℕ) + 1) % n := fun e => hi' (Fin.ext e)
    rw [ite_eq_right this]
  · simp

/-- Entries of `f(U)` for a polynomial of degree `< n`. -/
theorem aeval_cyclicShift_apply {n : ℕ} (f : Polynomial ℂ) (hdeg : f.natDegree < n)
    (i j : Fin n) :
    (Polynomial.aeval (cyclicShift n) f) i j
      = ∑ k ∈ Finset.range n, if (i : ℕ) = ((j : ℕ) + k) % n then f.coeff k else 0 := by
  rw [Polynomial.aeval_eq_sum_range' hdeg, Matrix.sum_apply]
  simp only [Matrix.smul_apply, cyclicShift_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

lemma natDegree_lt_of_coeff {f : Polynomial ℂ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : ∀ k, m ≤ k → f.coeff k = 0) : f.natDegree < n := by
  have : f.natDegree ≤ m - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => h N (by
      have : (m - 1 : ℕ) < N := by exact_mod_cast hN
      omega)
  omega

/-- **Rudin–Shapiro lower bound for the cyclic shift** (Müller–Tomilov, Proposition 4.17, lower
half): if `‖f(U_{n,p})‖ ≤ K sup_{W(U_{n,p})} |f|` for all polynomials `f` and `m = 2^s ≤ n`, then
`m ≤ (K √(2m))^p` and `m^p ≤ (K √(2m))^p m`. -/
theorem rudinShapiro_cyclic_lower {p : ℝ} (hp : 1 < p) {K : ℝ} (s n : ℕ) (hn : 2 ^ s ≤ n)
    (h : HasWBoundFor p (cyclicShift n) K) :
    ((2 ^ s : ℕ) : ℝ) ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p ∧
      ((2 ^ s : ℕ) : ℝ) ^ p ≤ (K * Real.sqrt (2 ^ (s + 1))) ^ p * ((2 ^ s : ℕ) : ℝ) := by
  have hp0 : 0 < p := by linarith
  set m := 2 ^ s with hm
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  set f := (rudinShapiro s).1 with hf
  have hW : ∀ z ∈ spatialRangeN p (cyclicShift n), ‖f.eval z‖ ≤ Real.sqrt (2 ^ (s + 1)) :=
    fun z hz => rudinShapiro_fst_norm_le_disc s
      (norm_le_one_of_contraction hp _ (cyclicShift_contraction p n) hz)
  have hB := h f _ (Real.sqrt_nonneg _) hW
  have hcoeff1 : ∀ k < m, ‖f.coeff k‖ = 1 := by
    intro k hk
    rcases ((rudinShapiro_coeff s k).1 hk).1 with e | e <;> simp [hf, e]
  have hcoeff0 : ∀ k, m ≤ k → f.coeff k = 0 := fun k hk => ((rudinShapiro_coeff s k).2 hk).1
  have hcsq : ∀ k < m, f.coeff k * f.coeff k = 1 := by
    intro k hk
    rcases ((rudinShapiro_coeff s k).1 hk).1 with e | e <;> simp [hf, e]
  have hdeg : f.natDegree < n := natDegree_lt_of_coeff hm1 hn hcoeff0
  -- entries of `f(U)` in the two relevant positions
  have hent : ∀ (i j : Fin n), (j : ℕ) ≤ i → (i : ℕ) < m →
      (Polynomial.aeval (cyclicShift n) f) i j = f.coeff ((i : ℕ) - j) := by
    intro i j hji him
    rw [aeval_cyclicShift_apply f hdeg, Finset.sum_eq_single ((i : ℕ) - j)]
    · rw [ite_eq_left]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro k hk hk'
      rw [Finset.mem_range] at hk
      rw [ite_eq_right]
      intro e
      by_cases hjk : (j : ℕ) + k < n
      · rw [Nat.mod_eq_of_lt hjk] at e; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
        omega
    · intro hk; rw [Finset.mem_range] at hk; omega
  constructor
  · set x : Fin n → ℂ := fun j => if (j : ℕ) = 0 then 1 else 0 with hx
    have hxn : ∑ j, ‖x j‖ ^ p = 1 := by
      have := sum_fin_indicator (R := ℝ) (m := 1) (n := n) (by omega)
        (fun i => ‖(if i = 0 then (1 : ℂ) else 0)‖ ^ p) (fun i hi => by simp [show i = 0 by omega])
        (fun i hi _ => by simp [show i ≠ 0 by omega, Real.zero_rpow hp0.ne'])
      rw [Nat.cast_one] at this
      exact this
    have hcol : ∀ i : Fin n, ((Polynomial.aeval (cyclicShift n) f).mulVec x) i
        = (Polynomial.aeval (cyclicShift n) f) i ⟨0, by omega⟩ := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hx, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
        simp [this]
      · simp
    have hcol' : ∀ i : Fin n, (Polynomial.aeval (cyclicShift n) f) i ⟨0, by omega⟩
        = f.coeff i := by
      intro i
      rw [aeval_cyclicShift_apply f hdeg, Finset.sum_eq_single (i : ℕ)]
      · simp [Nat.mod_eq_of_lt i.isLt]
      · intro k hk hk'
        rw [Finset.mem_range] at hk
        simp only [zero_add, Nat.mod_eq_of_lt hk]
        rw [ite_eq_right (Ne.symm hk')]
      · intro hk; exact absurd (Finset.mem_range.mpr i.isLt) hk
    have hsum : ∑ i : Fin n, ‖((Polynomial.aeval (cyclicShift n) f).mulVec x) i‖ ^ p = m := by
      simp_rw [hcol, hcol']
      exact sum_fin_indicator hn (fun i => ‖f.coeff i‖ ^ p)
        (fun i hi => by simp [hcoeff1 i hi]) (fun i hi _ => by
          simp [hcoeff0 i hi, Real.zero_rpow hp0.ne'])
    have hB0 := hB x
    rw [hxn, hsum, mul_one] at hB0
    exact hB0
  · set x : Fin n → ℂ := fun j => if (j : ℕ) < m then f.coeff (m - 1 - j) else 0 with hx
    have hxn : ∑ j, ‖x j‖ ^ p = m :=
      sum_fin_indicator hn (fun i => ‖(if i < m then f.coeff (m - 1 - i) else 0)‖ ^ p)
        (fun i hi => by simp [hi, hcoeff1 _ (show m - 1 - i < m by omega)])
        (fun i hi _ => by simp [show ¬ i < m by omega, Real.zero_rpow hp0.ne'])
    have hrow : ((Polynomial.aeval (cyclicShift n) f).mulVec x) ⟨m - 1, by omega⟩ = m := by
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin n, (Polynomial.aeval (cyclicShift n) f) ⟨m - 1, by omega⟩ j * x j
          = (fun i : ℕ => if i < m then f.coeff (m - 1 - i) * f.coeff (m - 1 - i) else 0) j := by
        intro j
        by_cases hj : (j : ℕ) < m
        · simp only [hx, hj, ite_true]
          rw [hent ⟨m - 1, by omega⟩ j (by simp; omega) (by simp; omega)]
        · simp [hx, hj]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      exact sum_fin_indicator hn
        (fun i : ℕ => if i < m then f.coeff (m - 1 - i) * f.coeff (m - 1 - i) else 0)
        (fun i hi => by simp only [hi, ite_true]; exact hcsq _ (by omega))
        (fun i hi _ => by simp only [show ¬ i < m by omega, ite_false])
    have hge : (m : ℝ) ^ p ≤ ∑ i, ‖((Polynomial.aeval (cyclicShift n) f).mulVec x) i‖ ^ p := by
      have := Finset.single_le_sum
        (f := fun i => ‖((Polynomial.aeval (cyclicShift n) f).mulVec x) i‖ ^ p)
        (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ ⟨m - 1, by omega⟩)
      simpa [hrow] using this
    have hB0 := hB x
    rw [hxn] at hB0
    exact hge.trans hB0

/-- **Müller–Tomilov, Proposition 4.17, lower half (explicit constant `1/2`).** If
`‖f(U_{n,p})‖ ≤ K sup_{W(U_{n,p})} |f|` for all polynomials `f`, then `K ≥ n^{|1/p-1/2|}/2`. -/
theorem cyclicShift_crouzeix_ge_half_n_pow_alpha {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    {K : ℝ} (hK : 0 ≤ K) (h : HasWBoundFor p (cyclicShift n) K) :
    (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  have hmn : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnm : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨ha, hb⟩ := rudinShapiro_cyclic_lower hp _ n hmn h
  exact n_pow_alpha_le_of_flat_bounds hp hnm hK ha hb

end Shift


/-! ## The `ℓ_p^n` / `ℓ_2^n` comparison -/

section Comparison

variable {ι : Type} [Fintype ι]

/-- The `ℓ_u` norm `(∑ |y_j|^u)^{1/u}` on `ℂ^ι`. -/
def lpN (u : ℝ) (y : ι → ℂ) : ℝ := (∑ j, ‖y j‖ ^ u) ^ (1 / u)

lemma lpN_nonneg (u : ℝ) (y : ι → ℂ) : 0 ≤ lpN u y :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- `∑ aᵢ^r ≤ (∑ aᵢ)^r` for `aᵢ ≥ 0`, `r ≥ 1`. -/
theorem sum_rpow_le_rpow_sum (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i, a i ^ r ≤ (∑ i, a i) ^ r := by
  set S := ∑ i, a i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  rcases eq_or_lt_of_le hS0 with h0 | h0
  · have hz : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).1 h0.symm i (Finset.mem_univ _)
    simp [hz, Real.zero_rpow (by linarith : r ≠ 0)]
    exact Real.rpow_nonneg hS0 _
  · have hle : ∀ i, a i ^ r ≤ a i * S ^ (r - 1) := by
      intro i
      have hai : a i ≤ S := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
      rcases eq_or_lt_of_le (ha i) with hz | hp
      · rw [← hz, Real.zero_rpow (by linarith : r ≠ 0)]; simp
      · rw [show a i ^ r = a i * a i ^ (r - 1) by
          rw [← Real.rpow_one_add' (ha i) (by linarith)]; norm_num]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha i) hai (by linarith)) (ha i)
    calc ∑ i, a i ^ r ≤ ∑ i, a i * S ^ (r - 1) := Finset.sum_le_sum fun i _ => hle i
      _ = S * S ^ (r - 1) := by rw [← Finset.sum_mul]
      _ = S ^ r := by rw [← Real.rpow_one_add' hS0 (by linarith)]; norm_num

/-- Monotonicity of `ℓ_u` norms: `‖y‖_v ≤ ‖y‖_u` for `0 < u ≤ v`. -/
theorem lpN_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y : ι → ℂ) : lpN v y ≤ lpN u y := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hr : 1 ≤ v / u := by rw [le_div_iff₀ hu]; linarith
  have h := sum_rpow_le_rpow_sum (fun j => ‖y j‖ ^ u)
    (fun j => Real.rpow_nonneg (norm_nonneg _) _) hr
  have hpow : ∀ j, (‖y j‖ ^ u) ^ (v / u) = ‖y j‖ ^ v := fun j => by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hu.ne']
  simp only [hpow] at h
  have hSu : 0 ≤ ∑ j, ‖y j‖ ^ u := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    h (by positivity : (0 : ℝ) ≤ 1 / v)
  rw [← Real.rpow_mul hSu, show v / u * (1 / v) = 1 / u by field_simp] at h2
  exact h2

/-- Reverse comparison: `‖y‖_u ≤ n^{1/u - 1/v} ‖y‖_v` for `0 < u ≤ v`, `n = card ι`. -/
theorem lpN_le_card_rpow_mul {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y : ι → ℂ) :
    lpN u y ≤ (Fintype.card ι : ℝ) ^ (1 / u - 1 / v) * lpN v y := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hr : 1 ≤ v / u := by rw [le_div_iff₀ hu]; linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hr
    (f := fun j => ‖y j‖ ^ u) (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpow : ∀ j, (‖y j‖ ^ u) ^ (v / u) = ‖y j‖ ^ v := fun j => by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hu.ne']
  simp only [hpow, Finset.card_univ] at h
  have hSu : 0 ≤ ∑ j, ‖y j‖ ^ u := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hSv : 0 ≤ ∑ j, ‖y j‖ ^ v := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hSu _) h (by positivity : (0 : ℝ) ≤ 1 / v)
  rw [← Real.rpow_mul hSu, show v / u * (1 / v) = 1 / u by field_simp,
    Real.mul_rpow (Real.rpow_nonneg hn _) hSv, ← Real.rpow_mul hn,
    show (v / u - 1) * (1 / v) = 1 / u - 1 / v by field_simp] at h2
  exact h2

/-- **`ℓ_p^n` versus `ℓ_2^n` operator norms** (Müller–Tomilov, eq. (4.7) in arXiv:2606.22693v1): if
`‖B x‖_2 ≤ K ‖x‖_2` for all `x`, then `‖B x‖_p ≤ n^{|1/p - 1/2|} K ‖x‖_p` for all `x`
(`1 ≤ p`, `n = card ι`). -/
theorem lp_l2_operator_norm_comparison {p : ℝ} (hp : 1 ≤ p) (B : Matrix ι ι ℂ) {K : ℝ}
    (hK : 0 ≤ K) (hB : ∀ x, lpN 2 (B.mulVec x) ≤ K * lpN 2 x) (x : ι → ℂ) :
    lpN p (B.mulVec x) ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * K * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_total p 2 with h2 | h2
  · have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 := by
      apply abs_of_nonneg
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 h2
    rw [habs] at hn ⊢
    calc lpN p (B.mulVec x) ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * lpN 2 (B.mulVec x) :=
          lpN_le_card_rpow_mul hp0 h2 _
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (K * lpN 2 x) :=
          mul_le_mul_of_nonneg_left (hB x) hn
      _ ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * (K * lpN p x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lpN_anti hp0 h2 x) hK) hn
      _ = _ := by ring
  · have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
      rw [abs_sub_comm]
      apply abs_of_nonneg
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) h2
    rw [habs] at hn ⊢
    calc lpN p (B.mulVec x) ≤ lpN 2 (B.mulVec x) := lpN_anti (by norm_num) h2 _
      _ ≤ K * lpN 2 x := hB x
      _ ≤ K * ((Fintype.card ι : ℝ) ^ (1 / 2 - 1 / p) * lpN p x) :=
          mul_le_mul_of_nonneg_left (lpN_le_card_rpow_mul (by norm_num) h2 x) hK
      _ = _ := by ring

lemma lpN_eq_norm {p : ℝ} (hp : 1 ≤ p) (y : ι → ℂ) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
    lpN p y = ‖WithLp.toLp (ENNReal.ofReal p) y‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  have hp0 : 0 < p := by linarith
  rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)]
  simp [lpN, ENNReal.toReal_ofReal hp0.le]

/-- Minkowski's inequality for `lpN`. -/
theorem lpN_add_le {p : ℝ} (hp : 1 ≤ p) (y z : ι → ℂ) : lpN p (y + z) ≤ lpN p y + lpN p z := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpN_eq_norm hp, lpN_eq_norm hp, lpN_eq_norm hp, WithLp.toLp_add]
  exact norm_add_le _ _

theorem lpN_smul {p : ℝ} (hp : 1 ≤ p) (c : ℂ) (y : ι → ℂ) : lpN p (c • y) = ‖c‖ * lpN p y := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpN_eq_norm hp, lpN_eq_norm hp, WithLp.toLp_smul, norm_smul]

end Comparison

/-! ## The Jordan block: two-sided bounds -/

theorem jordanTwo_sq : jordanTwo ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jordanTwo, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `f(J₂) = f(0) I + f'(0) J₂`. -/
theorem aeval_jordanTwo (f : Polynomial ℂ) :
    Polynomial.aeval jordanTwo f = f.eval 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + (Polynomial.derivative f).eval 0 • jordanTwo := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, hf, hg, Polynomial.eval_add, add_smul]
    abel
  | monomial k a =>
    rcases k with _ | _ | k
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one]
    · have h0 : jordanTwo ^ (k + 2) = 0 := by
        rw [pow_add, jordanTwo_sq, mul_zero]
      simp [Polynomial.aeval_monomial, h0]

/-- **Cauchy-estimate upper bound for `J₂`.** On `ℓ_p^2`, `1 < p < ∞`:
`‖f(J₂)‖ ≤ 3 sup_{W(J₂)} |f|`, because `W(J₂)` contains `0` and the circle of radius `1/2`. -/
theorem jordanTwo_polynomial_bound {p : ℝ} (hp : 1 < p) (f : Polynomial ℂ) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p jordanTwo, ‖f.eval z‖ ≤ M) (x : Fin 2 → ℂ) :
    lpN p ((Polynomial.aeval jordanTwo f).mulVec x) ≤ 3 * M * lpN p x := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : 0 < p := by linarith
  have hW : spatialRangeN p jordanTwo = spatialRange p 0 1 0 0 := by
    rw [spatialRangeN_two]; simp [jordanTwo]
  have hf0 : ‖f.eval 0‖ ≤ M := hM 0 (by rw [hW]; exact right_mem_spatialRange hp 0 1 0 0)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖f.eval z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    apply hM
    rw [hW]
    have := wpt_mem_spatialRange hp 0 1 0 0 (r := 1 / 2) (by norm_num) (by norm_num) (arg z)
    convert this using 1
    have hb : betaF p (1 / 2) = 1 / 2 := by
      unfold betaF
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num)]
      norm_num
    simp only [wpt, hb]
    rw [← hz]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    simp
  have hd : ‖(Polynomial.derivative f).eval 0‖ ≤ 2 * M := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2)
      (f := fun z => f.eval z) (by norm_num) (Polynomial.differentiable _).diffContOnCl hsphere
    rw [Polynomial.deriv] at this
    linarith
  have hJ : lpN p (jordanTwo.mulVec x) ≤ lpN p x := by
    unfold lpN
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by positivity)
    simp [jordanTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.zero_rpow hp0.ne']
    exact Real.rpow_nonneg (norm_nonneg _) _
  rw [aeval_jordanTwo, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  have hx0 := lpN_nonneg p x
  calc lpN p (f.eval 0 • x + (Polynomial.derivative f).eval 0 • jordanTwo.mulVec x)
      ≤ lpN p (f.eval 0 • x) + lpN p ((Polynomial.derivative f).eval 0 • jordanTwo.mulVec x) :=
        lpN_add_le hp1 _ _
    _ = ‖f.eval 0‖ * lpN p x + ‖(Polynomial.derivative f).eval 0‖ * lpN p (jordanTwo.mulVec x) := by
        rw [lpN_smul hp1, lpN_smul hp1]
    _ ≤ M * lpN p x + 2 * M * lpN p x := by
        exact add_le_add (mul_le_mul_of_nonneg_right hf0 hx0)
          (le_trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hd hx0))
    _ = 3 * M * lpN p x := by ring

/-! ## Upper half of Proposition 4.17 -/

section CyclicUpper

open scoped Matrix.Norms.L2Operator

theorem cyclicShift_pow_self (n : ℕ) : cyclicShift n ^ n = 1 := by
  ext i j
  rw [cyclicShift_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt, Matrix.one_apply]
  simp [Fin.ext_iff]

lemma add_pred_mod {j n : ℕ} (hj : j < n) :
    (j + (n - 1)) % n = if j = 0 then n - 1 else j - 1 := by
  split_ifs with h
  · subst h; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show j + (n - 1) = (j - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem star_cyclicShift (n : ℕ) : star (cyclicShift n) = cyclicShift n ^ (n - 1) := by
  ext i j
  rw [cyclicShift_pow_apply, Matrix.star_apply]
  simp only [cyclicShift, Matrix.of_apply]
  rw [succ_mod_of_lt i.isLt, add_pred_mod j.isLt]
  have := i.isLt; have := j.isLt
  by_cases h : (j : ℕ) = if (i : ℕ) + 1 < n then (i : ℕ) + 1 else 0
  · rw [ite_eq_left h, ite_eq_left (by split_ifs at h ⊢ <;> omega)]; simp
  · rw [ite_eq_right h, ite_eq_right (by split_ifs at h ⊢ <;> omega)]; simp

lemma commute_aeval_of_commute {A : Type*} [Ring A] [Algebra ℂ A] {a x : A} (h : Commute a x)
    (f : Polynomial ℂ) : Commute a (Polynomial.aeval x f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | monomial k c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_left c a).symm.mul_right (h.pow_right k)

theorem isStarNormal_aeval_cyclicShift (n : ℕ) (f : Polynomial ℂ) :
    IsStarNormal (Polynomial.aeval (cyclicShift n) f) := by
  have hAU : Commute (Polynomial.aeval (cyclicShift n) f) (star (cyclicShift n)) := by
    rw [star_cyclicShift]
    exact (commute_aeval_of_commute ((Commute.refl (cyclicShift n)).pow_left (n - 1)) f).symm
  have h1 : Commute (star (Polynomial.aeval (cyclicShift n) f)) (cyclicShift n) := by
    have := hAU.star_star
    rwa [star_star] at this
  exact ⟨commute_aeval_of_commute h1 f⟩

/-- `‖f(U_{n,2})‖_{ℓ_2 → ℓ_2} ≤ max_{ω^n = 1} |f(ω)|` (normality and spectral mapping). -/
theorem l2_opNorm_aeval_cyclicShift_le {n : ℕ} (hn : 1 ≤ n) (f : Polynomial ℂ) {M : ℝ}
    (hM : ∀ ω : ℂ, ω ^ n = 1 → ‖f.eval ω‖ ≤ M) :
    ‖Polynomial.aeval (cyclicShift n) f‖ ≤ M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := isStarNormal_aeval_cyclicShift n f
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (one_pow n))
  have hspec : ∀ k ∈ spectrum ℂ (Polynomial.aeval (cyclicShift n) f), ‖k‖ ≤ M := by
    intro k hk
    rw [spectrum.map_polynomial_aeval] at hk
    obtain ⟨ω, hω, rfl⟩ := hk
    apply hM
    have := spectrum.subset_polynomial_aeval (cyclicShift n) (Polynomial.X ^ n) ⟨ω, hω, rfl⟩
    simp only [map_pow, Polynomial.aeval_X, cyclicShift_pow_self, spectrum.one_eq,
      Set.mem_singleton_iff, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact this
  have hr := IsStarNormal.spectralRadius_eq_nnNorm (Polynomial.aeval (cyclicShift n) f)
  have : spectralRadius ℂ (Polynomial.aeval (cyclicShift n) f) ≤ ENNReal.ofReal M := by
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

lemma lpN_two_eq_norm {ι : Type} [Fintype ι] (y : ι → ℂ) :
    lpN 2 y = ‖(EuclideanSpace.equiv ι ℂ).symm y‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, lpN]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rfl

/-- `‖f(U)x‖_2 ≤ max_{ω^n=1} |f(ω)| ‖x‖_2`. -/
theorem lpN_two_aeval_cyclicShift_le {n : ℕ} (hn : 1 ≤ n) (f : Polynomial ℂ) {M : ℝ}
    (hM : ∀ ω : ℂ, ω ^ n = 1 → ‖f.eval ω‖ ≤ M) (x : Fin n → ℂ) :
    lpN 2 ((Polynomial.aeval (cyclicShift n) f).mulVec x) ≤ M * lpN 2 x := by
  have h := Matrix.l2_opNorm_mulVec (Polynomial.aeval (cyclicShift n) f)
    ((EuclideanSpace.equiv (Fin n) ℂ).symm x)
  rw [lpN_two_eq_norm, lpN_two_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (l2_opNorm_aeval_cyclicShift_le hn f hM)
    (norm_nonneg _))
  convert h using 2
  rfl

end CyclicUpper

lemma cyclicShift_mulVec_apply (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    ((cyclicShift n).mulVec x) i
      = x ⟨if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1, by have := i.isLt; split_ifs <;> omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, cyclicShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1,
    by have := i.isLt; split_ifs <;> omega⟩]
  · rw [ite_eq_left]
    rw [succ_mod_of_lt (by have := i.isLt; split_ifs <;> omega)]
    have := i.isLt
    dsimp only
    split_ifs <;> omega
  · intro l _ hl
    rw [ite_eq_right]
    intro e
    apply hl
    rw [Fin.ext_iff]
    rw [succ_mod_of_lt l.isLt] at e
    have := i.isLt; have := l.isLt
    simp only
    split_ifs at e ⊢ <;> omega
  · simp

/-- Every `n`-th root of unity is an eigenvalue of `U_{n,p}` with a flat eigenvector, hence lies in
`W(U_{n,p})`. -/
theorem root_of_unity_mem_spatialRangeN {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) {ω : ℂ}
    (hω : ω ^ n = 1) : ω ∈ spatialRangeN p (cyclicShift n) := by
  have hp0 : 0 < p := by linarith
  have hω1 : ‖ω‖ = 1 := by
    have := congrArg norm hω
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  set v := starRingEnd ℂ ω with hv
  have hωv : ω * v = 1 := by
    rw [hv, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; norm_num
  have hv1 : ‖v‖ = 1 := by rw [hv, Complex.norm_conj, hω1]
  set c : ℝ := (n : ℝ) ^ (-(1 / p)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set x : Fin n → ℂ := fun j => (c : ℂ) * v ^ (j : ℕ) with hx
  have hxn : ∀ j, ‖x j‖ = c := fun j => by
    simp [hx, norm_pow, hv1, abs_of_nonneg hc0]
  have hsum : ∑ j, ‖x j‖ ^ p = 1 := by
    simp only [hxn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc, ← Real.rpow_mul (Nat.cast_nonneg _), show -(1 / p) * p = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega))]
  have heig : ∀ i, ((cyclicShift n).mulVec x) i = ω * x i := by
    intro i
    rw [cyclicShift_mulVec_apply]
    simp only [hx]
    split_ifs with h
    · rw [h, pow_zero, mul_one]
      have hvn : v ^ n = 1 := by rw [hv, ← map_pow, hω, map_one]
      have : v ^ (n - 1) = ω := by
        have h2 : v ^ (n - 1) * v = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, hvn]
        calc v ^ (n - 1) = v ^ (n - 1) * (v * ω) := by rw [mul_comm v ω, hωv, mul_one]
          _ = (v ^ (n - 1) * v) * ω := by ring
          _ = ω := by rw [h2, one_mul]
      rw [this]; ring
    · have : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      linear_combination (↑c * v ^ ((i : ℕ) - 1)) * hωv.symm
  refine ⟨x, hsum, ?_⟩
  unfold pairingN
  simp_rw [heig]
  have : ∀ j, ω * x j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)
      = ω * ((‖x j‖ ^ p : ℝ) : ℂ) := by
    intro j
    rw [← mul_dualC hp0 (x j), dualC]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum]; simp

/-- **Müller–Tomilov, Proposition 4.17, upper half.** For `1 < p < ∞`, `n ≥ 1` and every
polynomial `f`, `‖f(U_{n,p})‖_{ℓ_p → ℓ_p} ≤ n^{|1/p - 1/2|} sup_{W(U_{n,p})} |f|`. -/
theorem cyclicShift_crouzeix_upper {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    (f : Polynomial ℂ) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p (cyclicShift n), ‖f.eval z‖ ≤ M)
    (x : Fin n → ℂ) :
    lpN p ((Polynomial.aeval (cyclicShift n) f).mulVec x)
      ≤ (n : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hroot : ∀ ω : ℂ, ω ^ n = 1 → ‖f.eval ω‖ ≤ M :=
    fun ω hω => hM ω (root_of_unity_mem_spatialRangeN hp hn hω)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hroot 1 (one_pow n))
  have := lp_l2_operator_norm_comparison hp.le (Polynomial.aeval (cyclicShift n) f) hM0
    (lpN_two_aeval_cyclicShift_le hn f hroot) x
  simpa using this

end

end OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
