import Mathlib
import OperatorTheoryNotes.LpSpatialNumericalRange
import OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

/-!
# The Hilbert numerical range inside the `ℓ_p` spatial numerical range

For a matrix `T` on `ℓ_p^n`, `1 < p < ∞`, let `W_p(T) = {⟨T y, J y⟩ : ‖y‖_p = 1}` be the spatial
numerical range (`spatialRangeN p T`); for `p = 2` this is the classical numerical range
(`pairingN_two`). We study the inclusion `W_2(T) ⊆ W_p(T)`, which turns the Crouzeix–Palencia
theorem on `ℓ_2` into an `ℓ_p` bound with the growth `n^{|1/p - 1/2|}` of Müller–Tomilov,
Question 4.18 (arXiv:2606.22693).

Main statements (all machine-checked):

* `massVec`, `massPairing`, `pairingN_massVec`, `mem_spatialRangeN_iff_mass`: mass–phase
  coordinates `m_j = |y_j|^p`, in which
  `⟨T y, J y⟩ = ∑ T_{jk} m_k^{1/p} m_j^{1-1/p} e^{i(θ_k - θ_j)}`;
* `flat_mem_spatialRangeN`: values at vectors of constant modulus do not depend on `p`;
* `hilbert_subset_two_equal_diag`: `W_2(T) ⊆ W_p(T)` for every `2 × 2` matrix with equal
  diagonal entries (via the filled slice ellipse `r = 1/2` of the Müller–Tomilov parametrisation);
* `quarter_mem_hilbert`, `quarter_not_mem_four`: the inclusion fails for the nonnegative matrix
  `[[1, 1/2], [0, 0]]` and `p = 4` (explicit point `1/4 + (√3/8) i`); nonnegativity is not the
  right hypothesis;
* `exists_mass_realMassPairing_eq_norm`, `norm_mem_of_persymmetric`: for real nonnegative
  persymmetric matrices with zero diagonal (`t (rev k) (rev j) = t j k`; e.g. `U_n`, nonnegative
  Toeplitz matrices with zero diagonal), `z ∈ W_2(T)` implies `|z| ∈ W_p(T)` (AM–GM for the
  pair `m, m ∘ rev` and the intermediate value theorem); `upperOnes_norm_mem` for `U_n`;
* `hilbert_subset_of_persymmetric_graded`: if in addition `T` is graded
  (`t j k ≠ 0 → g k - g j = 1`), then `W_2(T) ⊆ W_p(T)` for all `1 < p < ∞`;
  `hilbert_subset_truncShift`: in particular for the truncated shift `S_n` (all `n`);
* `CrouzeixPalenciaBound`: the Crouzeix–Palencia inequality `‖f(T)‖_2 ≤ (1 + √2) sup_{W_2(T)} |f|`
  for one matrix, as a named hypothesis (a theorem in the literature, not in Mathlib);
  `lp_bound_of_crouzeixPalencia`, `hasWBoundFor_of_crouzeixPalencia`: under it and
  `W_2(T) ⊆ W_p(T)`, `‖f(T)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(T)} |f|`;
* `truncShift_growth_two_sided`: modulo Crouzeix–Palencia, the best constant for `S_n` lies in
  `[n^{α_p}/2, (1 + √2) n^{α_p}]`, `α_p = |1/p - 1/2|`; `two_equal_diag_bound` for `2 × 2`.

What is unconditional: every inclusion and non-inclusion above. What is conditional: the `ℓ_p`
polynomial bounds, which use `CrouzeixPalenciaBound` as a hypothesis (it is never assumed globally).

Open (numerical evidence only): `W_2(T) ⊆ W_p(T)` for every persymmetric matrix (all Toeplitz
matrices, `U_n`) and every complex symmetric matrix, i.e. conjecturally whenever `T^T` is
permutation-similar to `T`; in particular the full inclusion for `U_n`, `n ≥ 3`, is not proved
here (it is proved later in `UpperOnesHilbertInclusion.hilbert_subset_upperOnes`).
-/

open Real Complex Set

namespace OperatorTheoryNotes.HilbertRangeInsideLpRange

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

noncomputable section

section Mass

variable {ι : Type} [Fintype ι]

/-! ## Mass–phase coordinates -/

/-- The vector `y_j = m_j^{1/p} e^{i θ_j}` of `ℓ_p`-mass `m_j` and phase `θ_j`. -/
def massVec (p : ℝ) (m θ : ι → ℝ) : ι → ℂ := fun j => ((m j ^ (1 / p) : ℝ) : ℂ) * exp (θ j * I)

/-- `Φ_p(m, θ) = ∑_{j,k} T_{jk} m_k^{1/p} m_j^{1-1/p} e^{i(θ_k - θ_j)}`. -/
def massPairing (p : ℝ) (T : Matrix ι ι ℂ) (m θ : ι → ℝ) : ℂ :=
  ∑ j, ∑ k, T j k * ((m k ^ (1 / p) * m j ^ (1 - 1 / p) : ℝ) : ℂ) * exp ((θ k - θ j) * I)

lemma rpow_inv_mul_rpow_sub {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    s ^ (1 / p) * (s ^ (1 / p)) ^ (p - 2) = s ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    rw [Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (one_sub_inv_ne_zero hp)]
  · rw [← Real.rpow_mul h.le, ← Real.rpow_add h]
    congr 1
    field_simp
    ring

lemma conj_exp_mul_I (θ : ℝ) : starRingEnd ℂ (exp (θ * I)) = exp (-(θ * I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

omit [Fintype ι] in
lemma norm_massVec {p : ℝ} {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j) (θ : ι → ℝ) (j : ι) :
    ‖massVec p m θ j‖ = m j ^ (1 / p) := by
  rw [massVec, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hm j) _)]

theorem sum_norm_massVec {p : ℝ} (hp : 0 < p) {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j) (θ : ι → ℝ) :
    ∑ j, ‖massVec p m θ j‖ ^ p = ∑ j, m j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_massVec hm, ← Real.rpow_mul (hm j), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The spatial pairing in mass–phase coordinates. -/
theorem pairingN_massVec {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j) (θ : ι → ℝ) :
    pairingN p T (massVec p m θ) = massPairing p T m θ := by
  unfold pairingN massPairing
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_massVec hm]
  have key := rpow_inv_mul_rpow_sub hp (hm j)
  simp only [massVec, map_mul, Complex.conj_ofReal, conj_exp_mul_I]
  have he : exp (θ k * I) * exp (-(θ j * I)) = exp ((θ k - θ j) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← key]
  simp only [Complex.ofReal_mul]
  linear_combination (T j k * ((m k ^ (1 / p) : ℝ) : ℂ) * ((m j ^ (1 / p) : ℝ) : ℂ)
    * (((m j ^ (1 / p)) ^ (p - 2) : ℝ) : ℂ)) * he

/-- Every mass–phase point with total mass one lies in `W_p(T)`. -/
theorem massPairing_mem {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hsum : ∑ j, m j = 1) (θ : ι → ℝ) :
    massPairing p T m θ ∈ spatialRangeN p T :=
  ⟨massVec p m θ, by rw [sum_norm_massVec (by linarith) hm, hsum],
    (pairingN_massVec hp T hm θ).symm⟩

/-- Conversely every point of `W_p(T)` is a mass–phase point. -/
theorem exists_mass_of_mem {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {z : ℂ}
    (hz : z ∈ spatialRangeN p T) :
    ∃ m θ : ι → ℝ, (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1 ∧ z = massPairing p T m θ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨fun j => ‖x j‖ ^ p, fun j => arg (x j), fun j => Real.rpow_nonneg (norm_nonneg _) _,
    hx, ?_⟩
  have hxv : massVec p (fun j => ‖x j‖ ^ p) (fun j => arg (x j)) = x := by
    funext j
    simp only [massVec]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Complex.norm_mul_exp_arg_mul_I]
  rw [← pairingN_massVec hp T (fun j => Real.rpow_nonneg (norm_nonneg _) _), hxv]

theorem mem_spatialRangeN_iff_mass {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spatialRangeN p T ↔
      ∃ m θ : ι → ℝ, (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1 ∧ z = massPairing p T m θ := by
  constructor
  · exact exists_mass_of_mem hp T
  · rintro ⟨m, θ, hm, hs, rfl⟩
    exact massPairing_mem hp T hm hs θ

/-- For `p = 2` the spatial pairing is the Hilbert-space quadratic form `⟨T x, x⟩`, so
`spatialRangeN 2 T` is the classical numerical range `W_2(T)`. -/
theorem pairingN_two (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN 2 T x = ∑ j, (T.mulVec x) j * starRingEnd ℂ (x j) := by
  simp [pairingN]

/-! ## Flat vectors -/

/-- At the uniform mass `m_j = 1/n` the pairing does not depend on `p`. -/
theorem massPairing_flat (p : ℝ) (T : Matrix ι ι ℂ) (θ : ι → ℝ) :
    massPairing p T (fun _ => 1 / (Fintype.card ι : ℝ)) θ
      = ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) * ∑ j, ∑ k, T j k * exp ((θ k - θ j) * I) := by
  have h : (1 / (Fintype.card ι : ℝ)) ^ (1 / p) * (1 / (Fintype.card ι : ℝ)) ^ (1 - 1 / p)
      = 1 / (Fintype.card ι : ℝ) := by
    rw [← Real.rpow_add' (by positivity) (by norm_num)]; norm_num
  simp only [massPairing, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Points of `W_2(T)` given by vectors of constant modulus lie in every `W_p(T)`. -/
theorem flat_mem_spatialRangeN [Nonempty ι] {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ)
    (θ : ι → ℝ) :
    ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) * ∑ j, ∑ k, T j k * exp ((θ k - θ j) * I)
      ∈ spatialRangeN p T := by
  rw [← massPairing_flat p T θ]
  refine massPairing_mem hp T (fun _ => by positivity) ?_ θ
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, Finset.card_univ]

end Mass

/-! ## Two dimensions: equal diagonal entries -/

lemma betaF_half_eq (p : ℝ) : betaF p (1 / 2) = 1 / 2 := by
  unfold betaF
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add' (by norm_num) (by norm_num)]
  norm_num

lemma gammaF_half_eq (p : ℝ) : gammaF p (1 / 2) = 1 / 2 := by
  rw [← betaF_half, betaF_half_eq]

/-- **`W_2(T) ⊆ W_p(T)` for `2 × 2` matrices with equal diagonal entries** (all `b, c ∈ ℂ`,
all `1 < p < ∞`). The Hilbert range is the filled slice ellipse `r = 1/2` of the
Müller–Tomilov parametrisation, since `β(1/2) = γ(1/2) = 1/2`. -/
theorem hilbert_subset_two_equal_diag {p : ℝ} (hp : 1 < p) (a b c : ℂ) :
    spatialRangeN 2 !![a, b; c, a] ⊆ spatialRangeN p !![a, b; c, a] := by
  intro z hz
  rw [spatialRangeN_two] at hz ⊢
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at hz ⊢
  obtain ⟨x₁, x₂, hx, rfl⟩ := hz
  have hn : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1 := by
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2, Real.rpow_natCast, Real.rpow_natCast] at hx; exact hx
  rw [mem_spatialRange_iff hp]
  set ω : ℂ := 2 * x₂ * starRingEnd ℂ x₁ with hω
  have hωn : ‖ω‖ ≤ 1 := by
    have hω' : ‖ω‖ = 2 * ‖x₂‖ * ‖x₁‖ := by simp [hω]
    rw [hω']
    have hsq := sq_nonneg (‖x₁‖ - ‖x₂‖)
    have hexp : (‖x₁‖ - ‖x₂‖) ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 - 2 * ‖x₂‖ * ‖x₁‖ := by ring
    rw [hexp, hn] at hsq
    linarith
  have hfill := filled_tube hp a a (norm_nonneg b) (norm_nonneg c) (arg b) (arg c)
    (r1 := 1 / 2) (by norm_num) (by norm_num) ω hωn
  rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I, betaF_half_eq,
    gammaF_half_eq] at hfill
  convert hfill using 1
  have h1 : x₁ * starRingEnd ℂ x₁ = ((‖x₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : x₂ * starRingEnd ℂ x₂ = ((‖x₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn' : ((‖x₁‖ ^ 2 : ℝ) : ℂ) + ((‖x₂‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, hn, Complex.ofReal_one]
  simp only [pairing2, hω, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, map_mul,
    Complex.conj_conj, map_ofNat]
  push_cast
  linear_combination a * h1 + a * h2 + a * hn'

/-! ## A non-persymmetric counterexample -/

/-- The point `1/4 + (√3/8) i` of the Hilbert range of `[[1, 1/2], [0, 0]]`. -/
theorem quarter_mem_hilbert :
    (1 / 4 + ((√3 / 8 : ℝ) : ℂ) * I) ∈ spatialRangeN 2 !![(1 : ℂ), 1 / 2; 0, 0] := by
  rw [spatialRangeN_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨1 / 2, ((√3 / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
  · have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2, Real.rpow_natCast, Real.rpow_natCast, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    norm_num
    nlinarith [h3]
  · simp only [pairing2, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one, map_mul,
      Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    push_cast
    ring

/-- **The inclusion `W_2(T) ⊆ W_p(T)` fails for a nonnegative `2 × 2` matrix.** For
`T = [[1, 1/2], [0, 0]]` the point `1/4 + (√3/8) i ∈ W_2(T)` is not in `W_4(T)`: on `ℓ_4^2`,
with `u = |y₁|²`, `v = |y₂|²`, `u² + v² = 1`, the pairing satisfies
`|⟨T y, J y⟩ - u²|² = u³ v / 4 ≤ u²/8 < (u² - 1/4)² + 3/64`. -/
theorem quarter_not_mem_four :
    (1 / 4 + ((√3 / 8 : ℝ) : ℂ) * I) ∉ spatialRangeN 4 !![(1 : ℂ), 1 / 2; 0, 0] := by
  rw [spatialRangeN_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rintro ⟨y₁, y₂, hy, h⟩
  set u : ℝ := ‖y₁‖ ^ 2 with hu
  set v : ℝ := ‖y₂‖ ^ 2 with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [← h4, Real.rpow_natCast, Real.rpow_natCast] at hy
    rw [hu, hv]; nlinarith [hy]
  have hp2 : ((4 : ℝ) - 2) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [pairing2, hp2, Real.rpow_natCast, zero_mul, add_zero] at h
  have h1 : y₁ * starRingEnd ℂ y₁ = ((u : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hE : ((1 / 4 - u ^ 2 : ℝ) : ℂ) + ((√3 / 8 : ℝ) : ℂ) * I
      = ((1 / 2 : ℝ) : ℂ) * y₂ * starRingEnd ℂ y₁ * ((u : ℝ) : ℂ) := by
    rw [hu] at h1 ⊢
    push_cast at h h1 ⊢
    linear_combination h + (‖y₁‖ : ℂ) ^ 2 * h1
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hN : (1 / 4 - u ^ 2) ^ 2 + (√3 / 8) ^ 2 = (1 / 2) ^ 2 * v * u * u ^ 2 := by
    have := congrArg Complex.normSq hE
    rw [Complex.normSq_add_mul_I] at this
    rw [this]
    simp only [map_mul, Complex.normSq_eq_norm_sq]
    simp only [Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs, sq_abs]
    rw [hu, hv]
  have h38 : (√3 / 8) ^ 2 = 3 / 64 := by rw [div_pow, h3]; norm_num
  have hkey : u ^ 3 * v ≤ u ^ 2 / 2 := by
    have h0 := mul_nonneg (sq_nonneg u) (sq_nonneg (u - v))
    have h1' : u ^ 2 * (u - v) ^ 2 = u ^ 2 * (u ^ 2 + v ^ 2) - 2 * (u ^ 3 * v) := by ring
    rw [h1', huv] at h0
    linarith
  nlinarith [sq_nonneg (u ^ 2 - 5 / 16), h3]

/-! ## Persymmetric graded nonnegative matrices -/

section Graded

variable {n : ℕ}

/-- The complex matrix with real entries `t j k`. -/
def ofRealMatrix (t : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => ((t j k : ℝ) : ℂ)

/-- The real pairing `R_p(t, m) = ∑_{j,k} t_{jk} m_k^{1/p} m_j^{1-1/p}` (zero phases). -/
def realMassPairing (p : ℝ) (t : Fin n → Fin n → ℝ) (m : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k, t j k * (m k ^ (1 / p) * m j ^ (1 - 1 / p))

/-- For a graded matrix (`t j k ≠ 0 → g k - g j = 1`) the phases `θ_j = φ g_j` rotate the real
pairing by `e^{iφ}`. -/
theorem massPairing_graded (p : ℝ) (t : Fin n → Fin n → ℝ) (m : Fin n → ℝ) {g : Fin n → ℝ}
    (hg : ∀ j k, t j k ≠ 0 → g k - g j = 1) (φ : ℝ) :
    massPairing p (ofRealMatrix t) m (fun j => φ * g j)
      = exp (φ * I) * ((realMassPairing p t m : ℝ) : ℂ) := by
  unfold massPairing realMassPairing ofRealMatrix
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply]
  by_cases h : t j k = 0
  · simp [h]
  · have hφ : ((φ * g k : ℝ) : ℂ) - ((φ * g j : ℝ) : ℂ) = (φ : ℂ) := by
      rw [← Complex.ofReal_sub, ← mul_sub, hg j k h, mul_one]
    push_cast at hφ
    rw [hφ]
    ring

/-- Two-term AM–GM: `2 √(ab) ≤ a^{1/p} b^{1-1/p} + b^{1/p} a^{1-1/p}`. -/
lemma two_sqrt_le {p a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (b ^ (1 / 2 : ℝ) * a ^ (1 - 1 / 2 : ℝ))
      ≤ b ^ (1 / p) * a ^ (1 - 1 / p) + a ^ (1 / p) * b ^ (1 - 1 / p) := by
  set X := b ^ (1 / p) * a ^ (1 - 1 / p)
  set Y := a ^ (1 / p) * b ^ (1 - 1 / p)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hXY : X * Y = a * b := by
    have h1 : a ^ (1 - 1 / p) * a ^ (1 / p) = a := by
      rw [← Real.rpow_add' ha (by norm_num)]; norm_num
    have h2 : b ^ (1 / p) * b ^ (1 - 1 / p) = b := by
      rw [← Real.rpow_add' hb (by norm_num)]; norm_num
    calc X * Y = (a ^ (1 - 1 / p) * a ^ (1 / p)) * (b ^ (1 / p) * b ^ (1 - 1 / p)) := by ring
      _ = a * b := by rw [h1, h2]
  have hs : b ^ (1 / 2 : ℝ) * a ^ (1 - 1 / 2 : ℝ) = √X * √Y := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hX, hXY, Real.sqrt_mul ha, mul_comm]
  rw [hs]
  have hx2 := Real.sq_sqrt hX
  have hy2 := Real.sq_sqrt hY
  nlinarith [sq_nonneg (√X - √Y)]

/-- For a persymmetric matrix (`t (rev k) (rev j) = t j k`) reversing the masses swaps the two
exponents. -/
theorem realMassPairing_rev (p : ℝ) {t : Fin n → Fin n → ℝ}
    (hper : ∀ j k, t (Fin.rev k) (Fin.rev j) = t j k) (m : Fin n → ℝ) :
    realMassPairing p t (m ∘ Fin.rev) = ∑ j, ∑ k, t j k * (m j ^ (1 / p) * m k ^ (1 - 1 / p)) := by
  unfold realMassPairing
  calc ∑ j, ∑ k, t j k * ((m ∘ Fin.rev) k ^ (1 / p) * (m ∘ Fin.rev) j ^ (1 - 1 / p))
      = ∑ j, ∑ k, t (Fin.rev j) (Fin.rev k) * (m k ^ (1 / p) * m j ^ (1 - 1 / p)) := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
        refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
        simp [Fin.rev_rev]
    _ = ∑ j, ∑ k, t k j * (m k ^ (1 / p) * m j ^ (1 - 1 / p)) := by simp only [hper]
    _ = _ := Finset.sum_comm

theorem norm_massPairing_le_real (p : ℝ) {t : Fin n → Fin n → ℝ} (ht : ∀ j k, 0 ≤ t j k)
    {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (θ : Fin n → ℝ) :
    ‖massPairing p (ofRealMatrix t) m θ‖ ≤ realMassPairing p t m := by
  unfold massPairing realMassPairing
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  have he : ‖exp ((((θ k : ℝ) : ℂ) - ((θ j : ℝ) : ℂ)) * I)‖ = 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I]
  simp only [ofRealMatrix, Matrix.of_apply]
  rw [norm_mul, norm_mul, he, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ht j k),
    abs_of_nonneg (by have := hm j; have := hm k; positivity)]

lemma realMassPairing_vertex (p : ℝ) (hp : 1 < p) {t : Fin n → Fin n → ℝ}
    (hdiag : ∀ j, t j j = 0) (i₀ : Fin n) :
    realMassPairing p t (fun j => if j = i₀ then 1 else 0) = 0 := by
  have hp0 : 0 < p := by linarith
  unfold realMassPairing
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have h1 : (0 : ℝ) ^ p⁻¹ = 0 := Real.zero_rpow (inv_ne_zero hp0.ne')
  have h2 : (0 : ℝ) ^ (1 - p⁻¹) = 0 := Real.zero_rpow (by simpa using one_sub_inv_ne_zero hp)
  by_cases hj : j = i₀
  · by_cases hk : k = i₀
    · subst hj; subst hk; simp [hdiag]
    · simp [hj, hk, h1]
  · simp [hj, h1, h2]

theorem continuous_realMassPairing_path (p : ℝ) (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (e m : Fin n → ℝ) :
    Continuous fun s : ℝ => realMassPairing p t (fun j => (1 - s) * e j + s * m j) := by
  have hp0 : 0 < p := by linarith
  have h1 : (0 : ℝ) ≤ 1 / p := by positivity
  have h2 : (0 : ℝ) ≤ 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  unfold realMassPairing
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact (Real.continuous_rpow_const h1).comp (by fun_prop)
  · exact (Real.continuous_rpow_const h2).comp (by fun_prop)

/-- **Key lemma (persymmetric nonnegative matrices with zero diagonal).** Let `t ≥ 0` be real with
zero diagonal and persymmetric (`t (rev k) (rev j) = t j k`). For every `z ∈ W_2(t)` and
`1 < p < ∞` there is a probability vector `μ` with `R_p(t, μ) = |z|`.

Proof: for `z = Φ_2(m, θ)`, `|z| ≤ R_2(m)`; by persymmetry and AM–GM,
`R_p(m) + R_p(m ∘ rev) ≥ 2 R_2(m)`; the intermediate value theorem along the segment from a
vertex (`R_p = 0`) to the better of `m, m ∘ rev` gives `μ`. -/
theorem exists_mass_realMassPairing_eq_norm {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hdiag : ∀ j, t j j = 0)
    (hper : ∀ j k, t (Fin.rev k) (Fin.rev j) = t j k) {z : ℂ}
    (hz : z ∈ spatialRangeN 2 (ofRealMatrix t)) :
    ∃ μ : Fin n → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ realMassPairing p t μ = ‖z‖ := by
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem (by norm_num : (1 : ℝ) < 2) _ hz
  set z := massPairing 2 (ofRealMatrix t) m θ with hzdef
  have hz1 : ‖z‖ ≤ realMassPairing 2 t m := norm_massPairing_le_real 2 ht hm θ
  have hsum : 2 * realMassPairing 2 t m
      ≤ realMassPairing p t m + realMassPairing p t (m ∘ Fin.rev) := by
    rw [realMassPairing_rev p hper, realMassPairing, realMassPairing, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := two_sqrt_le (p := p) (hm j) (hm k)
    have h2 : (1 : ℝ) / (2 : ℝ) = 1 / 2 := rfl
    nlinarith [ht j k]
  -- choose the better of `m` and `m ∘ rev`
  obtain ⟨m', hm', hs', hz'⟩ : ∃ m' : Fin n → ℝ, (∀ j, 0 ≤ m' j) ∧ ∑ j, m' j = 1 ∧
      ‖z‖ ≤ realMassPairing p t m' := by
    by_cases hc : realMassPairing 2 t m ≤ realMassPairing p t m
    · exact ⟨m, hm, hs, hz1.trans hc⟩
    · refine ⟨m ∘ Fin.rev, fun j => hm _, ?_, by linarith⟩
      rw [← hs]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => rfl
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  obtain ⟨i₀⟩ := hne
  set e : Fin n → ℝ := fun j => if j = i₀ then 1 else 0 with he
  set F : ℝ → ℝ := fun s => realMassPairing p t (fun j => (1 - s) * e j + s * m' j) with hF
  have hFc : Continuous F := continuous_realMassPairing_path p hp t e m'
  have hF0 : F 0 = 0 := by
    simp only [hF, sub_zero, one_mul, zero_mul, add_zero]
    exact realMassPairing_vertex p hp hdiag i₀
  have hF1 : F 1 = realMassPairing p t m' := by simp [hF]
  have hmem : ‖z‖ ∈ Icc (F 0) (F 1) := ⟨by rw [hF0]; exact norm_nonneg _, by rw [hF1]; exact hz'⟩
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

/-- With zero phases the pairing of a real matrix is the real pairing. -/
theorem massPairing_zero_phase (p : ℝ) (t : Fin n → Fin n → ℝ) (m : Fin n → ℝ) :
    massPairing p (ofRealMatrix t) m 0 = ((realMassPairing p t m : ℝ) : ℂ) := by
  simp [massPairing, realMassPairing, ofRealMatrix]

/-- **Moduli of the Hilbert range lie in `W_p`** (persymmetric nonnegative matrices with zero
diagonal, e.g. `U_n`, nonnegative Toeplitz matrices with zero diagonal): if `z ∈ W_2(T)` then
`|z| ∈ W_p(T)`. In particular the `ℓ_p` numerical radius is at least the Hilbert one. -/
theorem norm_mem_of_persymmetric {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hdiag : ∀ j, t j j = 0)
    (hper : ∀ j k, t (Fin.rev k) (Fin.rev j) = t j k) {z : ℂ}
    (hz : z ∈ spatialRangeN 2 (ofRealMatrix t)) :
    ((‖z‖ : ℝ) : ℂ) ∈ spatialRangeN p (ofRealMatrix t) := by
  obtain ⟨μ, hμ0, hμs, hμ⟩ := exists_mass_realMassPairing_eq_norm hp t ht hdiag hper hz
  have hpt := massPairing_mem hp (ofRealMatrix t) hμ0 hμs 0
  rwa [massPairing_zero_phase, hμ] at hpt

/-- **`W_2(T) ⊆ W_p(T)` for persymmetric, graded, nonnegative matrices with zero diagonal.**
Let `t ≥ 0` be real with zero diagonal, persymmetric (`t (rev k) (rev j) = t j k`) and graded
(`t j k ≠ 0 → g k - g j = 1` for some `g`), and `T = t` viewed as a complex matrix. Then for every
`1 < p < ∞` the Hilbert numerical range `W_2(T)` is contained in `W_p(T)`: the grading rotates
the real point `|z| ∈ W_p(T)` of `norm_mem_of_persymmetric` onto `z`. -/
theorem hilbert_subset_of_persymmetric_graded {p : ℝ} (hp : 1 < p) (t : Fin n → Fin n → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hdiag : ∀ j, t j j = 0)
    (hper : ∀ j k, t (Fin.rev k) (Fin.rev j) = t j k) {g : Fin n → ℝ}
    (hg : ∀ j k, t j k ≠ 0 → g k - g j = 1) :
    spatialRangeN 2 (ofRealMatrix t) ⊆ spatialRangeN p (ofRealMatrix t) := by
  intro z hz
  obtain ⟨μ, hμ0, hμs, hFs⟩ := exists_mass_realMassPairing_eq_norm hp t ht hdiag hper hz
  have hpt := massPairing_mem hp (ofRealMatrix t) hμ0 hμs (fun j => arg z * g j)
  rw [massPairing_graded p t μ hg, hFs, mul_comm] at hpt
  rwa [Complex.norm_mul_exp_arg_mul_I] at hpt

/-- The matrix `U_n` (ones strictly above the diagonal), `U_n = S(1 - S)^{-1}` for the forward
shift `S`. -/
def upperOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ofRealMatrix (fun j k : Fin n => if j < k then 1 else 0)

/-- For `U_n`: every modulus `|z|`, `z ∈ W_2(U_n)`, lies in `W_p(U_n)`, so
`w_p(U_n) ≥ w_2(U_n)` for the numerical radii. -/
theorem upperOnes_norm_mem {p : ℝ} (hp : 1 < p) (n : ℕ) {z : ℂ}
    (hz : z ∈ spatialRangeN 2 (upperOnes n)) :
    ((‖z‖ : ℝ) : ℂ) ∈ spatialRangeN p (upperOnes n) := by
  refine norm_mem_of_persymmetric hp _ (fun j k => by split_ifs <;> norm_num)
    (fun j => by simp) (fun j k => ?_) hz
  have h : Fin.rev k < Fin.rev j ↔ j < k := Fin.rev_lt_rev
  simp only [h]

/-- The truncated shift is persymmetric, graded and nonnegative with zero diagonal. -/
theorem truncShift_eq_ofRealMatrix (n : ℕ) :
    truncShift n = ofRealMatrix (fun i j : Fin n => if (i : ℕ) = j + 1 then 1 else 0) := by
  ext i j
  simp only [truncShift, ofRealMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- **`W_2(S_n) ⊆ W_p(S_n)` for the truncated shift**, all `n` and `1 < p < ∞`. -/
theorem hilbert_subset_truncShift {p : ℝ} (hp : 1 < p) (n : ℕ) :
    spatialRangeN 2 (truncShift n) ⊆ spatialRangeN p (truncShift n) := by
  rw [truncShift_eq_ofRealMatrix]
  refine hilbert_subset_of_persymmetric_graded hp _ (fun i j => by split_ifs <;> norm_num)
    (fun j => by simp) (fun j k => ?_) (g := fun j => -((j : ℕ) : ℝ)) (fun j k h => ?_)
  · simp only [Fin.val_rev]
    have := j.isLt
    have := k.isLt
    split_ifs <;> first | rfl | (exfalso; omega)
  · have h' : (j : ℕ) = k + 1 := by
      by_contra hc
      simp [hc] at h
    have : ((j : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h'
    linarith

end Graded

/-! ## The Crouzeix–Palencia theorem as a named hypothesis -/

section Conditional

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Crouzeix–Palencia inequality (2017) for one matrix on `ℓ_2^ι`:
`‖f(T)‖_{2→2} ≤ (1 + √2) sup_{W_2(T)} |f|` for every polynomial `f`. This is a theorem in the
literature but it is not available in Mathlib; it is used below only as a named hypothesis. -/
def CrouzeixPalenciaBound (T : Matrix ι ι ℂ) : Prop :=
  ∀ (f : Polynomial ℂ) (M : ℝ), (∀ z ∈ spatialRangeN 2 T, ‖f.eval z‖ ≤ M) →
    ∀ x : ι → ℂ, lpN 2 ((Polynomial.aeval T f).mulVec x) ≤ (1 + √2) * M * lpN 2 x

/-- **Conditional `ℓ_p` Crouzeix bound.** If `T` satisfies the Crouzeix–Palencia inequality on
`ℓ_2` and `W_2(T) ⊆ W_p(T)`, then
`‖f(T)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(T)} |f|`, `n = card ι`. -/
theorem lp_bound_of_crouzeixPalencia {p : ℝ} (hp : 1 ≤ p) (T : Matrix ι ι ℂ)
    (hCP : CrouzeixPalenciaBound T) (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T)
    (f : Polynomial ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((Polynomial.aeval T f).mulVec x)
      ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * M) * lpN p x :=
  lp_l2_operator_norm_comparison hp _ (by positivity)
    (hCP f M fun z hz => hM z (hincl hz)) x

/-- The same bound in the `p`-th power form of `HasWBoundFor`. -/
theorem hasWBoundFor_of_crouzeixPalencia {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ)
    (hCP : CrouzeixPalenciaBound T) (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T) :
    HasWBoundFor p T ((1 + √2) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lp_bound_of_crouzeixPalencia hp.le T hCP hincl f hM0 hM x
  have hK : 0 ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * M) := by positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le
  have hS : ∀ y : ι → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow
  convert hpow using 2
  ring_nf

/-- **Question 4.18 growth for the truncated shift, modulo Crouzeix–Palencia.** If the
Crouzeix–Palencia inequality holds for `S_n` on `ℓ_2`, the best constant `K` in
`‖f(S_n)‖_{p→p} ≤ K sup_{W_p(S_n)} |f|` satisfies `n^{α_p}/2 ≤ K ≤ (1 + √2) n^{α_p}`,
`α_p = |1/p - 1/2|`: the upper bound is admissible and every admissible `K` obeys the lower
bound. -/
theorem truncShift_growth_two_sided {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    (hCP : CrouzeixPalenciaBound (truncShift n)) :
    HasWBoundFor p (truncShift n) ((1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) ∧
      ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (truncShift n) K → (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  refine ⟨?_, fun K hK h => truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h⟩
  have := hasWBoundFor_of_crouzeixPalencia hp (truncShift n) hCP (hilbert_subset_truncShift hp n)
  simpa using this

/-- The conditional bound for `2 × 2` matrices with equal diagonal entries. -/
theorem two_equal_diag_bound {p : ℝ} (hp : 1 < p) (a b c : ℂ)
    (hCP : CrouzeixPalenciaBound !![a, b; c, a]) :
    HasWBoundFor p !![a, b; c, a] ((1 + √2) * (2 : ℝ) ^ |1 / p - 1 / 2|) := by
  have := hasWBoundFor_of_crouzeixPalencia hp _ hCP (hilbert_subset_two_equal_diag hp a b c)
  simpa using this

end Conditional

end

end OperatorTheoryNotes.HilbertRangeInsideLpRange
