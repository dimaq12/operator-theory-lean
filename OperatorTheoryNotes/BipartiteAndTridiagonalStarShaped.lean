import Mathlib
import OperatorTheoryNotes.LpSpatialNumericalRange

/-!
# Star-shapedness of the spatial numerical range for bipartite operators on `ℓ_p`

Let `1 < p < ∞` and let the index set be split into two classes by `part : ι → Bool`. An operator
`H` is *bipartite* if it maps vectors supported in one class to vectors supported in the other
class (for a matrix: `H i j = 0` whenever `part i = part j`; every tridiagonal matrix with zero
diagonal is bipartite for the parity partition). For `T = d₀ I + H` we prove that the spatial
numerical range
`W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}`, `⟨T x, J x⟩ = ∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}`,
is star-shaped with respect to `d₀` and contains `d₀` (no closure is taken).

The mechanism is a reduction to `ℓ_p^2`. Write a unit vector as `x = a + b` with `a`, `b` supported
in the two classes. For all `y₁, y₂ ∈ ℂ` the vector `y₁ a + y₂ b` has the pairing
`⟨[[0, P], [Q, 0]] (y₁, y₂), J (y₁, y₂)⟩` of a `2 × 2` matrix with zero diagonal, where `P`, `Q`
depend on `x` only, and it is a unit vector iff `|y₁|^p ‖a‖^p + |y₂|^p ‖b‖^p = 1`. After rescaling
this is the spatial numerical range of a `2 × 2` matrix with equal diagonal entries on `ℓ_p^2`,
which is star-shaped about its diagonal value (`star_shaped_of_diag_eq`, filled ellipses).
Hence `W(H)` is a union of sets star-shaped about `0` and containing `0`.

Main statements (all machine-checked):

* `exists_zero_diag_pairing_eq_smul`: the weighted `2 × 2` core;
* finite index types (`ℓ_p^n`, `W` as `spatialRangeN`): `pairingN_gauge`, `smul_mem_of_isBipartite`,
  `neg_mem_of_isBipartite`, `zero_mem_of_isBipartite`, `starConvex_of_isBipartite`,
  `center_mem_of_isBipartite`, `reflect_mem_of_isBipartite`, and for tridiagonal matrices with
  constant diagonal `starConvex_of_tridiagonal_const_diag`, `center_mem_of_tridiagonal_const_diag`;
* arbitrary index types (`ℓ_p(ι)`, e.g. `ℓ_p(ℕ)`, `W` as `lpSpatialRange`, bounded operators
  `lp →L[ℂ] lp`): `smul_mem_lpSpatialRange_of_isBipartite`, `starConvex_lpSpatialRange`,
  `center_mem_lpSpatialRange`, `reflect_mem_lpSpatialRange`.

`lpSpatialRange` records the pairing as the sum of the series `∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}`
(`HasSum`); for bounded `T` and `1 < p < ∞` this series converges absolutely by Young's inequality
(`summable_norm_lpPairingTerm`), every unit vector contributes its pairing
(`pairing_mem_lpSpatialRange`, `lpSpatialRange_eq`), and `lpSpatialRange` is the spatial numerical
range of arXiv:2606.22693.

Scope. The constant diagonal is used: for `T = D + H` with a non-constant diagonal the slices are
ellipses with moving centres, and the `ℓ_3^2` matrix of arXiv:2606.22693, Proposition 2.10, is
tridiagonal with `W(T)` not star-shaped about `tr T / 2`. Star-shapedness of `W(T)` for general
(non-bipartite) operators on `ℓ_p^n`, `n ≥ 3`, and on `ℓ_p`, remains open.
-/

open Real Complex Set

namespace OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped

open OperatorTheoryNotes.LpSpatialNumericalRange

noncomputable section

/-! ### The `2 × 2` core -/

/-- **Weighted `2 × 2` core.** For masses `m_a, m_b > 0` with `m_a + m_b = 1`, every point of the
segment `[0, P + Q]` is a value of the zero-diagonal `ℓ_p^2` pairing on the weighted sphere
`|y₁|^p m_a + |y₂|^p m_b = 1`. -/
theorem exists_zero_diag_pairing_eq_smul {p : ℝ} (hp : 1 < p) (P Q : ℂ) {ma mb : ℝ}
    (ha : 0 < ma) (hb : 0 < mb) (hab : ma + mb = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ y₁ y₂ : ℂ, ‖y₁‖ ^ p * ma + ‖y₂‖ ^ p * mb = 1 ∧
      pairing2 p 0 P Q 0 y₁ y₂ = (t : ℂ) * (P + Q) := by
  have hp0 : 0 < p := by linarith
  set c₁ : ℝ := ma ^ (1 / p) with hc₁
  set c₂ : ℝ := mb ^ (1 / p) with hc₂
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos ha _
  have hc₂0 : 0 < c₂ := Real.rpow_pos_of_pos hb _
  have hc₁p : c₁ ^ p = ma := rpow_rpow_inv' hp0 ha.le
  have hc₂p : c₂ ^ p = mb := rpow_rpow_inv' hp0 hb.le
  have he₁ : 0 < c₁ ^ (p - 2) := Real.rpow_pos_of_pos hc₁0 _
  have he₂ : 0 < c₂ ^ (p - 2) := Real.rpow_pos_of_pos hc₂0 _
  have hC₁ : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁0.ne'
  have hC₂ : (c₂ : ℂ) ≠ 0 := by exact_mod_cast hc₂0.ne'
  have hE₁ : ((c₁ ^ (p - 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he₁.ne'
  have hE₂ : ((c₂ ^ (p - 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he₂.ne'
  set P' : ℂ := P / ((c₂ : ℂ) * (c₁ : ℂ) * ((c₁ ^ (p - 2) : ℝ) : ℂ)) with hP'
  set Q' : ℂ := Q / ((c₁ : ℂ) * (c₂ : ℂ) * ((c₂ ^ (p - 2) : ℝ) : ℂ)) with hQ'
  have hnc₁ : ‖(c₁ : ℂ)‖ = c₁ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₁0]
  have hnc₂ : ‖(c₂ : ℂ)‖ = c₂ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₂0]
  have hz : pairing2 p 0 P' Q' 0 (c₁ : ℂ) (c₂ : ℂ) = P + Q := by
    unfold pairing2
    rw [hnc₁, hnc₂, Complex.conj_ofReal, Complex.conj_ofReal, hP', hQ']
    field_simp
    ring
  have hzW : P + Q ∈ spatialRange p 0 P' Q' 0 := by
    refine ⟨c₁, c₂, ?_, hz.symm⟩
    rw [hnc₁, hnc₂, hc₁p, hc₂p, hab]
  have hInW := (mem_spatialRange_iff hp _ _ _ _ _).1 hzW
  rw [← Complex.norm_mul_exp_arg_mul_I P', ← Complex.norm_mul_exp_arg_mul_I Q'] at hInW
  have hst := star_shaped_of_diag_eq hp 0 (norm_nonneg P') (norm_nonneg Q') (Complex.arg P')
    (Complex.arg Q') (P + Q) hInW ht0 ht1
  rw [Complex.norm_mul_exp_arg_mul_I P', Complex.norm_mul_exp_arg_mul_I Q'] at hst
  obtain ⟨z₁, z₂, hzz, hpz⟩ := (mem_spatialRange_iff hp _ _ _ _ _).2 hst
  refine ⟨z₁ / c₁, z₂ / c₂, ?_, ?_⟩
  · rw [norm_div, norm_div, hnc₁, hnc₂, Real.div_rpow (norm_nonneg _) hc₁0.le,
      Real.div_rpow (norm_nonneg _) hc₂0.le, hc₁p, hc₂p, div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne', hzz]
  · have h1 : (t : ℂ) * (P + Q) = pairing2 p 0 P' Q' 0 z₁ z₂ := by
      rw [← hpz]; ring
    rw [h1]
    unfold pairing2
    rw [norm_div, norm_div, hnc₁, hnc₂, Real.div_rpow (norm_nonneg _) hc₁0.le,
      Real.div_rpow (norm_nonneg _) hc₂0.le, map_div₀, map_div₀, Complex.conj_ofReal,
      Complex.conj_ofReal, hP', hQ']
    push_cast
    field_simp
    ring

/-! ### Gauge modulation -/

/-- The gauge-modulated vector `(y₁ a + y₂ b)ⱼ`: coordinates in the class `false` are multiplied
by `y₁`, those in the class `true` by `y₂`. -/
def gauge {ι : Type} (part : ι → Bool) (y₁ y₂ : ℂ) (x : ι → ℂ) : ι → ℂ :=
  fun j => (if part j then y₂ else y₁) * x j

/-- The ratio of a gauge-modulated pairing term to the original term. -/
def gaugeFactor (p : ℝ) (b : Bool) (y₁ y₂ : ℂ) : ℂ :=
  if b then y₁ * starRingEnd ℂ y₂ * ((‖y₂‖ ^ (p - 2) : ℝ) : ℂ)
  else y₂ * starRingEnd ℂ y₁ * ((‖y₁‖ ^ (p - 2) : ℝ) : ℂ)

lemma gauge_term (p : ℝ) (b : Bool) (y₁ y₂ u v : ℂ) :
    ((if b then y₁ else y₂) * u) * starRingEnd ℂ ((if b then y₂ else y₁) * v)
        * ((‖(if b then y₂ else y₁) * v‖ ^ (p - 2) : ℝ) : ℂ)
      = gaugeFactor p b y₁ y₂ * (u * starRingEnd ℂ v * ((‖v‖ ^ (p - 2) : ℝ) : ℂ)) := by
  cases b <;>
  · simp only [gaugeFactor, Bool.false_eq_true, ↓reduceIte, norm_mul, map_mul]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    push_cast
    ring

lemma pairing2_eq_factors (p : ℝ) (P Q y₁ y₂ : ℂ) :
    pairing2 p 0 P Q 0 y₁ y₂ = gaugeFactor p false y₁ y₂ * P + gaugeFactor p true y₁ y₂ * Q := by
  simp only [pairing2, gaugeFactor, Bool.false_eq_true, ↓reduceIte]
  ring

lemma norm_gauge_rpow (p : ℝ) (b : Bool) (y₁ y₂ v : ℂ) :
    ‖(if b then y₂ else y₁) * v‖ ^ p = (if b then ‖y₂‖ ^ p else ‖y₁‖ ^ p) * ‖v‖ ^ p := by
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  cases b <;> simp

lemma pairing2_zero_one (p : ℝ) (P Q : ℂ) : pairing2 p 0 P Q 0 0 1 = 0 := by
  simp [pairing2]

lemma pairing2_one_zero (p : ℝ) (P Q : ℂ) : pairing2 p 0 P Q 0 1 0 = 0 := by
  simp [pairing2]

lemma pairing2_one_neg_one (p : ℝ) (P Q : ℂ) : pairing2 p 0 P Q 0 1 (-1) = -(P + Q) := by
  simp [pairing2]
  ring

/-! ### Finite index types: `ℓ_p^n` -/

section Finite

variable {ι : Type} [Fintype ι]

/-- A matrix is bipartite for `part` if it has no entries inside a class. -/
def IsBipartite (part : ι → Bool) (H : Matrix ι ι ℂ) : Prop :=
  ∀ i j, part i = part j → H i j = 0

/-- The `j`-th summand of the spatial pairing `pairingN`. -/
def pairingTerm (p : ℝ) (T : Matrix ι ι ℂ) (x : ι → ℂ) (j : ι) : ℂ :=
  (T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)

/-- The cross term `P` (class `false` rows). -/
def crossP (p : ℝ) (part : ι → Bool) (T : Matrix ι ι ℂ) (x : ι → ℂ) : ℂ :=
  ∑ j, if part j then 0 else pairingTerm p T x j

/-- The cross term `Q` (class `true` rows). -/
def crossQ (p : ℝ) (part : ι → Bool) (T : Matrix ι ι ℂ) (x : ι → ℂ) : ℂ :=
  ∑ j, if part j then pairingTerm p T x j else 0

/-- The `ℓ_p`-mass of the class `false`. -/
def massA (p : ℝ) (part : ι → Bool) (x : ι → ℂ) : ℝ := ∑ j, if part j then 0 else ‖x j‖ ^ p

/-- The `ℓ_p`-mass of the class `true`. -/
def massB (p : ℝ) (part : ι → Bool) (x : ι → ℂ) : ℝ := ∑ j, if part j then ‖x j‖ ^ p else 0

theorem mulVec_gauge {part : ι → Bool} {H : Matrix ι ι ℂ} (hH : IsBipartite part H)
    (y₁ y₂ : ℂ) (x : ι → ℂ) (j : ι) :
    H.mulVec (gauge part y₁ y₂ x) j = (if part j then y₁ else y₂) * H.mulVec x j := by
  simp only [Matrix.mulVec, dotProduct, gauge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hjk : part j = part k
  · rw [hH j k hjk]; ring
  · cases hj : part j <;> cases hk : part k <;> simp_all <;> ring

theorem pairingN_eq_crossP_add_crossQ (p : ℝ) (part : ι → Bool) (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN p T x = crossP p part T x + crossQ p part T x := by
  unfold pairingN crossP crossQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [pairingTerm]

theorem massA_add_massB (p : ℝ) (part : ι → Bool) (x : ι → ℂ) :
    massA p part x + massB p part x = ∑ j, ‖x j‖ ^ p := by
  unfold massA massB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem massA_nonneg (p : ℝ) (part : ι → Bool) (x : ι → ℂ) : 0 ≤ massA p part x :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

theorem massB_nonneg (p : ℝ) (part : ι → Bool) (x : ι → ℂ) : 0 ≤ massB p part x :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

/-- **Gauge reduction.** For a bipartite `H`, the pairing of the gauge-modulated vector is the
zero-diagonal `ℓ_p^2` pairing with cross terms `P`, `Q` of `x`. -/
theorem pairingN_gauge (p : ℝ) {part : ι → Bool} {H : Matrix ι ι ℂ} (hH : IsBipartite part H)
    (y₁ y₂ : ℂ) (x : ι → ℂ) :
    pairingN p H (gauge part y₁ y₂ x)
      = pairing2 p 0 (crossP p part H x) (crossQ p part H x) 0 y₁ y₂ := by
  rw [pairing2_eq_factors]
  unfold pairingN crossP crossQ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_gauge hH]
  simp only [gauge]
  rw [gauge_term p (part j) y₁ y₂]
  cases part j <;> simp [pairingTerm]

theorem mass_gauge (p : ℝ) (part : ι → Bool) (y₁ y₂ : ℂ) (x : ι → ℂ) :
    ∑ j, ‖gauge part y₁ y₂ x j‖ ^ p = ‖y₁‖ ^ p * massA p part x + ‖y₂‖ ^ p * massB p part x := by
  unfold massA massB
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gauge]
  rw [norm_gauge_rpow]
  cases part j <;> simp

lemma eq_zero_of_massA_eq_zero {p : ℝ} {part : ι → Bool} {x : ι → ℂ}
    (h : massA p part x = 0) {j : ι} (hj : part j = false) : x j = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs <;> positivity)).1 h j
    (Finset.mem_univ _)
  simp only [hj, Bool.false_eq_true, ↓reduceIte] at this
  have h0 := (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 this
  exact norm_eq_zero.1 h0.1

lemma eq_zero_of_massB_eq_zero {p : ℝ} {part : ι → Bool} {x : ι → ℂ}
    (h : massB p part x = 0) {j : ι} (hj : part j = true) : x j = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs <;> positivity)).1 h j
    (Finset.mem_univ _)
  simp only [hj, ↓reduceIte] at this
  have h0 := (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 this
  exact norm_eq_zero.1 h0.1

/-- **Star-shapedness about `0` for bipartite matrices.** If `H` is bipartite, `w ∈ W(H)` and
`0 ≤ t ≤ 1`, then `t w ∈ W(H)`. -/
theorem smul_mem_of_isBipartite {p : ℝ} (hp : 1 < p) {part : ι → Bool} {H : Matrix ι ι ℂ}
    (hH : IsBipartite part H) {w : ℂ} (hw : w ∈ spatialRangeN p H) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (t : ℂ) * w ∈ spatialRangeN p H := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, hx, rfl⟩ := hw
  have hab : massA p part x + massB p part x = 1 := by rw [massA_add_massB, hx]
  rcases (massA_nonneg p part x).eq_or_lt with ha | ha
  · have hxe : gauge part 0 1 x = x := by
      funext j
      cases hj : part j
      · simp [gauge, hj, eq_zero_of_massA_eq_zero ha.symm hj]
      · simp [gauge, hj]
    have h0 : pairingN p H x = 0 := by
      calc pairingN p H x = pairingN p H (gauge part 0 1 x) := by rw [hxe]
        _ = 0 := by rw [pairingN_gauge p hH, pairing2_zero_one]
    rw [h0, mul_zero]
    exact ⟨x, hx, h0.symm⟩
  rcases (massB_nonneg p part x).eq_or_lt with hb | hb
  · have hxe : gauge part 1 0 x = x := by
      funext j
      cases hj : part j
      · simp [gauge, hj]
      · simp [gauge, hj, eq_zero_of_massB_eq_zero hb.symm hj]
    have h0 : pairingN p H x = 0 := by
      calc pairingN p H x = pairingN p H (gauge part 1 0 x) := by rw [hxe]
        _ = 0 := by rw [pairingN_gauge p hH, pairing2_one_zero]
    rw [h0, mul_zero]
    exact ⟨x, hx, h0.symm⟩
  obtain ⟨y₁, y₂, hy, hpy⟩ := exists_zero_diag_pairing_eq_smul hp (crossP p part H x)
    (crossQ p part H x) ha hb hab ht0 ht1
  refine ⟨gauge part y₁ y₂ x, by rw [mass_gauge, hy], ?_⟩
  rw [pairingN_gauge p hH, hpy, pairingN_eq_crossP_add_crossQ p part]

/-- **Point symmetry.** For bipartite `H`, `W(H) = -W(H)`. -/
theorem neg_mem_of_isBipartite {p : ℝ} {part : ι → Bool} {H : Matrix ι ι ℂ}
    (hH : IsBipartite part H) {w : ℂ} (hw : w ∈ spatialRangeN p H) : -w ∈ spatialRangeN p H := by
  obtain ⟨x, hx, rfl⟩ := hw
  refine ⟨gauge part 1 (-1) x, ?_, ?_⟩
  · rw [mass_gauge, ← hx, ← massA_add_massB p part]; simp
  · rw [pairingN_gauge p hH, pairing2_one_neg_one, pairingN_eq_crossP_add_crossQ p part]

/-- For bipartite `H` on a nonempty index type, `0 ∈ W(H)`. -/
theorem zero_mem_of_isBipartite [Nonempty ι] [DecidableEq ι] {p : ℝ} (hp : 1 < p)
    {part : ι → Bool} {H : Matrix ι ι ℂ} (hH : IsBipartite part H) : (0 : ℂ) ∈ spatialRangeN p H := by
  have hp0 : 0 < p := by linarith
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hW : pairingN p H (Pi.single i 1) ∈ spatialRangeN p H := by
    refine ⟨Pi.single i 1, ?_, rfl⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, Real.zero_rpow hp0.ne'])
      (by simp)]
    simp
  simpa using smul_mem_of_isBipartite hp hH hW le_rfl zero_le_one

theorem pairingN_smul_one_add {p : ℝ} (hp : 0 < p) [DecidableEq ι] (d₀ : ℂ) (H : Matrix ι ι ℂ)
    (x : ι → ℂ) :
    pairingN p (d₀ • (1 : Matrix ι ι ℂ) + H) x = d₀ * ((∑ j, ‖x j‖ ^ p : ℝ) : ℂ) + pairingN p H x := by
  unfold pairingN
  rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h := mul_dualC hp (x j)
  unfold dualC at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination d₀ * h

theorem mem_smul_one_add_iff {p : ℝ} (hp : 0 < p) [DecidableEq ι] (d₀ : ℂ) (H : Matrix ι ι ℂ)
    (z : ℂ) : z ∈ spatialRangeN p (d₀ • (1 : Matrix ι ι ℂ) + H) ↔ z - d₀ ∈ spatialRangeN p H := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [pairingN_smul_one_add hp, hx]; push_cast; ring⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, hx, by rw [pairingN_smul_one_add hp, hx, ← hz]; push_cast; ring⟩

/-- **Main theorem (finite dimension).** For `1 < p < ∞`, every partition `part` of a finite
index set, every bipartite `H` and every `d₀ ∈ ℂ`, the spatial numerical range of
`T = d₀ I + H` on `ℓ_p^ι` is star-shaped with respect to `d₀` (the set itself, not its closure). -/
theorem starConvex_of_isBipartite [DecidableEq ι] {p : ℝ} (hp : 1 < p) {part : ι → Bool}
    {H : Matrix ι ι ℂ} (hH : IsBipartite part H) (d₀ : ℂ) :
    StarConvex ℝ d₀ (spatialRangeN p (d₀ • (1 : Matrix ι ι ℂ) + H)) := by
  have hp0 : 0 < p := by linarith
  intro y hy a b ha hb hab
  rw [mem_smul_one_add_iff hp0] at hy ⊢
  have hb1 : b ≤ 1 := by linarith
  have h := smul_mem_of_isBipartite hp hH hy hb hb1
  have ha' : (a : ℂ) = 1 - b := by rw [show a = 1 - b by linarith]; push_cast; ring
  convert h using 1
  rw [Complex.real_smul, Complex.real_smul, ha']
  ring

/-- The centre `d₀` lies in `W(d₀ I + H)` (no closure). -/
theorem center_mem_of_isBipartite [Nonempty ι] [DecidableEq ι] {p : ℝ} (hp : 1 < p)
    {part : ι → Bool} {H : Matrix ι ι ℂ} (hH : IsBipartite part H) (d₀ : ℂ) :
    d₀ ∈ spatialRangeN p (d₀ • (1 : Matrix ι ι ℂ) + H) := by
  rw [mem_smul_one_add_iff (by linarith), sub_self]
  exact zero_mem_of_isBipartite hp hH

/-- `W(d₀ I + H)` is symmetric with respect to `d₀`. -/
theorem reflect_mem_of_isBipartite [DecidableEq ι] {p : ℝ} (hp : 0 < p) {part : ι → Bool}
    {H : Matrix ι ι ℂ} (hH : IsBipartite part H) (d₀ : ℂ) {z : ℂ}
    (hz : z ∈ spatialRangeN p (d₀ • (1 : Matrix ι ι ℂ) + H)) :
    2 * d₀ - z ∈ spatialRangeN p (d₀ • (1 : Matrix ι ι ℂ) + H) := by
  rw [mem_smul_one_add_iff hp] at hz ⊢
  convert neg_mem_of_isBipartite hH hz using 1
  ring

/-- The parity partition of `Fin n`. -/
def parity (n : ℕ) : Fin n → Bool := fun j => decide ((j : ℕ) % 2 = 1)

theorem isBipartite_of_tridiagonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} {d₀ : ℂ}
    (hdiag : ∀ i, T i i = d₀) (htri : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → T i j = 0) :
    IsBipartite (parity n) (T - d₀ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  intro i j hij
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [hdiag]
  · simp only [h, ↓reduceIte, smul_zero, sub_zero]
    apply htri
    have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp only [parity, decide_eq_decide] at hij
    omega

/-- **Tridiagonal matrices with constant diagonal.** If `T` on `ℓ_p^n` (`1 < p < ∞`) is
tridiagonal with all diagonal entries equal to `d₀`, then `W(T)` is star-shaped with respect to
`d₀` (no closure). -/
theorem starConvex_of_tridiagonal_const_diag {n : ℕ} {p : ℝ} (hp : 1 < p)
    {T : Matrix (Fin n) (Fin n) ℂ} {d₀ : ℂ} (hdiag : ∀ i, T i i = d₀)
    (htri : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → T i j = 0) :
    StarConvex ℝ d₀ (spatialRangeN p T) := by
  have h := starConvex_of_isBipartite hp (isBipartite_of_tridiagonal hdiag htri) d₀
  rwa [add_sub_cancel] at h

theorem center_mem_of_tridiagonal_const_diag {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p)
    {T : Matrix (Fin n) (Fin n) ℂ} {d₀ : ℂ} (hdiag : ∀ i, T i i = d₀)
    (htri : ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → T i j = 0) :
    d₀ ∈ spatialRangeN p T := by
  have h := center_mem_of_isBipartite hp (isBipartite_of_tridiagonal hdiag htri) d₀
  rwa [add_sub_cancel] at h

end Finite

/-! ### Arbitrary index types: `ℓ_p(ι)`, e.g. `ℓ_p(ℕ)` -/

section LpSpace

open scoped ENNReal

variable {ι : Type} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `j`-th summand `(T x)ⱼ x̄ⱼ |xⱼ|^{p-2}` of the spatial pairing on `ℓ_p(ι)`. -/
def lpPairingTerm (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p)
    (x : lp (fun _ : ι => ℂ) p) (j : ι) : ℂ :=
  T x j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p.toReal - 2) : ℝ) : ℂ)

/-- The spatial numerical range `W(T) = {∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2} : ‖x‖_p = 1}` on `ℓ_p(ι)`, the
pairing being the sum of the series. For bounded `T` and `1 < p < ∞` the series converges
absolutely (`summable_norm_lpPairingTerm`), so this is the numerical range of arXiv:2606.22693. -/
def lpSpatialRange (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) : Set ℂ :=
  {z | ∃ x : lp (fun _ : ι => ℂ) p, ‖x‖ = 1 ∧ HasSum (lpPairingTerm T x) z}

/-- Pointwise Young bound: `|(T x)ⱼ x̄ⱼ |xⱼ|^{p-2}| ≤ |(T x)ⱼ|^p / p + |xⱼ|^p / q`,
`q = p/(p-1)`. -/
theorem norm_lpPairingTerm_le (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (x : lp (fun _ : ι => ℂ) p) (j : ι) :
    ‖lpPairingTerm T x j‖ ≤ ‖T x j‖ ^ p.toReal / p.toReal
      + ‖x j‖ ^ p.toReal / Real.conjExponent p.toReal := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hb : ‖x j‖ * ‖x j‖ ^ (p.toReal - 2) ≤ ‖x j‖ ^ (p.toReal - 1) := by
    rcases eq_or_ne ‖x j‖ 0 with h | h
    · rw [h, zero_mul]; exact Real.rpow_nonneg le_rfl _
    · have hpos : 0 < ‖x j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      rw [show p.toReal - 1 = 1 + (p.toReal - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hq : (‖x j‖ ^ (p.toReal - 1)) ^ Real.conjExponent p.toReal = ‖x j‖ ^ p.toReal := by
    rw [← Real.rpow_mul (norm_nonneg _), Real.conjExponent]
    congr 1
    field_simp [show p.toReal - 1 ≠ 0 by linarith]
  have hY := Real.young_inequality_of_nonneg (norm_nonneg (T x j))
    (Real.rpow_nonneg (norm_nonneg (x j)) (p.toReal - 1)) hpq
  rw [hq] at hY
  have hn : ‖lpPairingTerm T x j‖ = ‖T x j‖ * (‖x j‖ * ‖x j‖ ^ (p.toReal - 2)) := by
    unfold lpPairingTerm
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    ring
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans hY

/-- **Absolute convergence of the pairing series.** For `1 < p < ∞`, a bounded operator `T` on
`ℓ_p(ι)` and any `x ∈ ℓ_p(ι)`, the series `∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}` is absolutely summable. -/
theorem summable_norm_lpPairingTerm (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (x : lp (fun _ : ι => ℂ) p) :
    Summable (fun j => ‖lpPairingTerm T x j‖) := by
  have hp0 : 0 < p.toReal := by linarith
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (norm_lpPairingTerm_le hp T x) ?_
  exact ((lp.hasSum_norm hp0 (T x)).summable.div_const _).add
    ((lp.hasSum_norm hp0 x).summable.div_const _)

/-- The pairing series converges for every `x ∈ ℓ_p(ι)`, `1 < p < ∞`. -/
theorem summable_lpPairingTerm (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (x : lp (fun _ : ι => ℂ) p) :
    Summable (lpPairingTerm T x) :=
  (summable_norm_lpPairingTerm hp T x).of_norm

/-- Every unit vector gives a point of `W(T)`: its pairing `∑' j, (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}`. -/
theorem pairing_mem_lpSpatialRange (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) {x : lp (fun _ : ι => ℂ) p}
    (hx : ‖x‖ = 1) : ∑' j, lpPairingTerm T x j ∈ lpSpatialRange T :=
  ⟨x, hx, (summable_lpPairingTerm hp T x).hasSum⟩

/-- `W(T) = {∑' j, (T x)ⱼ x̄ⱼ |xⱼ|^{p-2} : ‖x‖_p = 1}` on `ℓ_p(ι)`, `1 < p < ∞`. -/
theorem lpSpatialRange_eq (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) :
    lpSpatialRange T =
      {z | ∃ x : lp (fun _ : ι => ℂ) p, ‖x‖ = 1 ∧ ∑' j, lpPairingTerm T x j = z} := by
  ext z
  constructor
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, hs.tsum_eq⟩
  · rintro ⟨x, hx, rfl⟩
    exact pairing_mem_lpSpatialRange hp T hx

/-- `H` is bipartite for `part`: vectors supported in one class are mapped to vectors vanishing
on that class. -/
def IsBipartiteOp (part : ι → Bool) (H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) :
    Prop :=
  ∀ (x : lp (fun _ : ι => ℂ) p) (b : Bool), (∀ j, part j ≠ b → x j = 0) → ∀ j, part j = b → H x j = 0

omit [Fact (1 ≤ p)] in
lemma memℓp_gauge (part : ι → Bool) (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) :
    Memℓp (gauge part y₁ y₂ x) p := by
  refine Memℓp.mono (g := fun j => (‖y₁‖ + ‖y₂‖) * ‖x j‖)
    (((lp.memℓp x).norm).const_mul _) fun j => ?_
  simp only [gauge, norm_mul]
  gcongr
  split_ifs
  · linarith [norm_nonneg y₁]
  · linarith [norm_nonneg y₂]

/-- The gauge-modulated vector as an element of `ℓ_p(ι)`. -/
def gaugeLp (part : ι → Bool) (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) : lp (fun _ : ι => ℂ) p :=
  ⟨gauge part y₁ y₂ x, memℓp_gauge part y₁ y₂ x⟩

omit [Fact (1 ≤ p)] in
@[simp] lemma gaugeLp_apply (part : ι → Bool) (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) (j : ι) :
    gaugeLp part y₁ y₂ x j = (if part j then y₂ else y₁) * x j := rfl

omit [Fact (1 ≤ p)] in
lemma gaugeLp_eq (part : ι → Bool) (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) :
    gaugeLp part y₁ y₂ x = y₁ • gaugeLp part 1 0 x + y₂ • gaugeLp part 0 1 x := by
  ext j
  simp only [gaugeLp_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : part j <;> simp [h]

omit [Fact (1 ≤ p)] in
lemma gaugeLp_one_one (part : ι → Bool) (x : lp (fun _ : ι => ℂ) p) : gaugeLp part 1 1 x = x := by
  ext j
  simp

theorem apply_gaugeLp {part : ι → Bool} {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p}
    (hH : IsBipartiteOp part H) (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) (j : ι) :
    H (gaugeLp part y₁ y₂ x) j = (if part j then y₁ else y₂) * H x j := by
  have ha : ∀ j, part j = false → H (gaugeLp part 1 0 x) j = 0 :=
    hH _ false fun k hk => by simp [Bool.eq_true_of_not_eq_false hk]
  have hb : ∀ j, part j = true → H (gaugeLp part 0 1 x) j = 0 :=
    hH _ true fun k hk => by simp [Bool.eq_false_of_not_eq_true hk]
  have hx : H x j = H (gaugeLp part 1 0 x) j + H (gaugeLp part 0 1 x) j := by
    conv_lhs => rw [← gaugeLp_one_one part x, gaugeLp_eq, one_smul, one_smul]
    rw [map_add]; rfl
  rw [hx, gaugeLp_eq, map_add, map_smul, map_smul]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases hj : part j
  · rw [ha j hj]; simp
  · rw [hb j hj]; simp

theorem lpPairingTerm_gaugeLp {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H)
    (y₁ y₂ : ℂ) (x : lp (fun _ : ι => ℂ) p) (j : ι) :
    lpPairingTerm H (gaugeLp part y₁ y₂ x) j
      = gaugeFactor p.toReal (part j) y₁ y₂ * lpPairingTerm H x j := by
  unfold lpPairingTerm
  rw [apply_gaugeLp hH, gaugeLp_apply, gauge_term]

/-- **Gauge reduction on `ℓ_p(ι)`.** If the pairing series of a vector `x` converges, then so does
the pairing series of every gauge-modulated vector, with sum the zero-diagonal `ℓ_p^2` pairing
with cross terms `P`, `Q`; the sum for `x` itself is `P + Q`. -/
theorem hasSum_gaugeLp {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H)
    {x : lp (fun _ : ι => ℂ) p} {w : ℂ} (hw : HasSum (lpPairingTerm H x) w) :
    ∃ P Q : ℂ, w = P + Q ∧ ∀ y₁ y₂ : ℂ,
      HasSum (lpPairingTerm H (gaugeLp part y₁ y₂ x)) (pairing2 p.toReal 0 P Q 0 y₁ y₂) := by
  set sA : Set ι := {j | part j = false}
  set sB : Set ι := {j | part j = true}
  have hA := (hw.summable.indicator sA).hasSum
  have hB := (hw.summable.indicator sB).hasSum
  have hsplit : sA.indicator (lpPairingTerm H x) + sB.indicator (lpPairingTerm H x)
      = lpPairingTerm H x := by
    funext j
    simp only [Pi.add_apply, Set.indicator, sA, sB, Set.mem_ofPred_eq]
    by_cases h : part j <;> simp [h]
  refine ⟨∑' j, sA.indicator (lpPairingTerm H x) j, ∑' j, sB.indicator (lpPairingTerm H x) j,
    ?_, fun y₁ y₂ => ?_⟩
  · refine hw.unique ?_
    convert hA.add hB using 1
    funext j
    exact (congrFun hsplit j).symm
  · rw [pairing2_eq_factors]
    convert (hA.mul_left (gaugeFactor p.toReal false y₁ y₂)).add
      (hB.mul_left (gaugeFactor p.toReal true y₁ y₂)) using 1
    funext j
    rw [lpPairingTerm_gaugeLp hH]
    simp only [Set.indicator, sA, sB, Set.mem_ofPred_eq]
    by_cases h : part j <;> simp [h]

omit [Fact (1 ≤ p)] in
/-- The masses of the two classes and the norm of a gauge-modulated vector. -/
theorem hasSum_mass_gaugeLp (hp : 0 < p.toReal) (part : ι → Bool) (x : lp (fun _ : ι => ℂ) p) :
    ∃ ma mb : ℝ, 0 ≤ ma ∧ 0 ≤ mb ∧ ma + mb = ‖x‖ ^ p.toReal ∧
      (ma = 0 → ∀ j, part j = false → x j = 0) ∧ (mb = 0 → ∀ j, part j = true → x j = 0) ∧
      ∀ y₁ y₂ : ℂ, ‖gaugeLp part y₁ y₂ x‖ ^ p.toReal = ‖y₁‖ ^ p.toReal * ma + ‖y₂‖ ^ p.toReal * mb := by
  set f : ι → ℝ := fun j => ‖x j‖ ^ p.toReal
  have hf := lp.hasSum_norm hp x
  set sA : Set ι := {j | part j = false}
  set sB : Set ι := {j | part j = true}
  have hA := (hf.summable.indicator sA).hasSum
  have hB := (hf.summable.indicator sB).hasSum
  have hnn : ∀ s : Set ι, ∀ j, 0 ≤ s.indicator f j := fun s j =>
    Set.indicator_nonneg (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) j
  refine ⟨∑' j, sA.indicator f j, ∑' j, sB.indicator f j, hA.nonneg (hnn sA), hB.nonneg (hnn sB),
    ?_, ?_, ?_, fun y₁ y₂ => ?_⟩
  · have := hA.add hB
    have hsplit : sA.indicator f + sB.indicator f = f := by
      funext j
      simp only [Pi.add_apply, Set.indicator, sA, sB, Set.mem_ofPred_eq]
      by_cases h : part j <;> simp [h]
    refine HasSum.unique ?_ hf
    convert this using 1
    funext j
    exact (congrFun hsplit j).symm
  · intro h0 j hj
    rw [h0] at hA
    have := congrFun ((hasSum_zero_iff_of_nonneg (hnn sA)).1 hA) j
    simp only [Set.indicator, sA, Set.mem_ofPred_eq, hj, ↓reduceIte, Pi.zero_apply, f] at this
    exact norm_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 this).1
  · intro h0 j hj
    rw [h0] at hB
    have := congrFun ((hasSum_zero_iff_of_nonneg (hnn sB)).1 hB) j
    simp only [Set.indicator, sB, Set.mem_ofPred_eq, hj, ↓reduceIte, Pi.zero_apply, f] at this
    exact norm_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 this).1
  · refine (lp.hasSum_norm hp (gaugeLp part y₁ y₂ x)).unique ?_
    convert (hA.mul_left (‖y₁‖ ^ p.toReal)).add (hB.mul_left (‖y₂‖ ^ p.toReal)) using 1
    funext j
    rw [gaugeLp_apply, norm_gauge_rpow]
    simp only [Set.indicator, sA, sB, Set.mem_ofPred_eq]
    by_cases h : part j <;> simp [h]

lemma norm_eq_one_of_rpow_toReal (hp : 0 < p.toReal) {x : lp (fun _ : ι => ℂ) p}
    (h : ‖x‖ ^ p.toReal = 1) : ‖x‖ = 1 :=
  norm_eq_one_of_rpow hp (norm_nonneg _) h

/-- **Star-shapedness about `0` on `ℓ_p(ι)` for bipartite operators** (`1 < p < ∞`, any index
type, e.g. `ℓ_p(ℕ)`; no closure). -/
theorem smul_mem_lpSpatialRange_of_isBipartite (hp : 1 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H)
    {w : ℂ} (hw : w ∈ lpSpatialRange H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : ℂ) * w ∈ lpSpatialRange H := by
  have hp0 : 0 < p.toReal := by linarith
  obtain ⟨x, hx, hxw⟩ := hw
  obtain ⟨P, Q, hPQ, hsum⟩ := hasSum_gaugeLp hH hxw
  obtain ⟨ma, mb, ha0, hb0, hab, hA0, hB0, hmass⟩ := hasSum_mass_gaugeLp hp0 part x
  rw [hx, Real.one_rpow] at hab
  rcases ha0.eq_or_lt with ha | ha
  · have hxe : gaugeLp part 0 1 x = x := by
      ext j
      cases hj : part j
      · simp [hj, hA0 ha.symm j hj]
      · simp [hj]
    have h0 : w = 0 := by
      have := hsum 0 1
      rw [hxe, pairing2_zero_one] at this
      exact hxw.unique this
    rw [h0, mul_zero]
    exact ⟨x, hx, h0 ▸ hxw⟩
  rcases hb0.eq_or_lt with hb | hb
  · have hxe : gaugeLp part 1 0 x = x := by
      ext j
      cases hj : part j
      · simp [hj]
      · simp [hj, hB0 hb.symm j hj]
    have h0 : w = 0 := by
      have := hsum 1 0
      rw [hxe, pairing2_one_zero] at this
      exact hxw.unique this
    rw [h0, mul_zero]
    exact ⟨x, hx, h0 ▸ hxw⟩
  obtain ⟨y₁, y₂, hy, hpy⟩ := exists_zero_diag_pairing_eq_smul hp P Q ha hb hab ht0 ht1
  refine ⟨gaugeLp part y₁ y₂ x, norm_eq_one_of_rpow_toReal hp0 (by rw [hmass, hy]), ?_⟩
  rw [hPQ, ← hpy]
  exact hsum y₁ y₂

/-- Point symmetry `W(H) = -W(H)` on `ℓ_p(ι)` for bipartite `H`. -/
theorem neg_mem_lpSpatialRange_of_isBipartite (hp : 0 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H)
    {w : ℂ} (hw : w ∈ lpSpatialRange H) : -w ∈ lpSpatialRange H := by
  obtain ⟨x, hx, hxw⟩ := hw
  obtain ⟨P, Q, hPQ, hsum⟩ := hasSum_gaugeLp hH hxw
  obtain ⟨ma, mb, -, -, hab, -, -, hmass⟩ := hasSum_mass_gaugeLp hp part x
  refine ⟨gaugeLp part 1 (-1) x, norm_eq_one_of_rpow_toReal hp ?_, ?_⟩
  · rw [hmass, ← Real.one_rpow p.toReal, ← hx, ← hab]; simp
  · rw [hPQ, ← pairing2_one_neg_one]
    exact hsum 1 (-1)

/-- For bipartite `H` on `ℓ_p(ι)`, `ι` nonempty, `0 ∈ W(H)`. -/
theorem zero_mem_lpSpatialRange_of_isBipartite [Nonempty ι] (hp : 0 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H) :
    (0 : ℂ) ∈ lpSpatialRange H := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hpos : 0 < p := by
    rcases eq_or_ne p 0 with h | h
    · simp [h] at hp
    · exact pos_iff_ne_zero.2 h
  refine ⟨lp.single p i 1, by rw [lp.norm_single hpos]; simp, ?_⟩
  have hHi : H (lp.single p i 1) i = 0 :=
    hH _ (part i) (fun j hj => lp.single_apply_ne p i 1 (fun e => hj (e ▸ rfl))) i rfl
  have : lpPairingTerm H (lp.single p i 1) = 0 := by
    funext j
    unfold lpPairingTerm
    by_cases hj : j = i
    · subst hj; rw [hHi]; simp
    · rw [lp.single_apply_ne p i 1 hj]; simp
  rw [this]
  exact hasSum_zero

theorem lpPairingTerm_smul_id_add (hp : 0 < p.toReal) (d₀ : ℂ)
    (H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (x : lp (fun _ : ι => ℂ) p) (j : ι) :
    lpPairingTerm (d₀ • ContinuousLinearMap.id ℂ _ + H) x j
      = d₀ * ((‖x j‖ ^ p.toReal : ℝ) : ℂ) + lpPairingTerm H x j := by
  unfold lpPairingTerm
  have h := mul_dualC hp (x j)
  unfold dualC at h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination d₀ * h

theorem mem_lpSpatialRange_smul_id_add_iff (hp : 0 < p.toReal) (d₀ : ℂ)
    (H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (z : ℂ) :
    z ∈ lpSpatialRange (d₀ • ContinuousLinearMap.id ℂ _ + H) ↔ z - d₀ ∈ lpSpatialRange H := by
  have key : ∀ x : lp (fun _ : ι => ℂ) p, ‖x‖ = 1 →
      HasSum (fun j => d₀ * ((‖x j‖ ^ p.toReal : ℝ) : ℂ)) d₀ := by
    intro x hx
    have := ((lp.hasSum_norm hp x).mapL Complex.ofRealCLM).mul_left d₀
    rw [hx, Real.one_rpow] at this
    simpa using this
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, ?_⟩
    have := hs.sub (key x hx)
    convert this using 1
    funext j
    rw [lpPairingTerm_smul_id_add hp]
    ring
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, ?_⟩
    have := (key x hx).add hs
    rw [add_sub_cancel] at this
    convert this using 1
    funext j
    rw [lpPairingTerm_smul_id_add hp]

/-- **Main theorem (`ℓ_p(ι)`, e.g. `ℓ_p(ℕ)`).** For `1 < p < ∞`, every index type `ι`, every
partition `part` and every bounded bipartite `H`, the spatial numerical range of `d₀ I + H` is
star-shaped with respect to `d₀` (the set itself, not its closure). -/
theorem starConvex_lpSpatialRange (hp : 1 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H) (d₀ : ℂ) :
    StarConvex ℝ d₀ (lpSpatialRange (d₀ • ContinuousLinearMap.id ℂ _ + H)) := by
  have hp0 : 0 < p.toReal := by linarith
  intro y hy a b ha hb hab
  rw [mem_lpSpatialRange_smul_id_add_iff hp0] at hy ⊢
  have h := smul_mem_lpSpatialRange_of_isBipartite hp hH hy hb (by linarith)
  have ha' : (a : ℂ) = 1 - b := by rw [show a = 1 - b by linarith]; push_cast; ring
  convert h using 1
  rw [Complex.real_smul, Complex.real_smul, ha']
  ring

/-- The centre `d₀` lies in `W(d₀ I + H)` on `ℓ_p(ι)` (no closure). -/
theorem center_mem_lpSpatialRange [Nonempty ι] (hp : 0 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H) (d₀ : ℂ) :
    d₀ ∈ lpSpatialRange (d₀ • ContinuousLinearMap.id ℂ _ + H) := by
  rw [mem_lpSpatialRange_smul_id_add_iff hp, sub_self]
  exact zero_mem_lpSpatialRange_of_isBipartite hp hH

/-- `W(d₀ I + H)` on `ℓ_p(ι)` is symmetric with respect to `d₀`. -/
theorem reflect_mem_lpSpatialRange (hp : 0 < p.toReal) {part : ι → Bool}
    {H : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} (hH : IsBipartiteOp part H) (d₀ : ℂ)
    {z : ℂ} (hz : z ∈ lpSpatialRange (d₀ • ContinuousLinearMap.id ℂ _ + H)) :
    2 * d₀ - z ∈ lpSpatialRange (d₀ • ContinuousLinearMap.id ℂ _ + H) := by
  rw [mem_lpSpatialRange_smul_id_add_iff hp] at hz ⊢
  convert neg_mem_lpSpatialRange_of_isBipartite hp hH hz using 1
  ring

end LpSpace

end

end OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped
