import Mathlib
import OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
import OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth

/-!
# Weighted shifts on `ℓ_p^n`: a `√n` bound over the spatial numerical range

Let `S_w` be the weighted forward shift on `ℂ^n`, `S_w e_j = w_j e_{j+1}` (`e_{n-1} ↦ 0`), with
weights `w_j ≥ 0`, acting on `ℓ_p^n`, `1 ≤ p < ∞`, and let `W_p(S_w)` be its spatial numerical
range (`spatialRangeN`). For a window `j, j+1, …, j+k` (`j + k < n`) put
`ρ_{j,k} = (w_j + ⋯ + w_{j+k-1}) / (k+1)`.

## Main results

* `pairingN_weightedShift`: `⟨S_w x, J x⟩ = ∑_{l+1<n} w_l x_l x̄_{l+1} |x_{l+1}|^{p-2}`.
* `windowMean_smul_mem_spatialRangeN`, `sphere_windowMean_subset_spatialRangeN`: the flat vector
  `x_m = (k+1)^{-1/p} v̄^m` on the window gives `⟨S_w x, J x⟩ = ρ_{j,k} v` for `|v| = 1`; so the
  whole circle `|z| = ρ_{j,k}` lies in `W_p(S_w)`. In particular the spatial numerical radius
  satisfies `r_p(S_w) ≥ ρ_{j,k}` (`windowMean_le_of_forall_norm_le`).
* `weightedShift_pow_apply`: `S_w^k` is the weighted `k`-shift with weights
  `w_j w_{j+1} ⋯ w_{j+k-1}` (`windowProd`); `weightedShift_pow_self`: `S_w^n = 0`.
* `windowProd_le_exp_mul_windowMean_pow` (AM–GM and `(1 + 1/k)^k ≤ e`):
  `w_j ⋯ w_{j+k-1} ≤ e ρ_{j,k}^k`.
* `lpN_weightedShift_pow_le_of_radius`: if `|z| ≤ r` on `W_p(S_w)` then
  `‖S_w^k x‖_p ≤ e r^k ‖x‖_p`, i.e. `‖S_w^k‖_{p→p} ≤ e r_p(S_w)^k`.
* `weightedShift_lp_bound`: for every polynomial `f` with `|f| ≤ M` on `W_p(S_w)`,
  `‖f(S_w) x‖_p ≤ e √n M ‖x‖_p`. The proof uses the circle `|z| = R`, `R = max ρ_{j,k}`,
  inside `W_p(S_w)`, the bound `‖S_w^k‖ ≤ e R^k`, and the discrete-Parseval coefficient estimate
  `∑_{k<n} |a_k| R^k ≤ √n sup_{|z|=R} |f|`
  (`SingleEigenvaluePolynomialGrowth.sum_norm_hasseDeriv_mul_pow_le`).

This extends the constant-weight case `SingleEigenvaluePolynomialGrowth.norm_aeval_lpShift_le`
to arbitrary nonnegative weights. The growth `√n` obtained here is not the sharp one: the bound
`e n^{|1/p - 1/2|}` for weighted shifts with arbitrary complex weights (Müller–Tomilov,
Question 4.18, restricted to this class) is proved in `ComplexShiftSharpEulerBound`
(`complexWeightedShift_hasWBoundFor_euler`, `complexWeightedShift_growth_two_sided_euler`), by
the diagonal similarity on `ℓ_2^n` followed by the `ℓ_p`–`ℓ_2` norm comparison.
-/

open Real Complex Set Polynomial
open scoped ComplexConjugate

namespace OperatorTheoryNotes.WeightedShiftUniformBound

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

noncomputable section

/-- The weighted forward shift `S_w e_j = w_j e_{j+1}` on `ℂ^n`. -/
def weightedShift (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then (w j : ℂ) else 0

/-- The product `w_j w_{j+1} ⋯ w_{j+k-1}` of `k` consecutive weights. -/
def windowProd (w : ℕ → ℝ) (j k : ℕ) : ℝ := ∏ t ∈ Finset.range k, w (j + t)

/-- The flat-window value `ρ_{j,k} = (w_j + ⋯ + w_{j+k-1}) / (k+1)`. -/
def windowMean (w : ℕ → ℝ) (j k : ℕ) : ℝ := (∑ t ∈ Finset.range k, w (j + t)) / (k + 1)

lemma windowProd_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (j k : ℕ) : 0 ≤ windowProd w j k :=
  Finset.prod_nonneg fun _ _ => hw _

lemma windowMean_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (j k : ℕ) : 0 ≤ windowMean w j k :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hw _) (by positivity)

/-! ### Powers and nilpotency -/

theorem weightedShift_pow_apply (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (i j : Fin n) :
    (weightedShift n w ^ k) i j = if (i : ℕ) = j + k then (windowProd w j k : ℂ) else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, windowProd]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    simp only [weightedShift, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases h : (i : ℕ) = j + (k + 1)
    · rw [ite_eq_left h]
      have hl : (j : ℕ) + k < n := by omega
      rw [Finset.sum_eq_single ⟨j + k, hl⟩]
      · rw [ite_eq_left rfl, ite_eq_left (by simp; omega)]
        simp [windowProd, Finset.prod_range_succ, mul_comm]
      · intro l _ hl'
        have : (l : ℕ) ≠ j + k := fun e => hl' (Fin.ext e)
        rw [ite_eq_right this]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h1 h2 <;> first | rfl | omega

theorem weightedShift_pow_self (n : ℕ) (w : ℕ → ℝ) : weightedShift n w ^ n = 0 := by
  ext i j
  rw [weightedShift_pow_apply, ite_eq_right (by omega)]
  rfl

theorem weightedShift_pow_eq_zero {n k : ℕ} (w : ℕ → ℝ) (hk : n ≤ k) :
    weightedShift n w ^ k = 0 := by
  rw [show k = n + (k - n) by omega, pow_add, weightedShift_pow_self, zero_mul]

theorem weightedShift_pow_mulVec_norm_rpow {p : ℝ} (hp : 0 < p) (n : ℕ) (w : ℕ → ℝ) (k : ℕ)
    (x : Fin n → ℂ) (i : Fin n) :
    ‖((weightedShift n w ^ k).mulVec x) i‖ ^ p
      = ∑ l : Fin n, if (i : ℕ) = l + k then ‖(windowProd w l k : ℂ) * x l‖ ^ p else 0 := by
  simp only [Matrix.mulVec, dotProduct, weightedShift_pow_apply, ite_mul, zero_mul]
  by_cases hi : k ≤ (i : ℕ)
  · have hl : (i : ℕ) - k < n := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) - k, hl⟩, Finset.sum_eq_single ⟨(i : ℕ) - k, hl⟩]
    · simp only [ite_eq_left (show (i : ℕ) = (i : ℕ) - k + k by omega)]
    · intro l _ hl'
      have : (l : ℕ) ≠ (i : ℕ) - k := fun e => hl' (Fin.ext e)
      rw [ite_eq_right (by omega)]
    · simp
    · intro l _ hl'
      have : (l : ℕ) ≠ (i : ℕ) - k := fun e => hl' (Fin.ext e)
      rw [ite_eq_right (by omega)]
    · simp
  · rw [Finset.sum_eq_zero (fun l _ => by rw [ite_eq_right (by omega)]),
      Finset.sum_eq_zero (fun l _ => by rw [ite_eq_right (by omega)])]
    simp [Real.zero_rpow hp.ne']

/-- `S_w^k` is a weighted `k`-shift: if all window products `w_j ⋯ w_{j+k-1}` (`j + k < n`) are
at most `B`, then `‖S_w^k x‖_p ≤ B ‖x‖_p`. -/
theorem lpN_weightedShift_pow_le {p : ℝ} (hp : 0 < p) (n : ℕ) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (k : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, j + k < n → windowProd w j k ≤ B)
    (x : Fin n → ℂ) :
    lpN p ((weightedShift n w ^ k).mulVec x) ≤ B * lpN p x := by
  have hsum : ∑ i, ‖((weightedShift n w ^ k).mulVec x) i‖ ^ p ≤ B ^ p * ∑ l, ‖x l‖ ^ p := by
    simp_rw [weightedShift_pow_mulVec_norm_rpow hp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hc : 0 ≤ B ^ p * ‖x l‖ ^ p := by positivity
    by_cases hl : (l : ℕ) + k < n
    · rw [Finset.sum_eq_single ⟨l + k, hl⟩]
      · simp only [ite_true]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (windowProd_nonneg hw _ _),
          Real.mul_rpow (windowProd_nonneg hw _ _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (windowProd_nonneg hw _ _) (hB l hl) hp.le) (by positivity)
      · intro i _ hi'
        have : (i : ℕ) ≠ l + k := fun e => hi' (Fin.ext e)
        rw [ite_eq_right this]
      · simp
    · rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega)])]
      exact hc
  unfold lpN
  have h0 : 0 ≤ ∑ l, ‖x l‖ ^ p := Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ i, ‖((weightedShift n w ^ k).mulVec x) i‖ ^ p) ^ (1 / p)
      ≤ (B ^ p * ∑ l, ‖x l‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by positivity)
    _ = B * (∑ l, ‖x l‖ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) h0, one_div, Real.rpow_rpow_inv hB0 hp.ne']

/-! ### AM–GM for window products -/

/-- `w_j ⋯ w_{j+k-1} ≤ e ρ_{j,k}^k` (AM–GM and `(1 + 1/k)^k ≤ e`). -/
theorem windowProd_le_exp_mul_windowMean_pow {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (j k : ℕ) :
    windowProd w j k ≤ Real.exp 1 * windowMean w j k ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [windowProd, Real.one_le_exp zero_le_one]
  have hk0 : k ≠ 0 := hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.range k) (fun _ => (k : ℝ)⁻¹)
    (fun t => w (j + t)) (fun _ _ => by positivity)
    (by simp [Finset.card_range]; field_simp) (fun t _ => hw _)
  have hmean : ∑ t ∈ Finset.range k, (k : ℝ)⁻¹ * w (j + t)
      = (((k : ℝ) + 1) / k) * windowMean w j k := by
    unfold windowMean
    rw [← Finset.mul_sum]
    field_simp
  calc windowProd w j k = ∏ t ∈ Finset.range k, (w (j + t) ^ ((k : ℝ)⁻¹)) ^ k := by
        unfold windowProd
        exact Finset.prod_congr rfl fun t _ => (Real.rpow_inv_natCast_pow (hw _) hk0).symm
    _ = (∏ t ∈ Finset.range k, w (j + t) ^ ((k : ℝ)⁻¹)) ^ k := Finset.prod_pow _ _ _
    _ ≤ (∑ t ∈ Finset.range k, (k : ℝ)⁻¹ * w (j + t)) ^ k :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hw _) _) hgm k
    _ = (((k : ℝ) + 1) / k) ^ k * windowMean w j k ^ k := by rw [hmean, mul_pow]
    _ ≤ Real.exp 1 * windowMean w j k ^ k := by
        gcongr
        · exact pow_nonneg (windowMean_nonneg hw j k) k
        · exact OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth.one_add_inv_pow_le_exp_one
            hk le_rfl

/-! ### The pairing and flat windows -/

/-- The zero extension `ℕ → ℂ` of a vector on `Fin n`. -/
def extend {n : ℕ} (x : Fin n → ℂ) (m : ℕ) : ℂ := if h : m < n then x ⟨m, h⟩ else 0

theorem weightedShift_mulVec_apply (n : ℕ) (w : ℕ → ℝ) (xN : ℕ → ℂ) (i : Fin n) :
    ((weightedShift n w).mulVec (fun m : Fin n => xN m)) i
      = if (i : ℕ) = 0 then 0 else (w ((i : ℕ) - 1) : ℂ) * xN ((i : ℕ) - 1) := by
  simp only [Matrix.mulVec, dotProduct, weightedShift, Matrix.of_apply, ite_mul, zero_mul]
  by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_left hi]
    exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hi]
    have hl : (i : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, hl⟩]
    · rw [ite_eq_left (by simp; omega)]
    · intro l _ hl'
      have : (l : ℕ) ≠ (i : ℕ) - 1 := fun e => hl' (Fin.ext e)
      rw [ite_eq_right (by omega)]
    · simp

/-- The pairing of the weighted shift as a sum over sample indices
`⟨S_w x, J x⟩ = ∑_{1 ≤ m < n} w_{m-1} x_{m-1} x̄_m |x_m|^{p-2}`. -/
theorem pairingN_weightedShift (p : ℝ) (n : ℕ) (w : ℕ → ℝ) (xN : ℕ → ℂ) :
    pairingN p (weightedShift n w) (fun m : Fin n => xN m)
      = ∑ m ∈ Finset.range n, (if m = 0 then 0 else (w (m - 1) : ℂ) * xN (m - 1))
          * conj (xN m) * ((‖xN m‖ ^ (p - 2) : ℝ) : ℂ) := by
  unfold pairingN
  simp_rw [weightedShift_mulVec_apply]
  exact Fin.sum_univ_eq_sum_range (fun m => (if m = 0 then 0 else (w (m - 1) : ℂ) * xN (m - 1))
          * conj (xN m) * ((‖xN m‖ ^ (p - 2) : ℝ) : ℂ)) n

/-- **Flat windows.** For `j + k < n` and `|v| = 1`, the vector `x_m = (k+1)^{-1/p} v̄^m`
(`j ≤ m ≤ j + k`, zero elsewhere) is a unit vector of `ℓ_p^n` with
`⟨S_w x, J x⟩ = ρ_{j,k} v`. -/
theorem windowMean_smul_mem_spatialRangeN {p : ℝ} (hp : 0 < p) (n : ℕ) (w : ℕ → ℝ) {j k : ℕ}
    (hjk : j + k < n) {v : ℂ} (hv : ‖v‖ = 1) :
    (windowMean w j k : ℂ) * v ∈ spatialRangeN p (weightedShift n w) := by
  set c : ℝ := ((k : ℝ) + 1) ^ (-(1 / p)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hcp : c ^ p = 1 / ((k : ℝ) + 1) := by
    rw [hc, ← Real.rpow_mul (by positivity), show -(1 / p) * p = -1 by field_simp,
      Real.rpow_neg_one, one_div]
  have hvv : conj v * v = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  set xN : ℕ → ℂ := fun m => if j ≤ m ∧ m ≤ j + k then (c : ℂ) * conj v ^ m else 0 with hxN
  have hnorm_in : ∀ m, j ≤ m ∧ m ≤ j + k → ‖xN m‖ = c := by
    intro m hm
    simp [hxN, hm, norm_pow, hv, abs_of_pos hc0]
  have hnorm : ∀ m, ‖xN m‖ ^ p = if j ≤ m ∧ m ≤ j + k then 1 / ((k : ℝ) + 1) else 0 := by
    intro m
    by_cases hm : j ≤ m ∧ m ≤ j + k
    · rw [ite_eq_left hm, hnorm_in m hm, hcp]
    · rw [ite_eq_right hm]; simp [hxN, hm, Real.zero_rpow hp.ne']
  have hfilter : (Finset.range n).filter (fun m => j ≤ m ∧ m ≤ j + k) = Finset.Icc j (j + k) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  refine ⟨fun m : Fin n => xN m, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun m => ‖xN m‖ ^ p) n]
    simp_rw [hnorm]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show j + k + 1 - j = k + 1 by omega]
    push_cast
    field_simp
  · rw [pairingN_weightedShift]
    have hterm : ∀ m ∈ Finset.range n,
        (if m = 0 then 0 else (w (m - 1) : ℂ) * xN (m - 1)) * conj (xN m)
          * ((‖xN m‖ ^ (p - 2) : ℝ) : ℂ)
        = if j + 1 ≤ m ∧ m ≤ j + k then ((c ^ p : ℝ) : ℂ) * v * (w (m - 1) : ℂ) else 0 := by
      intro m _
      by_cases hm : j ≤ m ∧ m ≤ j + k
      · by_cases hm' : j + 1 ≤ m ∧ m ≤ j + k
        · rw [ite_eq_left hm', ite_eq_right (by omega)]
          have hm1 : j ≤ m - 1 ∧ m - 1 ≤ j + k := by omega
          rw [hnorm_in m hm]
          simp only [hxN, ite_eq_left hm, ite_eq_left hm1, map_mul, Complex.conj_ofReal, map_pow,
            Complex.conj_conj]
          have hpow : v ^ m = v ^ (m - 1) * v := by
            rw [← pow_succ]; congr 1; omega
          have hcc : ((c ^ p : ℝ) : ℂ) = (c : ℂ) * c * ((c ^ (p - 2) : ℝ) : ℂ) := by
            rw [← rpow_sub_two_mul_sq (p := p) hc0]; push_cast; ring
          rw [hcc, hpow]
          have : conj v ^ (m - 1) * v ^ (m - 1) = 1 := by rw [← mul_pow, hvv, one_pow]
          linear_combination ((w (m - 1) : ℂ) * c * c * ((c ^ (p - 2) : ℝ) : ℂ) * v) * this
        · rw [ite_eq_right hm']
          have hmj : m = j := by omega
          by_cases h0 : m = 0
          · rw [ite_eq_left h0]; ring
          · rw [ite_eq_right h0]
            have : xN (m - 1) = 0 := by simp only [hxN]; rw [ite_eq_right (by omega)]
            rw [this]; ring
      · rw [ite_eq_right (show ¬(j + 1 ≤ m ∧ m ≤ j + k) by omega)]
        have : xN m = 0 := by simp only [hxN]; rw [ite_eq_right hm]
        rw [this]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilter' : (Finset.range n).filter (fun m => j + 1 ≤ m ∧ m ≤ j + k)
        = Finset.Ico (j + 1) (j + k + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilter', ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
      show j + k + 1 - (j + 1) = k by omega]
    have hs : ∑ t ∈ Finset.range k, (w (j + 1 + t - 1) : ℂ)
        = ((∑ t ∈ Finset.range k, w (j + t) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun t _ => by rw [show j + 1 + t - 1 = j + t by omega]
    rw [hs, hcp, windowMean]
    push_cast
    ring

/-- The circle `|z| = ρ_{j,k}` lies in `W_p(S_w)`. -/
theorem sphere_windowMean_subset_spatialRangeN {p : ℝ} (hp : 0 < p) (n : ℕ) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {j k : ℕ} (hjk : j + k < n) :
    Metric.sphere (0 : ℂ) (windowMean w j k) ⊆ spatialRangeN p (weightedShift n w) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rcases eq_or_lt_of_le (windowMean_nonneg hw j k) with h0 | h0
  · have : z = 0 := by rw [← norm_eq_zero, hz, ← h0]
    have hmem := windowMean_smul_mem_spatialRangeN hp n w hjk (v := 1) (by simp)
    rw [← h0] at hmem
    simpa [this] using hmem
  · have hρ : (windowMean w j k : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hmem := windowMean_smul_mem_spatialRangeN hp n w hjk (v := z / windowMean w j k)
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, hz, div_self h0.ne'])
    rwa [mul_div_cancel₀ _ hρ] at hmem

/-- Lower bound for the spatial numerical radius: `r_p(S_w) ≥ ρ_{j,k}`. -/
theorem windowMean_le_of_forall_norm_le {p : ℝ} (hp : 0 < p) (n : ℕ) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖z‖ ≤ r)
    {j k : ℕ} (hjk : j + k < n) : windowMean w j k ≤ r := by
  have := hr _ (windowMean_smul_mem_spatialRangeN hp n w hjk (v := 1) (by simp))
  rwa [mul_one, Complex.norm_real, Real.norm_of_nonneg (windowMean_nonneg hw j k)] at this

/-- **Powers versus the numerical radius.** If `|z| ≤ r` on `W_p(S_w)`, then
`‖S_w^k x‖_p ≤ e r^k ‖x‖_p`; i.e. `‖S_w^k‖_{p→p} ≤ e r_p(S_w)^k`. -/
theorem lpN_weightedShift_pow_le_of_radius {p : ℝ} (hp : 0 < p) (n : ℕ) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖z‖ ≤ r) (k : ℕ) (x : Fin n → ℂ) :
    lpN p ((weightedShift n w ^ k).mulVec x) ≤ Real.exp 1 * r ^ k * lpN p x := by
  refine lpN_weightedShift_pow_le hp n hw k (by positivity) (fun j hjk => ?_) x
  calc windowProd w j k ≤ Real.exp 1 * windowMean w j k ^ k :=
        windowProd_le_exp_mul_windowMean_pow hw j k
    _ ≤ Real.exp 1 * r ^ k := by
        gcongr
        · exact windowMean_nonneg hw j k
        · exact windowMean_le_of_forall_norm_le hp n hw hr hjk

/-! ### The polynomial bound -/

lemma lpN_zero {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p) : lpN p (0 : ι → ℂ) = 0 := by
  simp [lpN, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.2 hp).ne']

lemma lpN_sum_le {ι : Type} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) {α : Type*} (s : Finset α)
    (y : α → ι → ℂ) : lpN p (∑ a ∈ s, y a) ≤ ∑ a ∈ s, lpN p (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpN_zero (by linarith : (0 : ℝ) < p)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lpN_add_le hp _ _).trans (by linarith)

lemma hasseDeriv_eval_zero (f : ℂ[X]) (k : ℕ) : (hasseDeriv k f).eval 0 = f.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

/-- **Uniform `√n` bound for weighted shifts.** For `1 ≤ p < ∞`, nonnegative weights and every
polynomial `f` with `|f| ≤ M` on the spatial numerical range `W_p(S_w)`,
`‖f(S_w) x‖_p ≤ e √n M ‖x‖_p`. -/
theorem weightedShift_lp_bound {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℂ[X]) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M)
    (x : Fin n → ℂ) :
    lpN p ((aeval (weightedShift n w) f).mulVec x) ≤ Real.exp 1 * √(n : ℝ) * M * lpN p x := by
  have hp0 : (0 : ℝ) < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ y : Fin 0 → ℂ, lpN p y = 0 := fun y => by
      simp [lpN, Real.zero_rpow (inv_pos.2 hp0).ne']
    rw [h0, h0]; simp
  -- the largest flat-window value
  set T := (Finset.range n ×ˢ Finset.range n).filter (fun jk : ℕ × ℕ => jk.1 + jk.2 < n) with hT
  have hTne : T.Nonempty := ⟨(0, 0), by simp [hT, hn]⟩
  obtain ⟨jk, hjkT, hmax⟩ := Finset.exists_max_image T (fun jk => windowMean w jk.1 jk.2) hTne
  set R := windowMean w jk.1 jk.2 with hR
  have hjk : jk.1 + jk.2 < n := (Finset.mem_filter.1 hjkT).2
  have hR0 : 0 ≤ R := windowMean_nonneg hw _ _
  have hsph : Metric.sphere (0 : ℂ) R ⊆ spatialRangeN p (weightedShift n w) :=
    sphere_windowMean_subset_spatialRangeN hp0 n hw hjk
  have hpow : ∀ k < n, ∀ y : Fin n → ℂ,
      lpN p ((weightedShift n w ^ k).mulVec y) ≤ Real.exp 1 * R ^ k * lpN p y := by
    intro k _ y
    refine lpN_weightedShift_pow_le hp0 n hw k (by positivity) (fun j hjk' => ?_) y
    have hmem : (j, k) ∈ T := by simp [hT]; omega
    have hjkR : windowMean w j k ≤ R := hmax (j, k) hmem
    calc windowProd w j k ≤ Real.exp 1 * windowMean w j k ^ k :=
          windowProd_le_exp_mul_windowMean_pow hw j k
      _ ≤ Real.exp 1 * R ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (windowMean_nonneg hw j k) hjkR k)
            (Real.exp_pos 1).le
  -- coefficient bound
  have hcoef : ∑ k ∈ Finset.range n, ‖f.coeff k‖ * R ^ k ≤ √(n : ℝ) * M := by
    rcases eq_or_lt_of_le hR0 with h0 | h0
    · rw [← h0]
      have hf0 : ‖f.eval 0‖ ≤ M := hM 0 (hsph (by simp [← h0]))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hf0
      have hs : 1 ≤ √(n : ℝ) := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero, pow_zero, mul_one, zero_add]
      rw [coeff_zero_eq_eval_zero]
      nlinarith
    · have := OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth.sum_norm_hasseDeriv_mul_pow_le
        f 0 h0 (fun z hz => hM z (hsph hz)) n
      simpa only [hasseDeriv_eval_zero] using this
  -- expansion of `f(S_w)`
  set N := n + f.natDegree + 1 with hN
  have hnN : n ≤ N := by omega
  rw [aeval_eq_sum_range' (show f.natDegree < N by omega), Matrix.sum_mulVec]
  have hx0 := lpN_nonneg p x
  calc lpN p (∑ k ∈ Finset.range N, (f.coeff k • weightedShift n w ^ k).mulVec x)
      ≤ ∑ k ∈ Finset.range N, lpN p ((f.coeff k • weightedShift n w ^ k).mulVec x) :=
        lpN_sum_le hp _ _
    _ = ∑ k ∈ Finset.range n, ‖f.coeff k‖ * lpN p ((weightedShift n w ^ k).mulVec x) := by
        rw [← Finset.sum_range_add_sum_Ico _ hnN]
        rw [Finset.sum_eq_zero (s := Finset.Ico n N) fun k hk => by
          rw [weightedShift_pow_eq_zero w (Finset.mem_Ico.1 hk).1, smul_zero, Matrix.zero_mulVec,
            lpN_zero hp0], add_zero]
        exact Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec, lpN_smul hp]
    _ ≤ ∑ k ∈ Finset.range n, ‖f.coeff k‖ * (Real.exp 1 * R ^ k * lpN p x) :=
        Finset.sum_le_sum fun k hk => by
          gcongr; exact hpow k (Finset.mem_range.1 hk) x
    _ = Real.exp 1 * (∑ k ∈ Finset.range n, ‖f.coeff k‖ * R ^ k) * lpN p x := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ Real.exp 1 * (√(n : ℝ) * M) * lpN p x := by gcongr
    _ = Real.exp 1 * √(n : ℝ) * M * lpN p x := by ring

end

end OperatorTheoryNotes.WeightedShiftUniformBound
