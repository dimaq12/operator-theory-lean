import Mathlib
import OperatorTheoryNotes.HilbertRangeInsideLpRange

/-!
# The `ℓ_p` Crouzeix constant of `U_n` stays bounded along even `n`

Let `U_n` be the strictly upper triangular all-ones matrix (`upperOnes`) on `ℓ_p^n`, `1 < p < ∞`.
The Crouzeix–Palencia theorem and `W_2(U_n) ⊆ W_p(U_n)` give
`‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p-1/2|} sup_{W_p(U_n)} |f|`
(`CrouzeixPalenciaCorollaries.upperOnes_lp_bound_unconditional`). For the truncated shift the
exponent `|1/p - 1/2|` is attained (Müller–Tomilov, Proposition 4.16, arXiv:2606.22693;
`truncShift_growth_two_sided`). For `U_n` it is not: for `p ≠ 2` the set `W_p(U_n)` contains a
circle around `0` of radius comparable to `n`, and this forces a bound independent of `n`.

Main statements (all machine-checked):

* `norm_coeff_le_of_sphere`: Cauchy estimate `|f_k| ≤ M R/(R - |c|)^{k+1}` for the coefficients at
  `0` of a polynomial bounded by `M` on an off-centre circle `|z - c| = R`, `|c| < R`;
* `schur_sum_rpow_le`, `lpN_upperOnes_pow_le`: Schur test and `‖U_n^k‖_{p→p} ≤ C(n-1, k)`
  (row sums `C(n-1-i, k)`, column sums `C(j, k)`);
* `upperOnes_hasWBoundFor_of_sphere`: if a circle `|z - c| = R`, `|c| < R`, lies in `W_p(U_n)`, then
  `‖f(U_n)‖_{p→p} ≤ R/(R-|c|) (1 + 1/(R-|c|))^{n-1} sup_{W_p(U_n)} |f|`;
* `pairingN_blockVec`, `sphere_subset_spatialRangeN`: the two-block vectors
  `(c₁,…,c₁, c₂e^{iφ},…,c₂e^{iφ})` give exactly the circle
  `|z - (c₁^p C(N₁,2) + c₂^p C(N₂,2))| = N₁N₂ c₁^{p-1} c₂` inside `W_p(U_{N₁+N₂})`;
* `half_lt_kappa`: `κ_p = (1-1/p)^{1-1/p} (1/p)^{1/p} > 1/2` for `p ≠ 2`;
* `upperOnes_even_hasWBoundFor`: `‖f(U_{2N})‖_{p→p} ≤ κ_p/δ · e^{2/δ} · sup_{W_p(U_{2N})} |f|`,
  `δ = κ_p - 1/2`, uniformly in `N ≥ 1`;
* `upperOnes_not_lower_growth`: for `p ≠ 2` no lower bound `c n^{|1/p-1/2|}` holds for the optimal
  constant of `U_n`; the exponent of the upper bound is not sharp for this matrix.

The constants are far from optimal (for `p = 4` the bound `κ_p/δ · e^{2/δ}` is about `e^{30.7}`, i.e.
roughly `e^{31}`; numerically the best
two-block circles give margins `≈ 0.10 n, 0.18 n, 0.45 n` for `p = 3, 4, 10`). Odd `n` is not
treated here (the same argument with blocks of lengths `⌊n/2⌋, ⌈n/2⌉` applies); the exact
asymptotic value of the optimal constant is not determined.
-/

open Real Complex Set Metric

namespace OperatorTheoryNotes.UpperOnesGrowthSharp

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.HilbertRangeInsideLpRange

noncomputable section

/-! ## Cauchy estimates for the coefficients of a polynomial on an off-centre circle -/

theorem circleIntegral_zpow_of_mem_ball {c : ℂ} {R : ℝ} (h0 : (0 : ℂ) ∈ ball c R) (m : ℤ) :
    (∮ z in C(c, R), z ^ m) = if m = -1 then 2 * π * I else 0 := by
  split_ifs with hm
  · subst hm
    simpa [zpow_neg_one] using circleIntegral.integral_sub_inv_of_mem_ball h0
  · simpa using circleIntegral.integral_sub_zpow_of_ne hm c 0 R

theorem circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : ∀ i ∈ s, CircleIntegrable (F i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, F i z) = ∑ i ∈ s, ∮ z in C(c, R), F i z := by
  simp only [circleIntegral, Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => (hF i hi).out

/-- The coefficient formula `∮_{|z - c| = R} f(z) z^{-(k+1)} dz = 2πi f_k` when `|c| < R`. -/
theorem circleIntegral_eval_mul_inv_pow (f : Polynomial ℂ) {c : ℂ} {R : ℝ} (hcR : ‖c‖ < R)
    (k : ℕ) : (∮ z in C(c, R), f.eval z * (z ^ (k + 1))⁻¹) = 2 * π * I * f.coeff k := by
  have hR : 0 < R := (norm_nonneg c).trans_lt hcR
  have h0 : (0 : ℂ) ∈ ball c R := by rw [mem_ball, dist_comm, dist_zero_right]; exact hcR
  have hne : ∀ z ∈ sphere c R, z ≠ 0 := by
    rintro z hz rfl
    rw [mem_sphere, dist_comm, dist_zero_right] at hz
    linarith
  set N := f.natDegree + k + 2
  have hN : f.natDegree < N := by omega
  have hcongr : EqOn (fun z => f.eval z * (z ^ (k + 1))⁻¹)
      (fun z => ∑ j ∈ Finset.range N, f.coeff j * z ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ)))
      (sphere c R) := by
    intro z hz
    simp only
    rw [Polynomial.eval_eq_sum_range' hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_sub₀ (hne z hz), zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
  rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral_finset_sum]
  · have hterm : ∀ j ∈ Finset.range N,
        (∮ z in C(c, R), f.coeff j * z ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ)))
          = if j = k then 2 * π * I * f.coeff k else 0 := by
      intro j _
      have := circleIntegral.integral_smul (f.coeff j)
        (fun z => z ^ ((j : ℤ) - ((k + 1 : ℕ) : ℤ))) c R
      simp only [smul_eq_mul] at this
      rw [this, circleIntegral_zpow_of_mem_ball h0]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · have : (j : ℤ) - ((k + 1 : ℕ) : ℤ) ≠ -1 := by push_cast; omega
        rw [ite_eq_right this, ite_eq_right hjk, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, ite_eq_left_iff]
    intro h; omega
  · intro j _
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact continuousOn_const.mul ((continuousOn_zpow₀ _).mono fun z hz => hne z hz)

/-- **Cauchy estimate on an off-centre circle.** If `|f| ≤ M` on the circle `|z - c| = R` and
`|c| < R`, then `|f_k| ≤ M R / (R - |c|)^{k+1}` for the Taylor coefficients of `f` at `0`. -/
theorem norm_coeff_le_of_sphere (f : Polynomial ℂ) {c : ℂ} {R M : ℝ} (hcR : ‖c‖ < R)
    (hM : ∀ z ∈ sphere c R, ‖f.eval z‖ ≤ M) (k : ℕ) :
    ‖f.coeff k‖ ≤ M * R / (R - ‖c‖) ^ (k + 1) := by
  have hR : 0 < R := (norm_nonneg c).trans_lt hcR
  have hρ : 0 < R - ‖c‖ := by linarith
  have hb : ∀ z ∈ sphere c R, ‖f.eval z * (z ^ (k + 1))⁻¹‖ ≤ M / (R - ‖c‖) ^ (k + 1) := by
    intro z hz
    have hz' : R - ‖c‖ ≤ ‖z‖ := by
      rw [mem_sphere_iff_norm] at hz
      linarith [norm_sub_le z c]
    rw [norm_mul, norm_inv, norm_pow, div_eq_mul_inv]
    exact mul_le_mul (hM z hz) (inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le hz' _))
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      ((norm_nonneg _).trans (hM z hz))
  have hI := circleIntegral.norm_integral_le_of_norm_le_const hR.le hb
  rw [circleIntegral_eval_mul_inv_pow f hcR k, norm_mul] at hI
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at hI
  have hpi : 0 < 2 * π := by positivity
  rw [le_div_iff₀ (pow_pos hρ _)]
  have := (mul_le_mul_iff_right₀ hpi).mp (by
    calc 2 * π * ‖f.coeff k‖ ≤ 2 * π * R * (M / (R - ‖c‖) ^ (k + 1)) := hI
      _ = 2 * π * (M * R / (R - ‖c‖) ^ (k + 1)) := by ring)
  rwa [le_div_iff₀ (pow_pos hρ _)] at this

/-! ## A Schur test on `ℓ_p^n` -/

/-- **Schur test.** For a nonnegative real matrix with row sums `≤ r` and column sums `≤ c`,
`‖T x‖_p^p ≤ r^{p-1} c ‖x‖_p^p`. -/
theorem schur_sum_rpow_le {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i j, 0 ≤ T i j)
    {r c p : ℝ} (hp : 1 ≤ p) (hr0 : 0 ≤ r) (hr : ∀ i, ∑ j, T i j ≤ r) (hc : ∀ j, ∑ i, T i j ≤ c)
    (x : Fin n → ℂ) :
    ∑ i, ‖(T.map ((↑) : ℝ → ℂ)).mulVec x i‖ ^ p ≤ r ^ (p - 1) * c * ∑ j, ‖x j‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hrow : ∀ i, ‖(T.map ((↑) : ℝ → ℂ)).mulVec x i‖ ^ p
      ≤ r ^ (p - 1) * ∑ j, T i j * ‖x j‖ ^ p := by
    intro i
    have h1 : ‖(T.map ((↑) : ℝ → ℂ)).mulVec x i‖ ≤ ∑ j, T i j * ‖x j‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hT i j)]
    have h2 := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp (fun j => T i j)
      (fun j => ‖x j‖) (fun j => hT i j) (fun j => norm_nonneg _)
    have hs0 : 0 ≤ ∑ j, T i j := Finset.sum_nonneg fun j _ => hT i j
    have hw0 : 0 ≤ ∑ j, T i j * ‖x j‖ ^ p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (Real.rpow_nonneg (norm_nonneg _) _)
    have h3 : (∑ j, T i j * ‖x j‖) ^ p ≤ (∑ j, T i j) ^ (p - 1) * ∑ j, T i j * ‖x j‖ ^ p := by
      have := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (norm_nonneg _))
        h2 hp0.le
      rw [Real.mul_rpow (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hw0 _), ← Real.rpow_mul hs0,
        ← Real.rpow_mul hw0, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
        show (1 - p⁻¹) * p = p - 1 by field_simp] at this
      exact this
    calc ‖(T.map ((↑) : ℝ → ℂ)).mulVec x i‖ ^ p ≤ (∑ j, T i j * ‖x j‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
      _ ≤ _ := h3
      _ ≤ r ^ (p - 1) * ∑ j, T i j * ‖x j‖ ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0 (hr i) (by linarith)) hw0
  calc ∑ i, ‖(T.map ((↑) : ℝ → ℂ)).mulVec x i‖ ^ p
      ≤ ∑ i, r ^ (p - 1) * ∑ j, T i j * ‖x j‖ ^ p := Finset.sum_le_sum fun i _ => hrow i
    _ = r ^ (p - 1) * ∑ j, (∑ i, T i j) * ‖x j‖ ^ p := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ r ^ (p - 1) * ∑ j, c * ‖x j‖ ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hc j) (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg hr0 _)
    _ = r ^ (p - 1) * c * ∑ j, ‖x j‖ ^ p := by rw [← Finset.mul_sum, mul_assoc]

/-- From the `p`-th power form to the norm form. -/
theorem lpN_le_of_sum_rpow_le {ι : Type} [Fintype ι] {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    {y x : ι → ℂ} (h : ∑ j, ‖y j‖ ^ p ≤ K ^ p * ∑ j, ‖x j‖ ^ p) : lpN p y ≤ K * lpN p x := by
  have hx0 : 0 ≤ ∑ j, ‖x j‖ ^ p := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  unfold lpN
  calc (∑ j, ‖y j‖ ^ p) ^ (1 / p) ≤ (K ^ p * ∑ j, ‖x j‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) h
          (by positivity)
    _ = K * (∑ j, ‖x j‖ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK _) hx0, ← Real.rpow_mul hK, mul_one_div_cancel hp.ne',
          Real.rpow_one]

/-- From the norm form to the `p`-th power form. -/
theorem sum_rpow_le_of_lpN_le {ι : Type} [Fintype ι] {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    {y x : ι → ℂ} (h : lpN p y ≤ K * lpN p x) : ∑ j, ‖y j‖ ^ p ≤ K ^ p * ∑ j, ‖x j‖ ^ p := by
  have hS : ∀ z : ι → ℂ, lpN p z ^ p = ∑ j, ‖z j‖ ^ p := fun z => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp.ne']
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp.le
  rwa [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow

/-! ## Powers of `U_n` -/

/-- The real matrix `U_n` (ones strictly above the diagonal). -/
def upperR (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i < j then 1 else 0

theorem upperOnes_eq_map (n : ℕ) : upperOnes n = (upperR n).map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [upperOnes, ofRealMatrix, upperR]

theorem upperOnes_pow_eq_map (n k : ℕ) :
    upperOnes n ^ k = ((upperR n) ^ k).map ((↑) : ℝ → ℂ) := by
  rw [upperOnes_eq_map]
  have := map_pow (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _) (upperR n) k
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
  have e : (⇑Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) :=
    funext fun r => Complex.ofRealHom_eq_coe r
  rw [e] at this
  exact this.symm

theorem upperR_pow_nonneg (n k : ℕ) (i j : Fin n) : 0 ≤ ((upperR n) ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) ?_
    simp only [upperR, Matrix.of_apply]; split_ifs <;> norm_num

/-- Hockey stick: `∑_{m < j} C(m, k) = C(j, k + 1)`. -/
theorem sum_range_choose_eq (j k : ℕ) : ∑ m ∈ Finset.range j, m.choose k = j.choose (k + 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] {n j : ℕ} (hj : j ≤ n) (g : ℕ → M) :
    ∑ m ∈ Finset.range n, (if m < j then g m else 0) = ∑ m ∈ Finset.range j, g m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Column sums of `U_n^k`: `∑_i (U_n^k)_{ij} = C(j, k)`. -/
theorem upperR_pow_col_sum (n k : ℕ) (j : Fin n) :
    ∑ i, ((upperR n) ^ k) i j = ((j : ℕ).choose k : ℝ) := by
  induction k generalizing j with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ih]
    simp only [upperR, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    have h1 : ∑ l : Fin n, (if l < j then (((l : ℕ).choose k : ℕ) : ℝ) else 0)
        = ∑ m ∈ Finset.range n, (if m < (j : ℕ) then ((m.choose k : ℕ) : ℝ) else 0) := by
      simp only [Fin.lt_def]
      exact Fin.sum_univ_eq_sum_range (fun m => if m < (j : ℕ) then ((m.choose k : ℕ) : ℝ) else 0) n
    rw [h1, sum_range_ite_lt j.isLt.le, ← Nat.cast_sum, sum_range_choose_eq]

/-- Row sums of `U_n^k`: `∑_j (U_n^k)_{ij} = C(n - 1 - i, k)`. -/
theorem upperR_pow_row_sum (n k : ℕ) (i : Fin n) :
    ∑ j, ((upperR n) ^ k) i j = ((n - 1 - (i : ℕ)).choose k : ℝ) := by
  induction k generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]
    simp only [upperR, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have h1 : ∑ l : Fin n, (if i < l then (((n - 1 - (l : ℕ)).choose k : ℕ) : ℝ) else 0)
        = ∑ m ∈ Finset.range n,
            (if (i : ℕ) < m then (((n - 1 - m).choose k : ℕ) : ℝ) else 0) := by
      simp only [Fin.lt_def]
      exact Fin.sum_univ_eq_sum_range (fun m => if (i : ℕ) < m then
        (((n - 1 - m).choose k : ℕ) : ℝ) else 0) n
    rw [h1, ← Finset.sum_range_reflect]
    have h2 : ∀ m ∈ Finset.range n,
        (if (i : ℕ) < n - 1 - m then (((n - 1 - (n - 1 - m)).choose k : ℕ) : ℝ) else 0)
          = if m < n - 1 - (i : ℕ) then ((m.choose k : ℕ) : ℝ) else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have : n - 1 - (n - 1 - m) = m := by omega
      rw [this]
      congr 1
      apply propext; omega
    rw [Finset.sum_congr rfl h2, sum_range_ite_lt (by omega), ← Nat.cast_sum, sum_range_choose_eq]

/-- `‖U_n^k‖_{p→p} ≤ C(n - 1, k)`. -/
theorem lpN_upperOnes_pow_le {p : ℝ} (hp : 1 ≤ p) (n k : ℕ) (x : Fin n → ℂ) :
    lpN p ((upperOnes n ^ k).mulVec x) ≤ ((n - 1).choose k : ℝ) * lpN p x := by
  have hp0 : 0 < p := by linarith
  set C : ℝ := ((n - 1).choose k : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  refine lpN_le_of_sum_rpow_le hp0 hC0 ?_
  rw [upperOnes_pow_eq_map]
  have h := schur_sum_rpow_le _ (upperR_pow_nonneg n k) (c := C) hp hC0
    (fun i => by
      rw [upperR_pow_row_sum, hC]
      exact_mod_cast Nat.choose_le_choose k (show n - 1 - (i : ℕ) ≤ n - 1 by omega))
    (fun j => by
      rw [upperR_pow_col_sum, hC]
      exact_mod_cast Nat.choose_le_choose k (show (j : ℕ) ≤ n - 1 by have := j.isLt; omega)) x
  rcases eq_or_lt_of_le hC0 with h0 | h0
  · rw [← h0] at h ⊢
    rw [Real.zero_rpow hp0.ne']
    simpa using h
  · rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne'] at h
    exact h

/-! ## The `ℓ_p` bound from a circle inside `W_p(U_n)` -/

theorem lpN_finset_sum_le {ι κ : Type} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (s : Finset κ)
    (v : κ → ι → ℂ) : lpN p (∑ k ∈ s, v k) ≤ ∑ k ∈ s, lpN p (v k) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [lpN, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lpN_add_le hp _ _).trans (add_le_add le_rfl ih)

/-- `∑_{k < D} C(m, k) t^k ≤ (1 + t)^m` for `t ≥ 0`. -/
theorem sum_range_choose_mul_pow_le (m D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ Finset.range D, (m.choose k : ℝ) * t ^ k ≤ (1 + t) ^ m := by
  have h1 : ∑ k ∈ Finset.range D, (m.choose k : ℝ) * t ^ k
      ≤ ∑ k ∈ Finset.range (D + (m + 1)), (m.choose k : ℝ) * t ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun k _ _ => by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [add_comm D, Finset.sum_range_add, add_comm (1 : ℝ) t, add_pow]
  have h3 : ∑ k ∈ Finset.range D, ((m.choose (m + 1 + k) : ℕ) : ℝ) * t ^ (m + 1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_comm]

/-- **Circle criterion.** If the circle `|z - c| = R` with `|c| < R` lies in `W_p(U_n)`, then
`‖f(U_n)‖_{p→p} ≤ R/(R - |c|) · (1 + 1/(R - |c|))^{n-1} · sup_{W_p(U_n)} |f|` for every polynomial
`f` (Cauchy estimates for the Taylor coefficients at `0` and `‖U_n^k‖_{p→p} ≤ C(n-1, k)`). -/
theorem upperOnes_hasWBoundFor_of_sphere {p : ℝ} (hp : 1 < p) {n : ℕ} {c : ℂ} {R : ℝ}
    (hcR : ‖c‖ < R) (hS : sphere c R ⊆ spatialRangeN p (upperOnes n)) :
    HasWBoundFor p (upperOnes n) (R / (R - ‖c‖) * (1 + 1 / (R - ‖c‖)) ^ (n - 1)) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have hR : 0 < R := (norm_nonneg c).trans_lt hcR
  set ρ := R - ‖c‖ with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hK0 : 0 ≤ R / ρ * (1 + 1 / ρ) ^ (n - 1) := by positivity
  refine sum_rpow_le_of_lpN_le hp0 (mul_nonneg hK0 hM0) ?_
  have hcoef : ∀ k, ‖f.coeff k‖ ≤ M * R / ρ ^ (k + 1) :=
    norm_coeff_le_of_sphere f hcR (fun z hz => hM z (hS hz))
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
  refine (lpN_finset_sum_le hp.le _ _).trans ?_
  calc ∑ k ∈ Finset.range (f.natDegree + 1), lpN p ((f.coeff k • upperOnes n ^ k).mulVec x)
      ≤ ∑ k ∈ Finset.range (f.natDegree + 1),
          M * R / ρ ^ (k + 1) * (((n - 1).choose k : ℝ) * lpN p x) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.smul_mulVec, lpN_smul hp.le]
        exact mul_le_mul (hcoef k) (lpN_upperOnes_pow_le hp.le n k x) (lpN_nonneg _ _)
          (by positivity)
    _ = M * R / ρ * lpN p x *
          ∑ k ∈ Finset.range (f.natDegree + 1), ((n - 1).choose k : ℝ) * (1 / ρ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ, one_div_pow]
        field_simp
    _ ≤ M * R / ρ * lpN p x * (1 + 1 / ρ) ^ (n - 1) := by
        have : 0 ≤ M * R / ρ * lpN p x := by
          have := lpN_nonneg p x
          positivity
        exact mul_le_mul_of_nonneg_left (sum_range_choose_mul_pow_le _ _ (by positivity)) this
    _ = R / ρ * (1 + 1 / ρ) ^ (n - 1) * M * lpN p x := by ring

/-! ## Two-block vectors: circles inside `W_p(U_n)` -/

/-- The two-block vector `(c₁, …, c₁, c₂ e^{iφ}, …, c₂ e^{iφ})`, blocks of lengths `N₁, N₂`. -/
def blockVec (N₁ N₂ : ℕ) (c₁ c₂ φ : ℝ) : Fin (N₁ + N₂) → ℂ :=
  fun j => if (j : ℕ) < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)

theorem sum_fin_add_split {M : Type*} [AddCommMonoid M] (N₁ N₂ : ℕ) (g : ℕ → M) :
    ∑ j : Fin (N₁ + N₂), g j = ∑ j ∈ Finset.range N₁, g j + ∑ m ∈ Finset.range N₂, g (N₁ + m) := by
  rw [Fin.sum_univ_eq_sum_range g, Finset.sum_range_add]

theorem sum_range_lt_const (N a : ℕ) (v : ℂ) :
    ∑ m ∈ Finset.range N, (if a < m then v else 0) = ((N - (a + 1) : ℕ) : ℂ) * v := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.range N).filter (fun m => a < m) = Finset.Ico (a + 1) N := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]

theorem blockVec_sum_rpow {p : ℝ} (N₁ N₂ : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (φ : ℝ) : ∑ j, ‖blockVec N₁ N₂ c₁ c₂ φ j‖ ^ p = N₁ * c₁ ^ p + N₂ * c₂ ^ p := by
  refine (sum_fin_add_split N₁ N₂
    (fun m : ℕ => ‖(if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I))‖ ^ p)).trans ?_
  have e1 : ∀ m ∈ Finset.range N₁,
      ‖(if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I))‖ ^ p = c₁ ^ p := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [ite_eq_left hm, Complex.norm_real, Real.norm_of_nonneg hc₁]
  have e2 : ∀ m ∈ Finset.range N₂,
      ‖(if N₁ + m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I))‖ ^ p = c₂ ^ p := by
    intro m _
    rw [ite_eq_right (by omega), norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₂,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem upperOnes_mulVec_apply {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    (upperOnes n).mulVec x j = ∑ k : Fin n, if (j : ℕ) < k then x k else 0 := by
  simp only [upperOnes, ofRealMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.lt_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem mulVec_blockVec_of_lt (N₁ N₂ : ℕ) (c₁ c₂ φ : ℝ) (j : Fin (N₁ + N₂)) (hj : (j : ℕ) < N₁) :
    (upperOnes (N₁ + N₂)).mulVec (blockVec N₁ N₂ c₁ c₂ φ) j
      = ((N₁ - ((j : ℕ) + 1) : ℕ) : ℂ) * c₁ + (N₂ : ℂ) * ((c₂ : ℂ) * exp (φ * I)) := by
  rw [upperOnes_mulVec_apply]
  refine (sum_fin_add_split N₁ N₂ (fun m : ℕ => if (j : ℕ) < m then
    (if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0)).trans ?_
  have e1 : ∀ m ∈ Finset.range N₁, (if (j : ℕ) < m then
      (if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0)
        = if (j : ℕ) < m then (c₁ : ℂ) else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp [hm]
  have e2 : ∀ m ∈ Finset.range N₂, (if (j : ℕ) < N₁ + m then
      (if N₁ + m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0)
        = (c₂ : ℂ) * exp (φ * I) := by
    intro m _
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sum_range_lt_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem mulVec_blockVec_of_ge (N₁ N₂ : ℕ) (c₁ c₂ φ : ℝ) (j : Fin (N₁ + N₂)) (hj : N₁ ≤ (j : ℕ)) :
    (upperOnes (N₁ + N₂)).mulVec (blockVec N₁ N₂ c₁ c₂ φ) j
      = ((N₁ + N₂ - ((j : ℕ) + 1) : ℕ) : ℂ) * ((c₂ : ℂ) * exp (φ * I)) := by
  rw [upperOnes_mulVec_apply]
  refine (sum_fin_add_split N₁ N₂ (fun m : ℕ => if (j : ℕ) < m then
    (if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0)).trans ?_
  have e1 : ∀ m ∈ Finset.range N₁, (if (j : ℕ) < m then
      (if m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0) = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [ite_eq_right (by omega)]
  have e2 : ∀ m ∈ Finset.range N₂, (if (j : ℕ) < N₁ + m then
      (if N₁ + m < N₁ then (c₁ : ℂ) else (c₂ : ℂ) * exp (φ * I)) else 0)
        = if (j : ℕ) - N₁ < m then (c₂ : ℂ) * exp (φ * I) else 0 := by
    intro m _
    by_cases h : (j : ℕ) < N₁ + m
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sum_range_lt_const, Finset.sum_const_zero,
    zero_add, show N₂ - ((j : ℕ) - N₁ + 1) = N₁ + N₂ - ((j : ℕ) + 1) by omega]

/-- **The pairing of a two-block vector.** With `A = c₁^p C(N₁,2) + c₂^p C(N₂,2)` and
`R = N₁ N₂ c₁^{p-1} c₂`, `⟨U x, J x⟩ = A + R e^{iφ}`. -/
theorem pairingN_blockVec (p : ℝ) (N₁ N₂ : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (φ : ℝ) :
    pairingN p (upperOnes (N₁ + N₂)) (blockVec N₁ N₂ c₁ c₂ φ)
      = ((c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) : ℝ) : ℂ)
        + ((N₁ * N₂ * c₁ ^ (p - 1) * c₂ : ℝ) : ℂ) * exp (φ * I) := by
  set e : ℂ := exp (φ * I) with he
  have hee : e * starRingEnd ℂ e = 1 := by
    rw [he, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hp1 : c₁ * c₁ ^ (p - 2) = c₁ ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hc₁.ne']; ring_nf
  have hp1' : c₁ * c₁ ^ (p - 1) = c₁ ^ p := by
    rw [mul_comm, ← Real.rpow_add_one hc₁.ne']; ring_nf
  have hp2 : c₂ * (c₂ * c₂ ^ (p - 2)) = c₂ ^ p := by
    rw [← mul_assoc, ← sq, mul_comm, ← Real.rpow_natCast, ← Real.rpow_add hc₂]; norm_num
  -- the summand as a function of the index
  set g : ℕ → ℂ := fun m => if m < N₁ then
      ((N₁ - (m + 1) : ℕ) : ℂ) * ((c₁ ^ p : ℝ) : ℂ) + (N₂ : ℂ) * ((c₁ ^ (p - 1) * c₂ : ℝ) : ℂ) * e
    else ((N₁ + N₂ - (m + 1) : ℕ) : ℂ) * ((c₂ ^ p : ℝ) : ℂ) with hg
  have hterm : ∀ j : Fin (N₁ + N₂),
      (upperOnes (N₁ + N₂)).mulVec (blockVec N₁ N₂ c₁ c₂ φ) j
        * starRingEnd ℂ (blockVec N₁ N₂ c₁ c₂ φ j)
        * ((‖blockVec N₁ N₂ c₁ c₂ φ j‖ ^ (p - 2) : ℝ) : ℂ) = g j := by
    intro j
    by_cases hj : (j : ℕ) < N₁
    · rw [mulVec_blockVec_of_lt _ _ _ _ _ _ hj]
      simp only [blockVec, ite_eq_left hj, hg, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hc₁.le]
      rw [← hp1', ← hp1]
      push_cast
      ring
    · rw [mulVec_blockVec_of_ge _ _ _ _ _ _ (by omega)]
      simp only [blockVec, ite_eq_right hj, hg, map_mul, Complex.conj_ofReal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hc₂.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [← hp2]
      push_cast
      rw [← he]
      linear_combination (((N₁ + N₂ - ((j : ℕ) + 1) : ℕ) : ℂ) * (c₂ : ℂ) * (c₂ : ℂ)
        * ((c₂ ^ (p - 2) : ℝ) : ℂ)) * hee
  unfold pairingN
  rw [Finset.sum_congr rfl fun j _ => hterm j, sum_fin_add_split]
  have e1 : ∀ m ∈ Finset.range N₁, g m = ((N₁ - (m + 1) : ℕ) : ℂ) * ((c₁ ^ p : ℝ) : ℂ)
      + (N₂ : ℂ) * ((c₁ ^ (p - 1) * c₂ : ℝ) : ℂ) * e := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [hg, ite_eq_left hm]
  have e2 : ∀ m ∈ Finset.range N₂, g (N₁ + m) = ((N₂ - (m + 1) : ℕ) : ℂ) * ((c₂ ^ p : ℝ) : ℂ) := by
    intro m _
    simp only [hg, ite_eq_right (show ¬ N₁ + m < N₁ by omega)]
    rw [show N₁ + N₂ - (N₁ + m + 1) = N₂ - (m + 1) by omega]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib,
    ← Finset.sum_mul (s := Finset.range N₁), ← Finset.sum_mul (s := Finset.range N₂),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgauss : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((N - (m + 1) : ℕ) : ℂ) = ((N.choose 2 : ℕ) : ℂ) := by
    intro N
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.sum_range_reflect, Nat.choose_two_right, ← Finset.sum_range_id]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    omega
  rw [hgauss, hgauss]
  push_cast
  ring

theorem block_mem_spatialRangeN {p : ℝ} (N₁ N₂ : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnorm : N₁ * c₁ ^ p + N₂ * c₂ ^ p = 1) (φ : ℝ) :
    ((c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) : ℝ) : ℂ)
        + ((N₁ * N₂ * c₁ ^ (p - 1) * c₂ : ℝ) : ℂ) * exp (φ * I)
      ∈ spatialRangeN p (upperOnes (N₁ + N₂)) :=
  ⟨blockVec N₁ N₂ c₁ c₂ φ, by rw [blockVec_sum_rpow N₁ N₂ hc₁.le hc₂.le]; exact hnorm,
    (pairingN_blockVec p N₁ N₂ hc₁ hc₂ φ).symm⟩

/-- **A circle inside `W_p(U_{N₁+N₂})`**: the whole circle `|z - A| = R` (notation of
`pairingN_blockVec`) consists of values of the two-block vectors. -/
theorem sphere_subset_spatialRangeN {p : ℝ} (N₁ N₂ : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnorm : N₁ * c₁ ^ p + N₂ * c₂ ^ p = 1) :
    sphere (((c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) : ℝ) : ℂ))
        (N₁ * N₂ * c₁ ^ (p - 1) * c₂) ⊆ spatialRangeN p (upperOnes (N₁ + N₂)) := by
  intro z hz
  have hR := mem_sphere_iff_norm.mp hz
  have h := block_mem_spatialRangeN N₁ N₂ hc₁ hc₂ hnorm
    (arg (z - ((c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) : ℝ) : ℂ)))
  rw [← hR, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel] at h
  exact h

/-- **Uniform `ℓ_p` bound for `U_{N₁+N₂}` from two blocks.** If the circle of
`pairingN_blockVec` surrounds `0` (`A < R`), then
`‖f(U)‖_{p→p} ≤ R/(R - A) (1 + 1/(R - A))^{N₁+N₂-1} sup_{W_p(U)} |f|`. -/
theorem upperOnes_hasWBoundFor_of_blocks {p : ℝ} (hp : 1 < p) (N₁ N₂ : ℕ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hnorm : N₁ * c₁ ^ p + N₂ * c₂ ^ p = 1)
    (hAR : c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) < N₁ * N₂ * c₁ ^ (p - 1) * c₂) :
    HasWBoundFor p (upperOnes (N₁ + N₂))
      (N₁ * N₂ * c₁ ^ (p - 1) * c₂ /
          (N₁ * N₂ * c₁ ^ (p - 1) * c₂ - (c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ)))
        * (1 + 1 / (N₁ * N₂ * c₁ ^ (p - 1) * c₂
            - (c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ)))) ^ (N₁ + N₂ - 1)) := by
  have hA0 : 0 ≤ c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) := by
    have := Real.rpow_nonneg hc₁.le p
    have := Real.rpow_nonneg hc₂.le p
    positivity
  have hnc : ‖(((c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) : ℝ) : ℂ))‖
      = c₁ ^ p * (N₁.choose 2 : ℝ) + c₂ ^ p * (N₂.choose 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hA0]
  have h := upperOnes_hasWBoundFor_of_sphere hp (by rw [hnc]; exact hAR)
    (sphere_subset_spatialRangeN N₁ N₂ hc₁ hc₂ hnorm)
  rwa [hnc] at h

/-! ## Uniform bound for even `n` and failure of the lower growth -/

theorem hasWBoundFor_mono {p : ℝ} (hp : 0 < p) {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} {K K' : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K') (h : HasWBoundFor p T K) :
    HasWBoundFor p T K' := by
  intro f M hM0 hM x
  refine (h f M hM0 hM x).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _))
  exact Real.rpow_le_rpow (mul_nonneg hK hM0) (mul_le_mul_of_nonneg_right hKK hM0) hp.le

/-- `κ_p = (1 - 1/p)^{1-1/p} (1/p)^{1/p} > 1/2` for `p ≠ 2` (strict weighted AM–GM). -/
theorem half_lt_kappa {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) : 1 / 2 < kappa p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := 1 / p with ha
  set b : ℝ := 1 - 1 / p with hb
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one hp0]; exact hp
  have hb0 : 0 < b := by rw [hb]; linarith
  have hab : a ≠ b := by
    intro h
    apply hp2
    have : 1 / p = 1 / 2 := by rw [ha, hb] at h; linarith
    have := congrArg (fun t => 1 / t) this
    simpa using this
  have key := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ ![b, a]
    ![1 / b, 1 / a] (by intro i _; fin_cases i <;> simp [ha0, hb0])
    (by simp [Fin.sum_univ_two, hb, ha]) (by intro i _; fin_cases i <;> simp [ha0.le, hb0.le])).mpr
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h
      apply hab
      have := congrArg (fun t => 1 / t) h
      simpa using this.symm⟩
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rw [mul_one_div_cancel hb0.ne', mul_one_div_cancel ha0.ne', Real.div_rpow zero_le_one hb0.le,
    Real.div_rpow zero_le_one ha0.le, Real.one_rpow, Real.one_rpow] at key
  have hk : kappa p = b ^ b * a ^ a := by simp [kappa, ha, hb]
  have hpos : 0 < b ^ b * a ^ a := mul_pos (Real.rpow_pos_of_pos hb0 _) (Real.rpow_pos_of_pos ha0 _)
  rw [hk]
  rw [div_mul_div_comm, one_mul, div_lt_iff₀ hpos] at key
  linarith

/-- **Uniform bound for `U_{2N}`.** For `1 < p < ∞` with `κ_p > 1/2` (i.e. `p ≠ 2`) and all `N ≥ 1`,
`‖f(U_{2N})‖_{p→p} ≤ κ_p/δ · e^{2/δ} · sup_{W_p(U_{2N})} |f|`, `δ = κ_p - 1/2`: the constant does
not depend on `N`. Proof: two blocks of length `N` with masses `1 - 1/p` and `1/p` give the circle
`|z - (N-1)/2| = N κ_p` inside `W_p(U_{2N})`. -/
theorem upperOnes_even_hasWBoundFor {p : ℝ} (hp : 1 < p) (hκ : 1 / 2 < kappa p) (N : ℕ)
    (hN : 1 ≤ N) :
    HasWBoundFor p (upperOnes (N + N))
      (kappa p / (kappa p - 1 / 2) * Real.exp (2 / (kappa p - 1 / 2))) := by
  have hp0 : 0 < p := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set u : ℝ := 1 - 1 / p with hu
  set v : ℝ := 1 / p with hv
  have hu' : u = 1 - 1 / p := by rw [hu, hv]
  have hv0 : 0 < v := by positivity
  have hu0 : 0 < u := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    rw [hu]; linarith
  set c₁ : ℝ := (u / N) ^ (1 / p) with hc₁
  set c₂ : ℝ := (v / N) ^ (1 / p) with hc₂
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hu0 hN0) _
  have hc₂0 : 0 < c₂ := Real.rpow_pos_of_pos (div_pos hv0 hN0) _
  have hc₁p : c₁ ^ p = u / N := by
    rw [hc₁, ← Real.rpow_mul (div_pos hu0 hN0).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hc₂p : c₂ ^ p = v / N := by
    rw [hc₂, ← Real.rpow_mul (div_pos hv0 hN0).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hnorm : (N : ℝ) * c₁ ^ p + N * c₂ ^ p = 1 := by
    rw [hc₁p, hc₂p, hu, hv]; field_simp; ring
  have hR : (N : ℝ) * N * c₁ ^ (p - 1) * c₂ = N * kappa p := by
    have h1 : c₁ ^ (p - 1) = u ^ u / (N : ℝ) ^ u := by
      rw [hc₁, ← Real.rpow_mul (div_pos hu0 hN0).le, Real.div_rpow hu0.le hN0.le,
        show 1 / p * (p - 1) = u by rw [hu']; field_simp]
    have h2 : c₂ = v ^ v / (N : ℝ) ^ v := by
      rw [hc₂, Real.div_rpow hv0.le hN0.le]
    have h3 : (N : ℝ) ^ u * (N : ℝ) ^ v = N := by
      rw [← Real.rpow_add hN0, show u + v = 1 by rw [hu, hv]; ring, Real.rpow_one]
    have hk : kappa p = u ^ u * v ^ v := by simp [kappa, hu, hv]
    rw [h1, h2, hk]
    have hNu : 0 < (N : ℝ) ^ u := Real.rpow_pos_of_pos hN0 _
    have hNv : 0 < (N : ℝ) ^ v := Real.rpow_pos_of_pos hN0 _
    field_simp
    exact h3.symm
  have hA : c₁ ^ p * (N.choose 2 : ℝ) + c₂ ^ p * (N.choose 2 : ℝ) = (N - 1) / 2 := by
    rw [hc₁p, hc₂p, Nat.cast_choose_two, hu, hv]
    field_simp
    ring
  set δ := kappa p - 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hρ : N * kappa p - (N - 1) / 2 = N * δ + 1 / 2 := by rw [hδ]; ring
  have hAR : c₁ ^ p * (N.choose 2 : ℝ) + c₂ ^ p * (N.choose 2 : ℝ)
      < N * N * c₁ ^ (p - 1) * c₂ := by
    rw [hA, hR]; nlinarith
  have h := upperOnes_hasWBoundFor_of_blocks hp N N hc₁0 hc₂0 hnorm hAR
  rw [hA, hR, hρ] at h
  have hρ0 : 0 < (N : ℝ) * δ + 1 / 2 := by positivity
  refine hasWBoundFor_mono hp0 (by positivity) ?_ h
  have hk0 : 0 < kappa p := by linarith
  -- `R/ρ ≤ κ/δ`
  have h1 : (N : ℝ) * kappa p / (N * δ + 1 / 2) ≤ kappa p / δ := by
    rw [div_le_div_iff₀ hρ0 hδ0]; nlinarith
  -- `(1 + 1/ρ)^{2N-1} ≤ e^{2/δ}`
  have h2 : (1 + 1 / ((N : ℝ) * δ + 1 / 2)) ^ (N + N - 1) ≤ Real.exp (2 / δ) := by
    have e1 : 1 + 1 / ((N : ℝ) * δ + 1 / 2) ≤ Real.exp (1 / ((N : ℝ) * δ + 1 / 2)) := by
      have := Real.add_one_le_exp (1 / ((N : ℝ) * δ + 1 / 2)); linarith
    calc (1 + 1 / ((N : ℝ) * δ + 1 / 2)) ^ (N + N - 1)
        ≤ Real.exp (1 / ((N : ℝ) * δ + 1 / 2)) ^ (N + N - 1) :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = Real.exp (((N + N - 1 : ℕ) : ℝ) * (1 / ((N : ℝ) * δ + 1 / 2))) := by
          rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 / δ) := by
          apply Real.exp_le_exp.mpr
          have hc : ((N + N - 1 : ℕ) : ℝ) = 2 * N - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hc, mul_one_div, div_le_div_iff₀ hρ0 hδ0]
          nlinarith
  calc (N : ℝ) * kappa p / (N * δ + 1 / 2) * (1 + 1 / (N * δ + 1 / 2)) ^ (N + N - 1)
      ≤ kappa p / δ * Real.exp (2 / δ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The exponent `|1/p - 1/2|` is not sharp for `U_n`.** For `1 < p < ∞`, `p ≠ 2`, there is no
`c > 0` such that every admissible constant `K` in `‖f(U_n)‖_{p→p} ≤ K sup_{W_p(U_n)} |f|` satisfies
`K ≥ c n^{|1/p - 1/2|}` for all `n ≥ 1`: along even `n` the optimal constant stays bounded
(`upperOnes_even_hasWBoundFor`). Contrast with the truncated shift, where the two-sided growth
`n^{|1/p-1/2|}` holds. -/
theorem upperOnes_not_lower_growth {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ¬ ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (upperOnes n) K →
      c * (n : ℝ) ^ |1 / p - 1 / 2| ≤ K := by
  rintro ⟨c, hc, h⟩
  have hκ := half_lt_kappa hp hp2
  set δ := kappa p - 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set K₀ := kappa p / δ * Real.exp (2 / δ) with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 < kappa p := by linarith
    positivity
  set α := |1 / p - 1 / 2| with hα
  have hα0 : 0 < α := by
    rw [hα, abs_pos, sub_ne_zero]
    intro h'
    apply hp2
    have hp0 : 0 < p := by linarith
    field_simp at h'
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((K₀ / c + 1) ^ (1 / α) + 1)
  have hX0 : 0 ≤ (K₀ / c + 1) ^ (1 / α) := Real.rpow_nonneg (by positivity) _
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hb := h (N + N) (by omega) K₀ hK₀0 (upperOnes_even_hasWBoundFor hp hκ N hN1)
  have hgrow : K₀ / c + 1 ≤ ((N + N : ℕ) : ℝ) ^ α := by
    calc K₀ / c + 1 = ((K₀ / c + 1) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      _ ≤ ((N + N : ℕ) : ℝ) ^ α := by
          refine Real.rpow_le_rpow hX0 ?_ hα0.le
          push_cast; linarith
  have : K₀ + c ≤ K₀ := by
    calc K₀ + c = c * (K₀ / c + 1) := by field_simp
      _ ≤ c * ((N + N : ℕ) : ℝ) ^ α := mul_le_mul_of_nonneg_left hgrow hc.le
      _ ≤ K₀ := hb
  linarith

end

end OperatorTheoryNotes.UpperOnesGrowthSharp
