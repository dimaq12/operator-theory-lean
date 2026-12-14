import Mathlib
import OperatorTheoryNotes.ComplexShiftSharpEulerBound
import OperatorTheoryNotes.LpWeightedCrouzeixTransfer

/-!
# The truncated shift on `ℓ_p^n`: constant `(cos (π/(n+1)))^{-(n-1)} n^{|1/p-1/2|}`

For the truncated shift `S_n` on `ℓ_p^n` (`1 < p < ∞`, `n ≥ 2`) and every polynomial `f`,
`‖f(S_n)‖_{p→p} ≤ (cos (π/(n+1)))^{-(n-1)} n^{|1/p-1/2|} sup_{W_p(S_n)} |f|`
(`truncShift_hasWBoundFor_cos`), and `(cos (π/(n+1)))^{-(n-1)} → 1`
(`tendsto_cos_inv_pow_one`).  V. Müller and Yu. Tomilov (arXiv:2606.22693v1, Prop. 4.16) prove
`c n^{|1/p-1/2|} ≤ C^W(S_n) ≤ e n^{|1/p-1/2|}`; the upper constant `e` is replaced here by
`1 + O(1/n)`.  Together with the matching lower bound `(1 - o(1)) n^{|1/p-1/2|}` obtained from
Kahane's ultraflat polynomials (J.-P. Kahane, *Bull. London Math. Soc.* 12 (1980), 321--342;
paper-level only, not formalized here) this gives `n^{-|1/p-1/2|} C^W(S_n) → 1`.

## Proof

* Sine vector.  With `s_j = sin (π (j+1)/(n+1)) > 0` (`sineVec`), `s_{n-1-j} = s_j` and
  `∑_{j<n-1} s_j s_{j+1} = cos (π/(n+1)) ∑_{j<n} s_j²` (`sum_sineVec_mul_succ`).  The unit vector
  `x_j ∝ v̄^j s_j^{2/p}` gives `⟨S_n x, J x⟩ = V v` for every `|v| = 1`, where
  `V = ∑_j s_j^{2/p} s_{j+1}^{2-2/p} / ∑_j s_j²` (`sineValue`, `sineValue_mul_mem_spatialRangeN`).
  Pairing the terms `j ↔ n-2-j` and using `t + t⁻¹ ≥ 2` gives `V ≥ cos (π/(n+1))`
  (`cos_le_sineValue`).  So the circle `|z| = V` lies in `W_p(S_n)`, and the closed disc of
  radius `cos (π/(n+1))` lies in its convex hull (`closedBall_cos_subset_convexHull`).
* Diagonal similarity.  With `ρ = cos (π/(n+1))` and `D = diag(ρ^{-j})`,
  `S_n D = D (ρ S_n)`, `1 ≤ ρ^{-j} ≤ ρ^{-(n-1)}` (`simWeight_one_eq`).
* von Neumann's inequality for the contraction `S_n` scaled to radius `ρ`
  (`ComplexShiftSharpEulerBound.l2_vonNeumann_of_weights_le`) and the maximum principle give
  `‖f(S_n)‖_{2→2} ≤ ρ^{-(n-1)} sup_{|z| = V} |f|` (`l2_bound_of_simWeight_le`).
* `‖B‖_{p→p} ≤ n^{|1/p-1/2|} ‖B‖_{2→2}` (`lp_l2_operator_norm_comparison`).

The bridge `hasWBoundFor_iff_opNorm` restates `HasWBoundFor p T K` as the operator-norm bound
`‖f(T)‖_{ℓ_p → ℓ_p} ≤ K M` for every `M ≥ sup_{W_p(T)} |f|`, the norm being that of the
continuous linear map `lpOp` on `WithLp p (ι → ℂ)`.
-/

open Real Complex Set Polynomial Filter Topology
open scoped ComplexConjugate ENNReal

namespace OperatorTheoryNotes.TruncatedShiftAsymptoticOne

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.WeightedShiftUniformBound
open OperatorTheoryNotes.WeightedShiftSharpGrowth
open OperatorTheoryNotes.ComplexShiftSharpEulerBound

noncomputable section

/-! ## The sine vector -/

/-- `s_j = sin (π (j+1)/(n+1))`. -/
def sineVec (n j : ℕ) : ℝ := Real.sin (((j : ℝ) + 1) * (π / ((n : ℝ) + 1)))

theorem sineVec_pos {n j : ℕ} (hj : j < n) : 0 < sineVec n j := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hjn : (j : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 < n + 1)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc ((j : ℝ) + 1) * (π / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * (π / ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hjn (by positivity)
    _ = π := by field_simp

theorem sineVec_symm {n j : ℕ} (hj : j < n) : sineVec n (n - 1 - j) = sineVec n j := by
  have e : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have h : (((n - 1 - j : ℕ) : ℝ) + 1) * (π / ((n : ℝ) + 1))
      = π - ((j : ℝ) + 1) * (π / ((n : ℝ) + 1)) := by
    rw [e]; field_simp; ring
  rw [sineVec, h, Real.sin_pi_sub]; rfl

/-- `∑_{j<n-1} s_j s_{j+1} = cos (π/(n+1)) ∑_{j<n} s_j²`. -/
theorem sum_sineVec_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), sineVec n j * sineVec n (j + 1)
      = Real.cos (π / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range n, sineVec n j ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set θ := π / (((m + 1 : ℕ) : ℝ) + 1) with hθ
  set S : ℕ → ℝ := fun k => Real.sin ((k : ℝ) * θ) with hS
  have hs : ∀ j, sineVec (m + 1) j = S (j + 1) := fun j => by
    simp only [sineVec, hS, hθ]; push_cast; ring_nf
  have key : ∀ j, S (j + 1) * (S j + S (j + 2)) = 2 * Real.cos θ * S (j + 1) ^ 2 := fun j => by
    have e1 : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have e2 : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    simp only [hS]
    rw [e1, e2, Real.sin_sub, Real.sin_add]
    ring
  have hS0 : S 0 = 0 := by simp [hS]
  have hSend : S (m + 2) = 0 := by
    simp only [hS]
    have : ((m + 2 : ℕ) : ℝ) * θ = π := by
      rw [hθ]; push_cast; field_simp; ring
    rw [this, Real.sin_pi]
  have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (m + 1)) => key j)
  rw [← Finset.mul_sum] at hsum
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_range_succ' (fun j => S (j + 1) * S j), Finset.sum_range_succ
    (fun j => S (j + 1) * S (j + 2)), hS0, hSend] at hsum
  simp only [mul_zero, add_zero] at hsum
  simp_rw [hs]
  have hP : ∑ j ∈ Finset.range m, S (j + 1 + 1) * S (j + 1)
      = ∑ j ∈ Finset.range m, S (j + 1) * S (j + 1 + 1) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hP] at hsum
  have h2 : ∀ j, S (j + 2) = S (j + 1 + 1) := fun j => rfl
  simp only [h2] at hsum
  linarith

/-- `u_j = s_j^{2/p}`. -/
def sinePow (p : ℝ) (n j : ℕ) : ℝ := sineVec n j ^ (2 / p)

/-- `a_j = u_j u_{j+1} u_{j+1}^{p-2} = s_j^{2/p} s_{j+1}^{2-2/p}`. -/
def pairTerm (p : ℝ) (n j : ℕ) : ℝ := sinePow p n j * sinePow p n (j + 1) * sinePow p n (j + 1) ^ (p - 2)

/-- `V = ∑_{j<n-1} a_j / ∑_{j<n} s_j²`, the value of the spatial pairing at the sine vector. -/
def sineValue (p : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (n - 1), pairTerm p n j) / ∑ j ∈ Finset.range n, sineVec n j ^ 2

theorem sinePow_pos {p : ℝ} {n j : ℕ} (hj : j < n) : 0 < sinePow p n j :=
  Real.rpow_pos_of_pos (sineVec_pos hj) _

theorem sinePow_rpow {p : ℝ} (hp : 0 < p) {n j : ℕ} (hj : j < n) :
    sinePow p n j ^ p = sineVec n j ^ 2 := by
  rw [sinePow, ← Real.rpow_mul (sineVec_pos hj).le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]

theorem sum_sineVec_sq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ j ∈ Finset.range n, sineVec n j ^ 2 :=
  Finset.sum_pos (fun j hj => pow_pos (sineVec_pos (Finset.mem_range.1 hj)) 2)
    ⟨0, Finset.mem_range.2 (by omega)⟩

/-- **The circle `|z| = V` lies in `W_p(S_n)`.** -/
theorem sineValue_mul_mem_spatialRangeN {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {v : ℂ}
    (hv : ‖v‖ = 1) : (sineValue p n : ℂ) * v ∈ spatialRangeN p (truncShift n) := by
  rw [← weightedShift_one_eq_truncShift]
  set Ssum := ∑ j ∈ Finset.range n, sineVec n j ^ 2 with hSsum
  have hS0 : 0 < Ssum := sum_sineVec_sq_pos hn
  set c : ℝ := Ssum ^ (-(1 / p)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hS0 _
  have hcp : c ^ p = Ssum⁻¹ := by
    rw [hc, ← Real.rpow_mul hS0.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  have hvv : conj v * v = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  set xN : ℕ → ℂ := fun m => (c : ℂ) * conj v ^ m * (sinePow p n m : ℂ) with hxN
  have hnorm : ∀ m, m < n → ‖xN m‖ = c * sinePow p n m := fun m hm => by
    simp only [hxN, norm_mul, norm_pow, Complex.norm_conj, hv, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg (sinePow_pos hm).le]
  refine ⟨fun m : Fin n => xN m, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun m => ‖xN m‖ ^ p) n]
    calc ∑ m ∈ Finset.range n, ‖xN m‖ ^ p = ∑ m ∈ Finset.range n, c ^ p * sineVec n m ^ 2 :=
          Finset.sum_congr rfl fun m hm => by
            have hm' := Finset.mem_range.1 hm
            rw [hnorm m hm', Real.mul_rpow hc0.le (sinePow_pos hm').le, sinePow_rpow hp hm']
      _ = 1 := by rw [← Finset.mul_sum, hcp, ← hSsum, inv_mul_cancel₀ hS0.ne']
  · rw [pairingN_weightedShift]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [if_pos rfl, zero_mul, add_zero, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _)]
    have hterm : ∀ j ∈ Finset.range k,
        ((1 : ℝ) : ℂ) * xN j * conj (xN (j + 1)) * ((‖xN (j + 1)‖ ^ (p - 2) : ℝ) : ℂ)
          = ((c ^ p : ℝ) : ℂ) * v * (pairTerm p (k + 1) j : ℂ) := by
      intro j hj
      have hj' : j + 1 < k + 1 := by have := Finset.mem_range.1 hj; omega
      rw [hnorm (j + 1) hj', Real.mul_rpow hc0.le (sinePow_pos hj').le]
      simp only [hxN, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_conj]
      have hcc : ((c ^ p : ℝ) : ℂ) = (c : ℂ) * c * ((c ^ (p - 2) : ℝ) : ℂ) := by
        rw [← rpow_sub_two_mul_sq (p := p) hc0]; push_cast; ring
      have hvv' : conj v ^ j * v ^ j = 1 := by rw [← mul_pow, hvv, one_pow]
      rw [hcc, pairTerm, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_one]
      linear_combination ((c : ℂ) * c * ((c ^ (p - 2) : ℝ) : ℂ) * (sinePow p (k + 1) j : ℂ)
        * (sinePow p (k + 1) (j + 1) : ℂ) * ((sinePow p (k + 1) (j + 1) ^ (p - 2) : ℝ) : ℂ) * v)
        * hvv'
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcp, sineValue, Nat.add_sub_cancel, ← hSsum]
    push_cast
    ring

/-- `a + a' ≥ 2 s t` for `a = u w w^{p-2}`, `a' = w u u^{p-2}`, `u = s^{2/p}`, `w = t^{2/p}`. -/
theorem two_mul_le_pair {p s t : ℝ} (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    2 * (s * t) ≤ s ^ (2 / p) * t ^ (2 / p) * (t ^ (2 / p)) ^ (p - 2)
      + t ^ (2 / p) * s ^ (2 / p) * (s ^ (2 / p)) ^ (p - 2) := by
  set u := s ^ (2 / p) with hu
  set w := t ^ (2 / p) with hw
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hw0 : 0 < w := Real.rpow_pos_of_pos ht _
  have hup : u ^ p = s ^ 2 := by
    rw [hu, ← Real.rpow_mul hs.le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]
  have hwp : w ^ p = t ^ 2 := by
    rw [hw, ← Real.rpow_mul ht.le, div_mul_cancel₀ _ hp.ne', Real.rpow_two]
  set X := u * w * w ^ (p - 2)
  set Y := w * u * u ^ (p - 2)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hXY : X * Y = (s * t) ^ 2 := by
    have h1 := rpow_sub_two_mul_sq (p := p) hu0
    have h2 := rpow_sub_two_mul_sq (p := p) hw0
    calc X * Y = (u ^ (p - 2) * u ^ 2) * (w ^ (p - 2) * w ^ 2) := by ring
      _ = (s * t) ^ 2 := by rw [h1, h2, hup, hwp]; ring
  have hsq : (2 * (s * t)) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- **`V ≥ cos (π/(n+1))`.** -/
theorem cos_le_sineValue {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (π / ((n : ℝ) + 1)) ≤ sineValue p n := by
  have hS0 := sum_sineVec_sq_pos (by omega : 1 ≤ n)
  rw [sineValue, le_div_iff₀ hS0, ← sum_sineVec_mul_succ (by omega : 1 ≤ n)]
  have hrefl := Finset.sum_range_reflect (pairTerm p n) (n - 1)
  have hpair : ∀ j ∈ Finset.range (n - 1),
      2 * (sineVec n j * sineVec n (j + 1)) ≤ pairTerm p n j + pairTerm p n (n - 1 - 1 - j) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e1 : n - 1 - 1 - j = n - 1 - (j + 1) := by omega
    have e2 : n - 1 - 1 - j + 1 = n - 1 - j := by omega
    simp only [pairTerm, sinePow]
    rw [e2, e1, sineVec_symm (j := j + 1) (by omega), sineVec_symm (j := j) (by omega)]
    exact two_mul_le_pair hp (sineVec_pos (by omega)) (sineVec_pos (by omega))
  have h2 := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, hrefl, ← Finset.mul_sum] at h2
  linarith

theorem cos_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.cos (π / ((n : ℝ) + 1)) := by
  have h1 : 0 < π / ((n : ℝ) + 1) := by positivity
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

/-- The disc of radius `cos (π/(n+1))` lies in the convex hull of `W_p(S_n)`. -/
theorem closedBall_cos_subset_convexHull {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) :
    Metric.closedBall (0 : ℂ) (Real.cos (π / ((n : ℝ) + 1)))
      ⊆ convexHull ℝ (spatialRangeN p (truncShift n)) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  have hcos0 : 0 < Real.cos (π / ((n : ℝ) + 1)) := cos_pi_div_pos hn
  have hV : Real.cos (π / ((n : ℝ) + 1)) ≤ sineValue p n := cos_le_sineValue hp hn
  have hV0 : 0 < sineValue p n := lt_of_lt_of_le hcos0 hV
  obtain ⟨u, hu, hzu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨1, by simp, by simp⟩
    · refine ⟨z / ‖z‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 hz0)]
      · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
        field_simp
  have ha := sineValue_mul_mem_spatialRangeN hp (by omega : 1 ≤ n) hu
  have hb := sineValue_mul_mem_spatialRangeN hp (by omega : 1 ≤ n) (v := -u) (by rw [norm_neg, hu])
  refine segment_subset_convexHull ha hb ⟨(1 + ‖z‖ / sineValue p n) / 2, (1 - ‖z‖ / sineValue p n) / 2, ?_, ?_, by ring, ?_⟩
  · have : 0 ≤ ‖z‖ / sineValue p n := div_nonneg (norm_nonneg _) hV0.le
    linarith
  · have : ‖z‖ / sineValue p n ≤ 1 := (div_le_one hV0).2 (hz.trans hV)
    linarith
  · rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [hzu]
    have hVc : (sineValue p n : ℂ) ≠ 0 := by exact_mod_cast hV0.ne'
    push_cast
    field_simp
    ring

/-! ## The diagonal similarity and the main bound -/

/-- For constant weights `1` and `0 < R ≤ 1`, the similarity weights are `d_j = R^{-j}`. -/
theorem simWeight_one_eq {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (j : ℕ) :
    simWeight (fun _ => 1) R j = R⁻¹ ^ j := by
  induction j with
  | zero => simp [simWeight]
  | succ j ih =>
    simp only [simWeight]
    rw [ih, one_mul]
    have e : R⁻¹ ^ j / R = R⁻¹ ^ (j + 1) := by rw [pow_succ, div_eq_mul_inv]
    rw [e]
    exact max_eq_right (one_le_pow₀ ((one_le_inv₀ hR).2 hR1))

/-- `ℓ_2` bound through a diagonal similarity with weights `≤ C`: if `0 < R`, the similarity
weights `simWeight w R j` (`j < n`) are at most `C`, and `|f| ≤ M` on `|z| = R`, then
`‖f(S_w) y‖_2 ≤ C M ‖y‖_2`. -/
theorem l2_bound_of_simWeight_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR : 0 < R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j, j < n → simWeight w R j ≤ C) (f : ℂ[X]) {M : ℝ}
    (hM0 : 0 ≤ M) (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ C * M * lpN 2 y := by
  set d : Fin n → ℂ := fun i => (simWeight w R i : ℂ) with hd
  set u : Fin n → ℂ := fun i => (d i)⁻¹ * y i with hu
  have hDu : (Matrix.diagonal d).mulVec u = y := by
    funext i
    rw [Matrix.mulVec_diagonal, hu, hd]
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (simWeight_pos w R i).ne'), one_mul]
  have hrep : (aeval (weightedShift n w) f).mulVec y
      = fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i := by
    rw [← hDu, Matrix.mulVec_mulVec, aeval_weightedShift_mul_diagonal, ← Matrix.mulVec_mulVec]
    funext i
    rw [Matrix.mulVec_diagonal]
  have hd_le : ∀ i, ‖d i‖ ≤ C := fun i => by
    rw [hd]; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
    exact hC i i.isLt
  have hdinv_le : ∀ i, ‖(d i)⁻¹‖ ≤ 1 := fun i => by
    rw [hd]; dsimp only
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
    exact inv_le_one_of_one_le₀ (one_le_simWeight w R i)
  have hVN := l2_vonNeumann_of_weights_le (simShiftWeight_nonneg hw R) hR.le
    (fun j _ => simShiftWeight_le hR j) f hf u
  have hu_le : lpN 2 u ≤ lpN 2 y := by
    have := lpN_mul_le (p := 2) (by norm_num) (fun i => (d i)⁻¹) y zero_le_one hdinv_le
    rw [one_mul] at this; exact this
  rw [hrep]
  calc lpN 2 (fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i)
      ≤ C * lpN 2 ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) :=
        lpN_mul_le (by norm_num) d _ hC0 hd_le
    _ ≤ C * (M * lpN 2 u) := mul_le_mul_of_nonneg_left hVN hC0
    _ ≤ C * (M * lpN 2 y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le hM0) hC0
    _ = C * M * lpN 2 y := by ring

/-- **The truncated shift: constant `(cos (π/(n+1)))^{-(n-1)} n^{|1/p-1/2|}`.** For `n ≥ 2`,
`1 < p` and every polynomial `f`,
`‖f(S_n)‖_{p→p} ≤ (cos (π/(n+1)))^{-(n-1)} n^{|1/p-1/2|} sup_{W_p(S_n)} |f|`. -/
theorem truncShift_hasWBoundFor_cos (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    HasWBoundFor p (truncShift n)
      (((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  set ρ := Real.cos (π / ((n : ℝ) + 1)) with hρ
  have hρ0 : 0 < ρ := cos_pi_div_pos hn
  have hρ1 : ρ ≤ 1 := Real.cos_le_one _
  set V := sineValue p n with hVdef
  have hV : ρ ≤ V := cos_le_sineValue hp0 hn
  have hV0 : 0 < V := lt_of_lt_of_le hρ0 hV
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) V, z ∈ spatialRangeN p (truncShift n) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV0.ne'
    have h := sineValue_mul_mem_spatialRangeN hp0 (by omega : 1 ≤ n) (v := z / V)
      (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hV0.le, hz, div_self hV0.ne'])
    rwa [mul_div_cancel₀ _ hVc] at h
  have hC0 : 0 ≤ ρ⁻¹ ^ (n - 1) := pow_nonneg (inv_nonneg.2 hρ0.le) _
  have hα0 : 0 ≤ (n : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_nonneg (Nat.cast_nonneg _) _
  intro f M hM0 hM x
  rw [← weightedShift_one_eq_truncShift] at hM ⊢
  rw [← weightedShift_one_eq_truncShift] at hsph
  have hf : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖f.eval z‖ ≤ M := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact norm_eval_le_of_norm_le hV0.le (fun w hw => hM w (hsph w hw)) (by rw [hz]; exact hV)
  have hl2 := l2_bound_of_simWeight_le (n := n) (w := fun _ => 1) (fun _ => zero_le_one) hρ0 hC0
    (fun j hj => by
      rw [simWeight_one_eq hρ0 hρ1]
      exact pow_le_pow_right₀ ((one_le_inv₀ hρ0).2 hρ1) (by omega : j ≤ n - 1)) f hM0 hf
  have h := lp_l2_operator_norm_comparison hp.le (aeval (weightedShift n fun _ => 1) f)
    (K := ρ⁻¹ ^ (n - 1) * M) (mul_nonneg hC0 hM0) hl2 x
  rw [Fintype.card_fin] at h
  refine OperatorTheoryNotes.UpperOnesGrowthSharp.sum_rpow_le_of_lpN_le hp0
    (mul_nonneg (mul_nonneg hC0 hα0) hM0) ?_
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **The constant tends to `1`:** `(cos (π/(n+1)))^{-(n-1)} → 1`; indeed
`1 ≤ (cos (π/(n+1)))^{-(n-1)}` for `n ≥ 2` (`one_le_cos_inv_pow`) and
`(cos (π/(n+1)))^{-(n-1)} ≤ (1 - π²/(2(n+1)))⁻¹` for `n ≥ 4` (`cos_inv_pow_le_explicit`). -/
theorem tendsto_cos_inv_pow_one :
    Tendsto (fun n : ℕ => ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ => 1 - π ^ 2 / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (π ^ 2 / 2)).const_sub 1
    simpa using this
  have h1 : Tendsto (fun n : ℕ => Real.cos (π / ((n : ℝ) + 1)) ^ (n - 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      set θ := π / ((n : ℝ) + 1) with hθ
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hθ0 : 0 ≤ θ := by positivity
      have hθ3 : θ ≤ π / 3 := by
        rw [hθ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      have hθsq : θ ^ 2 / 2 ≤ 1 := by
        have : θ ≤ 4 / 3 := by linarith [Real.pi_lt_four]
        nlinarith
      have hbase : 0 ≤ 1 - θ ^ 2 / 2 := by linarith
      have hk : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        have : ((n - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n + 1)
        simpa using this
      have hbern := one_add_mul_le_pow (a := -(θ ^ 2 / 2)) (by linarith) (n - 1)
      have hcmp : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2) ≤ π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) := by
        have e : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2)
            = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (π ^ 2 / 2 * (1 / ((n : ℝ) + 1))) := by
          rw [hθ]; field_simp
        rw [e]
        have hq : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hN).2 hk
        have hpos : 0 ≤ π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        nlinarith
      calc 1 - π ^ 2 / 2 * (1 / ((n : ℝ) + 1)) ≤ 1 + ((n - 1 : ℕ) : ℝ) * -(θ ^ 2 / 2) := by
            linarith
        _ ≤ (1 + -(θ ^ 2 / 2)) ^ (n - 1) := hbern
        _ = (1 - θ ^ 2 / 2) ^ (n - 1) := by ring
        _ ≤ Real.cos θ ^ (n - 1) :=
            pow_le_pow_left₀ hbase (Real.one_sub_sq_div_two_le_cos) _
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact pow_le_one₀ (cos_pi_div_pos hn).le (Real.cos_le_one _)
  simp_rw [inv_pow]
  simpa using h1.inv₀ one_ne_zero

/-- `1 ≤ (cos (π/(n+1)))^{-(n-1)}` for `n ≥ 2`. -/
theorem one_le_cos_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) :=
  one_le_pow₀ ((one_le_inv₀ (cos_pi_div_pos hn)).2 (Real.cos_le_one _))

/-- `1 - π²/(2(n+1)) ≤ (cos (π/(n+1)))^{n-1}` for `n ≥ 2` (Bernoulli's inequality applied to
`cos θ ≥ 1 - θ²/2 ≥ 0`, `θ = π/(n+1)`). -/
theorem one_sub_le_cos_pow {n : ℕ} (hn : 2 ≤ n) :
    1 - π ^ 2 / (2 * ((n : ℝ) + 1)) ≤ Real.cos (π / ((n : ℝ) + 1)) ^ (n - 1) := by
  set θ := π / ((n : ℝ) + 1) with hθ
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := by positivity
  have hθ3 : θ ≤ π / 3 := by
    rw [hθ]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hθsq : θ ^ 2 / 2 ≤ 1 := by
    have : θ ≤ 4 / 3 := by linarith [Real.pi_lt_four]
    nlinarith
  have hbase : 0 ≤ 1 - θ ^ 2 / 2 := by linarith
  have hk : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n + 1)
    simpa using this
  have hbern := one_add_mul_le_pow (a := -(θ ^ 2 / 2)) (by linarith) (n - 1)
  have hcmp : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2) ≤ π ^ 2 / (2 * ((n : ℝ) + 1)) := by
    have e : ((n - 1 : ℕ) : ℝ) * (θ ^ 2 / 2)
        = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * (π ^ 2 / (2 * ((n : ℝ) + 1))) := by
      rw [hθ]; field_simp
    rw [e]
    have hq : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hN).2 hk
    have hpos : 0 ≤ π ^ 2 / (2 * ((n : ℝ) + 1)) := by positivity
    nlinarith
  calc 1 - π ^ 2 / (2 * ((n : ℝ) + 1)) ≤ 1 + ((n - 1 : ℕ) : ℝ) * -(θ ^ 2 / 2) := by
        linarith
    _ ≤ (1 + -(θ ^ 2 / 2)) ^ (n - 1) := hbern
    _ = (1 - θ ^ 2 / 2) ^ (n - 1) := by ring
    _ ≤ Real.cos θ ^ (n - 1) := pow_le_pow_left₀ hbase Real.one_sub_sq_div_two_le_cos _

/-- `0 < 1 - π²/(2(n+1))` for `n ≥ 4` (since `π² < 10`). -/
theorem one_sub_pi_sq_div_pos {n : ℕ} (hn : 4 ≤ n) : 0 < 1 - π ^ 2 / (2 * ((n : ℝ) + 1)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [sub_pos, div_lt_one hN]
  linarith

/-- **Explicit bound for the constant.** For `n ≥ 4`,
`(cos (π/(n+1)))^{-(n-1)} ≤ (1 - π²/(2(n+1)))⁻¹`. -/
theorem cos_inv_pow_le_explicit {n : ℕ} (hn : 4 ≤ n) :
    ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) ≤ (1 - π ^ 2 / (2 * ((n : ℝ) + 1)))⁻¹ := by
  rw [inv_pow]
  exact inv_anti₀ (one_sub_pi_sq_div_pos hn) (one_sub_le_cos_pow (by omega))

/-! ## The operator-norm form of `HasWBoundFor` -/

section OpNorm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator `x ↦ B x` on `ℓ_q^ι = WithLp q (ι → ℂ)`. -/
def lpOp (q : ℝ≥0∞) [Fact (1 ≤ q)] (B : Matrix ι ι ℂ) :
    WithLp q (ι → ℂ) →L[ℂ] WithLp q (ι → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin q q B)

theorem lpOp_toLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    lpOp q B (WithLp.toLp q x) = WithLp.toLp q (B.mulVec x) := by
  simp [lpOp, Matrix.toLin'_apply]

omit [DecidableEq ι] in
theorem norm_toLp_ofReal {p : ℝ} (hp : 0 < p) (x : ι → ℂ) :
    ‖(WithLp.toLp (ENNReal.ofReal p) x : WithLp (ENNReal.ofReal p) (ι → ℂ))‖ = lpN p x := by
  have h : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp.le]; exact hp
  rw [PiLp.norm_eq_sum h, ENNReal.toReal_ofReal hp.le, lpN]
  try simp

/-- **Operator-norm form of `HasWBoundFor`.** For `1 < p` and `K ≥ 0`, `HasWBoundFor p T K`
holds iff `‖f(T)‖_{ℓ_p → ℓ_p} ≤ K M` for every polynomial `f` and every `M ≥ 0` with
`|f| ≤ M` on `W_p(T)`, i.e. `‖f(T)‖_{p→p} ≤ K sup_{W_p(T)} |f|`. -/
theorem hasWBoundFor_iff_opNorm {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K) :
    HasWBoundFor p T K ↔ ∀ (f : ℂ[X]) (M : ℝ), 0 ≤ M →
      (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
      ‖lpOp (ENNReal.ofReal p) (aeval T f)‖ ≤ K * M := by
  have hp0 : 0 < p := by linarith
  constructor
  · intro h f M hM0 hM
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK hM0) fun v => ?_
    obtain ⟨x, rfl⟩ : ∃ x : ι → ℂ, v = WithLp.toLp _ x := ⟨WithLp.ofLp v, rfl⟩
    rw [lpOp_toLp, norm_toLp_ofReal hp0, norm_toLp_ofReal hp0]
    exact (OperatorTheoryNotes.LpWeightedCrouzeixTransfer.lpN_le_iff_sum_rpow hp0
      (mul_nonneg hK hM0)).2 (h f M hM0 hM x)
  · intro h f M hM0 hM x
    refine (OperatorTheoryNotes.LpWeightedCrouzeixTransfer.lpN_le_iff_sum_rpow hp0
      (mul_nonneg hK hM0)).1 ?_
    have hle := (lpOp (ENNReal.ofReal p) (aeval T f)).le_opNorm (WithLp.toLp _ x)
    rw [lpOp_toLp, norm_toLp_ofReal hp0, norm_toLp_ofReal hp0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (h f M hM0 hM) (lpN_nonneg _ _))

/-- `HasWBound p ι K` (all matrices) in operator-norm form: the constant `C^W_{n,p}` of
Müller–Tomilov, Question 4.18, is at most `K`. -/
theorem hasWBound_iff_opNorm {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {K : ℝ}
    (hK : 0 ≤ K) :
    HasWBound p ι K ↔ ∀ (T : Matrix ι ι ℂ) (f : ℂ[X]) (M : ℝ), 0 ≤ M →
      (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
      ‖lpOp (ENNReal.ofReal p) (aeval T f)‖ ≤ K * M :=
  forall_congr' fun T => hasWBoundFor_iff_opNorm hp T hK

end OpNorm

/-- The truncated-shift bound in operator-norm form. -/
theorem norm_lpOp_aeval_truncShift_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ spatialRangeN p (truncShift n), ‖f.eval z‖ ≤ M) :
    ‖lpOp (ENNReal.ofReal p) (aeval (truncShift n) f)‖
      ≤ ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) * (n : ℝ) ^ |1 / p - 1 / 2| * M := by
  have hK : 0 ≤ ((Real.cos (π / ((n : ℝ) + 1)))⁻¹) ^ (n - 1) * (n : ℝ) ^ |1 / p - 1 / 2| :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 (cos_pi_div_pos hn).le) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (hasWBoundFor_iff_opNorm hp _ hK).1 (truncShift_hasWBoundFor_cos n hn p hp) f M hM0 hM

end

end OperatorTheoryNotes.TruncatedShiftAsymptoticOne
