import Mathlib
import OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier

/-!
# Growth bounds for inverse generators: the Lorist–Meyries–Veraar mechanism

Problem 1.3 of Lorist–Meyries–Veraar (arXiv:2608.06272v3) asks: if `A` generates an
exponentially stable `C₀`-semigroup on a Hilbert space, what is the optimal growth of
`t ↦ ‖e^{tA⁻¹}‖`? The known bounds are `≳ (log log t)^α` for every `α < 1` (LMV, Theorem 1.2(ii))
and `≲ log t` ([Zw07, Cor. 2.3] as cited in [LMV]; H. Zwart, Semigroup Forum 74 (2007), no. 3,
487–494). The problem is not settled here (claimed solved in jinshanmu/OpenProblemsInNLA
MF-17, unrefereed; not checked by us).
This module records what can be said about the mechanism behind the lower bound.

Machine-checked:

* Kreiss transfer (`inverse_sub_inv_eq`, `kreissHalfPlane_inverse`): in a normed `ℂ`-algebra,
  `(z - B⁻¹)⁻¹ = z⁻¹ - z⁻²(z⁻¹ - B)⁻¹`, hence the half-plane Kreiss condition
  `‖(z - B)⁻¹‖ ≤ K / Re z` passes to `B⁻¹` with constant `K + 1`. Higher resolvent powers do not
  transfer, which is why `A⁻¹` may fail to generate a bounded semigroup.
* Inverse blocks for an arbitrary frequency scale (`norm_exp_mult_mu_le_max`,
  `norm_exp_mult_mu_le_var`, `norm_exp_scaled_inverse_block_le`): for `μ_j = -1 + i y_j` with
  `y` monotone and `q ≥ 1 + y_{2n-1}²` (the rescaling that makes the block decay at rate `≥ 1`),
  `‖e^{(t/q) Δ_μ}‖ ≤ min(4 n^α, 1 + 5α/(1-α) · t / y_{2n-1})`. A block of the LMV operator
  contributes more than `1 + 5α/(1-α)` at time `t` only if all its `2n` frequencies lie below `t`.
* An example of LMV type is two-sided (`inverse_towerGen`, `lmv_inverse_block_le_doubleLog`): for every
  block of `A = ⊕_n ⊕_{q ≥ 1 + y_{2n-1}²} q A_n` built on the tower `y_{k+1} = y_k² + 1`,
  `‖e^{t (qA_n)⁻¹}‖ ≤ max(1 + 5α/(1-α), 4 ((log₂ log₂ t + 1)/2)^α)`. Here the scaling set is
  `q ≥ 1 + y_{2n-1}²`; in the proof of LMV, Theorem 1.2(ii) (arXiv:2608.06272v3, p. 10) it is
  `D_n = ℚ ∩ [ω_n^{-1}, ∞)`. Together with the LMV lower bound, the inverse semigroup of this
  operator of LMV type grows exactly like `(log log t)^α`; a faster
  lower bound needs a different operator, not a sharper analysis of this one. (The identity
  `‖e^{tA⁻¹}‖ = sup` over the blocks is the paper-level direct-sum step.)
* Frequency scales (`pow_window`, `window_iterate`, `index_lt_of_window`, `card_le_of_window`,
  `geometric_violates_window`, `exp_sq_violates_window`): if every window `[Y, Y²]` contains at
  most `V` frequencies, then at most `V (j+1)` frequencies lie below `y_0^{2^{j+1}}`, i.e.
  `O(V log log T)` frequencies below `T`. Power scales `y_{k+1} ≥ y_k^p`, `p > 1`, satisfy a window
  condition with `p^V ≥ 2`; geometric scales `b^k` and the scale `e^{k²}` satisfy none.
* `compensation_ceiling`: `(V m)^{c/V} ≤ e^c m^c` for `V, m ≥ 1`. If the semigroup bound costs
  a factor linear in `α V` (variation certificate `1 + 5α/(1-α) · Var`) and one compensates by
  `α ≈ c/V`, the block growth `n^α` with `n ≤ V m`, `m ≈ log₂ log₂ t` stays `O((log log t)^c)`.

NUMERICAL: sampled `sup_t ‖e^{tA_n}‖` grows with `n` for the geometric scales and for
`e^{k²}`, `e^{k^{1/0.7}}`, at the same rate as `‖e^{πA_n⁻¹}‖`.

Not formalized: Zwart's logarithmic bound, the continuous Kreiss matrix theorem
(`sup_t ‖e^{tM}‖ ≤ e d K` for `d × d` matrices, which with `kreissHalfPlane_inverse` bounds the
inverse semigroup of block-diagonal generators with blocks of dimension `≤ d` by `e d (K+1)`),
and any statement about the general optimal rate. Problem 1.3 is not settled here (claimed
solved in jinshanmu/OpenProblemsInNLA MF-17, unrefereed; not checked by us).
-/

namespace OperatorTheoryNotes.InverseGeneratorGrowthBounds

open Complex Real Finset Filter
open OperatorTheoryNotes.ToeplitzBasisConstruction
open OperatorTheoryNotes.SmallKreissAndSimilarity (mult_congr mult_smul exp_smul_mult
  norm_cexp_sub_cexp_le)
open OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier (towerGen towerMu towerLam
  towerLam_eq towerMu_ne_zero inverse_mult)

/-! ### Kreiss transfer to the inverse -/

section KreissTransfer

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]

omit [NormOneClass 𝔸] in
/-- Resolvent of the inverse: if `R = (z⁻¹ - B)⁻¹`, then `(z - B⁻¹)⁻¹ = z⁻¹ - z⁻² R`. -/
theorem inverse_sub_inv_eq (B : 𝔸ˣ) {z : ℂ} (hz : z ≠ 0) (R : 𝔸)
    (hR1 : R * (z⁻¹ • (1 : 𝔸) - B) = 1) (hR2 : (z⁻¹ • (1 : 𝔸) - B) * R = 1) :
    (z • (1 : 𝔸) - ↑B⁻¹) * (z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R) = 1 ∧
      (z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R) * (z • (1 : 𝔸) - ↑B⁻¹) = 1 := by
  have hBR : (↑B⁻¹ : 𝔸) * R = z • (↑B⁻¹ + R) := by
    have h := congrArg (fun X => (↑B⁻¹ : 𝔸) * X) hR2
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, one_mul,
      ← mul_assoc, Units.inv_mul] at h
    have h2 : z⁻¹ • ((↑B⁻¹ : 𝔸) * R) = ↑B⁻¹ + R := eq_add_of_sub_eq h
    rw [← h2, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hRB : R * (↑B⁻¹ : 𝔸) = z • (↑B⁻¹ + R) := by
    have h := congrArg (fun X => X * (↑B⁻¹ : 𝔸)) hR1
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, one_mul,
      mul_assoc, Units.mul_inv] at h
    have h2 : z⁻¹ • (R * (↑B⁻¹ : 𝔸)) = ↑B⁻¹ + R := eq_add_of_sub_eq h
    rw [← h2, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have e1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have e1' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have e2 : z * z⁻¹ ^ 2 = z⁻¹ := by field_simp
  have e3 : z⁻¹ ^ 2 * z = z⁻¹ := by field_simp
  constructor
  · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hBR]
    simp only [smul_sub, smul_add, smul_smul, e1', e3, one_smul]
    abel
  · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hRB]
    simp only [smul_sub, smul_add, smul_smul, e1, e2, e3, one_smul]
    abel

/-- The half-plane Kreiss condition `‖(z - B)⁻¹‖ · Re z ≤ K` for `Re z > 0`. -/
def KreissHalfPlane (B : 𝔸) (K : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.re → IsUnit (z • (1 : 𝔸) - B) ∧ ‖Ring.inverse (z • (1 : 𝔸) - B)‖ * z.re ≤ K

/-- **Kreiss transfer.** If `B` is invertible and satisfies the half-plane Kreiss condition with
constant `K`, then `B⁻¹` satisfies it with constant `K + 1`. -/
theorem kreissHalfPlane_inverse (B : 𝔸ˣ) {K : ℝ} (hK : KreissHalfPlane (B : 𝔸) K) :
    KreissHalfPlane (↑B⁻¹ : 𝔸) (K + 1) := by
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hwre : (z⁻¹).re = z.re / ‖z‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hw : 0 < (z⁻¹).re := by rw [hwre]; positivity
  obtain ⟨hU, hKw⟩ := hK z⁻¹ hw
  set R := Ring.inverse (z⁻¹ • (1 : 𝔸) - B) with hRdef
  have hR1 : R * (z⁻¹ • (1 : 𝔸) - B) = 1 := Ring.inverse_mul_cancel _ hU
  have hR2 : (z⁻¹ • (1 : 𝔸) - B) * R = 1 := Ring.mul_inverse_cancel _ hU
  obtain ⟨h1, h2⟩ := inverse_sub_inv_eq B hz0 R hR1 hR2
  let u : 𝔸ˣ := ⟨z • (1 : 𝔸) - ↑B⁻¹, z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R, h1, h2⟩
  have hinv : Ring.inverse (z • (1 : 𝔸) - ↑B⁻¹) = z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R :=
    Ring.inverse_unit u
  refine ⟨u.isUnit, ?_⟩
  rw [hinv]
  have hRle : ‖R‖ ≤ K / (z⁻¹).re := by
    rw [le_div_iff₀ hw]; exact hKw
  have hnorm : ‖z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R‖ ≤ ‖z‖⁻¹ + ‖z‖⁻¹ ^ 2 * ‖R‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_one, mul_one, norm_pow, norm_inv]
  have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
  calc ‖z⁻¹ • (1 : 𝔸) - (z⁻¹ ^ 2) • R‖ * z.re
      ≤ (‖z‖⁻¹ + ‖z‖⁻¹ ^ 2 * (K / (z⁻¹).re)) * z.re := by
        gcongr
        exact hnorm.trans (by gcongr)
    _ = z.re / ‖z‖ + K := by
        rw [hwre]; field_simp
    _ ≤ K + 1 := by
        have : z.re / ‖z‖ ≤ 1 := (div_le_one hn).2 hre_le
        linarith

end KreissTransfer

/-! ### Inverse blocks for an arbitrary frequency scale -/

section InverseBlocks

variable (n : ℕ) (α : ℝ)

/-- Points `μ_j = -1 + i y_j` on the line `Re μ = -1`. -/
noncomputable def muOf (y : ℕ → ℝ) (j : ℕ) : ℂ := -1 + (y j : ℂ) * I

theorem re_muOf (y : ℕ → ℝ) (j : ℕ) : (muOf y j).re = -1 := by simp [muOf]

theorem norm_exp_smul_muOf (y : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    ‖Complex.exp ((s : ℂ) * muOf y j)‖ = Real.exp (-s) := by
  rw [Complex.norm_exp]
  congr 1
  simp [muOf]

/-- Uniform bound: `‖e^{sΔ_μ}‖ ≤ 4 n^α e^{-s}` for every real `s`. -/
theorem norm_exp_mult_mu_le_max (hn : 1 ≤ n) (h0 : 0 ≤ α) (h1 : α < 1) (y : ℕ → ℝ) (s : ℝ) :
    ‖NormedSpace.exp ((s : ℂ) • mult n α (muOf y))‖ ≤ 4 * (n : ℝ) ^ α * Real.exp (-s) := by
  rw [exp_smul_mult]
  exact norm_mult_le_max n hn h0 h1 _ (fun j _ => (norm_exp_smul_muOf y s j).le)

/-- Small-time bound: `‖e^{sΔ_μ}‖ ≤ e^{-s} + 5α/(1-α) · s (y_{2n-1} - y_0)` for `s ≥ 0` and
monotone `y`. -/
theorem norm_exp_mult_mu_le_var (hn : 1 ≤ n) (h0 : 0 ≤ α) (h1 : α < 1) {y : ℕ → ℝ}
    (hy : Monotone y) {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp ((s : ℂ) • mult n α (muOf y))‖ ≤
      Real.exp (-s) + 5 * α / (1 - α) * (s * (y (2 * n - 1) - y 0)) := by
  rw [exp_smul_mult]
  refine (norm_mult_le_variation n hn h0 h1 _ (M := Real.exp (-s))
    (fun j _ => (norm_exp_smul_muOf y s j).le)).trans ?_
  have hc : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  gcongr
  have hterm : ∀ k, ‖Complex.exp ((s : ℂ) * muOf y k) - Complex.exp ((s : ℂ) * muOf y (k + 1))‖
      ≤ s * (y (k + 1) - y k) := by
    intro k
    have hre : ∀ j, ((s : ℂ) * muOf y j).re ≤ 0 := fun j => by
      simp [muOf]; linarith
    refine (norm_cexp_sub_cexp_le (hre k) (hre (k + 1))).trans (le_of_eq ?_)
    have : (s : ℂ) * muOf y k - (s : ℂ) * muOf y (k + 1) = ((s * (y k - y (k + 1)) : ℝ) : ℂ) * I := by
      simp only [muOf]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (by linarith [hy (Nat.le_succ k)]))]
    ring
  calc ∑ k ∈ range (2 * n - 1),
        ‖Complex.exp ((s : ℂ) * muOf y k) - Complex.exp ((s : ℂ) * muOf y (k + 1))‖
      ≤ ∑ k ∈ range (2 * n - 1), s * (y (k + 1) - y k) := sum_le_sum fun k _ => hterm k
    _ = s * (y (2 * n - 1) - y 0) := by
        rw [← mul_sum, sum_range_sub (fun k => y k)]

/-- **Rescaled inverse block.** If `q ≥ 1 + y_{2n-1}²` (so that `q Δ_{1/μ}` decays at rate `≥ 1`),
`y_0 ≥ 0`, `y_{2n-1} > 0` and `t ≥ 0`, then
`‖e^{(t/q) Δ_μ}‖ ≤ 1 + 5α/(1-α) · t / y_{2n-1}`. -/
theorem norm_exp_scaled_inverse_block_le (hn : 1 ≤ n) (h0 : 0 ≤ α) (h1 : α < 1) {y : ℕ → ℝ}
    (hy : Monotone y) (hy0 : 0 ≤ y 0) (hyt : 0 < y (2 * n - 1)) {q : ℝ}
    (hq : 1 + y (2 * n - 1) ^ 2 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (((t / q : ℝ) : ℂ) • mult n α (muOf y))‖ ≤
      1 + 5 * α / (1 - α) * (t / y (2 * n - 1)) := by
  set Y := y (2 * n - 1)
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hs : 0 ≤ t / q := div_nonneg ht hqpos.le
  refine (norm_exp_mult_mu_le_var n α hn h0 h1 hy hs).trans ?_
  have hc : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  have he : Real.exp (-(t / q)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hkey : t / q * (Y - y 0) ≤ t / Y := by
    have h1' : t / q * (Y - y 0) ≤ t / q * Y := by
      apply mul_le_mul_of_nonneg_left (by linarith) hs
    refine h1'.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hqpos hyt]
    have : Y * Y ≤ q := by nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hkey hc]

/-- **Dichotomy for one block.** Either the rescaled inverse block is bounded by
`1 + 5α/(1-α)`, or all frequencies of the block lie below `t` and the block is bounded by
`4n^α`. -/
theorem scaled_inverse_block_dichotomy (hn : 1 ≤ n) (h0 : 0 ≤ α) (h1 : α < 1) {y : ℕ → ℝ}
    (hy : Monotone y) (hy0 : 0 ≤ y 0) (hyt : 0 < y (2 * n - 1)) {q : ℝ}
    (hq : 1 + y (2 * n - 1) ^ 2 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (((t / q : ℝ) : ℂ) • mult n α (muOf y))‖ ≤ 1 + 5 * α / (1 - α) ∨
      (y (2 * n - 1) < t ∧
        ‖NormedSpace.exp (((t / q : ℝ) : ℂ) • mult n α (muOf y))‖ ≤ 4 * (n : ℝ) ^ α) := by
  rcases le_or_gt t (y (2 * n - 1)) with h | h
  · left
    refine (norm_exp_scaled_inverse_block_le n α hn h0 h1 hy hy0 hyt hq ht).trans ?_
    have hc : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
    have : t / y (2 * n - 1) ≤ 1 := (div_le_one hyt).2 h
    nlinarith
  · right
    refine ⟨h, (norm_exp_mult_mu_le_max n α hn h0 h1 y _).trans ?_⟩
    have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
    have : Real.exp (-(t / q)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := div_nonneg ht hqpos.le; linarith)
    have hnα : 0 ≤ (n : ℝ) ^ α := by positivity
    nlinarith

end InverseBlocks

/-! ### The Lorist–Meyries–Veraar tower: two-sided double-logarithmic growth -/

section Tower

open OperatorTheoryNotes.CogeneratorAndDiagonalPade (tower)

/-- The tower frequencies as reals. -/
noncomputable def towerY (j : ℕ) : ℝ := (tower 1 j : ℕ)

theorem towerMu_eq_muOf (j : ℕ) : towerMu j = muOf towerY j := by
  simp [towerMu, muOf, towerY]

theorem towerY_monotone : Monotone towerY := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [towerY, OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_succ]
  have h2 := OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_pos 1 le_rfl k
  exact_mod_cast (by nlinarith : tower 1 k ≤ tower 1 k ^ 2 + 1)

theorem two_le_towerY (j : ℕ) : 2 ≤ towerY j := by
  have := OperatorTheoryNotes.CogeneratorAndDiagonalPade.tower_pos 1 le_rfl j
  simp only [towerY]; exact_mod_cast this

/-- The inverse of the LMV block `A_n = Δ_λ` is `Δ_μ`, `μ_j = -1 + i y_j`. -/
theorem inverse_towerGen (n : ℕ) (α : ℝ) :
    Ring.inverse (towerGen n α) = mult n α (muOf towerY) := by
  rw [towerGen, inverse_mult n α _ (fun j _ => by
    rw [towerLam_eq]; exact one_div_ne_zero (towerMu_ne_zero j))]
  congr 1
  funext j
  rw [towerLam_eq, one_div, inv_inv, towerMu_eq_muOf]

/-- Double-exponential size of the tower in the form `2^{2^k} ≤ y_k`. -/
theorem two_pow_two_pow_le_towerY (k : ℕ) : (2 : ℝ) ^ (2 ^ k) ≤ towerY k := by
  have := (OperatorTheoryNotes.DiagonalPadeInstabilityAndHorocycleBarrier.tower_one_doubleLog_bounds
    k).1
  simp only [towerY]; exact_mod_cast this

/-- If `2^{2^m} < t` then `m < log₂ log₂ t`. -/
theorem lt_logb_logb_of_lt {m : ℕ} {t : ℝ} (h : (2 : ℝ) ^ (2 ^ m) < t) :
    (m : ℝ) < Real.logb 2 (Real.logb 2 t) := by
  have ht : 0 < t := lt_trans (by positivity) h
  have h1 : (2 : ℝ) ^ ((2 : ℝ) ^ (m : ℝ)) < t := by
    have e : (2 : ℝ) ^ ((2 : ℝ) ^ (m : ℝ)) = (2 : ℝ) ^ (2 ^ m) := by
      rw [Real.rpow_natCast, show ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
    rw [e]; exact h
  have h2 : (2 : ℝ) ^ (m : ℝ) < Real.logb 2 t :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) ht).2 h1
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) (lt_trans (by positivity) h2)).2 h2

/-- **The LMV operator grows at most double-logarithmically.** For every block `n ≥ 1` and
every rescaling `q ≥ 1 + y_{2n-1}²` used in `A = ⊕_n ⊕_q qA_n`, and every `t ≥ 0`,
`‖e^{t (qA_n)⁻¹}‖ ≤ max(1 + 5α/(1-α), 4 ((log₂ log₂ t + 1)/2)^α)`. -/
theorem lmv_inverse_block_le_doubleLog (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    {q : ℝ} (hq : 1 + towerY (2 * n - 1) ^ 2 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • ((q⁻¹ : ℝ) : ℂ) • Ring.inverse (towerGen n α))‖ ≤
      max (1 + 5 * α / (1 - α)) (4 * ((Real.logb 2 (Real.logb 2 t) + 1) / 2) ^ α) := by
  rw [inverse_towerGen, smul_smul, show (t : ℂ) * ((q⁻¹ : ℝ) : ℂ) = ((t / q : ℝ) : ℂ) by
    push_cast; ring]
  have hy0 : 0 ≤ towerY 0 := by linarith [two_le_towerY 0]
  have hyt : 0 < towerY (2 * n - 1) := by linarith [two_le_towerY (2 * n - 1)]
  rcases scaled_inverse_block_dichotomy n α hn h0 h1 towerY_monotone hy0 hyt hq ht with h | ⟨hlt, h⟩
  · exact h.trans (le_max_left _ _)
  · refine le_max_of_le_right (h.trans ?_)
    have hm := lt_logb_logb_of_lt ((two_pow_two_pow_le_towerY (2 * n - 1)).trans_lt hlt)
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hm
    have hle : (n : ℝ) ≤ (Real.logb 2 (Real.logb 2 t) + 1) / 2 := by linarith
    gcongr

end Tower

/-! ### Frequency scales: windows `[Y, Y²]` -/

section Scales

/-- A power scale `y_{k+1} ≥ y_k^p` (`p ≥ 1`, `y ≥ 1`) satisfies `y_{k+m} ≥ y_k^{p^m}`. -/
theorem pow_window {y : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hy1 : ∀ k, 1 ≤ y k)
    (hstep : ∀ k, y k ^ p ≤ y (k + 1)) (k m : ℕ) : y k ^ (p ^ m) ≤ y (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc y k ^ (p ^ (m + 1)) = (y k ^ (p ^ m)) ^ p := by
          rw [pow_succ, Real.rpow_mul (by linarith [hy1 k])]
      _ ≤ y (k + m) ^ p := by
          gcongr
          exact Real.rpow_nonneg (by linarith [hy1 k]) _
      _ ≤ y (k + (m + 1)) := by rw [← add_assoc]; exact hstep _

/-- In particular a power scale with `p^V ≥ 2` satisfies the window condition `y_{k+V} ≥ y_k²`. -/
theorem window_of_pow {y : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hy1 : ∀ k, 1 ≤ y k)
    (hstep : ∀ k, y k ^ p ≤ y (k + 1)) {V : ℕ} (hV : 2 ≤ p ^ V) (k : ℕ) :
    y k ^ 2 ≤ y (k + V) := by
  calc y k ^ 2 = y k ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ ≤ y k ^ (p ^ V) := Real.rpow_le_rpow_of_exponent_le (hy1 k) hV
    _ ≤ y (k + V) := pow_window hp hy1 hstep k V

/-- Iterating the window condition: `y_{jV} ≥ y_0^{2^j}`. -/
theorem window_iterate {y : ℕ → ℝ} {V : ℕ} (hy1 : ∀ k, 1 ≤ y k)
    (hwin : ∀ k, y k ^ 2 ≤ y (k + V)) (j : ℕ) : y 0 ^ (2 ^ j) ≤ y (j * V) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc y 0 ^ (2 ^ (j + 1)) = (y 0 ^ (2 ^ j)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ y (j * V) ^ 2 := by gcongr; exact pow_nonneg (by linarith [hy1 0]) _
      _ ≤ y ((j + 1) * V) := by rw [add_mul, one_mul]; exact hwin _

/-- **Counting below a threshold.** Under the window condition, a frequency `y_k ≤ T` with
`T < y_0^{2^{j+1}}` has index `k < V (j+1)`. -/
theorem index_lt_of_window {y : ℕ → ℝ} {V : ℕ} (hmono : Monotone y) (hy1 : ∀ k, 1 ≤ y k)
    (hwin : ∀ k, y k ^ 2 ≤ y (k + V)) {T : ℝ} {j : ℕ} (hT : T < y 0 ^ (2 ^ (j + 1)))
    {k : ℕ} (hk : y k ≤ T) : k < V * (j + 1) := by
  by_contra h
  have h' : (j + 1) * V ≤ k := by rw [Nat.mul_comm]; omega
  have h3 : y 0 ^ 2 ^ (j + 1) ≤ y k := (window_iterate hy1 hwin (j + 1)).trans (hmono h')
  linarith

/-- Card version: at most `V (j+1)` frequencies lie below `T < y_0^{2^{j+1}}`. -/
theorem card_le_of_window {y : ℕ → ℝ} {V : ℕ} (hmono : Monotone y) (hy1 : ∀ k, 1 ≤ y k)
    (hwin : ∀ k, y k ^ 2 ≤ y (k + V)) {T : ℝ} {j : ℕ} (hT : T < y 0 ^ (2 ^ (j + 1))) (K : ℕ) :
    ((range K).filter (fun k => y k ≤ T)).card ≤ V * (j + 1) := by
  calc ((range K).filter (fun k => y k ≤ T)).card ≤ (range (V * (j + 1))).card := by
        apply card_le_card
        intro k hk
        rw [mem_filter] at hk
        exact mem_range.2 (index_lt_of_window hmono hy1 hwin hT hk.2)
    _ = V * (j + 1) := card_range _

/-- Geometric scales `y_k = b^k`, `b > 1`, satisfy no window condition. -/
theorem geometric_violates_window {b : ℝ} (hb : 1 < b) (V : ℕ) :
    ¬ ∀ k, (b ^ k) ^ 2 ≤ b ^ (k + V) := by
  intro h
  have := h (V + 1)
  rw [← pow_mul] at this
  have h2 := (pow_le_pow_iff_right₀ hb).1 this
  omega

/-- The scale `y_k = e^{k²}` satisfies no window condition either: at `k = 3V`,
`y_k² = e^{18V²} > e^{16V²} = y_{k+V}`. -/
theorem exp_sq_violates_window (V : ℕ) (hV : 1 ≤ V) :
    ¬ ∀ k : ℕ, Real.exp ((k : ℝ) ^ 2) ^ 2 ≤ Real.exp (((k + V : ℕ) : ℝ) ^ 2) := by
  intro h
  have := h (3 * V)
  rw [← Real.exp_nat_mul, Real.exp_le_exp] at this
  have hV' : (1 : ℝ) ≤ V := by exact_mod_cast hV
  push_cast at this
  nlinarith

/-- **Compensation ceiling.** For `V, m ≥ 1` and `c ≥ 0`: `(V m)^{c/V} ≤ e^c m^c`. -/
theorem compensation_ceiling {V m c : ℝ} (hV : 1 ≤ V) (hm : 1 ≤ m) (hc : 0 ≤ c) :
    (V * m) ^ (c / V) ≤ Real.exp c * m ^ c := by
  have hV0 : 0 < V := by linarith
  rw [Real.mul_rpow (by linarith) (by linarith)]
  gcongr
  · rw [Real.rpow_def_of_pos hV0, Real.exp_le_exp]
    have hlog : Real.log V ≤ V := (Real.log_le_sub_one_of_pos hV0).trans (by linarith)
    rw [mul_div_assoc', div_le_iff₀ hV0]
    nlinarith [Real.log_nonneg hV]
  · exact div_le_self hc hV

end Scales

end OperatorTheoryNotes.InverseGeneratorGrowthBounds
