import Mathlib
import OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

/-!
# Certified resolvent bounds, Kreiss rigidity and rank-one strictly upper triangular matrices

Three elementary facts used by certified numerical Kreiss-constant computations.

1. *Rank-one matrices in the strictly upper triangular ideal.*  For nonzero `x, y : Fin N → R`
   over a ring without zero divisors, the dyad `x yᵀ` is strictly upper triangular (all entries
   with `j ≤ i` vanish) iff there is a cut `0 < p < N` with `x` supported in `{i < p}` and `y`
   supported in `{j ≥ p}`.  The complex version uses `x y*`.  The hypotheses `x ≠ 0`, `y ≠ 0`
   are needed for the forward direction (for `x = 0` the dyad is zero for every `y`).

2. *`p`-step Neumann resolvent bound.*  In a complex Banach algebra with `‖1‖ = 1`, if `R` is a
   two-sided inverse of `z_c • 1 - A` and `‖δ‖ ^ p * ‖R ^ p‖ < 1`, then `(z_c - δ) • 1 - A` is
   invertible, its inverse is `(∑_{k<p} δ^k R^{k+1}) (1 - δ^p R^p)⁻¹`, and
   `‖((z_c - δ) • 1 - A)⁻¹‖ ≤ (∑_{k<p} ‖δ‖^k ‖R^{k+1}‖) / (1 - ‖δ‖^p ‖R^p‖)`.
   For `p = 1` this is the classical first-order perturbation bound.

3. *Kreiss rigidity at a unimodular point.*  If `A = μ • 1 + Θ` with `‖μ‖ = 1`, `Θ` nilpotent,
   and the left inverses of `z • 1 - A` obey the Kreiss bound `K / (‖z‖ - 1)` for `‖z‖ > 1`,
   then `Θ = 0`.  The proof evaluates the resolvent radially at `z = μ (1 + t)`, `t ↓ 0`
   (power-growth arguments do not suffice: Kreiss operators may have linearly growing powers).
   Conversely, `μ • 1` with `‖μ‖ ≤ 1` satisfies the Kreiss condition with `K = 1`.

All statements are classical and elementary.
-/

namespace OperatorTheoryNotes.CertifiedKreissAndSchurRadical

open Finset

/-! ### 1. Rank-one strictly upper triangular matrices -/

section RankOne

theorem rankOne_strictUpperTriangular_iff_cut {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
    {N : ℕ} (x y : Fin N → R) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ i j, j ≤ i → x i * y j = 0) ↔
      ∃ p : Fin N, 0 < p.val ∧ (∀ i, p ≤ i → x i = 0) ∧ (∀ j, j < p → y j = 0) := by
  classical
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    obtain ⟨j₁, hj₁⟩ : ∃ j, y j ≠ 0 := by
      by_contra hc; push Not at hc; exact hy (funext hc)
    let s : Finset (Fin N) := univ.filter (fun i => x i ≠ 0)
    have hs : s.Nonempty := ⟨i₀, by simp [s, hi₀]⟩
    have hxm : x (s.max' hs) ≠ 0 := by
      have := s.max'_mem hs
      simpa [s] using this
    have hyj : ∀ j, j ≤ s.max' hs → y j = 0 := fun j hj =>
      (mul_eq_zero.mp (h _ j hj)).resolve_left hxm
    have hmj : s.max' hs < j₁ := by
      by_contra hc; push Not at hc; exact hj₁ (hyj j₁ hc)
    have hmj' := Fin.lt_def.mp hmj
    refine ⟨⟨(s.max' hs).val + 1, by omega⟩, by simp, ?_, ?_⟩
    · intro i hi
      by_contra hxi
      have h1 : i ≤ s.max' hs := s.le_max' i (by simp [s, hxi])
      have h2 := Fin.le_iff_val_le_val.mp hi
      have h3 := Fin.le_iff_val_le_val.mp h1
      simp only at h2
      omega
    · intro j hj
      apply hyj
      have h2 := Fin.lt_def.mp hj
      simp only at h2
      exact Fin.le_iff_val_le_val.mpr (by omega)
  · rintro ⟨p, -, hxp, hyp⟩ i j hji
    by_cases hi : p ≤ i
    · simp [hxp i hi]
    · push Not at hi
      simp [hyp j (lt_of_le_of_lt hji hi)]

/-- Complex form: the dyad `x y*` (entries `x i * conj (y j)`) vanishes on and below the
diagonal iff `x` and `y` are separated by a cut `p` with `0 < p`. -/
theorem rankOne_strictUpperTriangular_iff_ferrers {N : ℕ} (x y : Fin N → ℂ) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    (∀ i j, j ≤ i → Matrix.vecMulVec x (star y) i j = 0) ↔
      ∃ p : Fin N, 0 < p.val ∧ (∀ i, p ≤ i → x i = 0) ∧ (∀ j, j < p → y j = 0) := by
  have hy' : star y ≠ 0 := by simpa using hy
  simp only [Matrix.vecMulVec_apply]
  rw [rankOne_strictUpperTriangular_iff_cut x (star y) hx hy']
  simp [Pi.star_apply]

end RankOne

/-! ### 2. `p`-step Neumann resolvent bound -/

section Neumann

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

theorem one_sub_smul_mul_geom_sum (R : E) (δ : ℂ) (p : ℕ) :
    (1 - δ • R) * (∑ k ∈ range p, δ ^ k • R ^ k) = 1 - δ ^ p • R ^ p := by
  simp_rw [← smul_pow]; exact mul_neg_geom_sum _ _

theorem geom_sum_mul_one_sub_smul (R : E) (δ : ℂ) (p : ℕ) :
    (∑ k ∈ range p, δ ^ k • R ^ k) * (1 - δ • R) = 1 - δ ^ p • R ^ p := by
  simp_rw [← smul_pow]; exact geom_sum_mul_neg _ _

/-- Exact `p`-step identities: with `Q = ∑_{k<p} δ^k R^{k+1}` and `R` the inverse of
`z_c • 1 - A`, both `((z_c - δ) • 1 - A) Q` and `Q ((z_c - δ) • 1 - A)` equal `1 - δ^p R^p`. -/
theorem neumann_pStep_resolvent_identity (A R : E) (zc δ : ℂ)
    (hRM : R * (zc • (1 : E) - A) = 1) (hMR : (zc • (1 : E) - A) * R = 1) (p : ℕ) :
    ((zc - δ) • (1 : E) - A) * (∑ k ∈ range p, δ ^ k • R ^ (k + 1)) = 1 - δ ^ p • R ^ p ∧
      (∑ k ∈ range p, δ ^ k • R ^ (k + 1)) * ((zc - δ) • (1 : E) - A) = 1 - δ ^ p • R ^ p := by
  have hN : (zc - δ) • (1 : E) - A = (zc • (1 : E) - A) - δ • 1 := by
    rw [sub_smul]; abel
  have hQ1 : (∑ k ∈ range p, δ ^ k • R ^ (k + 1)) = R * ∑ k ∈ range p, δ ^ k • R ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, pow_succ']
  have hQ2 : (∑ k ∈ range p, δ ^ k • R ^ (k + 1)) = (∑ k ∈ range p, δ ^ k • R ^ k) * R := by
    rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, pow_succ]
  have hL : ((zc • (1 : E) - A) - δ • 1) * R = 1 - δ • R := by
    rw [sub_mul, hMR, smul_mul_assoc, one_mul]
  have hR : R * ((zc • (1 : E) - A) - δ • 1) = 1 - δ • R := by
    rw [mul_sub, hRM, mul_smul_comm, mul_one]
  constructor
  · rw [hN, hQ1, ← mul_assoc, hL, one_sub_smul_mul_geom_sum]
  · rw [hN, hQ2, mul_assoc, hR, geom_sum_mul_one_sub_smul]

/-- Certified `p`-step cell bound for the resolvent. -/
theorem neumann_pStep_resolvent_cell_bound [CompleteSpace E] [NormOneClass E] (A R : E)
    (zc δ : ℂ) (hRM : R * (zc • (1 : E) - A) = 1) (hMR : (zc • (1 : E) - A) * R = 1) (p : ℕ)
    (hsmall : ‖δ‖ ^ p * ‖R ^ p‖ < 1) :
    ∃ B : E, B * ((zc - δ) • (1 : E) - A) = 1 ∧ ((zc - δ) • (1 : E) - A) * B = 1 ∧
      ‖B‖ ≤ (∑ k ∈ range p, ‖δ‖ ^ k * ‖R ^ (k + 1)‖) / (1 - ‖δ‖ ^ p * ‖R ^ p‖) := by
  set T : E := δ ^ p • R ^ p with hTdef
  have hTle : ‖T‖ ≤ ‖δ‖ ^ p * ‖R ^ p‖ := by
    rw [hTdef, norm_smul, norm_pow]
  have hT : ‖T‖ < 1 := lt_of_le_of_lt hTle hsmall
  set Q : E := ∑ k ∈ range p, δ ^ k • R ^ (k + 1) with hQdef
  set G : E := ∑' n : ℕ, T ^ n with hGdef
  set Nz : E := (zc - δ) • (1 : E) - A with hNz
  obtain ⟨hNQ, hQN⟩ := neumann_pStep_resolvent_identity A R zc δ hRM hMR p
  have hright : Nz * (Q * G) = 1 := by
    rw [← mul_assoc, hNQ]; exact mul_neg_geom_series T hT
  have hleft' : (G * Q) * Nz = 1 := by
    rw [mul_assoc, hQN]; exact geom_series_mul_neg T hT
  have hGQ : G * Q = Q * G := by
    calc G * Q = (G * Q) * (Nz * (Q * G)) := by rw [hright, mul_one]
      _ = ((G * Q) * Nz) * (Q * G) := by simp only [mul_assoc]
      _ = Q * G := by rw [hleft', one_mul]
  refine ⟨Q * G, by rw [← hGQ]; exact hleft', hright, ?_⟩
  have hQn : ‖Q‖ ≤ ∑ k ∈ range p, ‖δ‖ ^ k * ‖R ^ (k + 1)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun k _ => ?_
    rw [norm_smul, norm_pow]
  have hGn : ‖G‖ ≤ (1 - ‖δ‖ ^ p * ‖R ^ p‖)⁻¹ := by
    have h1 := tsum_geometric_le_of_norm_lt_one T hT
    rw [norm_one, sub_self, zero_add] at h1
    refine h1.trans ?_
    exact inv_anti₀ (by linarith) (by linarith)
  rw [div_eq_mul_inv]
  calc ‖Q * G‖ ≤ ‖Q‖ * ‖G‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul hQn hGn (norm_nonneg _)
        (sum_nonneg fun k _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

/-- First-order case `p = 1`: `‖((z_c - δ) • 1 - A)⁻¹‖ ≤ ‖R‖ / (1 - ‖δ‖ ‖R‖)`. -/
theorem neumann_oneStep_resolvent_bound [CompleteSpace E] [NormOneClass E] (A R : E)
    (zc δ : ℂ) (hRM : R * (zc • (1 : E) - A) = 1) (hMR : (zc • (1 : E) - A) * R = 1)
    (hsmall : ‖δ‖ * ‖R‖ < 1) :
    ∃ B : E, B * ((zc - δ) • (1 : E) - A) = 1 ∧ ((zc - δ) • (1 : E) - A) * B = 1 ∧
      ‖B‖ ≤ ‖R‖ / (1 - ‖δ‖ * ‖R‖) := by
  have h := neumann_pStep_resolvent_cell_bound A R zc δ hRM hMR 1 (by simpa using hsmall)
  simpa using h

/-- Resolvent form of the cell bound, with Mathlib's `resolvent`. -/
theorem norm_resolvent_le_neumann_pStep [CompleteSpace E] [NormOneClass E] (A : E) (zc δ : ℂ)
    (hzc : zc ∈ resolventSet ℂ A) (p : ℕ)
    (hsmall : ‖δ‖ ^ p * ‖resolvent A zc ^ p‖ < 1) :
    zc - δ ∈ resolventSet ℂ A ∧
      ‖resolvent A (zc - δ)‖ ≤ (∑ k ∈ range p, ‖δ‖ ^ k * ‖resolvent A zc ^ (k + 1)‖) /
        (1 - ‖δ‖ ^ p * ‖resolvent A zc ^ p‖) := by
  have hu : IsUnit (zc • (1 : E) - A) := by
    simpa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] using hzc
  have hRM : resolvent A zc * (zc • (1 : E) - A) = 1 := by
    rw [resolvent, Algebra.algebraMap_eq_smul_one]; exact Ring.inverse_mul_cancel _ hu
  have hMR : (zc • (1 : E) - A) * resolvent A zc = 1 := by
    rw [resolvent, Algebra.algebraMap_eq_smul_one]; exact Ring.mul_inverse_cancel _ hu
  obtain ⟨B, hB1, hB2, hB⟩ :=
    neumann_pStep_resolvent_cell_bound A (resolvent A zc) zc δ hRM hMR p hsmall
  let u : Eˣ := ⟨(zc - δ) • (1 : E) - A, B, hB2, hB1⟩
  have hres : resolvent A (zc - δ) = B := by
    rw [resolvent, Algebra.algebraMap_eq_smul_one]
    exact Ring.inverse_unit u
  refine ⟨?_, hres ▸ hB⟩
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]
  exact u.isUnit

end Neumann

/-! ### 3. Kreiss rigidity at a unimodular point -/

section Kreiss

theorem eq_zero_of_forall_pos_le_mul {a c : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 < t → a ≤ t * c) :
    a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  have hc1 : 0 < |c| + 1 := by positivity
  set t := a / (2 * (|c| + 1)) with ht
  have htpos : 0 < t := by positivity
  have h1 := h t htpos
  have h2 : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) htpos.le
  have h3 : t * (|c| + 1) = a / 2 := by rw [ht]; field_simp
  nlinarith

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- One downward step: if `Θ ^ (j + 2) = 0` and `μ • 1 + Θ` satisfies the Kreiss bound with
`‖μ‖ = 1`, then `Θ ^ (j + 1) = 0`. -/
theorem pow_succ_eq_zero_of_kreiss_unimodular (μ : ℂ) (hμ : ‖μ‖ = 1) (Θ : E) (K : ℝ)
    (hK : ∀ z : ℂ, 1 < ‖z‖ →
      ∃ B : E, B * (z • (1 : E) - (μ • (1 : E) + Θ)) = 1 ∧ ‖B‖ ≤ K / (‖z‖ - 1))
    (j : ℕ) (hj : Θ ^ (j + 2) = 0) : Θ ^ (j + 1) = 0 := by
  have key : ∀ t : ℝ, 0 < t → ‖Θ ^ (j + 1)‖ ≤ t * ((K + 1) * ‖Θ ^ j‖) := by
    intro t ht
    set z : ℂ := μ * (1 + t) with hz
    have hzn : ‖z‖ = 1 + t := by
      rw [hz, norm_mul, hμ, one_mul]
      have : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    obtain ⟨B, hB, hBn⟩ := hK z (by rw [hzn]; linarith)
    set w : ℂ := z - μ with hw
    have hwn : ‖w‖ = t := by
      have : w = μ * t := by rw [hw, hz]; ring
      rw [this, norm_mul, hμ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hM : z • (1 : E) - (μ • (1 : E) + Θ) = w • (1 : E) - Θ := by
      rw [hw, sub_smul]; abel
    rw [hM] at hB
    rw [hzn, add_sub_cancel_left] at hBn
    have hprod : (w • (1 : E) - Θ) * ((w • (1 : E) + Θ) * Θ ^ j) = w ^ 2 • Θ ^ j := by
      have e1 : (w • (1 : E) + Θ) * Θ ^ j = w • Θ ^ j + Θ ^ (j + 1) := by
        rw [add_mul, smul_mul_assoc, one_mul, pow_succ']
      rw [e1, sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
        mul_smul_comm, ← pow_succ', ← pow_succ', hj, smul_smul, sq]
      abel
    have hid : Θ ^ (j + 1) = w ^ 2 • (B * Θ ^ j) - w • Θ ^ j := by
      have : B * (w ^ 2 • Θ ^ j) = w • Θ ^ j + Θ ^ (j + 1) := by
        rw [← hprod, ← mul_assoc, hB, one_mul, add_mul, smul_mul_assoc, one_mul, pow_succ']
      rw [← mul_smul_comm, this]; abel
    rw [hid]
    calc ‖w ^ 2 • (B * Θ ^ j) - w • Θ ^ j‖
        ≤ ‖w ^ 2 • (B * Θ ^ j)‖ + ‖w • Θ ^ j‖ := norm_sub_le _ _
      _ ≤ t ^ 2 * (‖B‖ * ‖Θ ^ j‖) + t * ‖Θ ^ j‖ := by
          rw [norm_smul, norm_smul, norm_pow, hwn]
          gcongr
          exact norm_mul_le _ _
      _ ≤ t ^ 2 * ((K / t) * ‖Θ ^ j‖) + t * ‖Θ ^ j‖ := by
          gcongr
      _ = t * ((K + 1) * ‖Θ ^ j‖) := by field_simp
  exact norm_eq_zero.mp (eq_zero_of_forall_pos_le_mul (norm_nonneg _) key)

/-- **Kreiss rigidity at a unimodular point.**  If `‖μ‖ = 1`, `Θ ^ N = 0` and the left
inverses of `z • 1 - (μ • 1 + Θ)` satisfy the Kreiss bound for `‖z‖ > 1`, then `Θ = 0`. -/
theorem kreiss_unimodular_singleton_eq_scalar (μ : ℂ) (hμ : ‖μ‖ = 1) (Θ : E) (K : ℝ)
    (hK : ∀ z : ℂ, 1 < ‖z‖ →
      ∃ B : E, B * (z • (1 : E) - (μ • (1 : E) + Θ)) = 1 ∧ ‖B‖ ≤ K / (‖z‖ - 1))
    (N : ℕ) (hN : Θ ^ N = 0) : Θ = 0 := by
  have main : ∀ n : ℕ, Θ ^ (n + 1) = 0 → Θ = 0 := by
    intro n
    induction n with
    | zero => intro h; simpa using h
    | succ n ih => intro h; exact ih (pow_succ_eq_zero_of_kreiss_unimodular μ hμ Θ K hK n h)
  cases N with
  | zero =>
    rw [pow_zero] at hN
    calc Θ = Θ * 1 := (mul_one Θ).symm
      _ = 0 := by rw [hN, mul_zero]
  | succ n => exact main n hN

/-- Consequence: the powers of `μ • 1 + Θ` are isometric multiples of `1`. -/
theorem norm_pow_eq_one_of_kreiss_unimodular_singleton [NormOneClass E] (μ : ℂ)
    (hμ : ‖μ‖ = 1) (Θ : E) (K : ℝ)
    (hK : ∀ z : ℂ, 1 < ‖z‖ →
      ∃ B : E, B * (z • (1 : E) - (μ • (1 : E) + Θ)) = 1 ∧ ‖B‖ ≤ K / (‖z‖ - 1))
    (N : ℕ) (hN : Θ ^ N = 0) (n : ℕ) : ‖(μ • (1 : E) + Θ) ^ n‖ = 1 := by
  rw [kreiss_unimodular_singleton_eq_scalar μ hμ Θ K hK N hN, add_zero, smul_pow, one_pow,
    norm_smul, norm_one, mul_one, norm_pow, hμ, one_pow]

open OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix in
/-- The same rigidity stated with the `KreissOutside` predicate. -/
theorem kreissOutside_unimodular_nilpotent_eq_zero [CompleteSpace E] (μ : ℂ) (hμ : ‖μ‖ = 1)
    (Θ : E) (K : ℝ) (hK : KreissOutside (μ • (1 : E) + Θ) K) (N : ℕ) (hN : Θ ^ N = 0) :
    Θ = 0 := by
  refine kreiss_unimodular_singleton_eq_scalar μ hμ Θ K (fun z hz => ?_) N hN
  obtain ⟨hzr, hzb⟩ := hK z hz
  have hu : IsUnit (algebraMap ℂ E z - (μ • (1 : E) + Θ)) := hzr
  refine ⟨resolvent (μ • (1 : E) + Θ) z, ?_, hzb⟩
  have hz1 : z • (1 : E) = algebraMap ℂ E z := (Algebra.algebraMap_eq_smul_one z).symm
  rw [resolvent, hz1]
  exact Ring.inverse_mul_cancel _ hu

open OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix in
/-- Converse: `μ • 1` with `‖μ‖ ≤ 1` satisfies the Kreiss condition with constant `1`. -/
theorem kreissOutside_smul_one [CompleteSpace E] [NormOneClass E] (μ : ℂ) (hμ : ‖μ‖ ≤ 1) :
    KreissOutside (μ • (1 : E)) 1 := by
  intro z hz
  have hne : z - μ ≠ 0 := by
    intro h
    have : z = μ := sub_eq_zero.mp h
    rw [this] at hz; linarith
  have hM : algebraMap ℂ E z - μ • (1 : E) = (z - μ) • (1 : E) := by
    rw [Algebra.algebraMap_eq_smul_one, sub_smul]
  let u : Eˣ := ⟨(z - μ) • (1 : E), (z - μ)⁻¹ • (1 : E),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]⟩
  have hres : resolvent (μ • (1 : E)) z = (z - μ)⁻¹ • (1 : E) := by
    rw [resolvent, hM]; exact Ring.inverse_unit u
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_resolventSet_iff, hM]; exact u.isUnit
  · rw [hres, norm_smul, norm_one, mul_one, norm_inv]
    have h1 : ‖z‖ - 1 ≤ ‖z - μ‖ := by
      have := norm_sub_norm_le z μ; linarith
    have h2 : 0 < ‖z‖ - 1 := by linarith
    rw [one_div]
    exact inv_anti₀ h2 h1

end Kreiss

end OperatorTheoryNotes.CertifiedKreissAndSchurRadical
