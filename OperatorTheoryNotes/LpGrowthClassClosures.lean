import Mathlib
import OperatorTheoryNotes.LpWeightedCrouzeixTransfer
import OperatorTheoryNotes.WeightedShiftSharpGrowth
import OperatorTheoryNotes.CrouzeixPalenciaGeneral

/-!
# Closure properties of the `n^{α_p}` growth class on `ℓ_p^n`

Let `1 < p < ∞`, `α_p = |1/p - 1/2|`, and let `W_p(T)` be the spatial numerical range of a matrix
on `ℓ_p^ι` (`spatialRangeN`). V. Müller and Y. Tomilov (arXiv:2606.22693, Question 4.18) ask
whether `‖f(T)‖_{p→p} ≤ C_p n^{α_p} sup_{W_p(T)} |f|` for all `n × n` matrices `T`. This module
records elementary closure properties of the class of matrices satisfying such a bound
(`HasWBoundFor p T (C n^{α_p})`), and assembles the classes known so far.

Main statements (all machine-checked):

* `hasWBoundFor_of_lpN_bound`: the norm form of the estimate implies `HasWBoundFor`;
  `normal_hasWBoundFor`: normal matrices satisfy the bound with `C = 1` (via `σ(T) ⊆ W_p(T)`,
  `spectrum_subset_spatialRangeN`, and the spectral theorem in `ℓ_2`).
* `norm_sum_mul_dualC_le` (Hölder with `‖J x‖_q = ‖x‖_p^{p-1}`), `resolvent_lower_bound`,
  `infDist_mul_lpN_le`: the Lumer estimate `dist(z, W_p(T)) ‖x‖_p ≤ ‖(z - T) x‖_p` on `ℓ_p^ι`;
  `resolvent_inv_bound`: for `z ∉ closure W_p(T)`,
  `dist(z, W_p(T)) ‖(z - T)⁻¹ y‖_p ≤ ‖y‖_p`.
* `aeval_fromBlocks`, `spatialRangeN_subset_fromBlocks_left/right`, `fromBlocks_hasWBoundFor`:
  the estimate passes to `A ⊕ B` with the same constant; `fromBlocks_hasWBoundFor_growth` and
  `blockDiagonal'_hasWBoundFor_growth`: constants `C n_j^{a}` for the blocks (`a ≥ 0`) give
  `C n^{a}` for the direct sum, `n = ∑ n_j`. (The range itself is the convex join
  `W_p(A ⊕ B) = {t w₁ + (1 - t) w₂}` by `LpSpatialNumericalRange.spatialRangeN_fromBlocks`; this is
  in general not `conv(W_p(A) ∪ W_p(B))`, and it is not needed here, only the inclusions of the
  summand ranges.)
* `hasWBoundFor_affine`: the class is invariant under `T ↦ c T + w I`;
  `hasWBoundFor_reindex`: and under permutations of the coordinates.
* `truncShift_hasWBoundFor`: `S_n` satisfies the bound with `C = 1 + √2` (Crouzeix–Palencia,
  `CrouzeixPalenciaGeneral.crouzeixPalenciaBound`, and `W_2(S_n) ⊆ W_p(S_n)`);
  `blockDiagonal'_normal_or_weightedShift`: every block-diagonal matrix whose blocks are normal
  matrices or weighted shifts with nonnegative weights (zero weights allowed, so the class
  contains all direct sums of weighted shifts, cyclic shifts and normal blocks) satisfies
  `‖f(T)‖_{p→p} ≤ e (1 + √2) n^{α_p} sup_{W_p(T)} |f|`.

Remark (paper level; Lean constants unchanged): for weighted shifts the factor `1 + √2` can be
dropped (von Neumann's inequality after the diagonal similarity, see `WeightedShiftSharpGrowth`);
for `S_n`, since `W_2(S_n)` is a disc, `1 + √2` can be replaced by `2` (Okubo–Ando, Manuscripta
Math. 16 (1975) 385–394).

Open: Question 4.18 for general matrices. Nothing here bounds `C^W_{n,p}` over all `T`.
-/

open Real Complex Set Polynomial

namespace OperatorTheoryNotes.LpGrowthClassClosures

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.LpTwoCrouzeixFiniteness OperatorTheoryNotes.LpWeightedCrouzeixTransfer
  OperatorTheoryNotes.HilbertRangeInsideLpRange OperatorTheoryNotes.WeightedShiftUniformBound
  OperatorTheoryNotes.WeightedShiftSharpGrowth OperatorTheoryNotes.CrouzeixPalenciaGeneral

noncomputable section

set_option linter.unusedSectionVars false

section Single

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Normal matrices -/

/-- The norm form `‖f(T) x‖_p ≤ K M ‖x‖_p` of the estimate implies `HasWBoundFor p T K`. -/
theorem hasWBoundFor_of_lpN_bound {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (f : ℂ[X]) (M : ℝ), 0 ≤ M → (∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) →
      ∀ x : ι → ℂ, lpN p ((aeval T f).mulVec x) ≤ K * M * lpN p x) :
    HasWBoundFor p T K := by
  intro f M hM0 hM x
  exact (lpN_le_iff_sum_rpow hp (mul_nonneg hK hM0)).1 (h f M hM0 hM x)

/-- **Normal matrices** satisfy `‖f(T)‖_{p→p} ≤ n^{α_p} sup_{W_p(T)} |f|`, `n = card ι`. -/
theorem normal_hasWBoundFor {p : ℝ} (hp : 1 ≤ p) (T : Matrix ι ι ℂ) [IsStarNormal T] :
    HasWBoundFor p T ((Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro f M _ _ x; simp
  exact hasWBoundFor_of_lpN_bound hp0 T (by positivity)
    fun f M hM0 hM x => normal_crouzeix_upper hp T f hM0 hM x

/-! ## The Lumer resolvent estimate on `ℓ_p^ι` -/

lemma norm_dualC {p : ℝ} (hp : 1 < p) (z : ℂ) : ‖dualC p z‖ = ‖z‖ ^ (p - 1) := by
  unfold dualC
  rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases eq_or_ne z 0 with hz | hz
  · subst hz; simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add_one (norm_ne_zero_iff.2 hz)]
    ring

/-- **Hölder step.** `|∑ y_j (J x)_j| ≤ ‖y‖_p (∑ |x_j|^p)^{1 - 1/p}`, i.e. `‖J x‖_q = ‖x‖_p^{p-1}`. -/
theorem norm_sum_mul_dualC_le {p : ℝ} (hp : 1 < p) (y x : ι → ℂ) :
    ‖∑ j, y j * dualC p (x j)‖ ≤ lpN p y * (∑ j, ‖x j‖ ^ p) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq : Real.conjExponent p = p / (p - 1) := rfl
  have h1 : ‖∑ j, y j * dualC p (x j)‖ ≤ ∑ j, ‖y j‖ * ‖x j‖ ^ (p - 1) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_dualC hp]
  have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun j => ‖y j‖)
    (g := fun j => ‖x j‖ ^ (p - 1)) hpq (fun j _ => norm_nonneg _)
    (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpow : ∀ j, (‖x j‖ ^ (p - 1)) ^ Real.conjExponent p = ‖x j‖ ^ p := fun j => by
    rw [← Real.rpow_mul (norm_nonneg _), hq, mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  simp only [hpow] at h2
  have hexp : 1 / Real.conjExponent p = 1 - 1 / p := by
    rw [hq]; field_simp
  rw [hexp] at h2
  exact h1.trans h2

/-- **Lumer's resolvent estimate on `ℓ_p^ι`.** If `d ≤ |z - w|` for every `w ∈ W_p(T)`, then
`d ‖x‖_p ≤ ‖(z - T) x‖_p`. -/
theorem resolvent_lower_bound {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (z : ℂ) {d : ℝ}
    (hd : ∀ w ∈ spatialRangeN p T, d ≤ ‖z - w‖) (x : ι → ℂ) :
    d * lpN p x ≤ lpN p ((z • (1 : Matrix ι ι ℂ) - T).mulVec x) := by
  have hp0 : 0 < p := by linarith
  set m := ∑ j, ‖x j‖ ^ p with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hlx : lpN p x = m ^ (1 / p) := rfl
  rcases eq_or_lt_of_le hm0 with h0 | h0
  · rw [hlx, ← h0, Real.zero_rpow (by positivity), mul_zero]
    exact lpN_nonneg _ _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · exfalso; simp [hm] at h0
  obtain ⟨w, hw, hxw⟩ := pairingN_eq_mass_smul hp0 T x ⟨_, diag_mem_spatialRangeN hp0 T j₀⟩
  set y := (z • (1 : Matrix ι ι ℂ) - T).mulVec x with hy
  have hpair : ∑ j, y j * dualC p (x j) = (m : ℂ) * (z - w) := by
    have hsplit : ∀ j, y j * dualC p (x j)
        = z * ((‖x j‖ ^ p : ℝ) : ℂ) - (T.mulVec x) j * starRingEnd ℂ (x j)
          * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ) := by
      intro j
      rw [← mul_dualC hp0 (x j)]
      simp only [hy, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, dualC]
      ring
    simp only [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, ← hm]
    have : ∑ j, (T.mulVec x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)
        = pairingN p T x := rfl
    rw [this, hxw]
    ring
  have hH := norm_sum_mul_dualC_le hp y x
  rw [hpair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0, ← hm] at hH
  have hmd : m * d ≤ lpN p y * m ^ (1 - 1 / p) :=
    (mul_le_mul_of_nonneg_left (hd w hw) hm0).trans hH
  have hpos : 0 < m ^ (1 - 1 / p) := Real.rpow_pos_of_pos h0 _
  rw [hlx]
  have this : m ^ (1 - 1 / p) * (d * m ^ (1 / p)) ≤ m ^ (1 - 1 / p) * lpN p y := by
    rw [show m ^ (1 - 1 / p) * (d * m ^ (1 / p)) = (m ^ (1 - 1 / p) * m ^ (1 / p)) * d by ring,
      ← Real.rpow_add h0, show 1 - 1 / p + 1 / p = (1 : ℝ) by ring, Real.rpow_one]
    linarith
  exact le_of_mul_le_mul_left this hpos

/-- `dist(z, W_p(T)) ‖x‖_p ≤ ‖(z - T) x‖_p`. -/
theorem infDist_mul_lpN_le {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (z : ℂ) (x : ι → ℂ) :
    Metric.infDist z (spatialRangeN p T) * lpN p x
      ≤ lpN p ((z • (1 : Matrix ι ι ℂ) - T).mulVec x) :=
  resolvent_lower_bound hp T z
    (fun w hw => by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw) x

/-- **Resolvent bound.** For `z ∉ closure W_p(T)`, `z - T` is invertible and
`dist(z, W_p(T)) ‖(z - T)⁻¹ y‖_p ≤ ‖y‖_p`, i.e. `‖(z - T)⁻¹‖_{p→p} ≤ 1 / dist(z, W_p(T))`. -/
theorem resolvent_inv_bound [Nonempty ι] {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {z : ℂ}
    (hz : z ∉ closure (spatialRangeN p T)) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - T) ∧ 0 < Metric.infDist z (spatialRangeN p T) ∧
      ∀ y : ι → ℂ, Metric.infDist z (spatialRangeN p T)
        * lpN p ((z • (1 : Matrix ι ι ℂ) - T)⁻¹.mulVec y) ≤ lpN p y := by
  have hp0 : 0 < p := by linarith
  have hspec : z ∉ spectrum ℂ T := fun h =>
    hz (subset_closure (spectrum_subset_spatialRangeN hp0 T h))
  have hU : IsUnit (z • (1 : Matrix ι ι ℂ) - T) := by
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hspec
    exact hspec
  refine ⟨hU, ?_, fun y => ?_⟩
  · obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact (Metric.infDist_pos_iff_notMem_closure ⟨_, diag_mem_spatialRangeN hp0 T j₀⟩).1 hz
  · have hdet : IsUnit (z • (1 : Matrix ι ι ℂ) - T).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 hU
    have h := infDist_mul_lpN_le hp T z ((z • (1 : Matrix ι ι ℂ) - T)⁻¹.mulVec y)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h

/-! ## Affine maps and permutations -/

theorem aeval_smul_add_smul_one (T : Matrix ι ι ℂ) (c w : ℂ) (f : ℂ[X]) :
    aeval (c • T + w • (1 : Matrix ι ι ℂ)) f = aeval T (f.comp (C c * X + C w)) := by
  rw [aeval_comp]
  congr 1
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- The class is invariant under affine maps `T ↦ c T + w I`. -/
theorem hasWBoundFor_affine {p : ℝ} (hp : 0 < p) {T : Matrix ι ι ℂ} {K : ℝ}
    (h : HasWBoundFor p T K) (c w : ℂ) :
    HasWBoundFor p (c • T + w • (1 : Matrix ι ι ℂ)) K := by
  intro f M hM0 hM x
  rw [aeval_smul_add_smul_one]
  refine h _ M hM0 (fun u hu => ?_) x
  obtain ⟨y, hy, rfl⟩ := hu
  have hmem : c * pairingN p T y + w ∈ spatialRangeN p (c • T + w • (1 : Matrix ι ι ℂ)) :=
    ⟨y, hy, by rw [pairingN_smul_add_smul_one hp, hy]; simp⟩
  have := hM _ hmem
  simpa [eval_comp] using this

theorem aeval_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (T : Matrix ι ι ℂ)
    (f : ℂ[X]) : aeval (Matrix.reindex e e T) f = Matrix.reindex e e (aeval T f) := by
  have := aeval_algHom_apply (Matrix.reindexAlgEquiv ℂ ℂ e) T f
  simpa using this

/-- The class is invariant under permutations of the coordinates. -/
theorem hasWBoundFor_reindex {p : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {T : Matrix ι ι ℂ} {K : ℝ} (h : HasWBoundFor p T K) :
    HasWBoundFor p (Matrix.reindex e e T) K := by
  intro f M hM0 hM x
  rw [spatialRangeN_reindex] at hM
  have h1 := h f M hM0 hM (x ∘ e)
  rw [aeval_reindex, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hx : x ∘ e.symm.symm = x ∘ e := rfl
  rw [hx]
  have hs1 : ∑ j, ‖((aeval T f).mulVec (x ∘ e) ∘ e.symm) j‖ ^ p
      = ∑ j, ‖((aeval T f).mulVec (x ∘ e)) j‖ ^ p :=
    Equiv.sum_comp e.symm (fun j => ‖((aeval T f).mulVec (x ∘ e)) j‖ ^ p)
  have hs2 : ∑ j, ‖(x ∘ e) j‖ ^ p = ∑ j, ‖x j‖ ^ p :=
    Equiv.sum_comp e (fun j => ‖x j‖ ^ p)
  rw [hs1, ← hs2]
  exact h1

end Single

/-! ## Direct sums -/

section TwoBlocks

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aeval_fromBlocks (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (f : ℂ[X]) :
    aeval (Matrix.fromBlocks A 0 0 B) f = Matrix.fromBlocks (aeval A f) 0 0 (aeval B f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, map_add, map_add, Matrix.fromBlocks_add]
    simp
  | monomial n c =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    rw [Matrix.fromBlocks_diagonal_pow, Matrix.fromBlocks_smul]
    simp

theorem spatialRangeN_subset_fromBlocks_left {p : ℝ} (hp : 0 < p) (A : Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) : spatialRangeN p A ⊆ spatialRangeN p (Matrix.fromBlocks A 0 0 B) := by
  rintro z ⟨y, hy, rfl⟩
  refine ⟨Sum.elim y 0, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]; simp [hy, Real.zero_rpow hp.ne']
  · rw [pairingN_fromBlocks]
    have h1 : (Sum.elim y 0 : ι ⊕ κ → ℂ) ∘ Sum.inl = y := rfl
    have h2 : (Sum.elim y 0 : ι ⊕ κ → ℂ) ∘ Sum.inr = 0 := rfl
    rw [h1, h2, pairingN_zero, add_zero]

theorem spatialRangeN_subset_fromBlocks_right {p : ℝ} (hp : 0 < p) (A : Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) : spatialRangeN p B ⊆ spatialRangeN p (Matrix.fromBlocks A 0 0 B) := by
  rintro z ⟨y, hy, rfl⟩
  refine ⟨Sum.elim 0 y, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]; simp [hy, Real.zero_rpow hp.ne']
  · rw [pairingN_fromBlocks]
    have h1 : (Sum.elim 0 y : ι ⊕ κ → ℂ) ∘ Sum.inl = 0 := rfl
    have h2 : (Sum.elim 0 y : ι ⊕ κ → ℂ) ∘ Sum.inr = y := rfl
    rw [h1, h2, pairingN_zero, zero_add]

/-- A Crouzeix-type estimate with constant `K` for `A` and `B` passes to `A ⊕ B`. -/
theorem fromBlocks_hasWBoundFor {p : ℝ} (hp : 0 < p) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    {K : ℝ} (hA : HasWBoundFor p A K) (hB : HasWBoundFor p B K) :
    HasWBoundFor p (Matrix.fromBlocks A 0 0 B) K := by
  intro f M hM0 hM x
  have h1 := hA f M hM0 (fun z hz => hM z (spatialRangeN_subset_fromBlocks_left hp A B hz))
    (x ∘ Sum.inl)
  have h2 := hB f M hM0 (fun z hz => hM z (spatialRangeN_subset_fromBlocks_right hp A B hz))
    (x ∘ Sum.inr)
  rw [aeval_fromBlocks, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type,
    mul_add]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  exact add_le_add h1 h2

/-- **Growth form.** If `A` and `B` satisfy the estimate with constants `C n_A^a` and `C n_B^a`
(`a ≥ 0`, `C ≥ 0`), then `A ⊕ B` satisfies it with `C (n_A + n_B)^a`. -/
theorem fromBlocks_hasWBoundFor_growth {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 ≤ C)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : HasWBoundFor p A (C * (Fintype.card ι : ℝ) ^ a))
    (hB : HasWBoundFor p B (C * (Fintype.card κ : ℝ) ^ a)) :
    HasWBoundFor p (Matrix.fromBlocks A 0 0 B) (C * (Fintype.card (ι ⊕ κ) : ℝ) ^ a) := by
  have hmono : ∀ m : ℕ, m ≤ Fintype.card (ι ⊕ κ) →
      C * (m : ℝ) ^ a ≤ C * (Fintype.card (ι ⊕ κ) : ℝ) ^ a := fun m hm =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) ha) hC
  refine fromBlocks_hasWBoundFor hp
    (HasWBoundFor.mono hp hA (by positivity) (hmono _ ?_))
    (HasWBoundFor.mono hp hB (by positivity) (hmono _ ?_))
  · rw [Fintype.card_sum]; omega
  · rw [Fintype.card_sum]; omega

end TwoBlocks

section ManyBlocks

variable {K : Type} [Fintype K] [DecidableEq K] {κ : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)]

/-- **Growth form for finitely many blocks.** If every block `T_k` satisfies the estimate with
constant `C n_k^a` (`a ≥ 0`, `C ≥ 0`), then `⊕_k T_k` satisfies it with `C n^a`, `n = ∑ n_k`. -/
theorem blockDiagonal'_hasWBoundFor_growth {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (T : ∀ k, Matrix (κ k) (κ k) ℂ)
    (hT : ∀ k, HasWBoundFor p (T k) (C * (Fintype.card (κ k) : ℝ) ^ a)) :
    HasWBoundFor p (Matrix.blockDiagonal' T) (C * (Fintype.card (Σ k, κ k) : ℝ) ^ a) := by
  refine blockDiagonal'_hasWBoundFor hp T fun k => ?_
  refine HasWBoundFor.mono hp (hT k) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ ha) hC)
  rw [Fintype.card_sigma]
  exact_mod_cast Finset.single_le_sum (f := fun k => Fintype.card (κ k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

end ManyBlocks

/-! ## Classes with growth `n^{α_p}` -/

/-- The truncated shift satisfies the estimate with constant `(1 + √2) n^{α_p}`. -/
theorem truncShift_hasWBoundFor {p : ℝ} (hp : 1 < p) (n : ℕ) :
    HasWBoundFor p (truncShift n) ((1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have := hasWBoundFor_of_crouzeixPalencia hp (truncShift n) (crouzeixPalenciaBound _)
    (hilbert_subset_truncShift hp n)
  simpa using this

/-- **Direct sums of normal blocks and weighted shifts.** If every block of a block-diagonal
matrix on `ℓ_p^n` is normal or a weighted shift with nonnegative weights, then
`‖f(T)‖_{p→p} ≤ e (1 + √2) n^{α_p} sup_{W_p(T)} |f|`. -/
theorem blockDiagonal'_normal_or_weightedShift {p : ℝ} (hp : 1 < p) {K : Type} [Fintype K]
    [DecidableEq K] (s : K → ℕ) (T : ∀ k, Matrix (Fin (s k)) (Fin (s k)) ℂ)
    (hT : ∀ k, IsStarNormal (T k) ∨ ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ T k = weightedShift (s k) w) :
    HasWBoundFor p (Matrix.blockDiagonal' T)
      (Real.exp 1 * (1 + √2) * (Fintype.card (Σ k, Fin (s k)) : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have hC1 : 1 ≤ Real.exp 1 * (1 + √2) := by
    have h1 : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : 1 ≤ 1 + √2 := by have := Real.sqrt_nonneg 2; linarith
    nlinarith
  refine blockDiagonal'_hasWBoundFor_growth hp0 (abs_nonneg _) (by linarith) T fun k => ?_
  rcases hT k with hN | ⟨w, hw, hTk⟩
  · have := hN
    have := normal_hasWBoundFor hp.le (T k)
    refine HasWBoundFor.mono hp0 this (by positivity) ?_
    have h0 : 0 ≤ (Fintype.card (Fin (s k)) : ℝ) ^ |1 / p - 1 / 2| := by positivity
    nlinarith
  · rw [hTk]
    simpa using weightedShift_hasWBoundFor hp (s k) w hw

end

end OperatorTheoryNotes.LpGrowthClassClosures
