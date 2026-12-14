import Mathlib
import OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

/-!
# Kreiss bounds for elements with finitely many unimodular spectral points

Let `𝔸` be a complex normed algebra (completeness is not used) and let `A ∈ 𝔸` satisfy the Kreiss resolvent condition
`‖(z - A)⁻¹‖ ≤ K / (|z| - 1)` for `|z| > 1` (`KreissOutside A K`).

## Results

* `sub_smul_mul_eq_zero_of_sq` and `sub_smul_mul_eq_zero_of_pow`: for `|λ| = 1`, the Kreiss
  condition excludes Jordan chains at `λ`: `(A - λ)^j X = 0` (`j ≥ 1`) implies `(A - λ) X = 0`.
* `resolvent_eq_sum_of_decomp`: if `A = ∑ λ_i P_i` for a complete family of orthogonal
  idempotents `P_i`, then `(z - A)⁻¹ = ∑ (z - λ_i)⁻¹ P_i` off `{λ_i}`.
* `norm_proj_le_of_kreiss`: if moreover the `λ_i` are distinct and unimodular, then
  `‖P_j‖ ≤ K` for every `j` (the residue of `(z - A)⁻¹` at `λ_j` is the radial limit of
  `(z - λ_j)(z - A)⁻¹`).
* `aeval_eq_sum_of_decomp`: `p(A) = ∑ p(λ_i) P_i`.
* `norm_aeval_le_of_kreiss_unimodular` (main result): if `(A - λ_i)^{e} P_i = 0` for a complete
  family of orthogonal idempotents and distinct unimodular `λ_0, …, λ_{m-1}`, then
  `‖p(A)‖ ≤ K ∑_i |p(λ_i)| ≤ m K sup_{|w| = 1} |p(w)|` for every polynomial `p`,
  and `‖A ^ k‖ ≤ m K` for every `k` (`norm_pow_le_card_mul_of_kreiss_unimodular`).

In `M_n(ℂ)` with any algebra norm, every matrix with spectrum in the unit circle and `m` distinct
eigenvalues has such a decomposition (generalized eigenprojections, `e = n`), so its power bound
is at most `m K(A)`, independently of `n` and of the degree of `p`. This decomposition is not
formalized here: it enters the theorems as a hypothesis.

## Context and status

Spijker's form of the Kreiss matrix theorem gives `sup_k ‖A^k‖ ≤ e n K(A)` for `A ∈ M_n`;
Nikolski (St. Petersburg Math. J. 25 (2014)) asked whether, for fixed `K`, the optimal bound
`P(n, K)` is sublinear in `n`, proved `sup_k ‖A^k‖ ≤ 2πK n^{1-ε}` for diagonalizable matrices
with unimodular spectrum (`ε` depending on the eigenbasis), and showed `P(n, K) ≥ n^{1-2/K}/5`
for `K > π + 1`. The general sublinearity question is OPEN and is not addressed here.
The bound of this file replaces `n` by the number `m` of distinct eigenvalues in the unimodular
case; it is elementary (the residue bound `‖P_j‖ ≤ K` is classical) and is recorded as a
formal, constant-explicit statement. For general spectra the number of distinct eigenvalues
cannot replace `n`: scaled nilpotent shifts (one eigenvalue) have `sup_k ‖A^k‖ / K(A)` growing
linearly in `n`. The correct algebraic parameter there is the degree `d` of the minimal
polynomial (`sup_k ‖A^k‖ ≤ e d K(A)`, via Spijker's lemma on cyclic subspaces); that estimate
requires Spijker's arc-length lemma for rational functions and is not formalized here.
Bounds linear in the degree of the minimal polynomial for algebraic operators satisfying a Kreiss
condition are due to Vitse (Math. Nachr. 278 (2005) 1811–1822); cf. Gorelick–Kranzer (Linear
Algebra Appl. 14 (1976) 237–255). The bound of this file is a special case of this type.
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes.KreissSublinearFewEigenvalues

open Filter Topology Polynomial Finset
open OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Points `r λ` with `r > 1` tend to `λ` as `r → 1⁺`. -/
theorem tendsto_ofReal_mul_nhdsGT (lam : ℂ) :
    Tendsto (fun r : ℝ => (r : ℂ) * lam) (𝓝[>] (1 : ℝ)) (𝓝 lam) := by
  have h : Tendsto (fun r : ℝ => (r : ℂ) * lam) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) * lam)) :=
    ((Complex.continuous_ofReal.mul continuous_const).tendsto 1)
  simpa using h.mono_left nhdsWithin_le_nhds

/-- For `|λ| = 1` and `r > 0`, `|r λ| = r` and `|r λ - λ| = |r - 1|`. -/
theorem norm_ofReal_mul_unimodular {lam : ℂ} (hl : ‖lam‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) * lam‖ = r ∧ ‖(r : ℂ) * lam - lam‖ = |r - 1| := by
  constructor
  · rw [norm_mul, hl, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · have : (r : ℂ) * lam - lam = ((r - 1 : ℝ) : ℂ) * lam := by push_cast; ring
    rw [this, norm_mul, hl, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **No Jordan chains of length two at unimodular points.** Under the Kreiss condition, if
`|λ| = 1` and `(A - λ)² X = 0`, then `(A - λ) X = 0`. -/
theorem sub_smul_mul_eq_zero_of_sq {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {lam : ℂ}
    (hl : ‖lam‖ = 1) {X : 𝔸} (hX : (A - lam • (1 : 𝔸)) * ((A - lam • (1 : 𝔸)) * X) = 0) :
    (A - lam • (1 : 𝔸)) * X = 0 := by
  set B := A - lam • (1 : 𝔸) with hB
  set Y := B * X with hY
  have hK0 := hK.nonneg
  -- key identity at every point `z` of the resolvent set
  have key : ∀ z : ℂ, z ∈ resolventSet ℂ A →
      Y = (z - lam) ^ 2 • (resolvent A z * X) - (z - lam) • X := by
    intro z hz
    have hu : IsUnit (algebraMap ℂ 𝔸 z - A) := spectrum.mem_resolventSet_iff.mp hz
    have hRu : resolvent A z * (algebraMap ℂ 𝔸 z - A) = 1 := Ring.inverse_mul_cancel _ hu
    have hu_eq : algebraMap ℂ 𝔸 z - A = (z - lam) • (1 : 𝔸) - B := by
      rw [hB, Algebra.algebraMap_eq_smul_one, sub_smul]; abel
    have huY : (algebraMap ℂ 𝔸 z - A) * Y = (z - lam) • Y := by
      rw [hu_eq, sub_mul, smul_mul_assoc, one_mul, hY, hX, sub_zero]
    have huX : (algebraMap ℂ 𝔸 z - A) * X = (z - lam) • X - Y := by
      rw [hu_eq, sub_mul, smul_mul_assoc, one_mul]
    have hRY : (z - lam) • (resolvent A z * Y) = Y := by
      rw [← mul_smul_comm, ← huY, ← mul_assoc, hRu, one_mul]
    have hX' : X = (z - lam) • (resolvent A z * X) - resolvent A z * Y := by
      calc X = resolvent A z * (algebraMap ℂ 𝔸 z - A) * X := by rw [hRu, one_mul]
        _ = _ := by rw [mul_assoc, huX, mul_sub, mul_smul_comm]
    calc Y = (z - lam) • (resolvent A z * Y) := hRY.symm
      _ = (z - lam) • ((z - lam) • (resolvent A z * X) - X) := by
          congr 1; nth_rewrite 2 [hX']; abel
      _ = _ := by rw [smul_sub, smul_smul, sq]
  -- estimate along `z = r λ`, `r → 1⁺`
  have hbound : ∀ r : ℝ, 1 < r → ‖Y‖ ≤ (r - 1) * ((K + 1) * ‖X‖) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    obtain ⟨hzn, hdn⟩ := norm_ofReal_mul_unimodular hl hr0
    rw [abs_of_pos (by linarith : 0 < r - 1)] at hdn
    set z := (r : ℂ) * lam
    have hz1 : 1 < ‖z‖ := by rw [hzn]; exact hr
    obtain ⟨hzres, hRn⟩ := hK z hz1
    rw [hzn] at hRn
    rw [key z hzres]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pow, hdn]
    have h1 : ‖resolvent A z * X‖ ≤ K / (r - 1) * ‖X‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hRn (norm_nonneg _))
    have hr1 : 0 < r - 1 := by linarith
    calc (r - 1) ^ 2 * ‖resolvent A z * X‖ + (r - 1) * ‖X‖
        ≤ (r - 1) ^ 2 * (K / (r - 1) * ‖X‖) + (r - 1) * ‖X‖ := by gcongr
      _ = (r - 1) * ((K + 1) * ‖X‖) := by field_simp
  have hlim : Tendsto (fun r : ℝ => (r - 1) * ((K + 1) * ‖X‖)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (r - 1) * ((K + 1) * ‖X‖)) (𝓝 (1 : ℝ))
        (𝓝 ((1 - 1) * ((K + 1) * ‖X‖))) :=
      ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : ‖Y‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => hbound r hr)
  exact norm_le_zero_iff.mp hle

/-- **No Jordan chains at unimodular points.** Under the Kreiss condition, if `|λ| = 1` and
`(A - λ)^j X = 0` for some `j ≥ 1`, then `(A - λ) X = 0`. -/
theorem sub_smul_mul_eq_zero_of_pow {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {lam : ℂ}
    (hl : ‖lam‖ = 1) {X : 𝔸} {j : ℕ} (hj : 1 ≤ j) (hX : (A - lam • (1 : 𝔸)) ^ j * X = 0) :
    (A - lam • (1 : 𝔸)) * X = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hX
    · apply ih hpos
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : (A - lam • (1 : 𝔸)) * ((A - lam • (1 : 𝔸)) * ((A - lam • (1 : 𝔸)) ^ i * X)) = 0 := by
        rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add, add_comm]; exact hX
      have := sub_smul_mul_eq_zero_of_sq hK hl h2
      rw [← mul_assoc, ← pow_succ'] at this
      exact this

section Decomposition

variable {m : ℕ}

/-- Products of finite sums of multiples of a complete family of orthogonal idempotents. -/
theorem sum_smul_mul_sum_smul (P : Fin m → 𝔸)
    (hP : ∀ i k, P i * P k = if i = k then P i else 0) (a b : Fin m → ℂ) :
    (∑ i, a i • P i) * (∑ k, b k • P k) = ∑ i, (a i * b i) • P i := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [smul_mul_smul_comm, hP]
  simp

/-- `A = ∑ λ_i P_i` gives `A ^ k = ∑ λ_i ^ k P_i`. -/
theorem pow_eq_sum_of_decomp (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1)
    (hP : ∀ i k, P i * P k = if i = k then P i else 0) (lam : Fin m → ℂ) (k : ℕ) :
    (∑ i, lam i • P i) ^ k = ∑ i, lam i ^ k • P i := by
  induction k with
  | zero => simp [hsum]
  | succ k ih => rw [pow_succ, ih, sum_smul_mul_sum_smul P hP]; simp [pow_succ]

/-- **Functional calculus of a finite spectral decomposition:** `p(A) = ∑ p(λ_i) P_i`. -/
theorem aeval_eq_sum_of_decomp (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1)
    (hP : ∀ i k, P i * P k = if i = k then P i else 0) (lam : Fin m → ℂ) (p : ℂ[X]) :
    aeval (∑ i, lam i • P i) p = ∑ i, p.eval (lam i) • P i := by
  rw [aeval_eq_sum_range]
  simp_rw [pow_eq_sum_of_decomp P hsum hP lam, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range, Finset.sum_smul]

/-- **Resolvent of a finite spectral decomposition:**
`(z - ∑ λ_i P_i)⁻¹ = ∑ (z - λ_i)⁻¹ P_i` whenever `z ≠ λ_i` for all `i`. -/
theorem resolvent_eq_sum_of_decomp (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1)
    (hP : ∀ i k, P i * P k = if i = k then P i else 0) (lam : Fin m → ℂ) {z : ℂ}
    (hz : ∀ i, z ≠ lam i) :
    resolvent (∑ i, lam i • P i) z = ∑ i, (z - lam i)⁻¹ • P i := by
  set A := ∑ i, lam i • P i
  have hu_eq : algebraMap ℂ 𝔸 z - A = ∑ i, (z - lam i) • P i := by
    rw [Algebra.algebraMap_eq_smul_one, ← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hS : (algebraMap ℂ 𝔸 z - A) * ∑ i, (z - lam i)⁻¹ • P i = 1 := by
    rw [hu_eq, sum_smul_mul_sum_smul P hP, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
  have hS' : (∑ i, (z - lam i)⁻¹ • P i) * (algebraMap ℂ 𝔸 z - A) = 1 := by
    rw [hu_eq, sum_smul_mul_sum_smul P hP, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
  have hu : IsUnit (algebraMap ℂ 𝔸 z - A) := ⟨⟨_, _, hS, hS'⟩, rfl⟩
  have hRu : resolvent A z * (algebraMap ℂ 𝔸 z - A) = 1 := Ring.inverse_mul_cancel _ hu
  calc resolvent A z = resolvent A z * ((algebraMap ℂ 𝔸 z - A) * ∑ i, (z - lam i)⁻¹ • P i) := by
        rw [hS, mul_one]
    _ = _ := by rw [← mul_assoc, hRu, one_mul]

/-- **Residue bound.** Under the Kreiss condition, for a complete family of orthogonal idempotents
`P_i` and distinct unimodular `λ_i`, with `A = ∑ λ_i P_i`, every `P_j` has norm at most `K`. -/
theorem norm_proj_le_of_kreiss (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1)
    (hP : ∀ i k, P i * P k = if i = k then P i else 0) (lam : Fin m → ℂ)
    (hinj : Function.Injective lam) (hl : ∀ i, ‖lam i‖ = 1) {K : ℝ}
    (hK : KreissOutside (∑ i, lam i • P i) K) (j : Fin m) : ‖P j‖ ≤ K := by
  set A := ∑ i, lam i • P i
  -- the continuous extension of `(z - λ_j)(z - A)⁻¹` near `λ_j`
  set g : ℂ → 𝔸 := fun z => P j + ∑ i ∈ univ.erase j, ((z - lam j) * (z - lam i)⁻¹) • P i
  have hg_cont : ContinuousAt g (lam j) := by
    refine continuousAt_const.add ?_
    refine tendsto_finsetSum _ fun i hi => ?_
    have hne : lam j - lam i ≠ 0 :=
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hi) (hinj h).symm
    exact ((continuousAt_id.sub continuousAt_const).mul
      ((continuousAt_id.sub continuousAt_const).inv₀ hne)).smul continuousAt_const
      |>.tendsto
  have hg_val : g (lam j) = P j := by simp [g]
  have heq : ∀ r : ℝ, 1 < r →
      ((r : ℂ) * lam j - lam j) • resolvent A ((r : ℂ) * lam j) = g ((r : ℂ) * lam j) := by
    intro r hr
    have hzn := (norm_ofReal_mul_unimodular (hl j) (by linarith : (0 : ℝ) < r)).1
    have hz : ∀ i, (r : ℂ) * lam j ≠ lam i := by
      intro i h
      have := congrArg norm h
      rw [hzn, hl i] at this
      linarith
    rw [resolvent_eq_sum_of_decomp P hsum hP lam hz, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (hz j)), one_smul]
    simp_rw [smul_smul]
    rfl
  have hbound : ∀ r : ℝ, 1 < r → ‖g ((r : ℂ) * lam j)‖ ≤ K := by
    intro r hr
    obtain ⟨hzn, hdn⟩ := norm_ofReal_mul_unimodular (hl j) (by linarith : (0 : ℝ) < r)
    rw [abs_of_pos (by linarith : 0 < r - 1)] at hdn
    have hR := (hK ((r : ℂ) * lam j) (by rw [hzn]; exact hr)).2
    rw [hzn] at hR
    rw [← heq r hr, norm_smul, hdn]
    have hr1 : 0 < r - 1 := by linarith
    calc (r - 1) * ‖resolvent A ((r : ℂ) * lam j)‖ ≤ (r - 1) * (K / (r - 1)) := by gcongr
      _ = K := by field_simp
  have hlim : Tendsto (fun r : ℝ => ‖g ((r : ℂ) * lam j)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖P j‖) := by
    rw [← hg_val]
    exact (hg_cont.tendsto.comp (tendsto_ofReal_mul_nhdsGT (lam j))).norm
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => hbound r hr)

/-- **Main estimate.** Let `P_0, …, P_{m-1}` be a complete family of orthogonal idempotents and
`λ_0, …, λ_{m-1}` distinct unimodular numbers with `(A - λ_i)^{e} P_i = 0` for some `e ≥ 1`.
If `A` satisfies the Kreiss condition with constant `K`, then `A = ∑ λ_i P_i` and
`‖p(A)‖ ≤ K ∑_i |p(λ_i)|` for every polynomial `p`. -/
theorem norm_aeval_le_sum_of_kreiss_unimodular {A : 𝔸} {K : ℝ} (hK : KreissOutside A K)
    (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1) (hP : ∀ i k, P i * P k = if i = k then P i else 0)
    (lam : Fin m → ℂ) (hinj : Function.Injective lam) (hl : ∀ i, ‖lam i‖ = 1) {e : ℕ}
    (he : 1 ≤ e) (hnil : ∀ i, (A - lam i • (1 : 𝔸)) ^ e * P i = 0) (p : ℂ[X]) :
    A = ∑ i, lam i • P i ∧ ‖aeval A p‖ ≤ K * ∑ i, ‖p.eval (lam i)‖ := by
  have hAP : ∀ i, A * P i = lam i • P i := by
    intro i
    have := sub_smul_mul_eq_zero_of_pow hK (hl i) he (hnil i)
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at this
    exact this
  have hA : A = ∑ i, lam i • P i := by
    calc A = A * ∑ i, P i := by rw [hsum, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hAP i
  refine ⟨hA, ?_⟩
  have hK' : KreissOutside (∑ i, lam i • P i) K := hA ▸ hK
  rw [hA, aeval_eq_sum_of_decomp P hsum hP lam, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (norm_proj_le_of_kreiss P hsum hP lam hinj hl hK' i)
    (norm_nonneg _)

/-- **Degree-free and dimension-free functional calculus bound.** Under the hypotheses of
`norm_aeval_le_sum_of_kreiss_unimodular`, if `|p| ≤ M` on the unit circle then
`‖p(A)‖ ≤ m K M`. -/
theorem norm_aeval_le_card_mul_of_kreiss_unimodular {A : 𝔸} {K : ℝ} (hK : KreissOutside A K)
    (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1) (hP : ∀ i k, P i * P k = if i = k then P i else 0)
    (lam : Fin m → ℂ) (hinj : Function.Injective lam) (hl : ∀ i, ‖lam i‖ = 1) {e : ℕ}
    (he : 1 ≤ e) (hnil : ∀ i, (A - lam i • (1 : 𝔸)) ^ e * P i = 0) (p : ℂ[X]) {M : ℝ}
    (hp : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ M) :
    ‖aeval A p‖ ≤ m * K * M := by
  have h := (norm_aeval_le_sum_of_kreiss_unimodular hK P hsum hP lam hinj hl he hnil p).2
  have hs : ∑ i, ‖p.eval (lam i)‖ ≤ m * M := by
    calc ∑ i, ‖p.eval (lam i)‖ ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => hp _ (hl i)
      _ = m * M := by simp
  calc ‖aeval A p‖ ≤ K * ∑ i, ‖p.eval (lam i)‖ := h
    _ ≤ K * (m * M) := mul_le_mul_of_nonneg_left hs hK.nonneg
    _ = m * K * M := by ring

/-- **Power bound with the number of distinct eigenvalues in place of the dimension:**
`‖A ^ k‖ ≤ m K` for all `k`, under the hypotheses of `norm_aeval_le_sum_of_kreiss_unimodular`. -/
theorem norm_pow_le_card_mul_of_kreiss_unimodular {A : 𝔸} {K : ℝ} (hK : KreissOutside A K)
    (P : Fin m → 𝔸) (hsum : ∑ i, P i = 1) (hP : ∀ i k, P i * P k = if i = k then P i else 0)
    (lam : Fin m → ℂ) (hinj : Function.Injective lam) (hl : ∀ i, ‖lam i‖ = 1) {e : ℕ}
    (he : 1 ≤ e) (hnil : ∀ i, (A - lam i • (1 : 𝔸)) ^ e * P i = 0) (k : ℕ) :
    ‖A ^ k‖ ≤ m * K := by
  have := norm_aeval_le_card_mul_of_kreiss_unimodular hK P hsum hP lam hinj hl he hnil (X ^ k)
    (M := 1) (fun w hw => by simp [hw])
  simpa using this

end Decomposition

end OperatorTheoryNotes.KreissSublinearFewEigenvalues
