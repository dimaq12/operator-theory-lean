import Mathlib
import OperatorTheoryNotes.CompleteCrouzeixDimensionThree
import OperatorTheoryNotes.HilbertRangeInsideLpRange

/-!
# The Crouzeix–Palencia method: kernel positivity, the disc case, and disc-shaped ranges

M. Crouzeix and C. Palencia (SIAM J. Matrix Anal. Appl. 38, 2017; arXiv:1702.00668) proved
`‖f(A)‖ ≤ (1 + √2) sup_{W(A)} |f|`. Their proof: for a smooth convex `Ω ⊃ W(A)`, the identity
`f(A) + (Cf)(A)⋆ = ∫_{∂Ω} f(σ) μ(σ, A) ds` with the double-layer kernel
`μ = (1/2π)(ν (σ - A)⁻¹ + (ν (σ - A)⁻¹)⋆) ⪰ 0`, the contractivity `‖Cf‖_Ω ≤ ‖f‖_Ω` of the
conjugate Cauchy transform, and the algebraic lemma of Ransford–Schwenninger (SIAM J. Matrix
Anal. Appl. 39, 2018; arXiv:1708.08633).

## Machine-checked here (no hypotheses beyond those displayed)

* `isPositive_doubleLayer`: the kernel `ν R + (ν R)⋆`, `R = (σ - A)⁻¹`, is positive whenever
  `W(A)` lies in the supporting half-plane `Re(ν̄(σ - z)) ≥ 0` (general convex `Ω`);
  `integrand_add_star_conj`: the integrand identity behind `f(A) + (Cf)(A)⋆`.
* `norm_sum_smul_le_of_isPositive`: `‖Σ c_j μ_j‖ ≤ max|c_j| ‖Σ μ_j‖` for positive `μ_j`.
* The disc `Ω = 𝔻`, discretised exactly at the `N`-th roots of unity: discrete Cauchy formula
  `sum_eval_smul_neumannSum`, conjugate transform `sum_eval_smul_star_neumannSum`, kernel
  positivity `isPositive_kernel`, level-`N` bound `norm_level_le`, and in the limit
  `norm_aeval_add_coeff_zero_le_of_tendsto`: `‖f(A) + f(0) I‖ ≤ 2 max_{|z|=1} |f|` when
  `w(A) ≤ 1` and `Aⁿ → 0` (here `Cf = conj f(0)`). `tendsto_pow_of_norm_inner_le` gives
  `Aⁿ → 0` from `w(A) ≤ r < 1` (via `r(A) ≤ w(A)` and Gelfand's formula).
* `norm_le_one_add_sqrt_two_of_symmetrized_on`: the Ransford–Schwenninger lemma on a
  multiplicatively closed set (reusing `CompleteCrouzeixDimensionThree`).
* `norm_aeval_le_one_add_sqrt_two_of_numRadius_le_one`: for any Hilbert-space operator with
  `w(A) ≤ 1`, `‖f(A)‖ ≤ (1 + √2) max_{|z|=1}|f|` (Okubo–Ando give `2`; this is the
  Crouzeix–Palencia argument run for the disc). `norm_aeval_le_of_disc`: discs `D̄(c, ρ)`.
  The Okubo–Ando and Berger inequalities are formalized in the Lean companion
  of arXiv:2606.02922 (`thm_OA_ineq`, `thm_OA_matrix_ineq`).
* Matrices: `crouzeixPalenciaBound_of_disc` — the named hypothesis `CrouzeixPalenciaBound T`
  of `HilbertRangeInsideLpRange` holds whenever `W(T)` is a closed disc;
  `crouzeixPalenciaBound_of_graded` — this is the case for constant-diagonal matrices with
  graded off-diagonal support; hence `crouzeixPalenciaBound_truncShift`,
  `truncShift_growth_two_sided_unconditional`, `crouzeixPalenciaBound_upper`,
  `upper_two_equal_diag_bound` (unconditional versions of the conditional results there).

## Scope of this file

In this file `CrouzeixPalenciaBound T` is proved only for matrices with disc-shaped numerical
range. The full theorem for arbitrary `A ∈ Mₙ(ℂ)` is formalized in `CrouzeixPalenciaGeneral`
(`crouzeixPalenciaBound`).
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap RCLike

namespace OperatorTheoryNotes.CrouzeixPalenciaTheorem

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem re_inner_apply_nonneg_of_mul_eq_one {B R : H →L[ℂ] H} (hBR : B * R = 1)
    (hB : ∀ y, 0 ≤ re ⟪B y, y⟫_ℂ) (x : H) : 0 ≤ re ⟪R x, x⟫_ℂ := by
  have hx : B (R x) = x := by
    have := congrArg (fun T : H →L[ℂ] H => T x) hBR
    simpa using this
  have : ⟪R x, x⟫_ℂ = conj ⟪B (R x), R x⟫_ℂ := by
    rw [inner_conj_symm, hx]
  rw [this, RCLike.conj_re]
  exact hB _

theorem isPositive_add_star_of_mul_eq_one {B R : H →L[ℂ] H} (hBR : B * R = 1)
    (hB : ∀ y, 0 ≤ re ⟪B y, y⟫_ℂ) : (R + star R).IsPositive := by
  rw [isPositive_def']
  refine ⟨by simp [IsSelfAdjoint, add_comm], fun x => ?_⟩
  rw [reApplyInnerSelf_apply]
  have h1 := re_inner_apply_nonneg_of_mul_eq_one hBR hB x
  have h2 : ⟪(star R) x, x⟫_ℂ = conj ⟪R x, x⟫_ℂ := by
    rw [star_eq_adjoint, adjoint_inner_left, inner_conj_symm]
  simp only [add_apply, inner_add_left, h2, map_add, RCLike.conj_re]
  linarith

/-- **Positivity of the Crouzeix–Palencia double-layer kernel (general convex domain).**
Let `σ ∈ ℂ`, `ν` a unit vector (the outward normal of a convex domain `Ω` at `σ ∈ ∂Ω`), and
`R = (σ - A)⁻¹`. If `W(A)` lies in the supporting half-plane `{z : Re(ν̄ (σ - z)) ≥ 0}`, i.e.
`Re(ν̄ (σ ‖y‖² - ⟨A y, y⟩)) ≥ 0` for all `y` (where `⟨A y, y⟩ = ⟪y, A y⟫`), then
`ν R + (ν R)⋆ ⪰ 0`. This is the kernel `2π μ(σ, A)` of `f(A) + (Cf)(A)⋆ = ∫ f μ ds`. -/
theorem isPositive_doubleLayer {A R : H →L[ℂ] H} {σ ν : ℂ} (hν : ‖ν‖ = 1)
    (hR : (σ • 1 - A) * R = 1)
    (hW : ∀ y, 0 ≤ re (conj ν * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, A y⟫_ℂ))) :
    (ν • R + star (ν • R)).IsPositive := by
  have hνc : conj ν * ν = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]; norm_num
  refine isPositive_add_star_of_mul_eq_one (B := conj ν • (σ • 1 - A)) ?_ fun y => ?_
  · rw [smul_mul_smul_comm, hνc, one_smul, hR]
  · have h : ⟪(conj ν • (σ • 1 - A)) y, y⟫_ℂ
        = conj (conj ν * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, A y⟫_ℂ)) := by
      simp [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_conj_symm]
      ring
    rw [h, RCLike.conj_re]
    exact hW y

/-- The Cauchy-integrand identity behind `f(A) + (Cf)(A)⋆`: for a boundary point with tangent
`σ'`, `c f R + (c f̄ R)⋆ = f (c R + (c R)⋆)` with `c = σ'/(2πi)`; for `σ' = i ν |σ'|` one has
`c = ν |σ'| / (2π)`, so the right-hand kernel is the positive kernel above. -/
theorem integrand_add_star_conj (R : H →L[ℂ] H) (c f : ℂ) :
    (c * f) • R + star ((c * conj f) • R) = f • (c • R + star (c • R)) := by
  simp only [star_smul, smul_add, smul_smul, star_mul', Complex.star_def, Complex.conj_conj]
  congr 1
  · rw [mul_comm]
  · rw [mul_comm f]

/-- Cauchy–Schwarz for a positive operator. -/
theorem norm_inner_sq_le_of_isPositive {T : H →L[ℂ] H} (hT : T.IsPositive) (x y : H) :
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ re ⟪T x, x⟫_ℂ * re ⟪T y, y⟫_ℂ := by
  have h0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  set s := CFC.sqrt T
  have hs : s * s = T := CFC.sqrt_mul_sqrt_self T h0
  have hsa : IsSelfAdjoint s := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsym := (isSelfAdjoint_iff_isSymmetric.mp hsa)
  have key : ∀ u v, ⟪T u, v⟫_ℂ = ⟪s u, s v⟫_ℂ := by
    intro u v
    rw [← hs]
    exact hsym (s u) v
  rw [key, key, key, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re]
  have := norm_inner_le_norm (𝕜 := ℂ) (s x) (s y)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2


/-- **Positive maps on `ℓ^∞` are bounded by their value at `1`.** If `μ_j ⪰ 0` and
`|c_j| ≤ M`, then `‖∑ c_j μ_j‖ ≤ M ‖∑ μ_j‖`. -/
theorem norm_sum_smul_le_of_isPositive {ι : Type*} (s : Finset ι) (μ : ι → H →L[ℂ] H)
    (hμ : ∀ j, (μ j).IsPositive) (c : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j ∈ s, ‖c j‖ ≤ M) :
    ‖∑ j ∈ s, c j • μ j‖ ≤ M * ‖∑ j ∈ s, μ j‖ := by
  set P := ∑ j ∈ s, μ j
  set T := ∑ j ∈ s, c j • μ j
  have hre : ∀ j x, 0 ≤ re ⟪μ j x, x⟫_ℂ := fun j x => (hμ j).re_inner_nonneg_left x
  have hPx : ∀ x, ∑ j ∈ s, re ⟪μ j x, x⟫_ℂ ≤ ‖P‖ * ‖x‖ ^ 2 := by
    intro x
    have : ∑ j ∈ s, re ⟪μ j x, x⟫_ℂ = re ⟪P x, x⟫_ℂ := by
      simp [P, sum_apply, map_sum]
    rw [this]
    calc re ⟪P x, x⟫_ℂ ≤ ‖⟪P x, x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖P x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖P‖ * ‖x‖ * ‖x‖ := by gcongr; exact le_opNorm _ _
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring
  have key : ∀ x y, ‖⟪T x, y⟫_ℂ‖ ≤ M * (‖P‖ * (‖x‖ * ‖y‖)) := by
    intro x y
    have hsum : ⟪T x, y⟫_ℂ = ∑ j ∈ s, conj (c j) * ⟪μ j x, y⟫_ℂ := by
      simp only [T, sum_apply, sum_inner, smul_apply, inner_smul_left]
    have hP0 : 0 ≤ ‖P‖ := norm_nonneg _
    calc ‖⟪T x, y⟫_ℂ‖ ≤ ∑ j ∈ s, ‖conj (c j) * ⟪μ j x, y⟫_ℂ‖ := by
          rw [hsum]; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ s, M * (√(re ⟪μ j x, x⟫_ℂ) * √(re ⟪μ j y, y⟫_ℂ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, RCLike.norm_conj]
          refine mul_le_mul (hc j hj) ?_ (norm_nonneg _) hM
          rw [← Real.sqrt_mul (hre j x)]
          exact Real.le_sqrt_of_sq_le (norm_inner_sq_le_of_isPositive (hμ j) x y)
      _ = M * ∑ j ∈ s, √(re ⟪μ j x, x⟫_ℂ) * √(re ⟪μ j y, y⟫_ℂ) := by rw [Finset.mul_sum]
      _ ≤ M * (√(∑ j ∈ s, re ⟪μ j x, x⟫_ℂ) * √(∑ j ∈ s, re ⟪μ j y, y⟫_ℂ)) := by
          gcongr
          exact Real.sum_sqrt_mul_sqrt_le s (fun j => hre j x) (fun j => hre j y)
      _ ≤ M * (√(‖P‖ * ‖x‖ ^ 2) * √(‖P‖ * ‖y‖ ^ 2)) := by
          gcongr
          · exact hPx x
          · exact hPx y
      _ = M * (‖P‖ * (‖x‖ * ‖y‖)) := by
          rw [← Real.sqrt_mul (by positivity), show ‖P‖ * ‖x‖ ^ 2 * (‖P‖ * ‖y‖ ^ 2)
            = (‖P‖ * (‖x‖ * ‖y‖)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have h := key x (T x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | h0
  · rw [← h0]; positivity
  · have : ‖T x‖ * ‖T x‖ ≤ (M * ‖P‖ * ‖x‖) * ‖T x‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0


/-! ### Roots of unity and the discrete Cauchy formula on the unit circle -/

open Polynomial Filter Topology Finset

/-- The primitive root `e^{2πi/N}`. -/
noncomputable def rootBase (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- The `N`-th roots of unity `ζ_j = e^{2πij/N}` (quadrature nodes on the unit circle). -/
noncomputable def rootPt (N j : ℕ) : ℂ := rootBase N ^ j

lemma isPrimitiveRoot_rootPt_one {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (rootBase N) N :=
  Complex.isPrimitiveRoot_exp N hN

lemma rootPt_pow_self {N : ℕ} (hN : N ≠ 0) (j : ℕ) : rootPt N j ^ N = 1 := by
  rw [rootPt, ← pow_mul, mul_comm j N, pow_mul, (isPrimitiveRoot_rootPt_one hN).pow_eq_one,
    one_pow]

lemma norm_rootPt {N : ℕ} (hN : N ≠ 0) (j : ℕ) : ‖rootPt N j‖ = 1 := by
  rw [rootPt, norm_pow, (isPrimitiveRoot_rootPt_one hN).norm'_eq_one hN, one_pow]

lemma conj_inv_rootPt {N : ℕ} (hN : N ≠ 0) (j : ℕ) : conj ((rootPt N j)⁻¹) = rootPt N j := by
  have h1 : Complex.normSq (rootPt N j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_rootPt hN, one_pow]
  rw [Complex.inv_def, h1]
  simp

lemma inv_rootPt_pow {N : ℕ} (hN : N ≠ 0) (j k : ℕ) (hk : k ≤ N) :
    (rootPt N j)⁻¹ ^ k = rootPt N j ^ (N - k) := by
  have h : rootPt N j ^ (N - k) * rootPt N j ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, rootPt_pow_self hN]
  rw [inv_pow, eq_inv_of_mul_eq_one_left h]

/-- Discrete orthogonality: `∑_j ζ_j^m ζ_j^k = N [N ∣ m + k]`. -/
lemma sum_rootPt_pow_mul_pow {N : ℕ} (hN : N ≠ 0) (m k : ℕ) :
    ∑ j ∈ range N, rootPt N j ^ m * rootPt N j ^ k = if N ∣ m + k then (N : ℂ) else 0 := by
  set ω := rootBase N
  have hω := isPrimitiveRoot_rootPt_one hN
  have h1 : ∀ j, rootPt N j ^ m * rootPt N j ^ k = (ω ^ (m + k)) ^ j := by
    intro j
    simp only [rootPt]
    rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm j (m + k)]
  simp_rw [h1]
  split_ifs with hd
  · rw [(hω.pow_eq_one_iff_dvd _).mpr hd]
    simp
  · have hq : ω ^ (m + k) ≠ 1 := fun h => hd ((hω.pow_eq_one_iff_dvd _).mp h)
    rw [geom_sum_eq hq, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

lemma dvd_add_sub_iff {N m k : ℕ} (hm : m < N) (hk : k < N) : N ∣ m + (N - k) ↔ m = k := by
  constructor
  · rintro ⟨q, hq⟩
    rcases q with _ | _ | q
    · omega
    · omega
    · have : N * (q + 1 + 1) = N * q + 2 * N := by ring
      omega
  · rintro rfl
    exact ⟨1, by omega⟩

/-- Discrete orthogonality: `∑_j ζ_j^m ζ_j^{-k} = N δ_{mk}` for `m, k < N`. -/
lemma sum_rootPt_pow_mul_inv_pow {N : ℕ} (hN : N ≠ 0) {m k : ℕ} (hm : m < N) (hk : k < N) :
    ∑ j ∈ range N, rootPt N j ^ m * (rootPt N j)⁻¹ ^ k = if m = k then (N : ℂ) else 0 := by
  simp_rw [inv_rootPt_pow hN _ k hk.le]
  rw [sum_rootPt_pow_mul_pow hN]
  simp only [dvd_add_sub_iff hm hk]

/-- Discrete Fourier coefficients: `∑_j f(ζ_j) ζ_j^{-k} = N f_k` when `deg f < N`, `k < N`. -/
lemma sum_eval_mul_inv_pow {N : ℕ} (f : ℂ[X]) (hf : f.natDegree < N) {k : ℕ} (hk : k < N) :
    ∑ j ∈ range N, f.eval (rootPt N j) * (rootPt N j)⁻¹ ^ k = N * f.coeff k := by
  have hN : N ≠ 0 := by omega
  simp_rw [eval_eq_sum_range' hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m hm => by
    rw [sum_rootPt_pow_mul_inv_pow hN (Finset.mem_range.mp hm) hk]]
  simp [Finset.sum_ite_eq', hk, mul_comm]

/-- `∑_j f(ζ_j) ζ_j^k = N ∑_m f_m [N ∣ m + k]`. -/
lemma sum_eval_mul_pow {N : ℕ} (f : ℂ[X]) (hf : f.natDegree < N) (k : ℕ) :
    ∑ j ∈ range N, f.eval (rootPt N j) * rootPt N j ^ k
      = ∑ m ∈ range N, f.coeff m * (if N ∣ m + k then (N : ℂ) else 0) := by
  have hN : N ≠ 0 := by omega
  simp_rw [eval_eq_sum_range' hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_rootPt_pow_mul_pow hN]

/-- Mean value property on the nodes: `|f(0)| ≤ max_j |f(ζ_j)|`. -/
theorem norm_coeff_zero_le (f : ℂ[X]) {M : ℝ} (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) :
    ‖f.coeff 0‖ ≤ M := by
  set N := f.natDegree + 1
  have hN : N ≠ 0 := by omega
  have h := sum_eval_mul_inv_pow (N := N) f (by omega) (k := 0) (by omega)
  simp only [pow_zero, mul_one] at h
  have hb : ‖∑ j ∈ range N, f.eval (rootPt N j)‖ ≤ N * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range N, ‖f.eval (rootPt N j)‖ ≤ ∑ j ∈ range N, M :=
          Finset.sum_le_sum fun j _ => hM _ (norm_rootPt hN j)
      _ = N * M := by simp
  rw [h, norm_mul, Complex.norm_natCast] at hb
  have hN0 : (0 : ℝ) < N := by positivity
  exact le_of_mul_le_mul_left hb hN0


/-! ### The double-layer kernel of the disc at the quadrature nodes -/

/-- `Σ_{k<N} [N ∣ m + k] g_k` picks `k = 0` (if `m = 0`) or `k = N - m`. -/
lemma sum_range_dvd_ite {X : Type*} [AddCommMonoid X] {N m : ℕ} (hm : m < N) (g : ℕ → X) :
    ∑ k ∈ range N, (if N ∣ m + k then g k else 0) = if m = 0 then g 0 else g (N - m) := by
  split_ifs with h0
  · subst h0
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hk' := Finset.mem_range.mp hk
      rw [if_neg]
      rintro ⟨q, hq⟩
      rcases q with _ | q
      · omega
      · have : N * (q + 1) = N * q + N := by ring
        omega
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [Finset.sum_eq_single (N - m)]
    · rw [if_pos ⟨1, by omega⟩]
    · intro k hk hkm
      have hk' := Finset.mem_range.mp hk
      rw [if_neg]
      rintro ⟨q, hq⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have : N * (q + 1 + 1) = N * q + 2 * N := by ring
        omega
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

variable (A : H →L[ℂ] H)

/-- Truncated Neumann sum `G_j = Σ_{k<N} (ζ_j^{-1} A)^k`, so that
`(1 - ζ_j^{-1} A) G_j = 1 - A^N`. -/
noncomputable def neumannSum (N j : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ range N, ((rootPt N j)⁻¹ • A) ^ k

/-- The tail operators `Q_N(m) = 1` (`m = 0`) and `(A⋆)^{N-m}` (`m ≠ 0`). -/
noncomputable def tailOp (N m : ℕ) : H →L[ℂ] H := if m = 0 then 1 else star A ^ (N - m)

/-- `P_N(f) = Σ_{m<N} f_m Q_N(m)`; it tends to `f(0)·1` when `A^n → 0`. -/
noncomputable def tailSum (N : ℕ) (f : ℂ[X]) : H →L[ℂ] H := ∑ m ∈ range N, f.coeff m • tailOp A N m

/-- **Discrete Cauchy formula**: `Σ_j f(ζ_j) G_j = N f(A)` for `deg f < N`. -/
theorem sum_eval_smul_neumannSum {N : ℕ} (f : ℂ[X]) (hf : f.natDegree < N) :
    ∑ j ∈ range N, f.eval (rootPt N j) • neumannSum A N j = (N : ℂ) • aeval A f := by
  simp only [neumannSum, Finset.smul_sum, _root_.smul_pow, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [aeval_eq_sum_range' hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_eval_mul_inv_pow f hf (Finset.mem_range.mp hk), smul_smul]

/-- **Discrete conjugate Cauchy transform**: `Σ_j f(ζ_j) G_j⋆ = N P_N(f)`. -/
theorem sum_eval_smul_star_neumannSum {N : ℕ} (f : ℂ[X]) (hf : f.natDegree < N) :
    ∑ j ∈ range N, f.eval (rootPt N j) • star (neumannSum A N j) = (N : ℂ) • tailSum A N f := by
  have hN : N ≠ 0 := by omega
  have hst : ∀ j, star (neumannSum A N j) = ∑ k ∈ range N, rootPt N j ^ k • star A ^ k := by
    intro j
    simp only [neumannSum, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_pow, star_smul, _root_.smul_pow, Complex.star_def, conj_inv_rootPt hN]
  simp only [hst, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_eval_mul_pow f hf, Finset.sum_smul]
  rw [Finset.sum_comm, tailSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  have : ∀ k, (f.coeff m * (if N ∣ m + k then (N : ℂ) else 0)) • star A ^ k
      = (f.coeff m * N) • (if N ∣ m + k then star A ^ k else 0) := by
    intro k; split_ifs <;> simp
  simp_rw [this, ← Finset.smul_sum, sum_range_dvd_ite hm', smul_smul, tailOp, mul_comm]
  split_ifs <;> simp

/-- The numerical-range hypothesis `w(A) ≤ 1` gives `Re (1 - ζ̄ A) ⪰ 0` on the unit circle. -/
theorem re_inner_one_sub_smul_nonneg (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (y : H) : 0 ≤ re ⟪(1 - ζ • A) y, y⟫_ℂ := by
  have h : ⟪(1 - ζ • A) y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) - conj ζ * ⟪A y, y⟫_ℂ := by
    simp [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
    ring
  have e : re (((‖y‖ ^ 2 : ℝ)) : ℂ) = ‖y‖ ^ 2 := Complex.ofReal_re _
  rw [h, map_sub, e]
  have : re (conj ζ * ⟪A y, y⟫_ℂ) ≤ ‖y‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, hζ, one_mul]
    exact hA y
  linarith

/-- **Positivity of the discrete double-layer kernel**: if `w(A) ≤ 1` and `1 - A^N` is
invertible, then `μ_j = R_j + R_j⋆ ⪰ 0` with `R_j = G_j (1 - A^N)^{-1} = (1 - ζ_j^{-1} A)^{-1}`. -/
theorem isPositive_kernel (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2) {N : ℕ} (hN : N ≠ 0)
    (hE : IsUnit (1 - A ^ N)) (j : ℕ) :
    (neumannSum A N j * Ring.inverse (1 - A ^ N)
      + star (neumannSum A N j * Ring.inverse (1 - A ^ N))).IsPositive := by
  refine isPositive_add_star_of_mul_eq_one (B := 1 - (rootPt N j)⁻¹ • A) ?_ ?_
  · rw [← mul_assoc, neumannSum, mul_neg_geom_sum, _root_.smul_pow, inv_pow, rootPt_pow_self hN,
      inv_one, one_smul]
    exact Ring.mul_inverse_cancel _ hE
  · refine re_inner_one_sub_smul_nonneg A hA ?_
    rw [norm_inv, norm_rootPt hN, inv_one]

/-- **The disc case of the Crouzeix–Palencia identity, at level `N`.** If `w(A) ≤ 1`,
`deg f < N`, `|f| ≤ M` on the unit circle and `E = 1 - A^N` is invertible, then
`‖f(A) E^{-1} + (E^{-1})⋆ P_N(f)‖ ≤ M ‖E^{-1} + (E^{-1})⋆‖`. -/
theorem norm_level_le (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) {N : ℕ} (hf : f.natDegree < N)
    (hE : IsUnit (1 - A ^ N)) :
    ‖aeval A f * Ring.inverse (1 - A ^ N) + star (Ring.inverse (1 - A ^ N)) * tailSum A N f‖
      ≤ M * ‖Ring.inverse (1 - A ^ N) + star (Ring.inverse (1 - A ^ N))‖ := by
  have hN : N ≠ 0 := by omega
  set Ei := Ring.inverse (1 - A ^ N)
  set μ : ℕ → H →L[ℂ] H := fun j => neumannSum A N j * Ei + star (neumannSum A N j * Ei)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  have hsum : ∀ g : ℂ[X], g.natDegree < N →
      ∑ j ∈ range N, g.eval (rootPt N j) • μ j
        = (N : ℂ) • (aeval A g * Ei + star Ei * tailSum A N g) := by
    intro g hg
    have e1 : ∑ j ∈ range N, g.eval (rootPt N j) • (neumannSum A N j * Ei)
        = (∑ j ∈ range N, g.eval (rootPt N j) • neumannSum A N j) * Ei := by
      rw [Finset.sum_mul]; simp_rw [smul_mul_assoc]
    have e2 : ∑ j ∈ range N, g.eval (rootPt N j) • star (neumannSum A N j * Ei)
        = star Ei * ∑ j ∈ range N, g.eval (rootPt N j) • star (neumannSum A N j) := by
      rw [Finset.mul_sum]; simp_rw [star_mul, mul_smul_comm]
    simp only [μ, smul_add, Finset.sum_add_distrib, e1, e2, sum_eval_smul_neumannSum A g hg,
      sum_eval_smul_star_neumannSum A g hg, smul_mul_assoc, mul_smul_comm]
  have h1 : tailSum A N 1 = 1 := by
    rw [tailSum, Finset.sum_eq_single 0]
    · simp [tailOp]
    · intro m _ hm; simp [coeff_one, hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)) h
  have key := norm_sum_smul_le_of_isPositive (range N) μ (fun j => isPositive_kernel A hA hN hE j)
    (fun j => f.eval (rootPt N j)) hM0 (fun j _ => hM _ (norm_rootPt hN j))
  have hμ1 : ∑ j ∈ range N, μ j = (N : ℂ) • (Ei + star Ei) := by
    have := hsum 1 (by simp; omega)
    simp only [eval_one, one_smul, map_one, one_mul, h1, mul_one] at this
    exact this
  rw [hsum f hf, hμ1, norm_smul, norm_smul, Complex.norm_natCast] at key
  have hN0 : (0 : ℝ) < N := by positivity
  nlinarith [norm_nonneg (aeval A f * Ei + star Ei * tailSum A N f),
    norm_nonneg (Ei + star Ei)]


/-! ### Passage to the limit `N → ∞` -/

theorem tendsto_tailSum (hpow : Tendsto (fun n => A ^ n) atTop (𝓝 0)) (f : ℂ[X]) :
    Tendsto (fun N => tailSum A N f) atTop (𝓝 (f.coeff 0 • (1 : H →L[ℂ] H))) := by
  set d := f.natDegree
  have heq : ∀ᶠ N in atTop, ∑ m ∈ range (d + 1), f.coeff m • tailOp A N m = tailSum A N f := by
    filter_upwards [eventually_ge_atTop (d + 1)] with N hN
    rw [tailSum]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun m _ hm => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hm), zero_smul]
  refine Tendsto.congr' heq ?_
  have hlim : ∀ m ∈ range (d + 1), Tendsto (fun N => f.coeff m • tailOp A N m) atTop
      (𝓝 (f.coeff m • (if m = 0 then (1 : H →L[ℂ] H) else 0))) := by
    intro m _
    refine Tendsto.const_smul ?_ _
    by_cases hm : m = 0
    · simp [tailOp, hm]
    · simp only [tailOp, hm, if_false]
      have h1 : Tendsto (fun N => A ^ (N - m)) atTop (𝓝 0) :=
        hpow.comp (tendsto_sub_atTop_nat m)
      have h2 := (continuous_star.tendsto (0 : H →L[ℂ] H)).comp h1
      simpa [Function.comp_def, star_pow] using h2
  have := tendsto_finsetSum _ hlim
  rwa [Finset.sum_eq_single 0 (fun m _ hm => by simp [hm])
    (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h), if_pos rfl] at this

theorem tendsto_inverse_one_sub_pow (hpow : Tendsto (fun n => A ^ n) atTop (𝓝 0)) :
    Tendsto (fun N => Ring.inverse (1 - A ^ N)) atTop (𝓝 (1 : H →L[ℂ] H)) := by
  have h1 : Tendsto (fun N => 1 - A ^ N) atTop (𝓝 (1 : H →L[ℂ] H)) := by
    simpa using (tendsto_const_nhds (x := (1 : H →L[ℂ] H))).sub hpow
  have hc := NormedRing.inverse_continuousAt (1 : (H →L[ℂ] H)ˣ)
  rw [Units.val_one] at hc
  have := hc.tendsto.comp h1
  rwa [Ring.inverse_one] at this

/-- **Crouzeix–Palencia identity bound for the disc** (`f(A) + (Cf)(A)⋆`, with the Cauchy
transform `Cf = conj f(0)` of the disc): if `w(A) ≤ 1` and `A^n → 0`, then
`‖f(A) + f(0) I‖ ≤ 2 max_{|z|=1} |f|`. -/
theorem norm_aeval_add_coeff_zero_le_of_tendsto (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2)
    (hpow : Tendsto (fun n => A ^ n) atTop (𝓝 0)) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) :
    ‖aeval A f + f.coeff 0 • (1 : H →L[ℂ] H)‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  have hEi := tendsto_inverse_one_sub_pow A hpow
  have hsEi : Tendsto (fun N => star (Ring.inverse (1 - A ^ N))) atTop (𝓝 (1 : H →L[ℂ] H)) := by
    have := (continuous_star.tendsto _).comp hEi
    simpa [Function.comp_def] using this
  have hL : Tendsto (fun N => ‖aeval A f * Ring.inverse (1 - A ^ N)
      + star (Ring.inverse (1 - A ^ N)) * tailSum A N f‖) atTop
      (𝓝 ‖aeval A f + f.coeff 0 • (1 : H →L[ℂ] H)‖) := by
    have := ((tendsto_const_nhds (x := aeval A f)).mul hEi).add
      (hsEi.mul (tendsto_tailSum A hpow f))
    simpa using this.norm
  have hR : Tendsto (fun N => M * ‖Ring.inverse (1 - A ^ N) + star (Ring.inverse (1 - A ^ N))‖)
      atTop (𝓝 (M * ‖(1 : H →L[ℂ] H) + 1‖)) := (hEi.add hsEi).norm.const_mul M
  have hev : ∀ᶠ N in atTop, ‖aeval A f * Ring.inverse (1 - A ^ N)
      + star (Ring.inverse (1 - A ^ N)) * tailSum A N f‖
        ≤ M * ‖Ring.inverse (1 - A ^ N) + star (Ring.inverse (1 - A ^ N))‖ := by
    have hsmall : ∀ᶠ N in atTop, ‖A ^ N‖ < 1 :=
      (tendsto_norm_zero.comp hpow).eventually (gt_mem_nhds one_pos)
    filter_upwards [hsmall, eventually_gt_atTop f.natDegree] with N h1 h2
    exact norm_level_le A hA f hM h2 (Units.oneSub _ h1).isUnit
  have hle := le_of_tendsto_of_tendsto hL hR hev
  have h11 : ‖(1 : H →L[ℂ] H) + 1‖ ≤ 2 := by
    have : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
    calc _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  calc _ ≤ M * ‖(1 : H →L[ℂ] H) + 1‖ := hle
    _ ≤ M * 2 := by gcongr
    _ = 2 * M := by ring

/-! ### Spectral radius below one from a strict numerical-radius bound -/

theorem norm_le_of_mem_spectrum {r : ℝ} (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ r * ‖x‖ ^ 2) {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : ‖z‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  rw [spectrum.mem_iff] at hz
  apply hz
  have hc : (0 : ℝ) < ‖z‖ - r := by linarith
  refine isUnit_of_forall_le_norm_inner_map _ (c := (⟨‖z‖ - r, hc.le⟩ : NNReal))
    (by exact_mod_cast hc) fun x => ?_
  have h1 : ⟪(algebraMap ℂ (H →L[ℂ] H) z - A) x, x⟫_ℂ
      = conj z * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪A x, x⟫_ℂ := by
    simp [Algebra.algebraMap_eq_smul_one, inner_sub_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    ring
  rw [h1]
  show ‖x‖ ^ 2 * (‖z‖ - r) ≤ _
  have h2 : ‖conj z * ((‖x‖ ^ 2 : ℝ) : ℂ)‖ = ‖z‖ * ‖x‖ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 := norm_sub_norm_le (conj z * ((‖x‖ ^ 2 : ℝ) : ℂ)) ⟪A x, x⟫_ℂ
  rw [h2] at h3
  nlinarith [hA x]

/-- If `|⟨Ax, x⟩| ≤ r ‖x‖²` with `r < 1`, then `A^n → 0` (via `r(A) ≤ w(A)` and Gelfand). -/
theorem tendsto_pow_of_norm_inner_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ r * ‖x‖ ^ 2) : Tendsto (fun n => A ^ n) atTop (𝓝 0) := by
  have hsr : spectralRadius ℂ A ≤ ENNReal.ofReal r := by
    refine iSup₂_le fun k hk => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union] at hk
    have hkr : ‖k‖ ≤ r := by
      rcases hk with hk | hk
      · exact norm_le_of_mem_spectrum A hA hk
      · rw [Set.mem_singleton_iff.mp hk, norm_zero]; exact hr0
    rw [ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top hr0]
    simpa using hkr
  set ρ := (1 + r) / 2
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hrρ : r < ρ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hlt : spectralRadius ℂ A < ENNReal.ofReal ρ :=
    hsr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ)
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
    (gt_mem_nhds hlt)
  have hbound : ∀ᶠ n in atTop, ‖A ^ n‖ ≤ ρ ^ n := by
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have h1 : ‖A ^ n‖ ^ (1 / n : ℝ) < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mp hn
    have h2 : ‖A ^ n‖ = (‖A ^ n‖ ^ (1 / n : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    rw [h2]
    exact (pow_lt_pow_left₀ h1 (by positivity) (by omega)).le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)


/-- Strict numerical-radius bound: `w(A) ≤ r < 1` gives the disc identity bound. -/
theorem norm_aeval_add_coeff_zero_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ r * ‖x‖ ^ 2) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) :
    ‖aeval A f + f.coeff 0 • (1 : H →L[ℂ] H)‖ ≤ 2 * M :=
  norm_aeval_add_coeff_zero_le_of_tendsto A
    (fun x => (hA x).trans (mul_le_of_le_one_left (by positivity) hr.le))
    (tendsto_pow_of_norm_inner_le A hr0 hr hA) f hM

end Core

/-! ### The Ransford–Schwenninger closing argument on a multiplicatively closed set -/

section RansfordSchwenninger

open OperatorTheoryNotes.CompleteCrouzeixDimensionThree

variable {𝒜 B : Type*} [Ring 𝒜] [NormedRing B] [StarRing B] [CStarRing B]

/-- **Ransford–Schwenninger `1 + √2` lemma, set version.** `S` plays the role of the unit ball
of a function algebra (closed under products, containing `0`), `θ` is multiplicative, bounded on
`S`, `α` maps `S` into itself and `‖θ f + θ(α f)⋆‖ ≤ 2` on `S`. Then `‖θ f‖ ≤ 1 + √2` on `S`.
The proof reuses the identity `self_mul_star_sq_eq` and the scalar core
`le_one_add_sqrt_two_of_pow_four_le`. -/
theorem norm_le_one_add_sqrt_two_of_symmetrized_on (S : Set 𝒜) (θ : 𝒜 → B) (α : 𝒜 → 𝒜)
    (h0 : (0 : 𝒜) ∈ S) (hS : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hmul : ∀ f g, θ (f * g) = θ f * θ g) (hα : ∀ f ∈ S, α f ∈ S)
    (hsym : ∀ f ∈ S, ‖θ f + star (θ (α f))‖ ≤ 2) (hbdd : ∃ K, ∀ f ∈ S, ‖θ f‖ ≤ K)
    {f : 𝒜} (hf : f ∈ S) : ‖θ f‖ ≤ 1 + Real.sqrt 2 := by
  obtain ⟨K, hK⟩ := hbdd
  set s : Set ℝ := (fun g => ‖θ g‖) '' S
  have hne : s.Nonempty := ⟨‖θ 0‖, 0, h0, rfl⟩
  have hbd : BddAbove s := ⟨K, by rintro _ ⟨g, hg, rfl⟩; exact hK g hg⟩
  set Sup := sSup s
  have hle : ∀ g ∈ S, ‖θ g‖ ≤ Sup := fun g hg => le_csSup hbd ⟨g, hg, rfl⟩
  have hS0 : 0 ≤ Sup := le_trans (norm_nonneg _) (hle 0 h0)
  have h4 : ∀ g ∈ S, ‖θ g‖ ^ 4 ≤ 2 * Sup ^ 3 + Sup ^ 2 := by
    intro g hg
    set X := θ g
    set Y := θ (α g)
    have hX : ‖X‖ ≤ Sup := hle g hg
    have hXYX : X * Y * X = θ (g * α g * g) := by rw [hmul, hmul]
    have hgag : g * α g * g ∈ S := hS _ (hS _ hg _ (hα g hg)) _ hg
    have h1 : ‖X * star (X + star Y) * (X * star X)‖ ≤ Sup * 2 * (Sup * Sup) := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        exact mul_le_mul hX (hsym g hg) (norm_nonneg _) hS0
      · refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        exact mul_le_mul hX hX (norm_nonneg _) hS0
    have h2 : ‖X * Y * X * star X‖ ≤ Sup * Sup := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star, hXYX]
      exact mul_le_mul (hle _ hgag) hX (norm_nonneg _) hS0
    rw [← norm_self_mul_star_sq, self_mul_star_sq_eq X Y]
    calc _ ≤ ‖X * star (X + star Y) * (X * star X)‖ + ‖X * Y * X * star X‖ := norm_sub_le _ _
      _ ≤ Sup * 2 * (Sup * Sup) + Sup * Sup := add_le_add h1 h2
      _ = 2 * Sup ^ 3 + Sup ^ 2 := by ring
  set N := 2 * Sup ^ 3 + Sup ^ 2
  have hN : 0 ≤ N := by positivity
  have hroot : ∀ g ∈ S, ‖θ g‖ ≤ Real.sqrt (Real.sqrt N) := by
    intro g hg
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    calc (‖θ g‖ ^ 2) ^ 2 = ‖θ g‖ ^ 4 := by ring
      _ ≤ N := h4 g hg
  have hSle : Sup ≤ Real.sqrt (Real.sqrt N) :=
    csSup_le hne (by rintro _ ⟨g, hg, rfl⟩; exact hroot g hg)
  have hS4 : Sup ^ 4 ≤ N := by
    have hpow : Sup ^ 4 ≤ Real.sqrt (Real.sqrt N) ^ 4 := pow_le_pow_left₀ hS0 hSle 4
    have : Real.sqrt (Real.sqrt N) ^ 4 = N := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hN]
    linarith
  exact (hle f hf).trans (le_one_add_sqrt_two_of_pow_four_le hS4)

end RansfordSchwenninger

/-! ### The `1 + √2` bound in the disc case -/

section DiscBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : H →L[ℂ] H)

open Polynomial Filter Topology

/-- **Crouzeix–Palencia method for the disc.** If `w(A) ≤ 1`, `A^n → 0` and `|f| ≤ M` on the
unit circle, then `‖f(A)‖ ≤ (1 + √2) M`. -/
theorem norm_aeval_le_one_add_sqrt_two_of_tendsto (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2)
    (hpow : Tendsto (fun n => A ^ n) atTop (𝓝 0)) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) :
    ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M := by
  set S : Set ℂ[X] := {g | ∀ z : ℂ, ‖z‖ = 1 → ‖g.eval z‖ ≤ 1}
  have hθ : ∀ g ∈ S, ‖aeval A g‖ ≤ 1 + Real.sqrt 2 := by
    intro g hg
    refine norm_le_one_add_sqrt_two_of_symmetrized_on S (fun g => aeval A g)
      (fun g => C (conj (g.coeff 0))) (fun z _ => by simp) ?_ (fun f g => map_mul _ f g) ?_ ?_ ?_ hg
    · intro f hf g hg z hz
      rw [eval_mul, norm_mul]
      exact mul_le_one₀ (hf z hz) (norm_nonneg _) (hg z hz)
    · intro f hf z _
      rw [eval_C, RCLike.norm_conj]
      exact norm_coeff_zero_le f hf
    · intro f hf
      have h := norm_aeval_add_coeff_zero_le_of_tendsto A hA hpow f hf
      simp only [aeval_C, ← algebraMap_star_comm, Complex.star_def, Complex.conj_conj]
      rw [Algebra.algebraMap_eq_smul_one]
      linarith
    · refine ⟨3, fun f hf => ?_⟩
      have h := norm_aeval_add_coeff_zero_le_of_tendsto A hA hpow f hf
      have h2 : ‖f.coeff 0 • (1 : H →L[ℂ] H)‖ ≤ 1 := by
        refine (norm_smul_le _ _).trans ?_
        exact mul_le_one₀ (norm_coeff_zero_le f hf) (norm_nonneg _) norm_id_le
      calc ‖aeval A f‖ = ‖(aeval A f + f.coeff 0 • (1 : H →L[ℂ] H))
            - f.coeff 0 • (1 : H →L[ℂ] H)‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖aeval A f + f.coeff 0 • (1 : H →L[ℂ] H)‖ + ‖f.coeff 0 • (1 : H →L[ℂ] H)‖ :=
            norm_sub_le _ _
        _ ≤ 2 * 1 + 1 := by linarith
        _ = 3 := by norm_num
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M' := M + ε / (1 + Real.sqrt 2)
  have hc : 0 < 1 + Real.sqrt 2 := by positivity
  have hM' : 0 < M' := by positivity
  have hg : C ((M' : ℂ)⁻¹) * f ∈ S := by
    intro z hz
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le]
    rw [inv_mul_le_iff₀ hM', mul_one]
    exact (hM z hz).trans (by simp only [M']; linarith [div_pos hε hc])
  have h := hθ _ hg
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le, inv_mul_le_iff₀ hM'] at h
  calc ‖aeval A f‖ ≤ M' * (1 + Real.sqrt 2) := h
    _ = (1 + Real.sqrt 2) * M + ε := by simp only [M']; field_simp

/-- **The disc case, `w(A) ≤ 1`.** For every bounded operator with numerical radius at most
one and every polynomial `f`, `‖f(A)‖ ≤ (1 + √2) max_{|z|=1} |f(z)|`. (Okubo–Ando give the
sharper constant `2`; here the bound is obtained by the Crouzeix–Palencia method, via the
positivity of the double-layer kernel of the disc at the `N`-th roots of unity.) -/
theorem norm_aeval_le_one_add_sqrt_two_of_numRadius_le_one
    (hA : ∀ x, ‖⟪A x, x⟫_ℂ‖ ≤ ‖x‖ ^ 2) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ M) :
    ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M := by
  set t : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n, 0 ≤ t n := fun n => by
    simp only [t]; rw [sub_nonneg, div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have ht1 : ∀ n, t n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    simp only [t]; linarith
  have htl : Tendsto t atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hbound : ∀ n, ‖aeval ((t n : ℂ) • A) f‖ ≤ (1 + Real.sqrt 2) * M := by
    intro n
    have hA' : ∀ x, ‖⟪((t n : ℂ) • A) x, x⟫_ℂ‖ ≤ t n * ‖x‖ ^ 2 := by
      intro x
      rw [smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (ht0 n)]
      exact mul_le_mul_of_nonneg_left (hA x) (ht0 n)
    exact norm_aeval_le_one_add_sqrt_two_of_tendsto _
      (fun x => (hA' x).trans (mul_le_of_le_one_left (by positivity) (ht1 n).le))
      (tendsto_pow_of_norm_inner_le _ (ht0 n) (ht1 n) hA') f hM
  have hconv : Tendsto (fun n => aeval ((t n : ℂ) • A) f) atTop (𝓝 (aeval A f)) := by
    have h1 : Tendsto (fun n => (t n : ℂ) • A) atTop (𝓝 ((1 : ℂ) • A)) :=
      ((Complex.continuous_ofReal.tendsto 1).comp htl).smul_const A
    rw [one_smul] at h1
    exact ((Polynomial.continuous_aeval f).tendsto A).comp h1
  exact le_of_tendsto' hconv.norm hbound


/-- **Disc version, centred at `c`, radius `ρ`.** If `|⟪(A - c) y, y⟫| ≤ ρ ‖y‖²` and `|f| ≤ M`
on the circle `|z - c| = ρ` (and at `c` when `ρ = 0`), then `‖f(A)‖ ≤ (1 + √2) M`. -/
theorem norm_aeval_le_of_disc (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ y, ‖⟪(A - c • 1) y, y⟫_ℂ‖ ≤ ρ * ‖y‖ ^ 2) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z - c‖ = ρ → ‖f.eval z‖ ≤ M) (hfc : ρ = 0 → ‖f.eval c‖ ≤ M) :
    ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M := by
  rcases eq_or_lt_of_le hρ with h0 | hpos
  · subst h0
    have hfc := hfc rfl
    have hzero : A - c • 1 = 0 := by
      have h' : ∀ y, ⟪(A - c • 1).toLinearMap y, y⟫_ℂ = 0 := fun y => by
        have := hB y
        simp only [zero_mul] at this
        exact norm_le_zero_iff.mp this
      have := (inner_map_self_eq_zero _).mp h'
      ext1 y
      exact congrArg (fun L : _ →ₗ[ℂ] _ => L y) this
    have hA : A = algebraMap ℂ _ c := by
      rw [Algebra.algebraMap_eq_smul_one]; exact sub_eq_zero.mp hzero
    rw [hA, aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one]
    calc ‖f.eval c • (1 : H →L[ℂ] H)‖
        ≤ ‖f.eval c‖ * 1 := (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg _))
      _ ≤ (1 + Real.sqrt 2) * M := by
          have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          nlinarith [norm_nonneg (f.eval c), hfc]
  · set A' := ((ρ : ℂ)⁻¹) • (A - c • 1)
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hA' : ∀ y, ‖⟪A' y, y⟫_ℂ‖ ≤ ‖y‖ ^ 2 := by
      intro y
      rw [smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hρ, inv_mul_le_iff₀ hpos]
      exact hB y
    set g := f.comp (C (ρ : ℂ) * X + C c)
    have hg : ∀ z : ℂ, ‖z‖ = 1 → ‖g.eval z‖ ≤ M := by
      intro z hz
      rw [eval_comp]
      refine hM _ ?_
      simp [hz, Real.norm_of_nonneg hρ]
    have hcomp : aeval A' g = aeval A f := by
      rw [aeval_comp]
      congr 1
      simp only [A', map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hρc, one_smul]
      abel
    rw [← hcomp]
    exact norm_aeval_le_one_add_sqrt_two_of_numRadius_le_one A' hA' g hg

end DiscBound


/-! ### Matrices: numerical ranges that are discs -/

section Matrices

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.HilbertRangeInsideLpRange Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The classical quadratic form: `pairingN 2 T x = conj ⟪T y, y⟫` for `y = toLp x`. -/
theorem pairingN_two_eq_conj_inner (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN 2 T x = conj ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) T (WithLp.toLp 2 x),
      WithLp.toLp 2 x⟫_ℂ := by
  rw [pairingN_two, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, map_sum, mul_comm]

theorem sum_norm_rpow_two_eq (x : ι → ℂ) :
    ∑ j, ‖x j‖ ^ (2 : ℝ) = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.rpow_two]

theorem lpN_two_eq_norm (x : ι → ℂ) : lpN 2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
  rw [lpN, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  simp [Real.rpow_two]

theorem mem_spatialRangeN_two_iff (T : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spatialRangeN 2 T ↔ ∃ y : EuclideanSpace ℂ ι, ‖y‖ = 1 ∧
      z = conj ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) T y, y⟫_ℂ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 x, ?_, pairingN_two_eq_conj_inner T x⟩
    rw [sum_norm_rpow_two_eq] at hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hx
  · rintro ⟨y, hy, rfl⟩
    refine ⟨WithLp.ofLp y, ?_, ?_⟩
    · rw [sum_norm_rpow_two_eq, WithLp.toLp_ofLp, hy, one_pow]
    · rw [pairingN_two_eq_conj_inner, WithLp.toLp_ofLp]

/-- If `W(T) ⊆ D̄(c, ρ)` then `|⟪(T - c) y, y⟫| ≤ ρ ‖y‖²`. -/
theorem norm_inner_sub_le (T : Matrix ι ι ℂ) (c : ℂ) {ρ : ℝ}
    (hsub : ∀ z ∈ spatialRangeN 2 T, ‖z - c‖ ≤ ρ) (y : EuclideanSpace ℂ ι) :
    ‖⟪(Matrix.toEuclideanCLM (𝕜 := ℂ) T - c • 1) y, y⟫_ℂ‖ ≤ ρ * ‖y‖ ^ 2 := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) T
  by_cases hy : y = 0
  · subst hy; simp
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  set u : EuclideanSpace ℂ ι := ((‖y‖ : ℂ)⁻¹) • y
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ hn
  have hyu : y = (‖y‖ : ℂ) • u := by
    simp only [u, smul_smul]
    rw [mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  have hz := hsub _ ((mem_spatialRangeN_two_iff T _).mpr ⟨u, hu, rfl⟩)
  have h1 : ⟪(A - c • 1) u, u⟫_ℂ = conj (conj ⟪A u, u⟫_ℂ - c) := by
    simp [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hu]
  have h2 : ⟪(A - c • 1) y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) * ⟪(A - c • 1) u, u⟫_ℂ := by
    conv_lhs => rw [hyu]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  rw [h2, norm_mul, h1, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖y‖]

/-- **Crouzeix–Palencia (with constant `1 + √2`) for matrices whose numerical range is a disc.**
If `W(T) ⊆ D̄(c, ρ)` and the circle `|z - c| = ρ` lies in `W(T)` (so `W(T)` is the closed disc),
then `‖f(T)‖_{2→2} ≤ (1 + √2) sup_{W(T)} |f|` for every polynomial `f`. -/
theorem crouzeixPalenciaBound_of_disc (T : Matrix ι ι ℂ) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsub : ∀ z ∈ spatialRangeN 2 T, ‖z - c‖ ≤ ρ)
    (hsph : ∀ z, ‖z - c‖ = ρ → z ∈ spatialRangeN 2 T) : CrouzeixPalenciaBound T := by
  intro f M hM x
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T
  have hop : ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M :=
    norm_aeval_le_of_disc A c hρ (norm_inner_sub_le T c hsub) f
      (fun z hz => hM z (hsph z hz)) (fun h0 => hM c (hsph c (by simp [h0])))
  have hT : aeval A f = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (aeval T f) :=
    (aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv T f)
  rw [lpN_two_eq_norm, lpN_two_eq_norm, ← Matrix.toEuclideanCLM_toLp, ← hT]
  calc _ ≤ ‖aeval A f‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := le_opNorm _ _
    _ ≤ _ := by gcongr


/-- Expansion `pairingN 2 T x = Σᵢ Σⱼ Tᵢⱼ xⱼ x̄ᵢ`. -/
theorem pairingN_two_eq_sum (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN 2 T x = ∑ i, ∑ j, T i j * x j * conj (x i) := by
  rw [pairingN_two]
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul]

/-- **Rotation covariance for graded matrices.** If `Tᵢᵢ = c` and `Tᵢⱼ ≠ 0 → gᵢ = gⱼ + 1`
(`i ≠ j`), then for `|u| = 1` the unit vector `xⱼ ↦ u^{gⱼ} xⱼ` moves the numerical-range point
`z` to `c + ū (z - c)`. -/
theorem pairingN_two_rotate (T : Matrix ι ι ℂ) (c : ℂ) (g : ι → ℕ) (hdiag : ∀ i, T i i = c)
    (hgr : ∀ i j, i ≠ j → T i j ≠ 0 → g i = g j + 1) {u : ℂ} (hu : ‖u‖ = 1) (x : ι → ℂ)
    (hx : ∑ j, ‖x j‖ ^ (2 : ℝ) = 1) :
    pairingN 2 T (fun j => u ^ g j * x j) = c + conj u * (pairingN 2 T x - c) := by
  have hw : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have key : ∀ a : ℕ, u ^ a * conj u ^ a = 1 := fun a => by rw [← mul_pow, hw, one_pow]
  have hsum : ∑ i, x i * conj (x i) = 1 := by
    have : ∀ i, x i * conj (x i) = ((‖x i‖ ^ (2 : ℝ) : ℝ) : ℂ) := fun i => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two]
    simp_rw [this]
    exact_mod_cast hx
  have hterm : ∀ i j, T i j * (u ^ g j * x j) * conj (u ^ g i * x i)
      = conj u * (T i j * x j * conj (x i))
        + (if i = j then (1 - conj u) * c * (x i * conj (x i)) else 0) := by
    intro i j
    rw [map_mul, map_pow]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hdiag]
      linear_combination (c * x i * conj (x i)) * key (g i)
    · rw [if_neg hij]
      by_cases hT : T i j = 0
      · simp [hT]
      · rw [hgr i j hij hT, pow_succ]
        linear_combination (T i j * x j * conj (x i) * conj u) * key (g j)
  rw [pairingN_two_eq_sum, pairingN_two_eq_sum]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]
  rw [hsum]
  ring

/-- **Graded matrices have disc-shaped numerical range, hence satisfy Crouzeix–Palencia.**
If `Tᵢᵢ = c` for all `i` and the off-diagonal support is graded (`Tᵢⱼ ≠ 0 → gᵢ = gⱼ + 1`), then
`W(T)` is the closed disc about `c` of radius `max_{W(T)} |z - c|`, and
`CrouzeixPalenciaBound T` holds. Examples: truncated shifts, `[[a, b], [0, a]]`, nilpotent
weighted shifts. -/
theorem crouzeixPalenciaBound_of_graded [Nonempty ι] (T : Matrix ι ι ℂ) (c : ℂ) (g : ι → ℕ)
    (hdiag : ∀ i, T i i = c) (hgr : ∀ i j, i ≠ j → T i j ≠ 0 → g i = g j + 1) :
    CrouzeixPalenciaBound T := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T
  set F : EuclideanSpace ℂ ι → ℝ := fun y => ‖conj ⟪A y, y⟫_ℂ - c‖
  have hF : Continuous F := by fun_prop
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ ι) 1).Nonempty :=
    ⟨EuclideanSpace.single i0 1, by simp⟩
  obtain ⟨y0, hy0, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMaxOn hne
    hF.continuousOn
  have hy0' : ‖y0‖ = 1 := by simpa using hy0
  set z0 := conj ⟪A y0, y0⟫_ℂ
  have hz0 : z0 ∈ spatialRangeN 2 T := (mem_spatialRangeN_two_iff T z0).mpr ⟨y0, hy0', rfl⟩
  refine crouzeixPalenciaBound_of_disc T c (ρ := ‖z0 - c‖) (norm_nonneg _) ?_ ?_
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_spatialRangeN_two_iff T z).mp hz
    exact hmax (by simpa using hy)
  · intro z hz
    by_cases h0 : z0 - c = 0
    · rw [h0, norm_zero, norm_eq_zero, sub_eq_zero] at hz
      rw [sub_eq_zero] at h0
      rwa [hz, ← h0]
    · set v := (z - c) / (z0 - c)
      have hv : ‖v‖ = 1 := by
        rw [norm_div, hz, div_self (norm_ne_zero_iff.mpr h0)]
      obtain ⟨x0, hx0, hpx⟩ := hz0
      refine ⟨fun j => conj v ^ g j * x0 j, ?_, ?_⟩
      · simp only [norm_mul, norm_pow, RCLike.norm_conj, hv, one_pow, one_mul]
        exact hx0
      · rw [pairingN_two_rotate T c g hdiag hgr (by rw [RCLike.norm_conj, hv]) x0 hx0, ← hpx,
          Complex.conj_conj]
        simp only [v]
        field_simp
        ring

/-- **Crouzeix–Palencia for the truncated shift**, unconditionally. -/
theorem crouzeixPalenciaBound_truncShift (n : ℕ) : CrouzeixPalenciaBound (truncShift n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro f M _ x
    simp [lpN]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine crouzeixPalenciaBound_of_graded _ 0 (fun i => (i : ℕ)) (fun i => ?_) fun i j _ h => ?_
    · simp [truncShift]
    · simp only [truncShift, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at h
      exact h

/-- **Müller–Tomilov Question 4.18 growth for the truncated shift, unconditional.** The best
constant `K` in `‖f(S_n)‖_{p→p} ≤ K sup_{W_p(S_n)} |f|` satisfies
`n^{α_p}/2 ≤ K ≤ (1 + √2) n^{α_p}`, `α_p = |1/p - 1/2|`. -/
theorem truncShift_growth_two_sided_unconditional {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    HasWBoundFor p (truncShift n) ((1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) ∧
      ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (truncShift n) K → (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K :=
  truncShift_growth_two_sided hp hn (crouzeixPalenciaBound_truncShift n)

/-- Crouzeix–Palencia for the `2 × 2` Jordan-type matrix `[[a, b], [0, a]]`. -/
theorem crouzeixPalenciaBound_upper (a b : ℂ) : CrouzeixPalenciaBound !![a, b; 0, a] := by
  refine crouzeixPalenciaBound_of_graded _ a ![1, 0] (fun i => by fin_cases i <;> rfl) ?_
  intro i j hij h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Unconditional `ℓ_p` bound for `[[a, b], [0, a]]`. -/
theorem upper_two_equal_diag_bound {p : ℝ} (hp : 1 < p) (a b : ℂ) :
    HasWBoundFor p !![a, b; 0, a] ((1 + √2) * (2 : ℝ) ^ |1 / p - 1 / 2|) :=
  two_equal_diag_bound hp a b 0 (crouzeixPalenciaBound_upper a b)

end Matrices

end OperatorTheoryNotes.CrouzeixPalenciaTheorem
