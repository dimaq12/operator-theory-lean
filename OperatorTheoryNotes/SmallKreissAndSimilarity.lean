import Mathlib
import OperatorTheoryNotes.ToeplitzBasisConstruction

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Small Kreiss constants and similarity to contractions

Partial results around Questions 2, 3 and 4 of Chalmoukis, Tsikalas and Yakubovich
(arXiv:2512.10025, §6). None of these questions is resolved here.

Machine-checked (only the three standard foundational principles of Lean and Mathlib):

* `lyapQ_shift`, `lyapQ_decrease`, `lyapQ_equiv`, `similar_to_contraction_of_pow_norm_le_one`:
  if `‖T^N‖ ≤ 1` for some `N ≥ 1` on a complex Hilbert space, then `T` is similar to a
  contraction via `S = (∑_{j<N} (T^j)^* T^j)^{1/2}`, with `‖S‖ ≤ (∑_{j<N} ‖T^j‖²)^{1/2}`;
* `not_summable_of_unbounded_sq_log`: for antitone `b ≥ 0`, unbounded `b_K² log K` forces
  `∑ b_k²/k = ∞`, so such sequences fall under the authors' Pisier-type counterexample;
* `numRadius_le_one_of_kreiss_one`, `kreiss_one_of_numRadius_le_one`: for a bounded operator
  `A` on a complex inner product space, the Kreiss-1 *lower estimate*
  `(|z| − 1)‖x‖ ≤ ‖(zI − A)x‖` for all `|z| > 1` is equivalent to numerical radius `≤ 1`
  (neither invertibility of `zI − A` nor completeness of the space is assumed); `norm_apply_le_two_of_numRadius_le_one` and the
  sharp nilpotent example `kreiss_one_nilpotent_example`;
* `geom_identity`, `abel_excess_tendsto_zero`: `‖T^n‖ ≤ 1 + b_n` with `b_n → 0` gives
  vanishing resolvent excess.

Circular variation and Theorem 1.6 of Lorist, Meyries and Veraar (arXiv:2608.06272):

* `circOp_theorem`: on top of the machine-checked Proposition 2.1 (`ToeplitzBasisConstruction`),
  the operator `T z_j = -e^{-iθ_j} z_j` on the grid `lacGrid B` has unimodular eigenvalues,
  satisfies `‖e^{zT}‖ ≤ (1 + 5α/(1-α) V) e^{|z|}` for any admissible variation bound `V`,
  and `T^N = -Δ_±` for `N = 3^{B·4^n}`, so `‖T^N‖ ≥ n^α/2` and `T^{2N} = I`;
* `three_point_lower_bound`, `lacGrid_variation_ge`, `lacGrid_admissible_bound_ge`: for every
  `B ≥ 2` and `n ≥ 2` the circular variation exceeds `5/2` at some `z`, so no admissible `V`
  is below `5/2` (numerically the supremum is about `3.1`; the paper uses `V = 10`);
* `circPt_pow_odd_multiple`: on the grid with all factors `π` the phases cannot alternate.

The equivalence between the exponential bound and the strong Kreiss constant (Hille–Yosida) and
the unconditional upper variation bound are used at the level of the paper and are not
formalized here.

Upper-triangular block operators (Question 4):

* `blockOp_mul`, `blockOp_pow`: `[[A, X], [0, D]]^k = [[A^k, Σ_{j<k} A^{k-1-j} X D^j], [0, D^k]]`;
* `norm_pow_le_of_similar`, `blockOp_similarity_lower_bound`: if `S T S⁻¹` is a contraction then
  `‖S⁻¹‖ ‖S‖ ≥ sup_k ‖Σ_{j<k} A^{k-1-j} X D^j‖`.
-/

namespace OperatorTheoryNotes
namespace SmallKreissAndSimilarity

open scoped BigOperators InnerProductSpace ComplexConjugate
open Filter

section Lyapunov

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Lyapunov quadratic functional `q_N(x) = ∑_{j<N} ‖T^j x‖²`. -/
noncomputable def lyapQ (T : F →L[𝕜] F) (N : ℕ) (x : F) : ℝ :=
  ∑ j ∈ Finset.range N, ‖(T ^ j) x‖ ^ 2

/-- Exact telescoping identity: `q_N(Tx) + ‖x‖² = q_N(x) + ‖T^N x‖²`. -/
theorem lyapQ_shift (T : F →L[𝕜] F) (N : ℕ) (x : F) :
    lyapQ T N (T x) + ‖x‖ ^ 2 = lyapQ T N x + ‖(T ^ N) x‖ ^ 2 := by
  unfold lyapQ
  have h1 : ∀ j, (T ^ j) (T x) = (T ^ (j + 1)) x := by
    intro j; rw [pow_succ, ContinuousLinearMap.mul_apply]
  simp_rw [h1]
  have h2 := Finset.sum_range_succ' (fun j => ‖(T ^ j) x‖ ^ 2) N
  have h3 := Finset.sum_range_succ (fun j => ‖(T ^ j) x‖ ^ 2) N
  simp only [pow_zero, ContinuousLinearMap.one_apply] at h2
  linarith

/-- If `‖T^N‖ ≤ 1` then `q_N` is a Lyapunov functional: `q_N(Tx) ≤ q_N(x)`,
with explicit defect `‖x‖² - ‖T^N x‖² ≥ 0`. -/
theorem lyapQ_decrease (T : F →L[𝕜] F) (N : ℕ) (hN : ‖T ^ N‖ ≤ 1) (x : F) :
    lyapQ T N (T x) = lyapQ T N x - (‖x‖ ^ 2 - ‖(T ^ N) x‖ ^ 2) ∧
      0 ≤ ‖x‖ ^ 2 - ‖(T ^ N) x‖ ^ 2 ∧ lyapQ T N (T x) ≤ lyapQ T N x := by
  have hs := lyapQ_shift T N x
  have hle : ‖(T ^ N) x‖ ≤ ‖x‖ := by
    calc ‖(T ^ N) x‖ ≤ ‖T ^ N‖ * ‖x‖ := (T ^ N).le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr
      _ = ‖x‖ := one_mul _
  have hsq : ‖(T ^ N) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Two-sided equivalence: `‖x‖² ≤ q_N(x) ≤ (∑_{j<N} ‖T^j‖²) ‖x‖²` for `N ≥ 1`. -/
theorem lyapQ_equiv (T : F →L[𝕜] F) (N : ℕ) (hN : 1 ≤ N) (x : F) :
    ‖x‖ ^ 2 ≤ lyapQ T N x ∧
      lyapQ T N x ≤ (∑ j ∈ Finset.range N, ‖T ^ j‖ ^ 2) * ‖x‖ ^ 2 := by
  constructor
  · unfold lyapQ
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [pow_zero, ContinuousLinearMap.one_apply]
    have : 0 ≤ ∑ j ∈ Finset.range M, ‖(T ^ (j + 1)) x‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  · unfold lyapQ
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_pow]
    gcongr
    exact (T ^ j).le_opNorm x

end Lyapunov

section Similarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inner_star_mul_self_apply (A : E →L[ℂ] E) (x : E) :
    ⟪(star A * A) x, x⟫_ℂ = ((‖A x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- **Exact Hilbert-space Lyapunov similarity theorem.** If `‖T^N‖ ≤ 1` for one
`N ≥ 1`, then with `S = (∑_{j<N} (T^j)^* T^j)^{1/2}` (continuous functional calculus),
`S` is invertible, `‖S T S⁻¹‖ ≤ 1`, `‖S⁻¹‖ ≤ 1` and `‖S‖ ≤ (∑_{j<N} ‖T^j‖²)^{1/2}`;
hence `T` is similar to a contraction with condition number `≤ (∑_{j<N} ‖T^j‖²)^{1/2}`. -/
theorem similar_to_contraction_of_pow_norm_le_one (T : E →L[ℂ] E) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ‖T ^ N‖ ≤ 1) :
    ∃ u : (E →L[ℂ] E)ˣ, ‖(u : E →L[ℂ] E) * T * ↑u⁻¹‖ ≤ 1 ∧ ‖(↑u⁻¹ : E →L[ℂ] E)‖ ≤ 1 ∧
      ‖(u : E →L[ℂ] E)‖ ≤ Real.sqrt (∑ j ∈ Finset.range N, ‖T ^ j‖ ^ 2) ∧
      ∀ x, ‖(u : E →L[ℂ] E) x‖ ^ 2 = ∑ j ∈ Finset.range N, ‖(T ^ j) x‖ ^ 2 := by
  set P : E →L[ℂ] E := ∑ j ∈ Finset.range N, star (T ^ j) * T ^ j with hP
  have hPnn : 0 ≤ P := Finset.sum_nonneg (fun j _ => star_mul_self_nonneg _)
  -- `P = 1 + Q` with `Q ≥ 0`
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hPdec : P = ∑ j ∈ Finset.range M, star (T ^ (j + 1)) * T ^ (j + 1) + 1 := by
    rw [hP, Finset.sum_range_succ']; simp
  have hQnn : 0 ≤ ∑ j ∈ Finset.range M, star (T ^ (j + 1)) * T ^ (j + 1) :=
    Finset.sum_nonneg (fun j _ => star_mul_self_nonneg _)
  have hPpos : IsStrictlyPositive P := by
    rw [hPdec, add_comm]; exact isStrictlyPositive_one.add_nonneg hQnn
  set S := CFC.sqrt P with hS
  have hSunit : IsUnit S := hPpos.isUnit_cfcSqrt
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg P).isSelfAdjoint
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hPnn
  have hnorm : ∀ x, ‖S x‖ ^ 2 = ∑ j ∈ Finset.range (M + 1), ‖(T ^ j) x‖ ^ 2 := by
    intro x
    have h1 : ⟪(star S * S) x, x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := inner_star_mul_self_apply S x
    rw [hSsa.star_eq, hSS, hP, ContinuousLinearMap.sum_apply, sum_inner] at h1
    simp_rw [inner_star_mul_self_apply] at h1
    push_cast at h1
    exact_mod_cast h1.symm
  have hlow : ∀ x, ‖x‖ ≤ ‖S x‖ := by
    intro x
    have := (lyapQ_equiv T (M + 1) hN1 x).1
    unfold lyapQ at this
    rw [← hnorm] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hcontr : ∀ x, ‖S (T x)‖ ≤ ‖S x‖ := by
    intro x
    have := (lyapQ_decrease T (M + 1) hN x).2.2
    unfold lyapQ at this
    rw [← hnorm, ← hnorm] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  set C := ∑ j ∈ Finset.range (M + 1), ‖T ^ j‖ ^ 2
  have hup : ‖S‖ ≤ Real.sqrt C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    have h2 := (lyapQ_equiv T (M + 1) hN1 x).2
    unfold lyapQ at h2
    rw [← hnorm] at h2
    rw [← Real.sqrt_sq (norm_nonneg (S x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul
      (Finset.sum_nonneg (fun j _ => by positivity))]
    exact Real.sqrt_le_sqrt h2
  obtain ⟨u, hu⟩ := hSunit
  have hinv : ∀ y, (u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) y) = y := by
    intro y; rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, one_mul]
    have := hcontr ((↑u⁻¹ : E →L[ℂ] E) y)
    rw [← hu] at this; rwa [hinv] at this
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    have := hlow ((↑u⁻¹ : E →L[ℂ] E) y)
    rw [← hu, hinv] at this; rwa [one_mul]
  · rw [hu]; exact hup
  · intro x; rw [hu]; exact hnorm x

end Similarity

section KreissOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Endpoint `K = 1`, direction ⇒.** If `(|z|-1)‖x‖ ≤ ‖(z-A)x‖` for all `|z|>1`
(which is implied by the Kreiss bound `‖(z-A)⁻¹‖ ≤ 1/(|z|-1)`), then the numerical
radius of `A` is at most `1`. -/
theorem numRadius_le_one_of_kreiss_one (A : E →L[ℂ] E)
    (h : ∀ z : ℂ, 1 < ‖z‖ → ∀ x : E, (‖z‖ - 1) * ‖x‖ ≤ ‖z • x - A x‖) (x : E) :
    ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ ^ 2 := by
  by_contra hc
  push Not at hc
  set c := ⟪x, A x⟫_ℂ with hcdef
  have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hcpos : 0 < ‖c‖ := lt_of_le_of_lt hx2 hc
  set d := ‖c‖ - ‖x‖ ^ 2 with hd
  have hdpos : 0 < d := by linarith
  set r : ℝ := 2 + ‖A x‖ ^ 2 / d with hr
  have hr1 : 1 < r := by have : 0 ≤ ‖A x‖ ^ 2 / d := by positivity
                         linarith
  set z : ℂ := (r : ℂ) * (c / (‖c‖ : ℂ)) with hz
  have hcne : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hznorm : ‖z‖ = r := by
    rw [hz, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < r), abs_of_pos hcpos,
      div_self hcpos.ne', mul_one]
  have hre : RCLike.re ⟪z • x, A x⟫_ℂ = r * ‖c‖ := by
    rw [inner_smul_left, ← hcdef, hz]
    have : (starRingEnd ℂ) ((r : ℂ) * (c / (‖c‖ : ℂ))) * c = ((r * ‖c‖ : ℝ) : ℂ) := by
      rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
      push_cast
      field_simp
    rw [this]; simp
  have hsq := norm_sub_sq (𝕜 := ℂ) (z • x) (A x)
  rw [hre, norm_smul, hznorm] at hsq
  have hb := h z (by rw [hznorm]; exact hr1) x
  rw [hznorm] at hb
  have hb2 : ((r - 1) * ‖x‖) ^ 2 ≤ ‖z • x - A x‖ ^ 2 := by
    have : 0 ≤ (r - 1) * ‖x‖ := by have := norm_nonneg x; nlinarith
    gcongr
  rw [hsq] at hb2
  -- (r-1)²‖x‖² ≤ r²‖x‖² - 2 r ‖c‖ + ‖Ax‖²  ⇒  2 r d ≤ ‖Ax‖² - ‖x‖²
  have key : 2 * r * d ≤ ‖A x‖ ^ 2 - ‖x‖ ^ 2 := by nlinarith
  have : r * d = 2 * d + ‖A x‖ ^ 2 := by rw [hr]; field_simp
  nlinarith

/-- **Endpoint `K = 1`, direction ⇐.** Numerical radius `≤ 1` gives the bounded-below
form of the Kreiss bound with constant exactly `1`. -/
theorem kreiss_one_of_numRadius_le_one (A : E →L[ℂ] E)
    (hw : ∀ x : E, ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ ^ 2) (z : ℂ) (hz : 1 < ‖z‖) (x : E) :
    (‖z‖ - 1) * ‖x‖ ≤ ‖z • x - A x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx]; simp
  have h1 : ‖⟪x, z • x - A x⟫_ℂ‖ ≤ ‖x‖ * ‖z • x - A x‖ := norm_inner_le_norm _ _
  have h2 : ⟪x, z • x - A x⟫_ℂ = z * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪x, A x⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h3 : ‖z‖ * ‖x‖ ^ 2 - ‖x‖ ^ 2 ≤ ‖⟪x, z • x - A x⟫_ℂ‖ := by
    rw [h2]
    have := norm_sub_norm_le (z * ((‖x‖ ^ 2 : ℝ) : ℂ)) ⟪x, A x⟫_ℂ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    linarith [hw x]
  have : ‖x‖ * ((‖z‖ - 1) * ‖x‖) ≤ ‖x‖ * ‖z • x - A x‖ := by nlinarith
  exact le_of_mul_le_mul_left this hx

/-- `‖Bx‖ ≤ 2‖x‖` whenever the numerical radius of `B` is `≤ 1`
(polarization; combined with Berger's power inequality `w(A^n) ≤ w(A)^n` this
gives `sup_n ‖A^n‖ ≤ 2` at Kreiss constant `1`). -/
theorem norm_apply_le_two_of_numRadius_le_one (B : E →L[ℂ] E)
    (hw : ∀ x : E, ‖⟪x, B x⟫_ℂ‖ ≤ ‖x‖ ^ 2) (y : E) : ‖B y‖ ≤ 2 * ‖y‖ := by
  have hw' : ∀ v : E, ‖⟪B v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 := by
    intro v; rw [← inner_conj_symm, RCLike.norm_conj]; exact hw v
  have pol : ∀ x : E, ‖⟪B y, x⟫_ℂ‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x
    have hp := inner_map_polarization (B : E →ₗ[ℂ] E) x y
    simp only [ContinuousLinearMap.coe_coe] at hp
    rw [hp, norm_div]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have e1 := hw' (x + y); have e2 := hw' (x - y)
    have e3 := hw' (x + Complex.I • y); have e4 := hw' (x - Complex.I • y)
    have p1 := parallelogram_law_with_norm ℂ x y
    have p2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
    have hIy : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [hIy] at p2
    have t := norm_sub_le (⟪B (x + y), x + y⟫_ℂ - ⟪B (x - y), x - y⟫_ℂ +
        Complex.I * ⟪B (x + Complex.I • y), x + Complex.I • y⟫_ℂ)
        (Complex.I * ⟪B (x - Complex.I • y), x - Complex.I • y⟫_ℂ)
    have t2 := norm_add_le (⟪B (x + y), x + y⟫_ℂ - ⟪B (x - y), x - y⟫_ℂ)
        (Complex.I * ⟪B (x + Complex.I • y), x + Complex.I • y⟫_ℂ)
    have t3 := norm_sub_le (⟪B (x + y), x + y⟫_ℂ) (⟪B (x - y), x - y⟫_ℂ)
    rw [norm_mul, Complex.norm_I, one_mul] at t t2
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    nlinarith
  rcases eq_or_lt_of_le (norm_nonneg (B y)) with h0 | hpos
  · rw [← h0]; positivity
  set x : E := ((‖y‖ / ‖B y‖ : ℝ) : ℂ) • B y
  have hxn : ‖x‖ = ‖y‖ := by
    simp only [x, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have hin : ‖⟪B y, x⟫_ℂ‖ = ‖y‖ * ‖B y‖ := by
    simp only [x, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    norm_cast
    rw [abs_of_nonneg (by positivity)]
    field_simp
  have := pol x
  rw [hin, hxn] at this
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · have := B.le_opNorm y
    rw [← hy, mul_zero] at this; linarith
  nlinarith

/-- **Sharpness at `K = 1`**: for an orthonormal pair `e, f`, the operator
`A x = 2⟪f,x⟫ e` has numerical radius `≤ 1` (so Kreiss constant `1`),
`A² = 0`, and `‖A f‖ = 2`. Hence `sup_n ‖A^n‖ = 2`, i.e. `P(N,1) ≥ 2` for `N ≥ 2`. -/
theorem kreiss_one_nilpotent_example (e f : E) (hef : Orthonormal ℂ ![e, f]) :
    let A : E →L[ℂ] E := (2 : ℂ) • (innerSL ℂ f).smulRight e
    (∀ x : E, ‖⟪x, A x⟫_ℂ‖ ≤ ‖x‖ ^ 2) ∧ A * A = 0 ∧ ‖A f‖ = 2 := by
  intro A
  have he : ‖e‖ = 1 := by simpa using hef.1 0
  have hf : ‖f‖ = 1 := by simpa using hef.1 1
  have hfe : ⟪f, e⟫_ℂ = 0 := by simpa using hef.2 (show (1 : Fin 2) ≠ 0 by decide)
  have hA : ∀ x, A x = (2 * ⟪f, x⟫_ℂ) • e := by
    intro x; simp [A, mul_smul]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [hA, inner_smul_right, norm_mul, norm_mul]
    have hb := hef.sum_inner_products_le (s := Finset.univ) (x := x)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    have : ‖⟪x, e⟫_ℂ‖ = ‖⟪e, x⟫_ℂ‖ := by rw [← inner_conj_symm, RCLike.norm_conj]
    rw [this]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    nlinarith [sq_nonneg (‖⟪e, x⟫_ℂ‖ - ‖⟪f, x⟫_ℂ‖)]
  · ext x
    rw [ContinuousLinearMap.mul_apply, hA (A x), hA x, inner_smul_right, hfe]
    simp
  · rw [hA, inner_self_eq_norm_sq_to_K, hf, norm_smul, he]; simp

end KreissOne

section PisierThreshold

/-- **Pisier–Paulsen threshold lemma.** For antitone `b ≥ 0`, if
`b_K² log K` is unbounded along `K → ∞` (in particular if
`limsup b_k √(log k) = ∞`), then `∑ b_k² / k = ∞`. Consequently (by
Theorem `thm-Pisier-counterex` of arXiv:2512.10025 with `β_k = b_k²`) no such `b_k` answers
Question 4 positively. -/
theorem not_summable_of_unbounded_sq_log (b : ℕ → ℝ) (hb : Antitone b) (h0 : ∀ k, 0 ≤ b k)
    (h : ∀ M : ℝ, ∃ K : ℕ, M ≤ b K ^ 2 * Real.log K) :
    ¬ Summable (fun k : ℕ => b k ^ 2 / k) := by
  intro hs
  have hnn : ∀ k, 0 ≤ b k ^ 2 / (k : ℝ) := fun k => by positivity
  obtain ⟨K, hK⟩ := h ((∑' k, b k ^ 2 / (k : ℝ)) + 1)
  have hpart : ∑ k ∈ Finset.range (K + 1), b k ^ 2 / (k : ℝ) ≤ ∑' k, b k ^ 2 / (k : ℝ) :=
    hs.sum_le_tsum _ (fun k _ => hnn k)
  have hlow : b K ^ 2 * Real.log K ≤ ∑ k ∈ Finset.range (K + 1), b k ^ 2 / (k : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    have hh : (harmonic K : ℝ) = ∑ i ∈ Finset.range K, ((i : ℝ) + 1)⁻¹ := by
      simp [harmonic]
    have hlog : Real.log K ≤ harmonic K := by
      have := log_add_one_le_harmonic K
      have h2 : Real.log K ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos K with hk | hk
        · subst hk; simp
        exact Real.log_le_log (by exact_mod_cast hk) (by push_cast; linarith)
      linarith
    calc b K ^ 2 * Real.log K ≤ b K ^ 2 * (harmonic K : ℝ) := by
          gcongr
      _ = ∑ i ∈ Finset.range K, b K ^ 2 / ((i : ℝ) + 1) := by
          rw [hh, Finset.mul_sum]; rfl
      _ ≤ ∑ i ∈ Finset.range K, b (i + 1) ^ 2 / ((i + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i + 1 ≤ K := Finset.mem_range.1 hi
          push_cast
          have := hb hi'
          have hbK := h0 K
          gcongr
  linarith

end PisierThreshold

section AbelExcess

/-- `x ∑_{n<M} (1+x)^{-(n+1)} = 1 - (1+x)^{-M}`. -/
theorem geom_identity (x : ℝ) (hx : 0 < x) (M : ℕ) :
    x * ∑ n ∈ Finset.range M, ((1 + x)⁻¹) ^ (n + 1) = 1 - ((1 + x)⁻¹) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (1 + x) ≠ 0 := by linarith
    have : x * ((1 + x)⁻¹) ^ (M + 1) = ((1 + x)⁻¹) ^ M - ((1 + x)⁻¹) ^ (M + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [this]; ring

/-- **Abel-mean excess lemma** (Question 3 / Question 4 bridge). If `b_n ≥ 0`, `b_n → 0`,
then `x ∑_n b_n (1+x)^{-(n+1)} → 0` uniformly in the truncation as `x → 0⁺`. Via the
Neumann series `(r-1)‖(z-T)⁻¹‖ ≤ 1 + (r-1)∑ b_n r^{-n-1}` (`r = |z| = 1+x`), this is the
implication `‖T^n‖ ≤ 1 + b_n, b_n → 0 ⟹` the resolvent bound with `ε(0⁺) = 0`. -/
theorem abel_excess_tendsto_zero (b : ℕ → ℝ) (h0 : ∀ n, 0 ≤ b n)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    ∀ η > 0, ∃ δ > 0, ∀ x, 0 < x → x < δ → ∀ M : ℕ,
      x * ∑ n ∈ Finset.range M, b n * ((1 + x)⁻¹) ^ (n + 1) ≤ η := by
  intro η hη
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hb) (η / 2) (by linarith)
  set B := ∑ n ∈ Finset.range N0, b n with hB
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun n _ => h0 n)
  refine ⟨η / (2 * (B + 1)), by positivity, fun x hx hxδ M => ?_⟩
  have hρ0 : 0 ≤ (1 + x)⁻¹ := by positivity
  have hρ1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsmall : ∀ n, N0 ≤ n → b n ≤ η / 2 := by
    intro n hn
    have := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)] at this
    linarith
  have hterm : ∀ n ∈ Finset.range M, b n * ((1 + x)⁻¹) ^ (n + 1) ≤
      (if n < N0 then b n else 0) + η / 2 * ((1 + x)⁻¹) ^ (n + 1) := by
    intro n _
    have hp0 : 0 ≤ ((1 + x)⁻¹) ^ (n + 1) := pow_nonneg hρ0 _
    have hp1 : ((1 + x)⁻¹) ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
    split_ifs with h
    · nlinarith [h0 n]
    · have := hsmall n (by omega)
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hif : ∑ n ∈ Finset.range M, (if n < N0 then b n else 0) ≤ B := by
    rw [hB, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
    · intro n _ _; exact h0 n
  have hg := geom_identity x hx M
  have hgle : x * ∑ n ∈ Finset.range M, ((1 + x)⁻¹) ^ (n + 1) ≤ 1 := by
    rw [hg]; have := pow_nonneg hρ0 M; linarith
  have hxB : x * B ≤ η / 2 := by
    have : x * (B + 1) ≤ η / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hxδ; nlinarith
    nlinarith
  calc x * ∑ n ∈ Finset.range M, b n * ((1 + x)⁻¹) ^ (n + 1)
      ≤ x * (B + η / 2 * ∑ n ∈ Finset.range M, ((1 + x)⁻¹) ^ (n + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hx.le; linarith
    _ = x * B + η / 2 * (x * ∑ n ∈ Finset.range M, ((1 + x)⁻¹) ^ (n + 1)) := by ring
    _ ≤ η / 2 + η / 2 * 1 := by gcongr
    _ = η := by ring
end AbelExcess

section CircleVariation

open Complex Real

/-- Unit-circle point `ζ_θ = -e^{-iθ}`. -/
noncomputable def circPt (θ : ℝ) : ℂ := -Complex.exp (-((θ : ℂ) * I))

/-- `ξ(z, θ) = exp(z ζ_θ - |z|)`. -/
noncomputable def circXi (z : ℂ) (θ : ℝ) : ℂ := Complex.exp (z * circPt θ - (‖z‖ : ℂ))

theorem norm_circPt (θ : ℝ) : ‖circPt θ‖ = 1 := by
  rw [circPt, norm_neg, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem norm_circXi_le_one (z : ℂ) (θ : ℝ) : ‖circXi z θ‖ ≤ 1 := by
  rw [circXi, Complex.norm_exp, Real.exp_le_one_iff]
  have h1 : (z * circPt θ).re ≤ ‖z * circPt θ‖ := Complex.re_le_norm _
  rw [norm_mul, norm_circPt, mul_one] at h1
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

theorem norm_polar (r ψ : ℝ) (hr : 0 ≤ r) : ‖-(r : ℂ) * Complex.exp ((ψ : ℂ) * I)‖ = r := by
  rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

theorem circXi_polar (r ψ θ : ℝ) (hr : 0 ≤ r) :
    circXi (-(r : ℂ) * Complex.exp ((ψ : ℂ) * I)) θ =
      Complex.exp ((r * (Real.cos (ψ - θ) - 1) : ℝ)) *
        Complex.exp (((r * Real.sin (ψ - θ) : ℝ) : ℂ) * I) := by
  rw [circXi, norm_polar r ψ hr, ← Complex.exp_add]
  congr 1
  have h : -(r : ℂ) * Complex.exp (ψ * I) * circPt θ =
      r * Complex.exp (((ψ - θ : ℝ) : ℂ) * I) := by
    rw [circPt, show ((ψ - θ : ℝ) : ℂ) * I = ψ * I + (-((θ : ℂ) * I)) by push_cast; ring,
      Complex.exp_add]
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem norm_circXi_polar (r ψ θ : ℝ) (hr : 0 ≤ r) :
    ‖circXi (-(r : ℂ) * Complex.exp ((ψ : ℂ) * I)) θ‖ = Real.exp (r * (Real.cos (ψ - θ) - 1)) := by
  rw [circXi_polar r ψ θ hr, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp_ofReal]

theorem exp_half_pi_I : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem exp_neg_half_pi_I : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem circPt_pow (θ : ℝ) (N : ℕ) :
    circPt θ ^ N = (-1) ^ N * Complex.exp (-(((N * θ : ℝ) : ℂ) * I)) := by
  rw [circPt, neg_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

/-- On the grid `θ_j = π 3^{-B 2^j}` (all factors `π`) consecutive angles satisfy
`θ_j = q θ_{j+1}` with `q` odd; then a common phase `e^{-iNθ_{j+1}} = ±1` forces
`ζ_{θ_j}^N = ζ_{θ_{j+1}}^N`, so the alternation `ζ_{θ_j}^N = -ζ_{θ_{j+1}}^N` needed for
`T^N = -Δ_±` is impossible; this is why `lacGrid` uses the factors `π, 2π`. -/
theorem circPt_pow_odd_multiple (θ : ℝ) (q N : ℕ) (hq : Odd q)
    (hs : Complex.exp (-(((N * θ : ℝ) : ℂ) * I)) = 1 ∨
      Complex.exp (-(((N * θ : ℝ) : ℂ) * I)) = -1) :
    circPt (q * θ) ^ N = circPt θ ^ N ∧ circPt (q * θ) ^ N ≠ -circPt θ ^ N := by
  have key : Complex.exp (-(((N * (q * θ) : ℝ) : ℂ) * I)) =
      Complex.exp (-(((N * θ : ℝ) : ℂ) * I)) ^ q := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have heq : circPt (q * θ) ^ N = circPt θ ^ N := by
    rw [circPt_pow, circPt_pow, key]
    rcases hs with h | h <;> rw [h]
    · rw [one_pow]
    · rw [hq.neg_one_pow]
  refine ⟨heq, fun h => ?_⟩
  have h0 : circPt θ ^ N = 0 := by
    have : circPt θ ^ N + circPt θ ^ N = 0 := by rw [← heq] at h ⊢; nth_rewrite 1 [h]; ring
    have h2 : (2 : ℂ) * circPt θ ^ N = 0 := by rw [two_mul]; exact this
    simpa using h2
  have h1 : ‖circPt θ ^ N‖ = 1 := by rw [norm_pow, norm_circPt, one_pow]
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Three-point lower bound for the circular variation. -/
theorem three_point_lower_bound {θ₁ θ₂ θ₃ : ℝ} (h1pos : 0 < θ₁) (h3 : 0 < θ₃) (h32 : θ₃ < θ₂)
    (h21 : θ₂ ≤ 2 / π * θ₁ ^ 2) (h1 : θ₁ ≤ 1 / 16) :
    ∃ z : ℂ, 5 / 2 ≤ ‖circXi z θ₂ - circXi z θ₁‖ + ‖circXi z θ₃ - circXi z θ₂‖ := by
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_le_four
  have hpipos := Real.pi_pos
  set δ := (θ₂ - θ₃) / 2 with hδ
  set ψ := (θ₂ + θ₃) / 2 with hψ
  clear_value δ ψ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hθ₂le : θ₂ ≤ θ₁ / 24 := by
    have h2pi : 2 / π ≤ 2 / 3.14 := by gcongr
    have hsq : θ₁ ^ 2 ≤ θ₁ / 16 := by nlinarith
    calc θ₂ ≤ 2 / π * θ₁ ^ 2 := h21
      _ ≤ 2 / 3.14 * (θ₁ / 16) := by gcongr
      _ ≤ θ₁ / 24 := by nlinarith
  have hδle : δ ≤ θ₂ / 2 := by rw [hδ]; linarith
  have hθ₂small : θ₂ ≤ 1 / 384 := by linarith
  have hδsmall : δ ≤ 1 / 768 := by linarith
  have hsin_lo : 2 / π * δ ≤ Real.sin δ := Real.mul_le_sin hδpos.le (by linarith)
  have hsin_hi : Real.sin δ ≤ δ := (Real.sin_lt hδpos).le
  have hsinpos : 0 < Real.sin δ := lt_of_lt_of_le (by positivity) hsin_lo
  set r := π / (2 * Real.sin δ) with hr
  have hrpos : 0 < r := by positivity
  have hrsin : r * Real.sin δ = π / 2 := by rw [hr]; field_simp
  -- values at θ₂ and θ₃
  set m := Real.exp (r * (Real.cos δ - 1)) with hm
  have hmpos : 0 < m := Real.exp_pos _
  set z : ℂ := -(r : ℂ) * Complex.exp ((ψ : ℂ) * I) with hz
  have hψ2 : ψ - θ₂ = -δ := by rw [hψ, hδ]; ring
  have hψ3 : ψ - θ₃ = δ := by rw [hψ, hδ]; ring
  have hξ2 : circXi z θ₂ = (m : ℂ) * (-I) := by
    rw [hz, circXi_polar r ψ θ₂ hrpos.le, hψ2, Real.cos_neg, Real.sin_neg, mul_neg, hrsin,
      exp_neg_half_pi_I, hm, Complex.ofReal_exp]
  have hξ3 : circXi z θ₃ = (m : ℂ) * I := by
    rw [hz, circXi_polar r ψ θ₃ hrpos.le, hψ3, hrsin, exp_half_pi_I, hm, Complex.ofReal_exp]
  have hdiff : ‖circXi z θ₃ - circXi z θ₂‖ = 2 * m := by
    rw [hξ3, hξ2, show (m : ℂ) * I - (m : ℂ) * -I = ((2 * m : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hnorm2 : ‖circXi z θ₂‖ = m := by
    rw [hξ2, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hmpos]
  -- lower bound for m
  have hcosδ : 1 - Real.cos δ ≤ δ ^ 2 := by
    have hb := Real.cos_bound (x := δ) (by rw [abs_of_pos hδpos]; linarith)
    rw [abs_of_pos hδpos] at hb
    have hd2 : δ ^ 2 ≤ 1 := by nlinarith
    have h4 : δ ^ 4 ≤ δ ^ 2 := by
      calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
        _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg δ)
        _ = δ ^ 2 := by ring
    have := (abs_le.mp hb).1
    linarith [sq_nonneg δ]
  have hrle : r ≤ π ^ 2 / (4 * δ) := by
    have h2 : 2 * (2 / π * δ) ≤ 2 * Real.sin δ := by linarith
    calc r = π / (2 * Real.sin δ) := hr
      _ ≤ π / (2 * (2 / π * δ)) := div_le_div_of_nonneg_left hpipos.le (by positivity) h2
      _ = π ^ 2 / (4 * δ) := by field_simp; ring
  have hA : r * (1 - Real.cos δ) ≤ 1 / 192 := by
    have h0 : 0 ≤ 1 - Real.cos δ := by linarith [Real.cos_le_one δ]
    calc r * (1 - Real.cos δ) ≤ π ^ 2 / (4 * δ) * δ ^ 2 :=
          mul_le_mul hrle hcosδ h0 (by positivity)
      _ = π ^ 2 * δ / 4 := by field_simp
      _ ≤ 16 * (1 / 768) / 4 := by
          have : π ^ 2 ≤ 16 := by nlinarith
          gcongr
      _ ≤ 1 / 192 := by norm_num
  have hmlo : 1 - 1 / 192 ≤ m := by
    have := Real.add_one_le_exp (r * (Real.cos δ - 1))
    rw [hm]; nlinarith
  -- upper bound for the value at θ₁
  obtain ⟨x, hx⟩ : ∃ x, x = θ₁ - ψ := ⟨_, rfl⟩
  have hxlo : (1 - 1 / 24) * θ₁ ≤ x := by
    rw [hx, hψ]; nlinarith
  have hxhi : x ≤ θ₁ := by rw [hx, hψ]; linarith
  have hxpos : 0 < x := by nlinarith
  have hcosx : 49 / 100 * x ^ 2 ≤ 1 - Real.cos x := by
    have hb := Real.cos_bound (x := x) (by rw [abs_of_pos hxpos]; linarith)
    rw [abs_of_pos hxpos] at hb
    have hx2 : x ^ 2 ≤ 1 / 256 := by
      have : x ≤ 1 / 16 := by linarith
      nlinarith
    have h4 : x ^ 4 ≤ x ^ 2 / 256 := by
      calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
        _ ≤ x ^ 2 * (1 / 256) := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
        _ = x ^ 2 / 256 := by ring
    have := (abs_le.mp hb).2
    linarith [sq_nonneg x]
  have hrge : π ^ 2 / (2 * θ₁ ^ 2) ≤ r := by
    have hθ₂pos : 0 < θ₂ := by linarith
    have h1' : π / θ₂ ≤ r := by
      rw [hr]; exact div_le_div_of_nonneg_left hpipos.le (by positivity) (by linarith)
    calc π ^ 2 / (2 * θ₁ ^ 2) = π / (2 / π * θ₁ ^ 2) := by field_simp
      _ ≤ π / θ₂ := by gcongr
      _ ≤ r := h1'
  have hB : 2 ≤ r * (1 - Real.cos x) := by
    calc (2 : ℝ) ≤ π ^ 2 / (2 * θ₁ ^ 2) * (49 / 100 * ((1 - 1 / 24) * θ₁) ^ 2) := by
          rw [show π ^ 2 / (2 * θ₁ ^ 2) * (49 / 100 * ((1 - 1 / 24) * θ₁) ^ 2)
              = π ^ 2 * (49 / 200 * (23 / 24) ^ 2) by field_simp; ring]
          have : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr
          norm_num at this ⊢; linarith
      _ ≤ r * (49 / 100 * x ^ 2) := by
          gcongr
      _ ≤ r * (1 - Real.cos x) := by gcongr
  have hnorm1 : ‖circXi z θ₁‖ ≤ 1 / 3 := by
    rw [hz, norm_circXi_polar r ψ θ₁ hrpos.le, show ψ - θ₁ = -x by rw [hx]; ring, Real.cos_neg]
    have h2 : Real.exp (r * (Real.cos x - 1)) ≤ Real.exp (-2) := by
      apply Real.exp_le_exp.mpr; linarith
    have h3 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (2 : ℝ)
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
    linarith
  refine ⟨z, ?_⟩
  have htri : ‖circXi z θ₂‖ - ‖circXi z θ₁‖ ≤ ‖circXi z θ₂ - circXi z θ₁‖ := norm_sub_norm_le _ _
  rw [hdiff]
  linarith


/-- `θ_j = c_j π 3^{-B 2^j}` with `c_j = 1` for odd `j` and `c_j = 2` for even `j`; `B = 2` is the
grid used by Lorist, Meyries and Veraar. -/
noncomputable def lacGrid (B j : ℕ) : ℝ := (if Odd j then π else 2 * π) / 3 ^ (B * 2 ^ j)

theorem lacGrid_variation_ge (B n : ℕ) (hB : 2 ≤ B) (hn : 2 ≤ n) :
    ∃ z : ℂ, 5 / 2 ≤ ∑ k ∈ Finset.range (2 * n - 1),
      ‖circXi z (lacGrid B (k + 1)) - circXi z (lacGrid B (k + 1 + 1))‖ := by
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_le_four
  have hpipos := Real.pi_pos
  set q : ℝ := 3 ^ (B * 2) with hq
  have hq81 : 81 ≤ q := by
    rw [hq]
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ (B * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hqpos : 0 < q := by linarith
  have e1 : lacGrid B 1 = π / q := by simp [lacGrid, hq]
  have e2 : lacGrid B 2 = 2 * π / q ^ 2 := by
    have : ¬ Odd 2 := by decide
    simp only [lacGrid, if_neg this, hq, ← pow_mul]; ring_nf
  have e3 : lacGrid B 3 = π / q ^ 4 := by
    have : Odd 3 := by decide
    simp only [lacGrid, if_pos this, hq, ← pow_mul]; ring_nf
  have hq2 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨z, hz⟩ := three_point_lower_bound (θ₁ := lacGrid B 1) (θ₂ := lacGrid B 2)
    (θ₃ := lacGrid B 3) (by rw [e1]; positivity) (by rw [e3]; positivity)
    (by
      rw [e2, e3, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg q, mul_pos hpipos (show 0 < q ^ 2 by positivity)])
    (by rw [e1, e2]; field_simp; rfl)
    (by rw [e1, div_le_iff₀ hqpos]; linarith)
  refine ⟨z, ?_⟩
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * n - 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  calc (5 : ℝ) / 2 ≤ ‖circXi z (lacGrid B 2) - circXi z (lacGrid B 1)‖ +
        ‖circXi z (lacGrid B 3) - circXi z (lacGrid B 2)‖ := hz
    _ = ∑ k ∈ ({0, 1} : Finset ℕ),
          ‖circXi z (lacGrid B (k + 1)) - circXi z (lacGrid B (k + 1 + 1))‖ := by
        rw [Finset.sum_pair (by norm_num), norm_sub_rev, norm_sub_rev (circXi z (lacGrid B 3))]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)

/-- No variation bound below `5/2` is admissible for `lacGrid B`, `B ≥ 2`, `n ≥ 2`; hence the
route through Proposition 2.1 cannot give a constant below `1 + 5α/(1-α)·(5/2)`. -/
theorem lacGrid_admissible_bound_ge (B n : ℕ) (hB : 2 ≤ B) (hn : 2 ≤ n) {V : ℝ}
    (hV : ∀ z : ℂ, ∑ k ∈ Finset.range (2 * n - 1),
      ‖circXi z (lacGrid B (k + 1)) - circXi z (lacGrid B (k + 1 + 1))‖ ≤ V) :
    5 / 2 ≤ V := by
  obtain ⟨z, hz⟩ := lacGrid_variation_ge B n hB hn
  exact hz.trans (hV z)

end CircleVariation

section LMVAssembly

open Complex Real Finset Matrix
open OperatorTheoryNotes.ToeplitzBasisConstruction

/-! ### Multipliers: products, powers, exponentials -/

theorem multD_mul (n : ℕ) (α : ℝ) (d e : Fin n ⊕ Fin n → ℂ) :
    multD n α d * multD n α e = multD n α (d * e) := by
  simp only [multD]
  rw [show Smat n α * diagonal d * Sinv n α * (Smat n α * diagonal e * Sinv n α)
      = Smat n α * diagonal d * (Sinv n α * Smat n α) * diagonal e * Sinv n α by
        simp only [Matrix.mul_assoc],
    Sinv_mul_Smat, Matrix.mul_one, Matrix.mul_assoc (Smat n α), diagonal_mul_diagonal]
  rfl

theorem multD_pow (n : ℕ) (α : ℝ) (d : Fin n ⊕ Fin n → ℂ) (N : ℕ) :
    multD n α d ^ N = multD n α (d ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero, Pi.one_def, multD_one]
  | succ N ih => rw [pow_succ, ih, multD_mul, pow_succ]

theorem opE_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (N : ℕ) :
    opE K ^ N = opE (K ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero, opE_one]
  | succ N ih => rw [pow_succ, ih, ← opE_mul, pow_succ]

theorem mult_pow (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (N : ℕ) :
    mult n α ξ ^ N = mult n α (fun p => ξ p ^ N) := by
  simp only [mult]
  rw [opE_pow, multD_pow]
  rfl

theorem mult_congr (n : ℕ) (α : ℝ) {ξ η : ℕ → ℂ} (h : ∀ p < 2 * n, ξ p = η p) :
    mult n α ξ = mult n α η := by
  simp only [mult]
  congr 2
  funext x
  exact h _ (pos_lt n x)

theorem mult_smul (n : ℕ) (α : ℝ) (c : ℂ) (ξ : ℕ → ℂ) :
    mult n α (fun p => c * ξ p) = c • mult n α ξ := by
  simp only [mult]
  rw [← opE_smul, ← multD_smul]
  rfl

/-- The diagonal embedding `d ↦ opE (diagonal d)` is continuous. -/
noncomputable def diagL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) where
  toFun d := opE (diagonal d)
  map_add' d e := by rw [← opE_add]; congr 1; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' c d := by
    rw [RingHom.id_apply, ← opE_smul]; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The diagonal embedding as a ring homomorphism. -/
noncomputable def diagHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℂ) →+* (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) where
  toFun d := opE (diagonal d)
  map_one' := by
    show opE (diagonal fun _ => (1 : ℂ)) = 1
    rw [diagonal_one, opE_one]
  map_mul' d e := by
    show opE (diagonal (d * e)) = opE (diagonal d) * opE (diagonal e)
    rw [← opE_mul, diagonal_mul_diagonal]; rfl
  map_zero' := by
    show opE (diagonal fun _ => (0 : ℂ)) = 0
    rw [diagonal_zero, opE_zero]
  map_add' d e := by
    show opE (diagonal (d + e)) = opE (diagonal d) + opE (diagonal e)
    rw [← opE_add]; congr 1; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]; split_ifs <;> simp

theorem exp_opE_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    NormedSpace.exp (opE (diagonal d)) = opE (diagonal fun x => Complex.exp (d x)) := by
  have hc : Continuous (diagHom ι) := (diagL ι).continuous_of_finiteDimensional
  have h := NormedSpace.map_exp (diagHom ι) hc d
  change NormedSpace.exp ((diagHom ι) d) = _
  rw [← h, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]
  rfl

theorem exp_smul_mult (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (z : ℂ) :
    NormedSpace.exp (z • mult n α ξ) = mult n α (fun p => Complex.exp (z * ξ p)) := by
  have : CompleteSpace (EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n)) :=
    FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let u : (EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))ˣ :=
    ⟨opE (Smat n α), opE (Sinv n α), by rw [← opE_mul, Smat_mul_Sinv, opE_one],
      by rw [← opE_mul, Sinv_mul_Smat, opE_one]⟩
  have hm : ∀ d : Fin n ⊕ Fin n → ℂ,
      opE (multD n α d) = (u : _) * opE (diagonal d) * ((u⁻¹ : _) : _) := by
    intro d; simp only [multD, opE_mul]; rfl
  simp only [mult]
  rw [← opE_smul, ← multD_smul, hm, hm, NormedSpace.exp_units_conj, exp_opE_diagonal]
  rfl


/-! ### The circle operator and its powers -/

/-- The diagonalizable operator `T z_j = ζ_{θ_j} z_j` (indices of `θ` counted from `1`). -/
noncomputable def circOp (n : ℕ) (α : ℝ) (θ : ℕ → ℝ) :
    EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  mult n α (fun p => circPt (θ (p + 1)))

/-- Exponential bound from a variation bound: `‖e^{zT}‖ ≤ (1 + 5α/(1-α) V) e^{|z|}`. -/
theorem norm_exp_circOp_le (n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (θ : ℕ → ℝ) {V : ℝ}
    (hV : ∀ z : ℂ, ∑ k ∈ range (2 * n - 1), ‖circXi z (θ (k + 1)) - circXi z (θ (k + 1 + 1))‖ ≤ V)
    (z : ℂ) :
    ‖NormedSpace.exp (z • circOp n α θ)‖ ≤ (1 + 5 * α / (1 - α) * V) * Real.exp ‖z‖ := by
  have hsplit : (fun p => Complex.exp (z * circPt (θ (p + 1))))
      = fun p => (Real.exp ‖z‖ : ℂ) * circXi z (θ (p + 1)) := by
    funext p
    rw [circXi, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; ring
  rw [circOp, exp_smul_mult, hsplit, mult_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr
  have hb := norm_mult_le_variation n hn h0 h1 (fun p => circXi z (θ (p + 1)))
    (M := 1) (fun p _ => norm_circXi_le_one z _)
  have hpos : 0 ≤ 5 * α / (1 - α) := div_nonneg (by linarith) (by linarith)
  calc ‖mult n α fun p => circXi z (θ (p + 1))‖
      ≤ 1 + 5 * α / (1 - α) * ∑ k ∈ range (2 * n - 1),
          ‖circXi z (θ (k + 1)) - circXi z (θ (k + 1 + 1))‖ := hb
    _ ≤ 1 + 5 * α / (1 - α) * V := by gcongr; exact hV z

/-! ### Super-lacunary angle grids -/

theorem exp_neg_odd_pi (M : ℕ) (hM : Odd M) : Complex.exp (-(((M * π : ℝ) : ℂ) * I)) = -1 := by
  rw [show -(((M * π : ℝ) : ℂ) * I) = (M : ℂ) * (-(π * I)) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, hM.neg_one_pow]

theorem exp_neg_two_pi_nat (M : ℕ) : Complex.exp (-(((M * (2 * π) : ℝ) : ℂ) * I)) = 1 := by
  rw [show -(((M * (2 * π) : ℝ) : ℂ) * I) = -((M : ℂ) * (2 * π * I)) by push_cast; ring,
    Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

/-- Phase locking: with `N = 3^{B·4^n}` one has `ζ_{θ_j}^N = -(-1)^j` for `1 ≤ j ≤ 2n`. -/
theorem circPt_lacGrid_pow (B n j : ℕ) (hj : j ≤ 2 * n) :
    circPt (lacGrid B j) ^ (3 ^ (B * 2 ^ (2 * n))) = -(-1) ^ j := by
  set N := 3 ^ (B * 2 ^ (2 * n)) with hN
  have hNodd : Odd N := Odd.pow (by decide)
  have hle : B * 2 ^ j ≤ B * 2 ^ (2 * n) :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by norm_num) hj)
  set M := 3 ^ (B * 2 ^ (2 * n) - B * 2 ^ j) with hM
  have hModd : Odd M := Odd.pow (by decide)
  have hNM : (N : ℝ) / 3 ^ (B * 2 ^ j) = M := by
    rw [hN, hM]; push_cast
    rw [pow_sub₀ _ (by norm_num) hle, div_eq_mul_inv]
  rw [circPt_pow, hNodd.neg_one_pow]
  by_cases hjo : Odd j
  · have : (N : ℝ) * lacGrid B j = M * π := by
      have hθ : lacGrid B j = π / 3 ^ (B * 2 ^ j) := by simp [lacGrid, hjo]
      rw [hθ, mul_div_assoc', mul_comm (N : ℝ) π, mul_div_assoc, hNM, mul_comm]
    rw [this, exp_neg_odd_pi M hModd, hjo.neg_one_pow]; ring
  · have hje : Even j := Nat.not_odd_iff_even.mp hjo
    have : (N : ℝ) * lacGrid B j = M * (2 * π) := by
      have hθ : lacGrid B j = 2 * π / 3 ^ (B * 2 ^ j) := by simp [lacGrid, hjo]
      rw [hθ, mul_div_assoc', mul_comm (N : ℝ) (2 * π), mul_div_assoc, hNM, mul_comm]
    rw [this, exp_neg_two_pi_nat, hje.neg_one_pow]; ring

/-- **Assembly of Theorem 1.6 of Lorist–Meyries–Veraar** (exponential form), on top of the
machine-checked Proposition 2.1, for the grid `lacGrid B` and any admissible variation bound `V`.
The operator `T = circOp n α (lacGrid B)` has unimodular eigenvalues, satisfies
`‖e^{zT}‖ ≤ (1 + 5α/(1-α) V) e^{|z|}`, its power `T^N`, `N = 3^{B·4^n}`, equals `-Δ_±` (so
`‖T^N‖ ≥ n^α/2`), and `T^{2N} = I`. -/
theorem circOp_theorem (B n : ℕ) (hn : 1 ≤ n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {V : ℝ}
    (hV : ∀ z : ℂ, ∑ k ∈ range (2 * n - 1),
      ‖circXi z (lacGrid B (k + 1)) - circXi z (lacGrid B (k + 1 + 1))‖ ≤ V) :
    (∀ j, ‖circPt (lacGrid B j)‖ = 1) ∧
    (∀ z : ℂ, ‖NormedSpace.exp (z • circOp n α (lacGrid B))‖ ≤
      (1 + 5 * α / (1 - α) * V) * Real.exp ‖z‖) ∧
    circOp n α (lacGrid B) ^ (3 ^ (B * 2 ^ (2 * n))) = -mult n α (fun p => -(-1 : ℂ) ^ p) ∧
    (n : ℝ) ^ α / 2 ≤ ‖circOp n α (lacGrid B) ^ (3 ^ (B * 2 ^ (2 * n)))‖ ∧
    circOp n α (lacGrid B) ^ (2 * 3 ^ (B * 2 ^ (2 * n))) = 1 := by
  have hpow' : circOp n α (lacGrid B) ^ (3 ^ (B * 2 ^ (2 * n)))
      = mult n α (fun p => (-1 : ℂ) ^ p) := by
    rw [circOp, mult_pow]
    apply mult_congr
    intro p hp
    rw [circPt_lacGrid_pow B n (p + 1) (by omega)]
    ring
  have hpow : circOp n α (lacGrid B) ^ (3 ^ (B * 2 ^ (2 * n)))
      = -mult n α (fun p => -(-1 : ℂ) ^ p) := by
    rw [hpow', ← neg_one_smul ℂ (mult n α _), ← mult_smul]
    apply mult_congr
    intro p _
    ring
  refine ⟨fun j => norm_circPt _, norm_exp_circOp_le n hn h0 h1 _ hV, hpow, ?_, ?_⟩
  · rw [hpow, norm_neg]; exact (norm_mult_alt n hn h0 h1).1
  · rw [mul_comm, pow_mul, hpow', mult_pow]
    have : (fun p => ((-1 : ℂ) ^ p) ^ 2) = fun _ => 1 := by
      funext p; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [this, mult, multD_one, opE_one]

end LMVAssembly

section FoguelBlock

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Upper-triangular block operator `[[A, X], [0, D]]` on the Hilbert sum `E ⊕₂ E`. -/
noncomputable def blockOp (A X D : E →L[ℂ] E) : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap ∘L
    (((A ∘L ContinuousLinearMap.fst ℂ E E) + (X ∘L ContinuousLinearMap.snd ℂ E E)).prod
      (D ∘L ContinuousLinearMap.snd ℂ E E)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap

theorem blockOp_fst (A X D : E →L[ℂ] E) (v : WithLp 2 (E × E)) :
    (blockOp A X D v).fst = A v.fst + X v.snd := rfl

theorem blockOp_snd (A X D : E →L[ℂ] E) (v : WithLp 2 (E × E)) :
    (blockOp A X D v).snd = D v.snd := rfl

theorem blockOp_ext {S T : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)}
    (h1 : ∀ v, (S v).fst = (T v).fst) (h2 : ∀ v, (S v).snd = (T v).snd) : S = T := by
  ext v : 1
  apply WithLp.ofLp_injective
  exact Prod.ext (h1 v) (h2 v)

theorem blockOp_mul (A X D A' X' D' : E →L[ℂ] E) :
    blockOp A X D * blockOp A' X' D' = blockOp (A * A') (A * X' + X * D') (D * D') := by
  apply blockOp_ext
  · intro v
    change A ((blockOp A' X' D' v).fst) + X ((blockOp A' X' D' v).snd) = _
    rw [blockOp_fst, blockOp_snd, blockOp_fst]
    simp only [map_add, ContinuousLinearMap.add_apply]
    abel
  · intro v; rfl

/-- Off-diagonal entry of the `k`-th power: `Σ_{j<k} A^{k-1-j} X D^j`. -/
noncomputable def offDiag (A X D : E →L[ℂ] E) (k : ℕ) : E →L[ℂ] E :=
  ∑ j ∈ range k, A ^ (k - 1 - j) * X * D ^ j

theorem offDiag_succ (A X D : E →L[ℂ] E) (k : ℕ) :
    offDiag A X D (k + 1) = A ^ k * X + offDiag A X D k * D := by
  rw [offDiag, offDiag, sum_range_succ', sum_mul, add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ]
  noncomm_ring

/-- **Exact power formula** for upper-triangular block operators. -/
theorem blockOp_pow (A X D : E →L[ℂ] E) (k : ℕ) :
    blockOp A X D ^ k = blockOp (A ^ k) (offDiag A X D k) (D ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    apply blockOp_ext
    · intro v; simp [blockOp_fst, offDiag]
    · intro v; simp [blockOp_snd]
  | succ k ih =>
    rw [pow_succ, ih, blockOp_mul, offDiag_succ, ← pow_succ, ← pow_succ]

/-- The off-diagonal entry is dominated by the power: `‖offDiag k y‖ ≤ ‖T^k‖ ‖y‖`. -/
theorem norm_offDiag_apply_le (A X D : E →L[ℂ] E) (k : ℕ) (y : E) :
    ‖offDiag A X D k y‖ ≤ ‖blockOp A X D ^ k‖ * ‖y‖ := by
  have h : offDiag A X D k y = ((blockOp A X D ^ k) (WithLp.toLp 2 ((0 : E), y))).fst := by
    rw [blockOp_pow, blockOp_fst]; simp
  rw [h]
  calc ‖((blockOp A X D ^ k) (WithLp.toLp 2 ((0 : E), y))).fst‖
      ≤ ‖(blockOp A X D ^ k) (WithLp.toLp 2 ((0 : E), y))‖ := by apply WithLp.norm_fst_le
    _ ≤ ‖blockOp A X D ^ k‖ * ‖WithLp.toLp 2 ((0 : E), y)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖blockOp A X D ^ k‖ * ‖y‖ := by rw [WithLp.norm_toLp_snd]

/-- Similarity to a contraction bounds all powers by the similarity constant. -/
theorem norm_pow_le_of_similar {R : Type*} [NormedRing R] {T S Sinv : R}
    (h2 : Sinv * S = 1) (hc : ‖S * T * Sinv‖ ≤ 1) (k : ℕ) :
    ‖T ^ k‖ ≤ ‖Sinv‖ * ‖S‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [pow_zero, ← h2]; exact norm_mul_le _ _
  have hk : T ^ k = Sinv * (S * T * Sinv) ^ k * S := by
    clear hkpos
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, h2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc Sinv * (S * T * Sinv) ^ k * S * T
          = Sinv * (S * T * Sinv) ^ k * (S * T * (Sinv * S)) := by rw [h2, mul_one]; noncomm_ring
        _ = Sinv * ((S * T * Sinv) ^ k * (S * T * Sinv)) * S := by noncomm_ring
  rw [hk]
  calc ‖Sinv * (S * T * Sinv) ^ k * S‖ ≤ ‖Sinv‖ * ‖(S * T * Sinv) ^ k‖ * ‖S‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ ‖Sinv‖ * 1 * ‖S‖ := by
        gcongr
        exact (norm_pow_le' _ hkpos).trans (pow_le_one₀ (norm_nonneg _) hc)
    _ = ‖Sinv‖ * ‖S‖ := by ring


/-- **Lower bound for the similarity constant** of an upper-triangular block operator: if
`S T S⁻¹` is a contraction, then `‖S⁻¹‖ ‖S‖ ≥ ‖Σ_{j<k} A^{k-1-j} X D^j‖` for every `k`. -/
theorem blockOp_similarity_lower_bound (A X D : E →L[ℂ] E)
    {S Sinv : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)} (h2 : Sinv * S = 1)
    (hc : ‖S * blockOp A X D * Sinv‖ ≤ 1) (k : ℕ) :
    ‖offDiag A X D k‖ ≤ ‖Sinv‖ * ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  exact (norm_offDiag_apply_le A X D k y).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le_of_similar (R := WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) h2 hc k) (norm_nonneg _))

end FoguelBlock

end SmallKreissAndSimilarity
end OperatorTheoryNotes
