import Mathlib

/-!
# Complete Crouzeix inequality in dimension three: finite-dimensional cores

This module formalizes parts of the proofs of known results. Sections (B)–(E) concern
P. Åhag, R. Czyż, J. Virtanen, *The complete Crouzeix conjecture in dimension three and the
Clouâtre–Ostermann–Ransford conjecture*, arXiv:2608.27346 (cited below as [ACV]). Section (A)
is the abstract `1 + √2` lemma of the Crouzeix–Palencia method in the form isolated by
Ransford–Schwenninger (SIAM J. Matrix Anal. Appl. 2018); [ACV] only cites it (introduction).
Nothing here is new mathematics: these are theorems of the cited papers, and the analytic
inputs that are not formalized appear as explicit, named hypotheses.

## (A) The abstract `1 + √2` lemma (Ransford–Schwenninger), fully formalized

`norm_le_one_add_sqrt_two_of_symmetrized`: let `𝒜` be a normed ring, `B` a C⋆-ring, `θ : 𝒜 → B`
multiplicative and bounded on the unit ball, `α : 𝒜 → 𝒜` mapping the unit ball into itself, with
`‖θ f + θ(α f)⋆‖ ≤ 2` for `‖f‖ ≤ 1`. Then `‖θ f‖ ≤ 1 + √2` for `‖f‖ ≤ 1`. The proof is the
identity `X X⋆ X X⋆ = X (X + Y⋆)⋆ X X⋆ − θ(f · α f · f) X⋆` together with
`‖X‖⁴ = ‖X X⋆ X X⋆‖`, giving `K⁴ ≤ 2K³ + K²`. Applied to the matrix amplifications
`θ⁽ⁿ⁾ : Mₙ(𝒜) → Mₙ(B)` (a C⋆-ring when `B` is a C⋆-algebra) it gives the completely bounded
version. The sharpness example (Clouâtre–Ostermann–Ransford, with `α(1) = −1`) is not
formalized: its source is not available here.

## (B) Square-function core of [ACV, Theorem 1.5 / Proposition 3.5]

[ACV, Theorem 1.5]: if `Σ |f_j|² ≤ 1` on `K_A = closure W(A)` then
`I ⪯ P_τ(f, A) ⪯ (1 − τ)⁻¹ I` (and the same for the row function `Q_τ`), hence the column and
row norms are `≤ 2`. Machine-checked here: the sampling identity and the matrix identity
`M = 2P + (2/(1−τ)) Y`, the algebraic reduction to `(2/(1−τ)) Y − Y G⁻¹ P − P G⁻¹ Y ⪰ 0`,
the series comparison `τᵏ − τ²ᵏ ≥ ((1−τ)/τ) τ²ᵏ`, and the decisive eigenvalue step
(`posSemidef_sub_of_square_function_key`): from `P̂ ⪰ I`, `Ŷ ⪰ ((1−τ)/τ)(P̂ − I)` and
`(2/(1−τ)) Ŷ − Ŷ P̂ − P̂ Ŷ ⪰ 0` it follows that `P̂ ⪯ (1−τ)⁻¹ I`. Then
`column_bound_of_square_function` derives `Σ T_jᴴ T_j ⪯ 4 I` at `τ = 1/2`.
Not formalized (cited from [ACV]): the double-layer/Herglotz positivity which yields the key
inequality, the norm convergence of the series, and the approximation from simple spectrum.

## (C) Variational orthogonality, [ACV, Lemma 5.2] (Hartz–McCarthy, Visnyk Kharkiv Univ. 104 (2026) 5–)

`inner_eq_zero_of_second_order_bound`: if `R⋆ R x = C² x`, `C > 1`, and the linearization
`R x + t K x − t̄ R K⋆ R x` of the Möbius perturbation `m_{tK}(R) x` has squared norm
`≤ C² + M |t|²` for small `t`, then `⟪R x, K x⟫ = 0`. The norm expansion is an exact identity
(`norm_sq_linearization`). The hypothesis encodes the analytic input of [ACV, Lemma 5.2]
(contractivity of `m_{tB}` on the operator ball, `θ⁽ⁿ⁾(m_{tB}(F)) = m_{tK}(R)` and the
second-order Taylor remainder), which is not formalized. `adjoint_apply_eq_of_norm_attained`
proves `R⋆ R x = C² x` from `‖R‖ ≤ C`, `‖R x‖ = C`, `‖x‖ = 1`.

## (D) Rectangular extremals, [ACV, Theorem 5.3]: `r + s ≤ d`

Writing `x ∈ ℂʳ ⊗ ℂᵈ` as an `r × d` matrix `X` (rows = tensor slices), `(D ⊗ I) x` is `D X`
and the Schmidt rank of `x` is `rank X`. `mul_conjTranspose_eq_zero_of_rectangular_orthogonality`
turns the relation `⟨y, (D ⊗ I) x⟩ = 0 (D ∈ M_{s,r})` into `X Yᴴ = 0`, and
`rank_add_rank_le_of_mul_conjTranspose_eq_zero` gives `rank X + rank Y ≤ d`. For `d = 4`,
`r = s = 2` and the two Schmidt families span complementary subspaces
(`range_conjTranspose_eq_ker_of_rank_add_eq`).

## (E) [ACV, Theorems 1.1 and 1.6]: dimension count and the equality case

`complete_bound_le_two_of_dim_le_three` assembles Theorem 1.1 from the three inputs
(minimal rectangular extremal with orthogonality, Theorem 5.3; column and row bounds,
Theorem 1.5), all stated as hypotheses; only the dimension count and the rank argument are
proved here. `column_extremal_impossible` is the complete finite-dimensional core of the proof
of Theorem 1.6 (`ψ_cb(A) = 2 ⇔ ψ(A) = 2` for `d ≤ 3`), including the Cayley–Hamilton step
`dim alg(A) ≤ 3` (`aeval_mem_span_one_self_sq`); its hypotheses are the outputs of
Theorems 1.5 and 5.3 at a `(1,2)` extremal.

Not formalized, and cited from [ACV]: existence of extremals (compactness and the quotient
functional calculus, Lemma 5.1, Proposition 2.1), the Möbius-map analysis of Lemma 5.2, the
analytic proof of Theorem 1.5, and the adjoint symmetry used for the `(2,1)` case. The complete
Crouzeix conjecture for all dimensions (constant `2`, also for operators on any Hilbert space) is
proved by a different method in manuscripts of OpenAI (Sep 2026, github.com/openai/math, family
325; formalized in Lean, not peer reviewed). The method of Lorist–Schwenninger does not give it
(arXiv:2608.03841v2, §3(iv)). For `d = 4`, [ACV] reduce it to the `2 × 2` level.
-/

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexOrder Matrix
open ContinuousLinearMap

namespace OperatorTheoryNotes.CompleteCrouzeixDimensionThree

/-! ### (A) The abstract `1 + √2` lemma -/

/-- Scalar core: `0 ≤ K` and `K⁴ ≤ 2K³ + K²` imply `K ≤ 1 + √2`. -/
theorem le_one_add_sqrt_two_of_pow_four_le {K : ℝ}
    (h : K ^ 4 ≤ 2 * K ^ 3 + K ^ 2) : K ≤ 1 + Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  by_contra hlt
  push Not at hlt
  have hK1 : 0 < K := lt_of_le_of_lt (by positivity) hlt
  have hq : K ^ 2 ≤ 2 * K + 1 := by
    have : K ^ 2 * (K ^ 2 - 2 * K - 1) ≤ 0 := by nlinarith
    have hK2 : 0 < K ^ 2 := by positivity
    nlinarith
  nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < K - 1 + Real.sqrt 2)]

/-- The constant is attained: `K = 1 + √2` satisfies `K⁴ = 2K³ + K²`. -/
theorem one_add_sqrt_two_pow_four :
    (1 + Real.sqrt 2) ^ 4 = 2 * (1 + Real.sqrt 2) ^ 3 + (1 + Real.sqrt 2) ^ 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by nlinarith
  have e4 : (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
  have e3 : (1 + Real.sqrt 2) ^ 3 = (1 + Real.sqrt 2) ^ 2 * (1 + Real.sqrt 2) := by ring
  rw [e4, e3, this]; ring_nf

section RansfordSchwenninger

variable {𝒜 B : Type*} [NormedRing 𝒜] [NormedRing B] [StarRing B] [CStarRing B]

/-- The C⋆-identity `‖X X⋆ X X⋆‖ = ‖X‖⁴`. -/
theorem norm_self_mul_star_sq (X : B) : ‖X * star X * (X * star X)‖ = ‖X‖ ^ 4 := by
  have hsa : star (X * star X) = X * star X := by rw [star_mul, star_star]
  have := CStarRing.norm_star_mul_self (x := X * star X)
  rw [hsa, CStarRing.norm_self_mul_star] at this
  rw [this]; ring

omit [CStarRing B] in
/-- The algebraic identity of the Ransford–Schwenninger argument:
`X X⋆ X X⋆ = X (X + Y⋆)⋆ X X⋆ − (X Y X) X⋆`. -/
theorem self_mul_star_sq_eq (X Y : B) :
    X * star X * (X * star X) = X * star (X + star Y) * (X * star X) - X * Y * X * star X := by
  rw [star_add, star_star]; noncomm_ring

/-- **Ransford–Schwenninger, quartic inequality.** Under the hypotheses of the abstract
Crouzeix–Palencia lemma, if `‖θ g‖ ≤ K` on the unit ball, then `‖θ f‖⁴ ≤ 2K³ + K²` there. -/
theorem norm_pow_four_le_of_symmetrized (θ : 𝒜 → B) (α : 𝒜 → 𝒜)
    (hmul : ∀ f g, θ (f * g) = θ f * θ g) (hα : ∀ f, ‖f‖ ≤ 1 → ‖α f‖ ≤ 1)
    (hsym : ∀ f, ‖f‖ ≤ 1 → ‖θ f + star (θ (α f))‖ ≤ 2) {K : ℝ}
    (hK : ∀ f, ‖f‖ ≤ 1 → ‖θ f‖ ≤ K) {f : 𝒜} (hf : ‖f‖ ≤ 1) :
    ‖θ f‖ ^ 4 ≤ 2 * K ^ 3 + K ^ 2 := by
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 (by simp))
  set X := θ f
  set Y := θ (α f)
  have hX : ‖X‖ ≤ K := hK f hf
  have hfgf : ‖f * α f * f‖ ≤ 1 := by
    calc ‖f * α f * f‖ ≤ ‖f‖ * ‖α f‖ * ‖f‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * 1 * 1 := by
          gcongr
          exact hα f hf
      _ = 1 := by ring
  have hXYX : X * Y * X = θ (f * α f * f) := by rw [hmul, hmul]
  have h1 : ‖X * star (X + star Y) * (X * star X)‖ ≤ K * 2 * (K * K) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hX (hsym f hf) (norm_nonneg _) hK0
    · refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hX hX (norm_nonneg _) hK0
  have h2 : ‖X * Y * X * star X‖ ≤ K * K := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star, hXYX]
    exact mul_le_mul (hK _ hfgf) hX (norm_nonneg _) hK0
  rw [← norm_self_mul_star_sq, self_mul_star_sq_eq X Y]
  calc _ ≤ ‖X * star (X + star Y) * (X * star X)‖ + ‖X * Y * X * star X‖ := norm_sub_le _ _
    _ ≤ K * 2 * (K * K) + K * K := add_le_add h1 h2
    _ = 2 * K ^ 3 + K ^ 2 := by ring

/-- **Ransford–Schwenninger `1 + √2` lemma** (abstract form of the Crouzeix–Palencia bound).
Let `θ : 𝒜 → B` be multiplicative from a normed ring into a C⋆-ring and bounded on the unit
ball, and let `α : 𝒜 → 𝒜` map the unit ball into itself, with `‖θ f + θ(α f)⋆‖ ≤ 2` whenever
`‖f‖ ≤ 1`. Then `‖θ f‖ ≤ 1 + √2` whenever `‖f‖ ≤ 1`. -/
theorem norm_le_one_add_sqrt_two_of_symmetrized (θ : 𝒜 → B) (α : 𝒜 → 𝒜)
    (hmul : ∀ f g, θ (f * g) = θ f * θ g) (hα : ∀ f, ‖f‖ ≤ 1 → ‖α f‖ ≤ 1)
    (hsym : ∀ f, ‖f‖ ≤ 1 → ‖θ f + star (θ (α f))‖ ≤ 2)
    (hbdd : ∃ K, ∀ f, ‖f‖ ≤ 1 → ‖θ f‖ ≤ K) {f : 𝒜} (hf : ‖f‖ ≤ 1) :
    ‖θ f‖ ≤ 1 + Real.sqrt 2 := by
  obtain ⟨K, hK⟩ := hbdd
  set s : Set ℝ := (fun g => ‖θ g‖) '' {g | ‖g‖ ≤ 1} with hs
  have hne : s.Nonempty := ⟨‖θ 0‖, 0, by simp, rfl⟩
  have hbd : BddAbove s := ⟨K, by rintro _ ⟨g, hg, rfl⟩; exact hK g hg⟩
  set S := sSup s
  have hle : ∀ g, ‖g‖ ≤ 1 → ‖θ g‖ ≤ S := fun g hg => le_csSup hbd ⟨g, hg, rfl⟩
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hle 0 (by simp))
  have h4 := fun g (hg : ‖g‖ ≤ 1) => norm_pow_four_le_of_symmetrized θ α hmul hα hsym hle hg
  set N := 2 * S ^ 3 + S ^ 2
  have hN : 0 ≤ N := by positivity
  have hroot : ∀ g, ‖g‖ ≤ 1 → ‖θ g‖ ≤ Real.sqrt (Real.sqrt N) := by
    intro g hg
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    have := h4 g hg
    calc (‖θ g‖ ^ 2) ^ 2 = ‖θ g‖ ^ 4 := by ring
      _ ≤ N := this
  have hSle : S ≤ Real.sqrt (Real.sqrt N) := csSup_le hne (by rintro _ ⟨g, hg, rfl⟩; exact hroot g hg)
  have hS4 : S ^ 4 ≤ N := by
    have h0 : 0 ≤ Real.sqrt (Real.sqrt N) := Real.sqrt_nonneg _
    have hpow : S ^ 4 ≤ Real.sqrt (Real.sqrt N) ^ 4 := pow_le_pow_left₀ hS0 hSle 4
    have : Real.sqrt (Real.sqrt N) ^ 4 = N := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hN]
    linarith
  exact (hle f hf).trans (le_one_add_sqrt_two_of_pow_four_le hS4)

end RansfordSchwenninger
/-! ### (B) Square-function core of [ACV, Theorem 1.5] -/

/-- The scalar partial-fraction identity used in the Pick–Herglotz sampling argument:
`2/((1−τx)(1−τ²x)) = 2/(1−τ²x) + (2/(1−τ)) (1/(1−τx) − 1/(1−τ²x))`. -/
theorem sampling_identity {τ x : ℂ} (h1 : 1 - τ * x ≠ 0) (h2 : 1 - τ ^ 2 * x ≠ 0)
    (h3 : 1 - τ ≠ 0) :
    2 / ((1 - τ * x) * (1 - τ ^ 2 * x)) =
      2 / (1 - τ ^ 2 * x) + 2 / (1 - τ) * (1 / (1 - τ * x) - 1 / (1 - τ ^ 2 * x)) := by
  field_simp
  ring

/-- Entrywise form: with `P_{ij} = G_{ij}/(1 − τ² c_{ij})`, `Q_{ij} = G_{ij}/(1 − τ c_{ij})` and
`M_{ij} = 2G_{ij}/((1 − τ c_{ij})(1 − τ² c_{ij}))`, one has `M = 2P + (2/(1−τ))(Q − P)`. -/
theorem sampling_matrix_identity {n : Type*} (G c : Matrix n n ℂ) {τ : ℂ}
    (h1 : ∀ i j, 1 - τ * c i j ≠ 0) (h2 : ∀ i j, 1 - τ ^ 2 * c i j ≠ 0) (h3 : 1 - τ ≠ 0) :
    Matrix.of (fun i j => 2 * G i j / ((1 - τ * c i j) * (1 - τ ^ 2 * c i j))) =
      (2 : ℂ) • Matrix.of (fun i j => G i j / (1 - τ ^ 2 * c i j)) +
        (2 / (1 - τ)) • (Matrix.of (fun i j => G i j / (1 - τ * c i j)) -
          Matrix.of (fun i j => G i j / (1 - τ ^ 2 * c i j))) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  have := sampling_identity (h1 i j) (h2 i j) h3
  rw [mul_div_assoc', show 2 * G i j / ((1 - τ * c i j) * (1 - τ ^ 2 * c i j)) =
    G i j * (2 / ((1 - τ * c i j) * (1 - τ ^ 2 * c i j))) by ring, this]
  ring

/-- The algebraic reduction after inserting the origin vector `v = −G⁻¹ P u`: if
`M = 2P + c Y` and `Q = P + Y`, then
`M − (G+Q) G⁻¹ P − P G⁻¹ (G+Q) + 2 P G⁻¹ P = c Y − Y G⁻¹ P − P G⁻¹ Y`. -/
theorem origin_reduction_identity {n : Type*} [Fintype n] [DecidableEq n]
    (G Ginv P Y : Matrix n n ℂ) (c : ℂ) (hGG : G * Ginv = 1) (hGG' : Ginv * G = 1) :
    (2 • P + c • Y) - (G + (P + Y)) * Ginv * P - P * Ginv * (G + (P + Y)) +
        2 • (P * Ginv * P) =
      c • Y - Y * Ginv * P - P * Ginv * Y := by
  have e1 : (G + (P + Y)) * Ginv * P = P + P * Ginv * P + Y * Ginv * P := by
    simp only [add_mul, hGG, Matrix.one_mul]
    abel
  have e2 : P * Ginv * (G + (P + Y)) = P + P * Ginv * P + P * Ginv * Y := by
    simp only [mul_add, Matrix.mul_assoc, hGG', Matrix.mul_one]
    abel
  rw [e1, e2]
  simp only [two_smul]
  abel

/-- Series comparison: for `0 < τ < 1` and `k ≥ 1`, `τᵏ − τ²ᵏ ≥ ((1−τ)/τ) τ²ᵏ`. -/
theorem pow_sub_pow_two_mul_ge {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - τ) / τ * τ ^ (2 * k) ≤ τ ^ k - τ ^ (2 * k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : (1 - τ) / τ * τ ^ (2 * (m + 1)) = τ ^ (2 * m + 1) - τ ^ (2 * (m + 1)) := by
    field_simp
    ring
  rw [e]
  have : τ ^ (2 * m + 1) ≤ τ ^ (m + 1) := pow_le_pow_of_le_one h0.le h1.le (by omega)
  linarith

section SquareFunction

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- For a Hermitian `P` with `P e = γ e` (`γ` real), `e⋆ (P w) = γ (e⋆ w)`. -/
theorem star_dotProduct_mulVec_of_eigen {P : Matrix n n ℂ} (hP : P.IsHermitian) {e : n → ℂ}
    {γ : ℝ} (he : P *ᵥ e = (γ : ℂ) • e) (w : n → ℂ) :
    star e ⬝ᵥ (P *ᵥ w) = (γ : ℂ) * (star e ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hP.eq]
  rw [← Matrix.star_mulVec, he, star_smul, Complex.star_def, Complex.conj_ofReal,
    smul_dotProduct, smul_eq_mul]

omit [DecidableEq n] in
theorem re_star_dotProduct_self_pos {e : n → ℂ} (he : e ≠ 0) : 0 < (star e ⬝ᵥ e).re := by
  have h0 := dotProduct_star_self_nonneg e
  rw [Complex.nonneg_iff] at h0
  rcases h0.1.lt_or_eq with h | h
  · exact h
  · exfalso
    apply he
    apply dotProduct_star_self_eq_zero.mp
    exact Complex.ext h.symm h0.2.symm

/-- **Eigenvalue step of [ACV, Proposition 3.5].** Let `0 < τ < 1`, `P̂` Hermitian with
`P̂ ⪰ I`, `Ŷ ⪰ ((1−τ)/τ)(P̂ − I)` and `(2/(1−τ)) Ŷ − Ŷ P̂ − P̂ Ŷ ⪰ 0`. Then every eigenvalue
of `P̂` is at most `1/(1−τ)`. -/
theorem eigenvalue_le_of_square_function_key {P Y : Matrix n n ℂ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hP : P.IsHermitian) (hP1 : (P - 1).PosSemidef)
    (hY : (Y - (((1 - τ) / τ : ℝ) : ℂ) • (P - 1)).PosSemidef)
    (hkey : ((((2 / (1 - τ)) : ℝ) : ℂ) • Y - Y * P - P * Y).PosSemidef)
    {e : n → ℂ} (he0 : e ≠ 0) {γ : ℝ} (he : P *ᵥ e = (γ : ℂ) • e) :
    γ ≤ 1 / (1 - τ) := by
  have hn := re_star_dotProduct_self_pos he0
  set nn := (star e ⬝ᵥ e).re
  set y := star e ⬝ᵥ (Y *ᵥ e)
  have hPe1 : (P - 1) *ᵥ e = ((γ : ℂ) - 1) • e := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, he, sub_smul, one_smul]
  -- `P̂ ⪰ I` gives `γ ≥ 1`
  have hγ1 : 1 ≤ γ := by
    have h := (Complex.nonneg_iff.mp (hP1.dotProduct_mulVec_nonneg e)).1
    rw [hPe1, dotProduct_smul, smul_eq_mul, Complex.mul_re] at h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.sub_im,
      Complex.ofReal_im, Complex.one_im, sub_zero, zero_mul] at h
    by_contra hlt
    push Not at hlt
    nlinarith
  -- lower bound for `y`
  have hyl : (1 - τ) / τ * ((γ - 1) * nn) ≤ y.re := by
    have h := (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg e)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hPe1, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.mul_re] at h
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, zero_mul] at h
    linarith
  -- the key form equals `(2/(1−τ) − 2γ) y`
  have hk := (Complex.nonneg_iff.mp (hkey.dotProduct_mulVec_nonneg e)).1
  have hform : star e ⬝ᵥ (((((2 / (1 - τ)) : ℝ) : ℂ) • Y - Y * P - P * Y) *ᵥ e) =
      ((((2 / (1 - τ)) : ℝ) : ℂ) - 2 * γ) * y := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      star_dotProduct_mulVec_of_eigen hP he]
    ring
  rw [hform, Complex.mul_re] at hk
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_im, Complex.sub_im, Complex.mul_im, zero_mul, sub_zero,
    mul_zero, add_zero] at hk
  have h1τ : 0 < 1 - τ := by linarith
  by_contra hlt
  push Not at hlt
  have hc1 : 1 < 1 / (1 - τ) := by rw [lt_div_iff₀ h1τ]; linarith
  have hγ : 1 < γ := lt_trans hc1 hlt
  have hypos : 0 < y.re := by
    have : 0 < (1 - τ) / τ * ((γ - 1) * nn) := by
      apply mul_pos (div_pos h1τ hτ0) (mul_pos (by linarith) hn)
    linarith
  have hneg : 2 / (1 - τ) - 2 * γ < 0 := by
    have : 2 / (1 - τ) = 2 * (1 / (1 - τ)) := by ring
    linarith
  have : (2 / (1 - τ) - 2 * γ) * y.re < 0 := mul_neg_of_neg_of_pos hneg hypos
  linarith

/-- **[ACV, Proposition 3.5], final step: `P̂ ⪯ (1−τ)⁻¹ I`.** Under the hypotheses of
`eigenvalue_le_of_square_function_key`, the matrix `(1−τ)⁻¹ I − P̂` is positive semidefinite. -/
theorem posSemidef_sub_of_square_function_key {P Y : Matrix n n ℂ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hP : P.IsHermitian) (hP1 : (P - 1).PosSemidef)
    (hY : (Y - (((1 - τ) / τ : ℝ) : ℂ) • (P - 1)).PosSemidef)
    (hkey : ((((2 / (1 - τ)) : ℝ) : ℂ) • Y - Y * P - P * Y).PosSemidef) :
    ((((1 / (1 - τ)) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - P).PosSemidef := by
  set c : ℝ := 1 / (1 - τ)
  have hB : ((c : ℂ) • (1 : Matrix n n ℂ) - P).IsHermitian := by
    refine IsSelfAdjoint.sub (IsSelfAdjoint.smul ?_ (IsSelfAdjoint.one _)) hP
    simp [IsSelfAdjoint, Complex.conj_ofReal]
  rw [hB.posSemidef_iff_eigenvalues_nonneg]
  intro i
  set v : n → ℂ := ⇑(hB.eigenvectorBasis i)
  have hv := hB.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := by
    intro h
    have hn := (hB.eigenvectorBasis).orthonormal.1 i
    have : hB.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h j
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hPv : P *ᵥ v = ((c - hB.eigenvalues i : ℝ) : ℂ) • v := by
    have hv' : ((c : ℂ) • (1 : Matrix n n ℂ) - P) *ᵥ v = ((hB.eigenvalues i : ℝ) : ℂ) • v := by
      rw [hv]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv'
    have : P *ᵥ v = (c : ℂ) • v - ((hB.eigenvalues i : ℝ) : ℂ) • v := by
      rw [← hv']; abel
    rw [this, ← sub_smul]
    push_cast
    rfl
  have := eigenvalue_le_of_square_function_key hτ0 hτ1 hP hP1 hY hkey hv0 hPv
  show 0 ≤ hB.eigenvalues i
  linarith

omit [Fintype n] in
/-- **Column bound at `τ = 1/2`** ([ACV, Theorem 1.5]): if `P ⪯ 2 I` and
`P ⪰ I + ¼ S` with `S = Σ T_jᴴ T_j`, then `S ⪯ 4 I`, i.e. `‖(T_1, …, T_q)ᵀ‖ ≤ 2`. -/
theorem column_bound_of_square_function {P S : Matrix n n ℂ}
    (hup : ((2 : ℂ) • (1 : Matrix n n ℂ) - P).PosSemidef)
    (hlow : (P - 1 - (1 / 4 : ℂ) • S).PosSemidef) :
    ((4 : ℂ) • (1 : Matrix n n ℂ) - S).PosSemidef := by
  have hsum := hup.add hlow
  have e : (4 : ℂ) • (1 : Matrix n n ℂ) - S =
      (4 : ℝ) • ((2 : ℂ) • (1 : Matrix n n ℂ) - P + (P - 1 - (1 / 4 : ℂ) • S)) := by
    rw [← Complex.coe_smul]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    module
  rw [e]
  exact hsum.smul (by norm_num)

end SquareFunction

/-- `τ = 1/2` is optimal in `‖column‖² ≤ 1/(τ(1−τ))`: for `0 < τ < 1`, `4 ≤ 1/(τ(1−τ))`. -/
theorem four_le_inv_mul_one_sub {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : 4 ≤ 1 / (τ * (1 - τ)) := by
  have hp : 0 < τ * (1 - τ) := mul_pos h0 (by linarith)
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (τ - 1 / 2)]


/-! ### (C) Variational orthogonality, [ACV, Lemma 5.2] -/

/-- A first-order coefficient that is dominated by a second-order remainder vanishes:
if `a > 0`, `q ≥ 0`, and `a ε q ≤ M ε² q` for all `0 < ε < ε₀`, then `q = 0`. -/
theorem first_order_coeff_eq_zero {a q M ε₀ : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hε₀ : 0 < ε₀)
    (h : ∀ ε, 0 < ε → ε < ε₀ → a * ε * q ≤ M * ε ^ 2 * q) : q = 0 := by
  by_contra hq0
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  set ε := min (ε₀ / 2) (a / (2 * (|M| + 1)))
  have hM1 : 0 < |M| + 1 := by positivity
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε2 : ε ≤ a / (2 * (|M| + 1)) := min_le_right _ _
  have h1 := h ε hεpos hεlt
  have h2 : a ≤ M * ε := by
    have : a * ε * q ≤ (M * ε) * ε * q := by nlinarith
    have hεq : 0 < ε * q := mul_pos hεpos hqpos
    nlinarith
  have h3 : M * ε ≤ |M| * ε := mul_le_mul_of_nonneg_right (le_abs_self M) hεpos.le
  have h4 : |M| * ε ≤ |M| * (a / (2 * (|M| + 1))) :=
    mul_le_mul_of_nonneg_left hε2 (abs_nonneg M)
  have h5 : |M| * (a / (2 * (|M| + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]
  linarith

section Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `‖R‖ ≤ C` and `‖R x‖ = C` for a unit vector `x`, then `R⋆ R x = C² x`. -/
theorem adjoint_apply_eq_of_norm_attained {R : H →L[ℂ] H} {C : ℝ} (hR : ‖R‖ ≤ C) {x : H}
    (hx : ‖x‖ = 1) (hRx : ‖R x‖ = C) : (R†) (R x) = ((C ^ 2 : ℝ) : ℂ) • x := by
  have hC : 0 ≤ C := hRx ▸ norm_nonneg _
  set u := (R†) (R x)
  have hu : ‖u‖ ≤ C ^ 2 := by
    calc ‖u‖ ≤ ‖R†‖ * ‖R x‖ := le_opNorm _ _
      _ = ‖R‖ * C := by rw [LinearIsometryEquiv.norm_map, hRx]
      _ ≤ C * C := mul_le_mul_of_nonneg_right hR hC
      _ = C ^ 2 := by ring
  have hin : ⟪u, x⟫_ℂ = ((C ^ 2 : ℝ) : ℂ) := by
    rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K, hRx]
    norm_cast
  have hsq : ‖u - ((C ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, hin, norm_smul, hx]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_one]
    rw [abs_of_nonneg (by positivity)]
    have : RCLike.re (((C ^ 2 : ℝ) : ℂ) * ((C ^ 2 : ℝ) : ℂ)) = C ^ 2 * C ^ 2 := by
      rw [← Complex.ofReal_mul]; rfl
    rw [this]
    have hu2 : ‖u‖ ^ 2 ≤ (C ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    nlinarith
  have h0 : ‖u - ((C ^ 2 : ℝ) : ℂ) • x‖ = 0 := by
    have := sq_nonneg ‖u - ((C ^ 2 : ℝ) : ℂ) • x‖
    nlinarith [norm_nonneg (u - ((C ^ 2 : ℝ) : ℂ) • x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Exact norm expansion of the linearized Möbius perturbation.** If `R⋆ R x = C² x`, then
for every `t ∈ ℂ`, with `b = t K x − t̄ R K⋆ R x`,
`‖R x + b‖² = ‖R x‖² + 2 (1 − C²) Re(t ⟪R x, K x⟫) + ‖b‖²`. -/
theorem norm_sq_linearization {R K : H →L[ℂ] H} {C : ℝ} {x : H}
    (hRR : (R†) (R x) = ((C ^ 2 : ℝ) : ℂ) • x) (t : ℂ) :
    ‖R x + (t • K x - conj t • R ((K†) (R x)))‖ ^ 2 =
      ‖R x‖ ^ 2 + 2 * (1 - C ^ 2) * (t * ⟪R x, K x⟫_ℂ).re +
        ‖t • K x - conj t • R ((K†) (R x))‖ ^ 2 := by
  rw [@norm_add_sq ℂ]
  congr 2
  have h2 : ⟪R x, R ((K†) (R x))⟫_ℂ = ((C ^ 2 : ℝ) : ℂ) * conj ⟪R x, K x⟫_ℂ := by
    rw [← adjoint_inner_left, hRR, inner_smul_left, Complex.conj_ofReal, adjoint_inner_right,
      inner_conj_symm]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, h2]
  set w := ⟪R x, K x⟫_ℂ
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **[ACV, Lemma 5.2], finite-order core** (Hartz–McCarthy variational argument).
Let `C > 1`, `R⋆ R x = C² x`, and assume the analytic input of Lemma 5.2: the first-order
expansion `R x + t K x − t̄ R K⋆ R x` of `m_{tK}(R) x` satisfies
`‖R x + t K x − t̄ R K⋆ R x‖² ≤ C² + M |t|²` for `|t| < δ` (this follows from
`‖m_{tK}(R)‖ ≤ C` and the second-order Taylor remainder of the Möbius map, which are not
formalized). Then `⟪R x, K x⟫ = 0`. -/
theorem inner_eq_zero_of_second_order_bound {R K : H →L[ℂ] H} {C : ℝ} {x : H} (hC : 1 < C)
    (hRR : (R†) (R x) = ((C ^ 2 : ℝ) : ℂ) • x) (hRx : ‖R x‖ = C)
    (hsec : ∃ δ > 0, ∃ M : ℝ, ∀ t : ℂ, ‖t‖ < δ →
      ‖R x + (t • K x - conj t • R ((K†) (R x)))‖ ^ 2 ≤ C ^ 2 + M * ‖t‖ ^ 2) :
    ⟪R x, K x⟫_ℂ = 0 := by
  obtain ⟨δ, hδ, M, hM⟩ := hsec
  set w := ⟪R x, K x⟫_ℂ
  have hq : ‖w‖ ^ 2 = 0 := by
    refine first_order_coeff_eq_zero (a := 2 * (C ^ 2 - 1)) (M := M)
      (ε₀ := δ / (‖w‖ + 1)) (by nlinarith) (by positivity) (by positivity) ?_
    intro ε hε hεlt
    set t : ℂ := -((ε : ℂ) * conj w)
    have ht : ‖t‖ = ε * ‖w‖ := by
      simp [t, norm_neg, Complex.norm_real, abs_of_pos hε]
    have htw : (t * w).re = -(ε * ‖w‖ ^ 2) := by
      have : t * w = -((ε : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [t, neg_mul, mul_assoc, Complex.conj_mul']
        push_cast; ring
      rw [this]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have htδ : ‖t‖ < δ := by
      rw [ht]
      have h1 : ε * ‖w‖ < ε * (‖w‖ + 1) := by nlinarith
      have h2 : ε * (‖w‖ + 1) < δ := by
        rwa [lt_div_iff₀ (by positivity)] at hεlt
      linarith
    have h := hM t htδ
    rw [norm_sq_linearization hRR t, hRx, htw, ht] at h
    have hb := sq_nonneg ‖t • K x - conj t • R ((K†) (R x))‖
    nlinarith
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hq)

end Variational

/-! ### (D) Rectangular extremals, [ACV, Theorem 5.3] -/

section Rectangular

variable {r s d : ℕ}

/-- The rectangular orthogonality relation `⟨y, (D ⊗ I) x⟩ = 0` for all `D ∈ M_{s,r}(ℂ)`
([ACV, proof of Theorem 5.3]), written for the coefficient matrices `X` (`r × d`) and `Y` (`s × d`) of
`x ∈ ℂʳ ⊗ ℂᵈ` and `y ∈ ℂˢ ⊗ ℂᵈ`, is equivalent to `X Yᴴ = 0`; here we prove the direction
used in the paper (testing on matrix units). -/
theorem mul_conjTranspose_eq_zero_of_rectangular_orthogonality
    (X : Matrix (Fin r) (Fin d) ℂ) (Y : Matrix (Fin s) (Fin d) ℂ)
    (h : ∀ D : Matrix (Fin s) (Fin r) ℂ, ∑ i, ∑ k, star (Y i k) * (D * X) i k = 0) :
    X * Yᴴ = 0 := by
  ext j i
  have hij := h (Matrix.single i j 1)
  simp only [Matrix.mul_apply, Matrix.single_apply] at hij
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
  rw [← hij]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro k _
    simp [Ne.symm hb]
  · simp

/-- **[ACV, Theorem 5.3], dimension count.** If `X Yᴴ = 0` for `X : r × d`, `Y : s × d`, then
`rank X + rank Y ≤ d`: the row spaces (the spans of the Schmidt vectors) are orthogonal. -/
theorem rank_add_rank_le_of_mul_conjTranspose_eq_zero
    (X : Matrix (Fin r) (Fin d) ℂ) (Y : Matrix (Fin s) (Fin d) ℂ) (h : X * Yᴴ = 0) :
    X.rank + Y.rank ≤ d := by
  have hle : LinearMap.range Yᴴ.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simp [Matrix.mulVec_mulVec, h]
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hmono := Submodule.finrank_mono hle
  rw [Module.finrank_fin_fun] at hrn
  have hY : Y.rank = Module.finrank ℂ (LinearMap.range Yᴴ.mulVecLin) := by
    rw [← Matrix.rank_conjTranspose]; rfl
  have hX : X.rank = Module.finrank ℂ (LinearMap.range X.mulVecLin) := rfl
  omega

/-- **Schmidt ranks at a minimal extremal**: under the rectangular orthogonality relation,
input and output Schmidt ranks `r = rank X` and `s = rank Y` satisfy `r + s ≤ d`. -/
theorem schmidt_rank_add_le (X : Matrix (Fin r) (Fin d) ℂ) (Y : Matrix (Fin s) (Fin d) ℂ)
    (hX : X.rank = r) (hY : Y.rank = s)
    (h : ∀ D : Matrix (Fin s) (Fin r) ℂ, ∑ i, ∑ k, star (Y i k) * (D * X) i k = 0) :
    r + s ≤ d := by
  have := rank_add_rank_le_of_mul_conjTranspose_eq_zero X Y
    (mul_conjTranspose_eq_zero_of_rectangular_orthogonality X Y h)
  omega

/-- **Exact complementarity.** If `X Yᴴ = 0` and `rank X + rank Y = d`, the range of `Yᴴ`
(spanned by the conjugated Schmidt vectors of `y`) is exactly the kernel of `X`. For `d = 4`
and `r = s = 2` the two Schmidt families together form an orthonormal basis of `ℂ⁴`. -/
theorem range_conjTranspose_eq_ker_of_rank_add_eq
    (X : Matrix (Fin r) (Fin d) ℂ) (Y : Matrix (Fin s) (Fin d) ℂ) (h : X * Yᴴ = 0)
    (hrank : X.rank + Y.rank = d) :
    LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin := by
  have hle : LinearMap.range Yᴴ.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simp [Matrix.mulVec_mulVec, h]
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hY : Y.rank = Module.finrank ℂ (LinearMap.range Yᴴ.mulVecLin) := by
    rw [← Matrix.rank_conjTranspose]; rfl
  have hX : X.rank = Module.finrank ℂ (LinearMap.range X.mulVecLin) := rfl
  omega

end Rectangular

/-! ### (E) [ACV, Theorems 1.1 and 1.6] -/

/-- Dimension count: positive `r, s` with `r + s ≤ d ≤ 3` force a column or a row. -/
theorem column_or_row_of_add_le_three {r s d : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ d)
    (hd : d ≤ 3) : r = 1 ∨ s = 1 := by omega

/-- Dimension count in dimension four: `r, s ≥ 2` and `r + s ≤ 4` force `r = s = 2`. -/
theorem eq_two_of_add_le_four {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hrs : r + s ≤ 4) :
    r = 2 ∧ s = 2 := by omega

/-- **Assembly of [ACV, Theorem 1.1]** (complete Crouzeix bound for `d ≤ 3`). Let
`level s r` denote the norm of the amplification `θ⁽ˢ'ʳ⁾` of the numerical-range functional
calculus of `A ∈ M_d(ℂ)` and `C = ψ_cb(A)`. The hypotheses are the cited inputs:
`hextremal` (Lemma 5.1 and Theorem 5.3: if `C > 1`, `C` is attained at a level `(s, r)` by an
extremal whose norming vectors have Schmidt ranks `r, s` and satisfy the rectangular
orthogonality relation), and `hcol`, `hrow` (Theorem 1.5 via Lemma 6.1: column and row levels
have norm `≤ 2`). The dimension count and the rank argument are proved here. -/
theorem complete_bound_le_two_of_dim_le_three {d : ℕ} (hd : d ≤ 3) (level : ℕ → ℕ → ℝ)
    (C : ℝ)
    (hextremal : 1 < C → ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ level s r = C ∧
      ∃ (X : Matrix (Fin r) (Fin d) ℂ) (Y : Matrix (Fin s) (Fin d) ℂ),
        X.rank = r ∧ Y.rank = s ∧
        ∀ D : Matrix (Fin s) (Fin r) ℂ, ∑ i, ∑ k, star (Y i k) * (D * X) i k = 0)
    (hcol : ∀ s, level s 1 ≤ 2) (hrow : ∀ r, level 1 r ≤ 2) : C ≤ 2 := by
  by_contra hC
  push Not at hC
  obtain ⟨r, s, hr, hs, hlev, X, Y, hX, hY, horth⟩ := hextremal (by linarith)
  have hrs := schmidt_rank_add_le X Y hX hY horth
  rcases column_or_row_of_add_le_three hr hs hrs hd with h | h
  · subst h; linarith [hcol s]
  · subst h; linarith [hrow r]

/-- **[ACV, Theorem 1.1], second part, and the `d = 4` reduction.** Under the same inputs, if
`C > 2` then the minimal extremal level satisfies `r, s ≥ 2` and `r + s ≤ d`; for `d = 4` it is
`(2, 2)` and the Schmidt families are complementary (`range Yᴴ = ker X`). -/
theorem dim_four_reduction (level : ℕ → ℕ → ℝ) (C : ℝ) (hC : 2 < C)
    (hextremal : ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ level s r = C ∧
      ∃ (X : Matrix (Fin r) (Fin 4) ℂ) (Y : Matrix (Fin s) (Fin 4) ℂ),
        X.rank = r ∧ Y.rank = s ∧
        ∀ D : Matrix (Fin s) (Fin r) ℂ, ∑ i, ∑ k, star (Y i k) * (D * X) i k = 0)
    (hcol : ∀ s, level s 1 ≤ 2) (hrow : ∀ r, level 1 r ≤ 2) :
    ∃ (X : Matrix (Fin 2) (Fin 4) ℂ) (Y : Matrix (Fin 2) (Fin 4) ℂ),
      level 2 2 = C ∧ X.rank = 2 ∧ Y.rank = 2 ∧ X * Yᴴ = 0 ∧
      LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin := by
  obtain ⟨r, s, hr, hs, hlev, X, Y, hX, hY, horth⟩ := hextremal
  have hrs := schmidt_rank_add_le X Y hX hY horth
  have hr2 : 2 ≤ r := by
    by_contra h
    have : r = 1 := by omega
    subst this; linarith [hcol s]
  have hs2 : 2 ≤ s := by
    by_contra h
    have : s = 1 := by omega
    subst this; linarith [hrow r]
  obtain ⟨rfl, rfl⟩ := eq_two_of_add_le_four hr2 hs2 hrs
  have h0 := mul_conjTranspose_eq_zero_of_rectangular_orthogonality X Y horth
  exact ⟨X, Y, hlev, hX, hY, h0, range_conjTranspose_eq_ker_of_rank_add_eq X Y h0 (by omega)⟩


/-! ### (E) The equality case [ACV, Theorem 1.6]: finite-dimensional core -/

open Polynomial in
/-- Cayley–Hamilton in dimension three: every polynomial in `A ∈ M₃(ℂ)` lies in
`span {I, A, A²}`; hence `dim alg(A) ≤ 3`. -/
theorem aeval_mem_span_one_self_sq (A : Matrix (Fin 3) (Fin 3) ℂ) (p : ℂ[X]) :
    aeval A p ∈ Submodule.span ℂ (Set.range ![1, A, A * A]) := by
  have hm := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = 3 := by simp
  have hne1 : A.charpoly ≠ 1 := by
    intro h; rw [h] at hdeg; simp at hdeg
  rw [← aeval_modByMonic_eq_self_of_root (p := p) (Matrix.aeval_self_charpoly A)]
  have hlt := natDegree_modByMonic_lt p hm hne1
  rw [hdeg] at hlt
  rw [aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_)
  rw [Finset.mem_range] at hi
  interval_cases i
  · exact Submodule.subset_span ⟨0, by simp⟩
  · exact Submodule.subset_span ⟨1, by simp⟩
  · exact Submodule.subset_span ⟨2, by simp [sq]⟩

section EqualityCase

variable {n : Type*} [Fintype n]

omit [Fintype n] in
theorem eq_zero_of_re_star_dotProduct_self_eq_zero [Fintype n] {v : n → ℂ}
    (h : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  have h0 := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)
  exact Complex.ext h h0.2.symm

theorem star_dotProduct_conjTranspose_mul_self (M : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

variable [DecidableEq n]

/-- **Second words vanish at a column extremal** ([ACV, proof of Theorem 1.6]).
If the truncated square function at `τ = 1/2` satisfies
`I + ¼ Σⱼ Tⱼᴴ Tⱼ + (1/16) Σᵢⱼ (TᵢTⱼ)ᴴ (TᵢTⱼ) ⪯ 2 I` (a consequence of Theorem 1.5 / Lemma 6.1)
and `Σⱼ ‖Tⱼ ξ‖² = 4` at a unit vector `ξ` (extremality at the value `2`), then `TᵢTⱼ ξ = 0`. -/
theorem second_words_vanish {q : ℕ} (T : Fin q → Matrix n n ℂ) (ξ : n → ℂ)
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (hsq : ((2 : ℂ) • (1 : Matrix n n ℂ) - (1 + (1 / 4 : ℂ) • ∑ j, (T j)ᴴ * T j +
      (1 / 16 : ℂ) • ∑ i, ∑ j, (T i * T j)ᴴ * (T i * T j))).PosSemidef)
    (hfirst : ∑ j, star (T j *ᵥ ξ) ⬝ᵥ (T j *ᵥ ξ) = 4) :
    ∀ i j, (T i * T j) *ᵥ ξ = 0 := by
  have h := (Complex.nonneg_iff.mp (hsq.dotProduct_mulVec_nonneg ξ)).1
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_sum,
    star_dotProduct_conjTranspose_mul_self, hfirst, hξ, smul_eq_mul] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_sum,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.im_sum] at h
  set f : Fin q → Fin q → ℝ := fun i j => (star ((T i * T j) *ᵥ ξ) ⬝ᵥ ((T i * T j) *ᵥ ξ)).re
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j =>
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
  have hsum : ∑ i, ∑ j, f i j ≤ 0 := by
    norm_num at h
    simp only [f]
    linarith
  have hsum0 : ∑ i, ∑ j, f i j = 0 :=
    le_antisymm hsum (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf0 i j)
  intro i j
  apply eq_zero_of_re_star_dotProduct_self_eq_zero
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hf0 i j)).mp hsum0 i (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf0 i j)).mp hi j (Finset.mem_univ _)

end EqualityCase

open Polynomial in
/-- **Finite-dimensional core of [ACV, Theorem 1.6]** (no minimal `(1,2)` extremal at the value
`2` in dimension three). Let `A ∈ M₃(ℂ)`, `T₁, T₂ ∈ alg(A)`, and `ξ ≠ 0` with
* `TᵢTⱼ ξ = 0` for all `i, j` (from `second_words_vanish`),
* `ξ ⊥ Tⱼ ξ` (rectangular orthogonality, Theorem 5.3),
* `T₁ ξ, T₂ ξ` linearly independent (Schmidt rank two, minimality in Theorem 5.3).
This is impossible: `ξ, T₁ξ, T₂ξ` is a basis, so `TᵢTⱼ = 0`; then `I, T₁, T₂` span `alg(A)`,
`A = aI + N` with `N² = 0`, and `dim alg(A) ≤ 2`, a contradiction. -/
theorem column_extremal_impossible (A : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hT : ∀ j, ∃ p : ℂ[X], T j = aeval A p)
    (ξ : Fin 3 → ℂ) (hξ : ξ ≠ 0) (hsecond : ∀ i j, (T i * T j) *ᵥ ξ = 0)
    (horth : ∀ j, star ξ ⬝ᵥ (T j *ᵥ ξ) = 0)
    (hind : LinearIndependent ℂ (fun j => T j *ᵥ ξ)) : False := by
  -- Step 1: `ξ, T₁ξ, T₂ξ` span `ℂ³`.
  have hξnot : ξ ∉ Submodule.span ℂ (Set.range (fun j => T j *ᵥ ξ)) := by
    intro hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    apply hξ
    apply dotProduct_star_self_eq_zero.mp
    nth_rewrite 2 [← hc]
    simp [dotProduct_smul, horth]
  have hlin3 : LinearIndependent ℂ
      (Fin.cons ξ (fun j => T j *ᵥ ξ) : Fin 3 → (Fin 3 → ℂ)) := hind.finCons hξnot
  have hspan : Submodule.span ℂ (Set.range
      (Fin.cons ξ (fun j => T j *ᵥ ξ) : Fin 3 → (Fin 3 → ℂ))) = ⊤ :=
    hlin3.span_eq_top_of_card_eq_finrank' (by simp)
  -- Step 2: `TᵢTⱼ = 0`.
  have hzero : ∀ i j, T i * T j = 0 := by
    intro i j
    have hlin : (T i * T j).mulVecLin = 0 := by
      refine LinearMap.ext_on_range hspan (fun k => ?_)
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [hsecond i j]
      · simp only [Fin.cons_succ, Matrix.mulVecLin_apply, LinearMap.zero_apply]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hsecond j l,
          Matrix.mulVec_zero]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', hlin]
    simp
  -- Step 3: `I, T₁, T₂` are linearly independent.
  let ev : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun M => M *ᵥ ξ
      map_add' := fun M N => Matrix.add_mulVec M N ξ
      map_smul' := fun c M => Matrix.smul_mulVec c M ξ }
  have hTind : LinearIndependent ℂ T := LinearIndependent.of_comp ev hind
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∉ Submodule.span ℂ (Set.range T) := by
    intro hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    have h11 : (∑ i, c i • T i) * (∑ i, c i • T i) = 0 := by
      simp only [Fin.sum_univ_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hzero, smul_zero, add_zero]
    rw [hc, Matrix.mul_one] at h11
    exact one_ne_zero h11
  have hlinM : LinearIndependent ℂ
      (Fin.cons (1 : Matrix (Fin 3) (Fin 3) ℂ) T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :=
    hTind.finCons hone
  -- Step 4: dimension count in `alg(A)`.
  set W := Submodule.span ℂ (Set.range ![1, A, A * A])
  set L := Submodule.span ℂ (Set.range
    (Fin.cons (1 : Matrix (Fin 3) (Fin 3) ℂ) T : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ))
  have hLW : L ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Fin.cases ?_ (fun l => ?_) k
    · exact Submodule.subset_span ⟨0, by simp⟩
    · obtain ⟨p, hp⟩ := hT l
      simp only [Fin.cons_succ, SetLike.mem_coe]
      rw [hp]
      exact aeval_mem_span_one_self_sq A p
  have hL3 : Module.finrank ℂ L = 3 := by
    simpa using finrank_span_eq_card hlinM
  have hW3 : Module.finrank ℂ W ≤ 3 := by
    exact le_trans (finrank_range_le_card (R := ℂ) ![1, A, A * A]) (by simp)
  have hLeqW : L = W := Submodule.eq_of_le_of_finrank_le hLW (by omega)
  have hAW : A ∈ W := Submodule.subset_span ⟨1, by simp⟩
  rw [← hLeqW] at hAW
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hAW
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_zero,
    add_zero] at hc
  set N := c 1 • T 0 + c (Fin.succ 1) • T 1 with hN
  have hN2 : N * N = 0 := by
    simp only [hN, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hzero, smul_zero,
      add_zero]
  have hA : A = c 0 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + N := by
    rw [← hc]; simp only [hN]; rfl
  set V := Submodule.span ℂ (Set.range ![(1 : Matrix (Fin 3) (Fin 3) ℂ), N])
  have h1V : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ V := Submodule.subset_span ⟨0, by simp⟩
  have hNV : N ∈ V := Submodule.subset_span ⟨1, by simp⟩
  have hWV : W ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact h1V
    · simp only [SetLike.mem_coe]
      rw [hA]
      exact V.add_mem (V.smul_mem _ h1V) hNV
    · simp only [SetLike.mem_coe]
      have : A * A = (c 0 * c 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (2 * c 0) • N := by
        rw [hA]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hN2, smul_smul, add_zero]
        rw [two_mul, add_smul]
        abel
      show ![1, A, A * A] 2 ∈ V
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [this]
      exact V.add_mem (V.smul_mem _ h1V) (V.smul_mem _ hNV)
  have hV2 : Module.finrank ℂ V ≤ 2 := by
    exact le_trans (finrank_range_le_card (R := ℂ) ![(1 : Matrix (Fin 3) (Fin 3) ℂ), N])
      (by simp)
  have := Submodule.finrank_mono hWV
  rw [← hLeqW] at this
  omega


open Polynomial in
/-- **[ACV, Theorem 1.6], combined finite-dimensional step.** A minimal column extremal
`(T₁, T₂)` of value `2` for `A ∈ M₃(ℂ)`, at a unit vector `ξ`, cannot exist if the truncated
square-function bound of Theorem 1.5 holds, `ξ ⊥ Tⱼ ξ` (Theorem 5.3), and `T₁ξ, T₂ξ` are
linearly independent (minimal Schmidt rank). The row case `(2,1)` is the adjoint case. -/
theorem column_extremal_impossible_of_square_function (A : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hT : ∀ j, ∃ p : ℂ[X], T j = aeval A p)
    (ξ : Fin 3 → ℂ) (hξ : star ξ ⬝ᵥ ξ = 1)
    (hsq : ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1 + (1 / 4 : ℂ) • ∑ j, (T j)ᴴ * T j +
      (1 / 16 : ℂ) • ∑ i, ∑ j, (T i * T j)ᴴ * (T i * T j))).PosSemidef)
    (hfirst : ∑ j, star (T j *ᵥ ξ) ⬝ᵥ (T j *ᵥ ξ) = 4)
    (horth : ∀ j, star ξ ⬝ᵥ (T j *ᵥ ξ) = 0)
    (hind : LinearIndependent ℂ (fun j => T j *ᵥ ξ)) : False := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξ
  exact column_extremal_impossible A T hT ξ hξ0 (second_words_vanish T ξ hξ hsq hfirst) horth hind

end OperatorTheoryNotes.CompleteCrouzeixDimensionThree
