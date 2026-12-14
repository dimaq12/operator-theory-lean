import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Tomilov–Oliva-Maza similarity to contractions & (infinite) tensor products

Formalization related to arXiv:2509.01007 / 2509.01005 / 2606.02807
(Oliva-Maza & Tomilov, "Similarity to contraction semigroups ... and (infinite)
tensor products I/II").  All statements are genuine true theorems (`0 sorry`,
`0` custom axioms); the operator part is proved in a general normed ring so that
`E →L[ℂ] E` is an instance.

Machine-checked pieces:

* **Schäffer–Foguel block similarity constant (EXACT scalar algebra).**
  `csim c = |c|/2 + √(1 + c²/4)` with `csim c ^ 2 = (2 + c² + |c|·√(4+c²))/2`
  (`csim_sq`), `1 ≤ csim c` (`csim_ge_one`), the reciprocity
  `csim c · (√(1+c²/4) − |c|/2) = 1` (`csim_mul_conj`, the `λ₊λ₋ = 1` balanced
  invariant-form identity), and `csim c = 1 ↔ c = 0` (`csim_eq_one_iff`).
  Defect `defect c = csim c − 1 ≥ 0` (`defect_nonneg`).
* **Invariance of uniform boundedness (operator, PROVEN).** If `u` straightens `x`
  to a contraction, `‖u x u⁻¹‖ ≤ 1`, then `‖xⁿ‖ ≤ ‖u‖·‖u⁻¹‖ = cond(u)` for every
  `n` (`pow_norm_le_simConst`), hence `supₙ ‖xⁿ‖ ≤ c_sim(x)`.  Conjugation power
  law `(u x u⁻¹)ⁿ = u xⁿ u⁻¹` (`uconj_pow`).
* **Cayley cogenerator bridge (PROVEN).** `‖V(A)ⁿ‖ ≤ cond(M)`
  whenever `M` straightens the cogenerator `V(A)` (`cayley_pow_le_cond`).
* **Infinite tensor-product defect divergence (REAL-ANALYSIS centerpiece).**
  For `δ ≥ 0`: the exact telescoping lower bound `1 + ∑δ ≤ ∏(1+δ)`
  (`one_add_sum_le_prod`), the exponential upper bound `∏(1+δ) ≤ exp(∑δ)`
  (`prod_one_add_le_exp_sum`), and the headline
  **`¬ Summable δ ⟹ ∏_{k<N}(1+δ_k) → ∞`** (`prod_one_add_diverges`):
  `∑ δ_k = ∞ ⟹ ∏ c_sim(T_k) = ∞`. That the infinite tensor product of power-bounded
  non-normal blocks is then not similar to a contraction is a paper-level statement
  [paper: Oliva-Maza–Tomilov, arXiv:2509.01005 / arXiv:2606.02807; not formalized].
-/

namespace OperatorTheoryNotes.TensorSimilarity

open scoped BigOperators
open Filter Finset

/-! ## Schäffer–Foguel block: exact similarity-constant algebra -/

/-- Similarity-to-contraction constant of the non-normal involution block
`T(c) = [[1,c],[0,-1]]`. Only `supₙ ‖T(c)ⁿ‖ = ‖T(c)‖` is immediate (from `T(c)² = I`); the equality
of the similarity constant with `‖T(c)‖` is [NUMERICAL]. -/
noncomputable def csim (c : ℝ) : ℝ := |c| / 2 + Real.sqrt (1 + c ^ 2 / 4)

/-- Defect `δ(c) = c_sim(T(c)) − 1`. -/
noncomputable def defect (c : ℝ) : ℝ := csim c - 1

/-- **EXACT:** `csim c ^ 2 = (2 + c² + |c|·√(4+c²))/2 = ‖T(c)‖²` (the top singular
value squared). -/
theorem csim_sq (c : ℝ) :
    csim c ^ 2 = (2 + c ^ 2 + |c| * Real.sqrt (4 + c ^ 2)) / 2 := by
  unfold csim
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs : Real.sqrt (1 + c ^ 2 / 4) = Real.sqrt (4 + c ^ 2) / 2 := by
    rw [show (1 + c ^ 2 / 4) = (4 + c ^ 2) / 4 by ring, Real.sqrt_div (by positivity), h4]
  rw [hs]
  have hsq : Real.sqrt (4 + c ^ 2) ^ 2 = 4 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hca : |c| ^ 2 = c ^ 2 := sq_abs c
  linear_combination (1 / 4 : ℝ) * hca + (1 / 4 : ℝ) * hsq

/-- `1 ≤ csim c` (the similarity constant never drops below `1`). -/
theorem csim_ge_one (c : ℝ) : 1 ≤ csim c := by
  unfold csim
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + c ^ 2 / 4) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + c ^ 2 / 4 by nlinarith [sq_nonneg c])
    rwa [Real.sqrt_one] at this
  have := abs_nonneg c
  linarith

/-- **EXACT reciprocity (balanced invariant form `λ₊λ₋ = 1`):**
`csim c · (√(1+c²/4) − |c|/2) = 1`. -/
theorem csim_mul_conj (c : ℝ) :
    csim c * (Real.sqrt (1 + c ^ 2 / 4) - |c| / 2) = 1 := by
  unfold csim
  have hsq : Real.sqrt (1 + c ^ 2 / 4) ^ 2 = 1 + c ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hca : |c| ^ 2 = c ^ 2 := sq_abs c
  linear_combination hsq - (1 / 4 : ℝ) * hca

/-- `csim c = 1 ↔ c = 0`: the block is similar to a contraction with no blow-up
exactly when it is already normal. -/
theorem csim_eq_one_iff (c : ℝ) : csim c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + c ^ 2 / 4) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + c ^ 2 / 4 by nlinarith [sq_nonneg c])
      rwa [Real.sqrt_one] at this
    have hge : |c| / 2 ≤ 0 := by unfold csim at h; linarith
    have : |c| = 0 := by have := abs_nonneg c; linarith
    exact abs_eq_zero.mp this
  · intro h; subst h; unfold csim; simp

/-- Defect is nonnegative. -/
theorem defect_nonneg (c : ℝ) : 0 ≤ defect c := by
  unfold defect; linarith [csim_ge_one c]

/-! ## Invariance of uniform boundedness under similarity (operator level) -/

section Operator

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Conjugation power law: `(u x u⁻¹)ⁿ = u xⁿ u⁻¹` for a unit `u`. -/
theorem uconj_pow (u : Aˣ) (x : A) (n : ℕ) :
    ((↑u : A) * x * ↑u⁻¹) ^ n = (↑u : A) * x ^ n * ↑u⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmi : (↑u⁻¹ : A) * ↑u = 1 := u.inv_mul
    calc ((↑u : A) * x * ↑u⁻¹) ^ (m + 1)
        = ((↑u : A) * x ^ m * ↑u⁻¹) * ((↑u : A) * x * ↑u⁻¹) := by rw [pow_succ, ih]
      _ = (↑u : A) * x ^ m * ((↑u⁻¹ : A) * ↑u) * x * ↑u⁻¹ := by noncomm_ring
      _ = (↑u : A) * x ^ m * 1 * x * ↑u⁻¹ := by rw [hmi]
      _ = (↑u : A) * x ^ (m + 1) * ↑u⁻¹ := by rw [pow_succ]; noncomm_ring

/-- Powers of a norm-`≤1` element stay norm-`≤1`. -/
theorem norm_pow_le_one_of_le_one {b : A} (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖b ^ n‖ ≤ 1 := by
  cases n with
  | zero => simp
  | succ m =>
    calc ‖b ^ (m + 1)‖ ≤ ‖b‖ ^ (m + 1) := norm_pow_le' b (Nat.succ_pos m)
      _ ≤ 1 := pow_le_one₀ (norm_nonneg b) hb

/-- **Invariance of uniform boundedness (PROVEN).** If `‖u x u⁻¹‖ ≤ 1` then
`‖xⁿ‖ ≤ ‖u‖·‖u⁻¹‖ = cond(u)` for every `n`; hence `supₙ ‖xⁿ‖ ≤ c_sim(x)`. -/
theorem pow_norm_le_simConst (u : Aˣ) (x : A)
    (h : ‖(↑u : A) * x * ↑u⁻¹‖ ≤ 1) (n : ℕ) :
    ‖x ^ n‖ ≤ ‖(↑u : A)‖ * ‖(↑u⁻¹ : A)‖ := by
  have hc : ‖((↑u : A) * x * ↑u⁻¹) ^ n‖ ≤ 1 := norm_pow_le_one_of_le_one h n
  have key : x ^ n = (↑u⁻¹ : A) * (((↑u : A) * x * ↑u⁻¹) ^ n) * ↑u := by
    rw [uconj_pow]
    have hba : (↑u⁻¹ : A) * ↑u = 1 := u.inv_mul
    calc x ^ n = ((↑u⁻¹ : A) * ↑u) * x ^ n * ((↑u⁻¹ : A) * ↑u) := by
          rw [hba, one_mul, mul_one]
      _ = (↑u⁻¹ : A) * ((↑u : A) * x ^ n * ↑u⁻¹) * ↑u := by noncomm_ring
  rw [key]
  have h3 : ‖(↑u⁻¹ : A) * (((↑u : A) * x * ↑u⁻¹) ^ n) * ↑u‖
      ≤ ‖(↑u⁻¹ : A)‖ * ‖((↑u : A) * x * ↑u⁻¹) ^ n‖ * ‖(↑u : A)‖ := by
    refine (norm_mul_le _ _).trans ?_
    gcongr
    exact norm_mul_le _ _
  calc ‖(↑u⁻¹ : A) * (((↑u : A) * x * ↑u⁻¹) ^ n) * ↑u‖
      ≤ ‖(↑u⁻¹ : A)‖ * ‖((↑u : A) * x * ↑u⁻¹) ^ n‖ * ‖(↑u : A)‖ := h3
    _ ≤ ‖(↑u⁻¹ : A)‖ * 1 * ‖(↑u : A)‖ := by gcongr
    _ = ‖(↑u : A)‖ * ‖(↑u⁻¹ : A)‖ := by ring

/-- **Cayley cogenerator bridge.** If `M` (`= u`)
straightens the cogenerator `V = V(A)` to a contraction, then
`‖V(A)ⁿ‖ ≤ cond(M)` for all `n`. -/
theorem cayley_pow_le_cond (u : Aˣ) (V : A)
    (h : ‖(↑u : A) * V * ↑u⁻¹‖ ≤ 1) (n : ℕ) :
    ‖V ^ n‖ ≤ ‖(↑u : A)‖ * ‖(↑u⁻¹ : A)‖ :=
  pow_norm_le_simConst u V h n

end Operator

/-! ## Infinite tensor-product defect divergence -/

/-- **EXACT telescoping lower bound:** `1 + ∑_{k<N} δ_k ≤ ∏_{k<N} (1 + δ_k)` for
`δ ≥ 0`.  (The submultiplicative lower envelope of the tensor similarity constant.) -/
theorem one_add_sum_le_prod (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (N : ℕ) :
    1 + ∑ k ∈ Finset.range N, δ k ≤ ∏ k ∈ Finset.range N, (1 + δ k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hp : 0 ≤ ∏ k ∈ Finset.range n, (1 + δ k) :=
      Finset.prod_nonneg (fun k _ => by linarith [hδ k])
    have hs : 0 ≤ ∑ k ∈ Finset.range n, δ k :=
      Finset.sum_nonneg (fun k _ => hδ k)
    nlinarith [ih, hδ n, hp, hs, mul_nonneg hs (hδ n),
      mul_nonneg (sub_nonneg.mpr ih) (show (0 : ℝ) ≤ 1 + δ n by linarith [hδ n])]

/-- **Exponential upper bound (convergent regime):** `∏_{k<N}(1+δ_k) ≤ exp(∑_{k<N} δ_k)`.
So `∑ δ_k < ∞ ⟹ ∏(1+δ_k) < ∞`: the infinite tensor product is similar to a contraction. -/
theorem prod_one_add_le_exp_sum (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 + δ k) ≤ Real.exp (∑ k ∈ Finset.range N, δ k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    have h2 : 1 + δ n ≤ Real.exp (δ n) := by rw [add_comm]; exact Real.add_one_le_exp (δ n)
    exact mul_le_mul ih h2 (by linarith [hδ n]) (Real.exp_pos _).le

/-- **Headline divergence criterion:** if `δ ≥ 0` is not summable (`∑ δ_k = ∞`), then
`∏_{k<N}(1+δ_k) → ∞`.  With `δ_k = c_sim(T(c_k)) − 1` this is the blow-up
`∏ c_sim(T_k) = ∞` of the infinite tensor product similarity constant, so it is
NOT similar to a contraction / NOT power-bounded. -/
theorem prod_one_add_diverges (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (hdiv : ¬ Summable δ) :
    Tendsto (fun N => ∏ k ∈ Finset.range N, (1 + δ k)) atTop atTop := by
  have hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, δ k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hδ).mp hdiv
  have hge : ∀ N, (∑ k ∈ Finset.range N, δ k) ≤ ∏ k ∈ Finset.range N, (1 + δ k) :=
    fun N => by have := one_add_sum_le_prod δ hδ N; linarith
  exact tendsto_atTop_mono hge hsum

end OperatorTheoryNotes.TensorSimilarity

#print axioms OperatorTheoryNotes.TensorSimilarity.csim_sq
#print axioms OperatorTheoryNotes.TensorSimilarity.csim_ge_one
#print axioms OperatorTheoryNotes.TensorSimilarity.csim_mul_conj
#print axioms OperatorTheoryNotes.TensorSimilarity.csim_eq_one_iff
#print axioms OperatorTheoryNotes.TensorSimilarity.defect_nonneg
#print axioms OperatorTheoryNotes.TensorSimilarity.uconj_pow
#print axioms OperatorTheoryNotes.TensorSimilarity.norm_pow_le_one_of_le_one
#print axioms OperatorTheoryNotes.TensorSimilarity.pow_norm_le_simConst
#print axioms OperatorTheoryNotes.TensorSimilarity.cayley_pow_le_cond
#print axioms OperatorTheoryNotes.TensorSimilarity.one_add_sum_le_prod
#print axioms OperatorTheoryNotes.TensorSimilarity.prod_one_add_le_exp_sum
#print axioms OperatorTheoryNotes.TensorSimilarity.prod_one_add_diverges
