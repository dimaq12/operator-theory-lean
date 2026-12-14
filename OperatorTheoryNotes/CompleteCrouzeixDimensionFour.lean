import Mathlib
import OperatorTheoryNotes.CompleteCrouzeixDimensionThree

/-!
# Complete Crouzeix inequality in dimension four: the `2 × 2` level

Let `A ∈ M₄(ℂ)` and `C = ψ_cb(A) > 2`. By P. Åhag, R. Czyż, J. Virtanen, arXiv:2608.27346
([ACV], Theorems 1.1, 5.3 and 1.5; formalized as `dim_four_reduction` in
`CompleteCrouzeixDimensionThree`), `C` is attained at a minimal `2 × 2` extremal
`F = [f_ij]`, `‖F‖_{W(A)} ≤ 1`, with `R = F(A) = [T_ij]`, `T_ij = p_ij(A)` (polynomial
representatives), and unit vectors `x = Σ_j e_j ⊗ u_j`, `y = Σ_i e_i ⊗ v_i` with
`R x = C y`, `R⋆ y = C x`, Schmidt rank two, and `Ξ = span{u_j} ⊥ H = span{v_i}`,
`ℂ⁴ = Ξ ⊕ H`. In coefficient form (`X`, `Y` with rows `u_j`, `v_i`), the extremal equations are

  `∑_j T_ij u_j = C v_i`,  `∑_i T_ijᴴ v_i = C u_j`,  `range Yᴴ = ker X`.

This module derives finite-dimensional consequences of this configuration.

## (A) Eigenvector transfer (no analytic input)

`dotProduct_transfer_of_left_eigen`: if `ω` is a common left eigenvector of the entries,
`ω T_ij = φ_ij ω`, then `C (ω·v_i)_i = Φ (ω·u_j)_j` with `Φ = [φ_ij]`; for `T_ij = p_ij(A)`
and `ω A = μ ω` one has `Φ = F(μ)` (`vecMul_aeval_of_left_eigen`). The adjoint version is
`dotProduct_transfer_of_right_eigen`.

## (B) The `(2, 2)` obstruction (no analytic input)

`no_left_eigen_in_ker`, `no_right_eigen_orthogonal_to_output`: in the configuration
`range Yᴴ = ker X` with `C ≠ 0`, the output span `H` contains no eigenvector of `Aᴴ`, and the
input span `Ξ` contains no eigenvector of `A`. Consequently (`input_not_in_proper_invariant`)
`Ξ` lies in no proper `A`-invariant subspace, i.e. the polynomials in `A` applied to `Ξ`
generate `ℂ⁴`, and dually (`output_not_in_proper_coinvariant`) for `H` and `Aᴴ`.
`two_two_extremal_structure` collects these for `d = 4`.

## (C) Transfer through invariant and co-invariant subspaces

For an orthogonal projection `P` with `P A = P A P` (range `Aᴴ`-invariant) the compressions
satisfy `P p(A) = p(PAP) P` (`mul_aeval_of_coinvariant`), and the extremal equations pass to
`PAP` (`transfer_of_intertwining`). If the level norm of the compressed calculus is `≤ c` on
`range P` (an analytic input: for `dim range P ≤ 3` it is [ACV, Theorem 1.1] applied to the
compression, whose numerical range lies in `W(A)`), then `C² ‖P y‖² ≤ c² ‖P x‖²`
(`sq_mul_le_of_coinvariant`); dually `C² ‖Q x‖² ≤ c² ‖Q y‖²` for `A Q = Q A Q`
(`sq_mul_le_of_invariant`). For a reducing projection this gives `C ≤ max(c₁, c₂)`
(`le_max_of_reducing`), and `two_two_reducible_le_two` shows that a `2 × 2` extremal of a
unitarily reducible `A ∈ M₄(ℂ)` has `C ≤ 2` (the analytic inputs are named hypotheses).

## Status

Everything stated is proved. The analytic inputs (existence of the minimal extremal, [ACV,
Theorem 5.3]; the dimension `≤ 3` bound for compressions, [ACV, Theorem 1.1]) appear only as
explicit hypotheses. The reducible case is elementary and known in substance. The complete
Crouzeix conjecture (all `d`, in particular `d = 4`) has since been proved by a different method
in manuscripts of OpenAI (Sep 2026, github.com/openai/math, family 325; formalized in Lean, not
peer reviewed). The results here are therefore structural statements about a hypothetical
extremal and are of historical interest: the obstruction in (B) shows that a counterexample would
need a `2 × 2` extremal whose orthogonal Schmidt spans `Ξ ⊕ H = ℂ⁴` contain no eigenvector of `A`
(resp. `Aᴴ`), which is a generic condition on a pair of complementary planes.
-/

open Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes.CompleteCrouzeixDimensionFour

section Transfer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A left eigenvector of `A` is a left eigenvector of every polynomial in `A`. -/
theorem vecMul_aeval_of_left_eigen {A : Matrix n n ℂ} {ω : n → ℂ} {μ : ℂ}
    (h : ω ᵥ* A = μ • ω) (p : ℂ[X]) : ω ᵥ* aeval A p = p.eval μ • ω := by
  have hpow : ∀ k : ℕ, ω ᵥ* A ^ k = μ ^ k • ω := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [vecMul_add, hp, hq, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      vecMul_smul, hpow, smul_smul]

/-- A right eigenvector of `A` is a right eigenvector of every polynomial in `A`. -/
theorem aeval_mulVec_of_right_eigen {A : Matrix n n ℂ} {w : n → ℂ} {μ : ℂ}
    (h : A *ᵥ w = μ • w) (p : ℂ[X]) : aeval A p *ᵥ w = p.eval μ • w := by
  have hpow : ∀ k : ℕ, A ^ k *ᵥ w = μ ^ k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mulVec, hp, hq, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, hpow, smul_smul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]


/-- **Eigenvector transfer.** If `∑_j T_ij u_j = C v_i` and `ω` is a common left eigenvector of the
entries, `ω T_ij = φ_ij ω`, then `C (ω · v_i) = ∑_j φ_ij (ω · u_j)`. -/
theorem dotProduct_transfer_of_left_eigen (T : ι → κ → Matrix n n ℂ) (X : κ → n → ℂ)
    (Y : ι → n → ℂ) (C : ℂ) (hR : ∀ i, ∑ j, T i j *ᵥ X j = C • Y i) (ω : n → ℂ)
    (φ : ι → κ → ℂ) (hω : ∀ i j, ω ᵥ* T i j = φ i j • ω) (i : ι) :
    C * (ω ⬝ᵥ Y i) = ∑ j, φ i j * (ω ⬝ᵥ X j) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← hR i, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_mulVec, hω, smul_dotProduct, smul_eq_mul]

/-- **Adjoint eigenvector transfer.** If `∑_i T_ijᴴ v_i = C u_j` and `w` is a common right
eigenvector of the entries, `T_ij w = φ_ij w`, then `C ⟨w, u_j⟩ = ∑_i conj φ_ij ⟨w, v_i⟩`. -/
theorem dotProduct_transfer_of_right_eigen (T : ι → κ → Matrix n n ℂ) (X : κ → n → ℂ)
    (Y : ι → n → ℂ) (C : ℂ) (hR : ∀ j, ∑ i, (T i j)ᴴ *ᵥ Y i = C • X j) (w : n → ℂ)
    (φ : ι → κ → ℂ) (hw : ∀ i j, T i j *ᵥ w = φ i j • w) (j : κ) :
    C * (star w ⬝ᵥ X j) = ∑ i, star (φ i j) * (star w ⬝ᵥ Y i) := by
  rw [← smul_eq_mul, ← dotProduct_smul, ← hR j, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_mulVec, ← star_mulVec, hw, star_smul, smul_dotProduct, smul_eq_mul]

/-- The intertwining step: if `P T_ij = S_ij P` then the extremal equation passes to `S` and the
projected vectors. -/
theorem transfer_of_intertwining (T S : ι → κ → Matrix n n ℂ) (P : Matrix n n ℂ)
    (X : κ → n → ℂ) (Y : ι → n → ℂ) (C : ℂ) (hR : ∀ i, ∑ j, T i j *ᵥ X j = C • Y i)
    (hPS : ∀ i j, P * T i j = S i j * P) (i : ι) :
    ∑ j, S i j *ᵥ (P *ᵥ X j) = C • (P *ᵥ Y i) := by
  rw [← mulVec_smul, ← hR i, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_mulVec, mulVec_mulVec, hPS]

end Transfer

section Projections

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compression to a co-invariant subspace is multiplicative on powers:
`P A = P A P`, `P² = P` give `P Aᵏ = (PAP)ᵏ P`. -/
theorem mul_pow_of_coinvariant {A P : Matrix n n ℂ} (hPP : P * P = P)
    (hPA : P * A = P * A * P) (k : ℕ) : P * A ^ k = (P * A * P) ^ k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P * A ^ (k + 1) = P * A ^ k * A := by rw [pow_succ, mul_assoc]
      _ = (P * A * P) ^ k * (P * A) := by rw [ih, mul_assoc]
      _ = (P * A * P) ^ k * (P * A * P) := congrArg _ hPA
      _ = (P * A * P) ^ (k + 1) * P := by
        rw [pow_succ, mul_assoc ((P * A * P) ^ k), mul_assoc (P * A) P P, hPP]

/-- `P p(A) = p(PAP) P` for a co-invariant idempotent `P` (`P A = P A P`). -/
theorem mul_aeval_of_coinvariant {A P : Matrix n n ℂ} (hPP : P * P = P)
    (hPA : P * A = P * A * P) (p : ℂ[X]) : P * aeval A p = aeval (P * A * P) p * P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc]
    rw [mul_pow_of_coinvariant hPP hPA]

/-- Restriction to an invariant subspace is multiplicative on powers:
`A Q = Q A Q`, `Q² = Q` give `Aᵏ Q = (QAQ)ᵏ Q`. -/
theorem pow_mul_of_invariant {A Q : Matrix n n ℂ} (hQQ : Q * Q = Q)
    (hAQ : A * Q = Q * A * Q) (k : ℕ) : A ^ k * Q = (Q * A * Q) ^ k * Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A ^ (k + 1) * Q = A ^ k * (A * Q) := by rw [pow_succ, mul_assoc]
      _ = A ^ k * (Q * A * Q) := congrArg _ hAQ
      _ = (A ^ k * Q) * (A * Q) := by simp only [mul_assoc]
      _ = (Q * A * Q) ^ k * (Q * (A * Q)) := by rw [ih]; simp only [mul_assoc]
      _ = (Q * A * Q) ^ (k + 1) * Q := by
        rw [pow_succ, mul_assoc ((Q * A * Q) ^ k), mul_assoc (Q * A) Q Q, hQQ, mul_assoc Q A Q]

/-- `p(A) Q = p(QAQ) Q` for an invariant idempotent `Q` (`A Q = Q A Q`). -/
theorem aeval_mul_of_invariant {A Q : Matrix n n ℂ} (hQQ : Q * Q = Q)
    (hAQ : A * Q = Q * A * Q) (p : ℂ[X]) : aeval A p * Q = aeval (Q * A * Q) p * Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [pow_mul_of_invariant hQQ hAQ]

/-- `Q` commutes with every polynomial in `QAQ` when `Q² = Q`. -/
theorem commute_aeval_compression {A Q : Matrix n n ℂ} (hQQ : Q * Q = Q) (p : ℂ[X]) :
    Q * aeval (Q * A * Q) p = aeval (Q * A * Q) p * Q := by
  have hc : Commute Q (Q * A * Q) := by
    show Q * (Q * A * Q) = Q * A * Q * Q
    rw [← mul_assoc, ← mul_assoc, hQQ, mul_assoc (Q * A) Q Q, hQQ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]
    rw [(hc.pow_right k).eq]

end Projections

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Euclidean norm `‖v‖² = Re (v⋆ v)`. -/
def sqn (v : n → ℂ) : ℝ := (star v ⬝ᵥ v).re

theorem sqn_nonneg (v : n → ℂ) : 0 ≤ sqn v := by
  have h := dotProduct_star_self_nonneg (R := ℂ) v
  have := (Complex.le_def.mp h).1
  simpa [sqn] using this

theorem sqn_smul_ofReal (c : ℝ) (v : n → ℂ) : sqn ((c : ℂ) • v) = c ^ 2 * sqn v := by
  simp only [sqn, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-- For an orthogonal projection, `‖P v‖² = Re ⟨v, P v⟩`. -/
theorem star_mulVec_dotProduct_of_proj {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (v : n → ℂ) : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
  rw [star_mulVec, hPh, ← dotProduct_mulVec, mulVec_mulVec, hPP]

/-- Pythagoras for an orthogonal projection: `‖P v‖² + ‖(1 − P) v‖² = ‖v‖²`. -/
theorem sqn_proj_add {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (v : n → ℂ) :
    sqn (P *ᵥ v) + sqn ((1 - P) *ᵥ v) = sqn v := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP]; simp
  unfold sqn
  rw [star_mulVec_dotProduct_of_proj hPh hPP, star_mulVec_dotProduct_of_proj hQh hQQ,
    ← Complex.add_re, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec]

theorem sqn_proj_le {P : Matrix n n ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (v : n → ℂ) :
    sqn (P *ᵥ v) ≤ sqn v := by
  have := sqn_proj_add hPh hPP v
  linarith [sqn_nonneg ((1 - P) *ᵥ v)]

end Norms

section TransferInequalities

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sum_sqn_smul_ofReal (C : ℝ) (Y : ι → n → ℂ) (s : Finset ι) :
    ∑ i ∈ s, sqn ((C : ℂ) • Y i) = C ^ 2 * ∑ i ∈ s, sqn (Y i) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => sqn_smul_ofReal C (Y i)

/-- **Transfer to a co-invariant subspace.** Let `P` be an orthogonal projection with
`P A = P A P` (its range is `Aᴴ`-invariant) and suppose `∑_j p_ij(A) u_j = C v_i`. If the
`s × r` level of the calculus of the compression `PAP` is bounded by `c` on `range P`
(hypothesis `hlevel`; for `dim range P ≤ 3` and `c = 2` this is [ACV, Theorem 1.1] applied to the
compression, whose numerical range lies in `W(A)`), then `C² ‖(I ⊗ P) y‖² ≤ c² ‖(I ⊗ P) x‖²`. -/
theorem sq_mul_le_of_coinvariant (A P : Matrix n n ℂ) (hPP : P * P = P)
    (hPA : P * A = P * A * P) (p : ι → κ → ℂ[X]) (X : κ → n → ℂ) (Y : ι → n → ℂ) (C c : ℝ)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = (C : ℂ) • Y i)
    (hlevel : ∀ Z : κ → n → ℂ, (∀ j, P *ᵥ Z j = Z j) →
      ∑ i, sqn (∑ j, aeval (P * A * P) (p i j) *ᵥ Z j) ≤ c ^ 2 * ∑ j, sqn (Z j)) :
    C ^ 2 * ∑ i, sqn (P *ᵥ Y i) ≤ c ^ 2 * ∑ j, sqn (P *ᵥ X j) := by
  have ht := transfer_of_intertwining (fun i j => aeval A (p i j))
    (fun i j => aeval (P * A * P) (p i j)) P X Y (C : ℂ) hR
    (fun i j => mul_aeval_of_coinvariant hPP hPA (p i j))
  have hfix : ∀ j, P *ᵥ (P *ᵥ X j) = P *ᵥ X j := fun j => by rw [mulVec_mulVec, hPP]
  have := hlevel (fun j => P *ᵥ X j) hfix
  simp only [ht] at this
  rwa [sum_sqn_smul_ofReal] at this

/-- **Transfer to an invariant subspace.** Let `Q` be an orthogonal projection with
`A Q = Q A Q` (its range is `A`-invariant) and suppose `∑_i p_ij(A)ᴴ v_i = C u_j`. If the level
of the calculus of the restriction `QAQ` is bounded by `c` on `range Q` (hypothesis `hlevel`,
stated for the adjoint amplification, which has the same norm), then
`C² ‖(I ⊗ Q) x‖² ≤ c² ‖(I ⊗ Q) y‖²`. -/
theorem sq_mul_le_of_invariant (A Q : Matrix n n ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hAQ : A * Q = Q * A * Q) (p : ι → κ → ℂ[X]) (X : κ → n → ℂ) (Y : ι → n → ℂ) (C c : ℝ)
    (hR : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (hlevel : ∀ Z : ι → n → ℂ, (∀ i, Q *ᵥ Z i = Z i) →
      ∑ j, sqn (∑ i, (aeval (Q * A * Q) (p i j))ᴴ *ᵥ Z i) ≤ c ^ 2 * ∑ i, sqn (Z i)) :
    C ^ 2 * ∑ j, sqn (Q *ᵥ X j) ≤ c ^ 2 * ∑ i, sqn (Q *ᵥ Y i) := by
  have hint : ∀ j i, Q * (aeval A (p i j))ᴴ = (aeval (Q * A * Q) (p i j))ᴴ * Q := by
    intro j i
    rw [← hQh, ← conjTranspose_mul, ← conjTranspose_mul, hQh, aeval_mul_of_invariant hQQ hAQ,
      ← commute_aeval_compression hQQ]
  have ht := transfer_of_intertwining (fun j i => (aeval A (p i j))ᴴ)
    (fun j i => (aeval (Q * A * Q) (p i j))ᴴ) Q Y X (C : ℂ) hR hint
  have hfix : ∀ i, Q *ᵥ (Q *ᵥ Y i) = Q *ᵥ Y i := fun i => by rw [mulVec_mulVec, hQQ]
  have := hlevel (fun i => Q *ᵥ Y i) hfix
  simp only [ht] at this
  rwa [sum_sqn_smul_ofReal] at this

/-- **Reducible case.** If an orthogonal projection `Q` commutes with `A` and the levels of the
two restrictions are bounded by `c₁, c₂ ≥ 0`, a normalized singular pair of the amplification
(`∑_i p_ij(A)ᴴ v_i = C u_j`, `‖x‖ = ‖y‖ = 1`) has `C ≤ max c₁ c₂`. -/
theorem le_max_of_reducing (A Q : Matrix n n ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hAQ : A * Q = Q * A) (p : ι → κ → ℂ[X]) (X : κ → n → ℂ) (Y : ι → n → ℂ) (C c₁ c₂ : ℝ)
    (hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hR : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1)
    (hlevel₁ : ∀ Z : ι → n → ℂ, (∀ i, Q *ᵥ Z i = Z i) →
      ∑ j, sqn (∑ i, (aeval (Q * A * Q) (p i j))ᴴ *ᵥ Z i) ≤ c₁ ^ 2 * ∑ i, sqn (Z i))
    (hlevel₂ : ∀ Z : ι → n → ℂ, (∀ i, (1 - Q) *ᵥ Z i = Z i) →
      ∑ j, sqn (∑ i, (aeval ((1 - Q) * A * (1 - Q)) (p i j))ᴴ *ᵥ Z i) ≤
        c₂ ^ 2 * ∑ i, sqn (Z i)) :
    C ≤ max c₁ c₂ := by
  have hPh : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hPP : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, mul_sub, mul_sub, hQQ]; simp
  have hinv₁ : A * Q = Q * A * Q := by rw [← hAQ, mul_assoc, hQQ]
  have hinv₂ : A * (1 - Q) = (1 - Q) * A * (1 - Q) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ← hAQ, mul_assoc, hQQ]; abel
  have h₁ := sq_mul_le_of_invariant A Q hQh hQQ hinv₁ p X Y C c₁ hR hlevel₁
  have h₂ := sq_mul_le_of_invariant A (1 - Q) hPh hPP hinv₂ p X Y C c₂ hR hlevel₂
  set m := max c₁ c₂
  have hm₁ : c₁ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hc₁ (le_max_left _ _) 2
  have hm₂ : c₂ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hc₂ (le_max_right _ _) 2
  have hsX : ∑ j, sqn (Q *ᵥ X j) + ∑ j, sqn ((1 - Q) *ᵥ X j) = 1 := by
    rw [← Finset.sum_add_distrib, ← hX1]
    exact Finset.sum_congr rfl fun j _ => sqn_proj_add hQh hQQ (X j)
  have hsY : ∑ i, sqn (Q *ᵥ Y i) + ∑ i, sqn ((1 - Q) *ᵥ Y i) = 1 := by
    rw [← Finset.sum_add_distrib, ← hY1]
    exact Finset.sum_congr rfl fun i _ => sqn_proj_add hQh hQQ (Y i)
  have hY₁ : 0 ≤ ∑ i, sqn (Q *ᵥ Y i) := Finset.sum_nonneg fun i _ => sqn_nonneg _
  have hY₂ : 0 ≤ ∑ i, sqn ((1 - Q) *ᵥ Y i) := Finset.sum_nonneg fun i _ => sqn_nonneg _
  have hCm : C ^ 2 ≤ m ^ 2 := by
    have e1 : c₁ ^ 2 * ∑ i, sqn (Q *ᵥ Y i) ≤ m ^ 2 * ∑ i, sqn (Q *ᵥ Y i) :=
      mul_le_mul_of_nonneg_right hm₁ hY₁
    have e2 : c₂ ^ 2 * ∑ i, sqn ((1 - Q) *ᵥ Y i) ≤ m ^ 2 * ∑ i, sqn ((1 - Q) *ᵥ Y i) :=
      mul_le_mul_of_nonneg_right hm₂ hY₂
    nlinarith
  have hm0 : 0 ≤ m := le_trans hc₁ (le_max_left _ _)
  exact (pow_le_pow_iff_left₀ hC hm0 (by norm_num)).mp hCm

end TransferInequalities

section Obstruction

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If `range Yᴴ = ker X` (complementary orthogonal Schmidt spans), then `ker X ∩ ker Y = 0`. -/
theorem eq_zero_of_mulVec_eq_zero (X : Matrix κ n ℂ) (Y : Matrix ι n ℂ)
    (hrange : LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin) {ω : n → ℂ}
    (hX : X *ᵥ ω = 0) (hY : Y *ᵥ ω = 0) : ω = 0 := by
  have hmem : ω ∈ LinearMap.ker X.mulVecLin := by simpa using hX
  rw [← hrange] at hmem
  obtain ⟨z, hz⟩ := hmem
  simp only [Matrix.mulVecLin_apply] at hz
  have h0 : star ω ⬝ᵥ ω = 0 := by
    rw [← hz, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hz, hY,
      dotProduct_zero]
  exact dotProduct_star_self_eq_zero.mp h0

/-- **The output span contains no eigenvector of `Aᴴ`.** In the configuration
`range Yᴴ = ker X` with `∑_j p_ij(A) u_j = C v_i`, `C ≠ 0`, every left eigenvector `ω` of `A`
(`ω A = μ ω`, i.e. `ω̄` is an eigenvector of `Aᴴ`) with `X ω = 0` (i.e. `ω̄ ⊥ Ξ`, so `ω̄ ∈ H`)
vanishes. -/
theorem no_left_eigen_in_ker (A : Matrix n n ℂ) (p : ι → κ → ℂ[X]) (X : Matrix κ n ℂ)
    (Y : Matrix ι n ℂ) (C : ℂ) (hC : C ≠ 0)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = C • Y i)
    (hrange : LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin)
    {ω : n → ℂ} {μ : ℂ} (hω : ω ᵥ* A = μ • ω) (hX : X *ᵥ ω = 0) : ω = 0 := by
  have hXj : ∀ j, ω ⬝ᵥ X j = 0 := fun j => by
    rw [dotProduct_comm]; exact congrFun hX j
  have hY : Y *ᵥ ω = 0 := by
    funext i
    have ht := dotProduct_transfer_of_left_eigen (fun i j => aeval A (p i j)) X Y C hR ω
      (fun i j => (p i j).eval μ) (fun i j => vecMul_aeval_of_left_eigen hω (p i j)) i
    simp only [hXj, mul_zero, Finset.sum_const_zero] at ht
    have : ω ⬝ᵥ Y i = 0 := (mul_eq_zero.mp ht).resolve_left hC
    show Y i ⬝ᵥ ω = 0
    rwa [dotProduct_comm]
  exact eq_zero_of_mulVec_eq_zero X Y hrange hX hY

/-- **The input span contains no eigenvector of `A`.** In the configuration
`range Yᴴ = ker X` with `∑_i p_ij(A)ᴴ v_i = C u_j`, `C ≠ 0`, every eigenvector `w` of `A`
orthogonal to all `v_i` (`Y w̄ = 0`, i.e. `w ∈ Ξ`) vanishes. -/
theorem no_right_eigen_orthogonal_to_output (A : Matrix n n ℂ) (p : ι → κ → ℂ[X])
    (X : Matrix κ n ℂ) (Y : Matrix ι n ℂ) (C : ℂ) (hC : C ≠ 0)
    (hR : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = C • X j)
    (hrange : LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin)
    {w : n → ℂ} {μ : ℂ} (hw : A *ᵥ w = μ • w) (hY : Y *ᵥ star w = 0) : w = 0 := by
  have hYi : ∀ i, star w ⬝ᵥ Y i = 0 := fun i => by
    rw [dotProduct_comm]; exact congrFun hY i
  have hX : X *ᵥ star w = 0 := by
    funext j
    have ht := dotProduct_transfer_of_right_eigen (fun i j => aeval A (p i j)) X Y C hR w
      (fun i j => (p i j).eval μ) (fun i j => aeval_mulVec_of_right_eigen hw (p i j)) j
    simp only [hYi, mul_zero, Finset.sum_const_zero] at ht
    have : star w ⬝ᵥ X j = 0 := (mul_eq_zero.mp ht).resolve_left hC
    show X j ⬝ᵥ star w = 0
    rwa [dotProduct_comm]
  have := eq_zero_of_mulVec_eq_zero X Y hrange hX hY
  simpa using this

/-- A nonzero projection `P` whose range is invariant under `B` (`B P = P B P`) carries an
eigenvector of `B` in its range. -/
theorem exists_eigenvector_in_range (B P : Matrix n n ℂ) (hP : P ≠ 0)
    (hBP : B * P = P * B * P) :
    ∃ w : n → ℂ, ∃ μ : ℂ, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ z, P *ᵥ z = w := by
  obtain ⟨v, hv⟩ : ∃ v, P *ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [mulVec_single] using this
  set V := LinearMap.range P.mulVecLin
  have hmaps : ∀ x ∈ V, B.mulVecLin x ∈ V := by
    rintro _ ⟨z, rfl⟩
    refine ⟨B *ᵥ (P *ᵥ z), ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← hBP]
  have : Nontrivial V := ⟨⟨⟨P *ᵥ v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩, 0, by
    intro h; apply hv; simpa using congrArg Subtype.val h⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (B.mulVecLin.restrict hmaps)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp x.2
  refine ⟨x, μ, fun h => hx.2 (Subtype.ext h), ?_, z, hz⟩
  have := congrArg Subtype.val hx.apply_eq_smul
  simpa using this

/-- **The input span lies in no proper invariant subspace.** In the configuration of
`no_left_eigen_in_ker`, no orthogonal projection `Q ≠ 1` with `A Q = Q A Q` fixes all `u_j`.
Equivalently, `span {p(A) u : p ∈ ℂ[z], u ∈ Ξ}` is the whole space. -/
theorem input_not_in_proper_invariant (A : Matrix n n ℂ) (p : ι → κ → ℂ[X])
    (X : Matrix κ n ℂ) (Y : Matrix ι n ℂ) (C : ℂ) (hC : C ≠ 0)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = C • Y i)
    (hrange : LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin)
    (Q : Matrix n n ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hQ1 : Q ≠ 1)
    (hAQ : A * Q = Q * A * Q) : ¬ ∀ j, Q *ᵥ X j = X j := by
  intro hXQ
  have hP : (1 - Q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hQ1)
  have hPh : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hPA : (1 - Q) * A = (1 - Q) * A * (1 - Q) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ← hAQ]; abel
  have hBP : Aᴴ * (1 - Q) = (1 - Q) * Aᴴ * (1 - Q) := by
    have := congrArg conjTranspose hPA
    simp only [conjTranspose_mul, hPh] at this
    rw [this, mul_assoc]
  obtain ⟨w, μ, hw0, hw, z, hz⟩ := exists_eigenvector_in_range Aᴴ (1 - Q) hP hBP
  have hω : star w ᵥ* A = star μ • star w := by
    rw [← conjTranspose_conjTranspose A, ← star_mulVec, hw, star_smul]
  have hQw : Q *ᵥ w = 0 := by
    rw [← hz, mulVec_mulVec, mul_sub, mul_one, hQQ, sub_self, zero_mulVec]
  have hX : X *ᵥ star w = 0 := by
    funext j
    show X j ⬝ᵥ star w = 0
    rw [← hXQ j, dotProduct_comm, dotProduct_mulVec, ← hQh, ← star_mulVec, hQw, star_zero,
      zero_dotProduct]
  have := no_left_eigen_in_ker A p X Y C hC hR hrange hω hX
  exact hw0 (by simpa using this)

/-- **The output span lies in no proper co-invariant subspace.** In the configuration of
`no_right_eigen_orthogonal_to_output`, no orthogonal projection `P ≠ 1` with `P A = P A P`
fixes all `v_i`; equivalently the polynomials in `Aᴴ` applied to `H` generate the space. -/
theorem output_not_in_proper_coinvariant (A : Matrix n n ℂ) (p : ι → κ → ℂ[X])
    (X : Matrix κ n ℂ) (Y : Matrix ι n ℂ) (C : ℂ) (hC : C ≠ 0)
    (hR : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = C • X j)
    (hrange : LinearMap.range Yᴴ.mulVecLin = LinearMap.ker X.mulVecLin)
    (P : Matrix n n ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) (hP1 : P ≠ 1)
    (hPA : P * A = P * A * P) : ¬ ∀ i, P *ᵥ Y i = Y i := by
  intro hYP
  have hQ : (1 - P) ≠ 0 := sub_ne_zero.mpr (Ne.symm hP1)
  have hAQ : A * (1 - P) = (1 - P) * A * (1 - P) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, ← hPA]; abel
  obtain ⟨w, μ, hw0, hw, z, hz⟩ := exists_eigenvector_in_range A (1 - P) hQ hAQ
  have hPw : P *ᵥ w = 0 := by
    rw [← hz, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  have hY : Y *ᵥ star w = 0 := by
    funext i
    show Y i ⬝ᵥ star w = 0
    rw [← hYP i, dotProduct_comm, dotProduct_mulVec, ← hPh, ← star_mulVec, hPw, star_zero,
      zero_dotProduct]
  exact hw0 (no_right_eigen_orthogonal_to_output A p X Y C hC hR hrange hw hY)

end Obstruction

section DimensionFour

open OperatorTheoryNotes.CompleteCrouzeixDimensionThree

/-- **Structure of a `2 × 2` extremal in dimension four.** Let `A ∈ M₄(ℂ)`, `T_ij = p_ij(A)`, and
let `X, Y ∈ M_{2,4}(ℂ)` (rows `u_j`, `v_i`) satisfy the extremal equations
`∑_j T_ij u_j = C v_i`, `∑_i T_ijᴴ v_i = C u_j` with `C > 0`, the rectangular orthogonality
`X Yᴴ = 0` and full Schmidt ranks `rank X = rank Y = 2` (the output of `dim_four_reduction`).
Then, with `Ξ = span{u_j}` and `H = span{v_i} = Ξ^⊥`:
1. `H` contains no eigenvector of `Aᴴ` (stated for left eigenvectors `ω` of `A`, `ω̄ ∈ H`);
2. `Ξ` contains no eigenvector of `A`;
3. `Ξ` lies in no proper `A`-invariant subspace;
4. `H` lies in no proper `Aᴴ`-invariant subspace.
No analytic input is used: these follow from the equations alone. -/
theorem two_two_extremal_structure (A : Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 2 → Fin 2 → ℂ[X])
    (X Y : Matrix (Fin 2) (Fin 4) ℂ) (C : ℝ) (hC : 0 < C)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = (C : ℂ) • Y i)
    (hR' : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (hXY : X * Yᴴ = 0) (hX : X.rank = 2) (hY : Y.rank = 2) :
    (∀ (ω : Fin 4 → ℂ) (μ : ℂ), ω ᵥ* A = μ • ω → X *ᵥ ω = 0 → ω = 0) ∧
    (∀ (w : Fin 4 → ℂ) (μ : ℂ), A *ᵥ w = μ • w → Y *ᵥ star w = 0 → w = 0) ∧
    (∀ Q : Matrix (Fin 4) (Fin 4) ℂ, Qᴴ = Q → Q * Q = Q → Q ≠ 1 → A * Q = Q * A * Q →
      ¬ ∀ j, Q *ᵥ X j = X j) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℂ, Pᴴ = P → P * P = P → P ≠ 1 → P * A = P * A * P →
      ¬ ∀ i, P *ᵥ Y i = Y i) := by
  have hrange := range_conjTranspose_eq_ker_of_rank_add_eq X Y hXY (by omega)
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  refine ⟨fun ω μ hω hXω => no_left_eigen_in_ker A p X Y _ hC' hR hrange hω hXω,
    fun w μ hw hYw => no_right_eigen_orthogonal_to_output A p X Y _ hC' hR' hrange hw hYw,
    fun Q hQh hQQ hQ1 hAQ => input_not_in_proper_invariant A p X Y _ hC' hR hrange Q hQh hQQ hQ1 hAQ,
    fun P hPh hPP hP1 hPA =>
      output_not_in_proper_coinvariant A p X Y _ hC' hR' hrange P hPh hPP hP1 hPA⟩

/-- **Reducible matrices in dimension four.** If `A ∈ M₄(ℂ)` commutes with an orthogonal
projection `Q` and the `2 × 2` levels of the calculi of the two restrictions are bounded by `2`
(hypotheses `hlevel₁`, `hlevel₂`: for `Q ≠ 0, 1` both restrictions act on spaces of dimension
`≤ 3` and this is [ACV, Theorem 1.1] together with `W(A|_N) ⊆ W(A)`), then a normalized
`2 × 2` singular pair has `C ≤ 2`. -/
theorem two_two_reducible_le_two (A Q : Matrix (Fin 4) (Fin 4) ℂ) (hQh : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hAQ : A * Q = Q * A) (p : Fin 2 → Fin 2 → ℂ[X])
    (X Y : Matrix (Fin 2) (Fin 4) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hR' : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1)
    (hlevel₁ : ∀ Z : Fin 2 → Fin 4 → ℂ, (∀ i, Q *ᵥ Z i = Z i) →
      ∑ j, sqn (∑ i, (aeval (Q * A * Q) (p i j))ᴴ *ᵥ Z i) ≤ 2 ^ 2 * ∑ i, sqn (Z i))
    (hlevel₂ : ∀ Z : Fin 2 → Fin 4 → ℂ, (∀ i, (1 - Q) *ᵥ Z i = Z i) →
      ∑ j, sqn (∑ i, (aeval ((1 - Q) * A * (1 - Q)) (p i j))ᴴ *ᵥ Z i) ≤
        2 ^ 2 * ∑ i, sqn (Z i)) :
    C ≤ 2 := by
  have := le_max_of_reducing A Q hQh hQQ hAQ p X Y C 2 2 hC (by norm_num) (by norm_num) hR' hX1
    hY1 hlevel₁ hlevel₂
  simpa using this

end DimensionFour

end OperatorTheoryNotes.CompleteCrouzeixDimensionFour
