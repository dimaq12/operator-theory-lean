import Mathlib
import OperatorTheoryNotes.CompleteCrouzeixDimensionFour

/-!
# Complete Crouzeix inequality in dimension four: constraints on a `2 × 2` extremal

Let `A ∈ M₄(ℂ)` and `C = ψ_cb(A) > 2`. By P. Åhag, R. Czyż, J. Virtanen, arXiv:2608.27346
([ACV], Theorems 1.1, 1.5, 5.3, Proposition 5.4; see `dim_four_reduction` and
`two_two_extremal_structure`), `C` is attained at a minimal `2 × 2` extremal `F = [f_ij]`,
`‖F‖_{W(A)} ≤ 1`, `T_ij = f_ij(A)`, with norming vectors `x = Σ_j e_j ⊗ u_j`,
`y = Σ_i e_i ⊗ v_i` of Schmidt rank two, `Σ_j T_ij u_j = C v_i`, `Σ_i T_ijᴴ v_i = C u_j`, and
`Ξ = span{u_j} ⊥ H = span{v_i}`, `ℂ⁴ = Ξ ⊕ H`. This module records further necessary
conditions on such a configuration and shows that the algebraic conditions alone are
consistent.

## (A) Commutant moment identity (no analytic input)

`moment_eq_of_commute`: if `B` commutes with every `T_ij`, then
`Σ_j ⟨B u_j, u_j⟩ = Σ_i ⟨B v_i, v_i⟩`. With `ρ_x = Σ_j u_j u_jᴴ`, `ρ_y = Σ_i v_i v_iᴴ` this reads
`tr (B ρ_x) = tr (B ρ_y)` for all `B` in the commutant; in particular
`tr (q(A) ρ_x) = tr (q(A) ρ_y)` for every polynomial `q` (`moment_aeval_eq`). Since `ρ_x` lives
on `Ξ` and `ρ_y` on `H = Ξ^⊥`, the difference `ρ_x − ρ_y` is a trace-zero Hermitian matrix with
sign pattern `(+, −)` in `Ξ ⊕ H` that annihilates `ℂ[A]`.

## (B) Block form in `Ξ ⊕ H` (no analytic input)

`block_equations`: for the orthogonal projection `P` onto `Ξ`, the diagonal blocks vanish,
`Σ_j P T_ij u_j = 0`, `Σ_i (1 − P) T_ijᴴ v_i = 0`, and the off-diagonal blocks carry the
extremal equations, `Σ_j (1 − P) T_ij u_j = C v_i`, `Σ_i P T_ijᴴ v_i = C u_j`.

## (C) Schmidt balance from the column and row bounds

`schmidt_balance_of_column_bound`: if each column of `F` obeys the column estimate
`Σ_i ‖T_ij h‖² ≤ 4 ‖h‖²` ([ACV, Theorem 1.5]; here a named hypothesis), `‖x‖ = ‖y‖ = 1`
and `C ≥ 2`, then `(C² − 4)² ≤ 64 ‖u_1‖² ‖u_2‖²`. In a Schmidt basis (`u_1 ⊥ u_2`) the right
side is `64 det ρ_x`. Hence `C ≤ 2√2` (`sq_le_eight_of_column_bound`) and, for `C > 2`, both
Schmidt weights are bounded below (`schmidt_weights_pos_of_column_bound`). The row version
(`schmidt_balance_of_row_bound`) bounds the output weights.

## (D) The algebraic conditions are consistent

`two_two_configuration_consistent`: for the nilpotent shift `S ∈ M₄(ℂ)` and
`F(z) = [[z², z], [z³, z²]]`, the vectors `u_j = e_j`, `v_i = e_{i+2}` satisfy the extremal
equations with `C = 2`, `Ξ = span{e₀, e₁} ⊥ H = span{e₂, e₃}`, and both Schmidt ranks are two
(the top singular value `2` of `F(S)` is simple; checked in the companion stand). Hence the
hypotheses of `two_two_extremal_structure` are satisfiable: no contradiction can be derived from
the extremal equations, the orthogonality of the Schmidt spans, the Schmidt ranks and the
moment identity alone. Any exclusion of a `2 × 2` extremal must use the analytic constraint
`‖F‖_{W(A)} ≤ 1` together with the maximality of `C` (in this example
`max_{W(S)} ‖F‖ > 1`).

## Status

Everything stated is proved; analytic inputs appear only as named hypotheses (in particular, the
column bound of [ACV, Theorem 1.5] enters as the hypothesis `hcol`). The complete Crouzeix
conjecture (all `d`, including `d = 4`) is proved by a different method in manuscripts of OpenAI
(Sep 2026, github.com/openai/math, family 325; formalized in Lean, not peer reviewed). The lemmas
here are structural statements about a hypothetical minimal `2 × 2` extremal with `C > 2`
(equivalently, a violation of `level 2 2 ≤ 2` for the numerical-range calculus of `A ∈ M₄(ℂ)`)
and are of historical interest.
-/

open Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes.CompleteCrouzeixTwoTwoExclusion

open OperatorTheoryNotes.CompleteCrouzeixDimensionFour

section Moment

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `⟨w, M v⟩ = ⟨Mᴴ w, v⟩` in coordinates. -/
theorem star_dotProduct_mulVec_eq (M : Matrix n n ℂ) (w v : n → ℂ) :
    star w ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ w) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- **Commutant moment identity.** If `Σ_j T_ij u_j = C v_i`, `Σ_i T_ijᴴ v_i = C u_j` with real
`C ≠ 0`, and `B` commutes with every `T_ij`, then `Σ_j ⟨B u_j, u_j⟩ = Σ_i ⟨B v_i, v_i⟩`. -/
theorem moment_eq_of_commute (T : ι → κ → Matrix n n ℂ) (X : κ → n → ℂ) (Y : ι → n → ℂ)
    (C : ℝ) (hC : C ≠ 0)
    (hR : ∀ i, ∑ j, T i j *ᵥ X j = (C : ℂ) • Y i)
    (hR' : ∀ j, ∑ i, (T i j)ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (B : Matrix n n ℂ) (hB : ∀ i j, B * T i j = T i j * B) :
    ∑ j, star (X j) ⬝ᵥ (B *ᵥ X j) = ∑ i, star (Y i) ⬝ᵥ (B *ᵥ Y i) := by
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  have hstar : star (C : ℂ) = (C : ℂ) := Complex.conj_ofReal C
  -- the double sum `Σ_i Σ_j ⟨v_i, T_ij B u_j⟩` computed in two ways
  have e1 : ∑ i, ∑ j, star (Y i) ⬝ᵥ (T i j *ᵥ (B *ᵥ X j)) =
      (C : ℂ) * ∑ i, star (Y i) ⬝ᵥ (B *ᵥ Y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, T i j *ᵥ (B *ᵥ X j) = B *ᵥ ((C : ℂ) • Y i) := by
      rw [← hR i, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_mulVec, mulVec_mulVec, hB]
    rw [← dotProduct_sum, this, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e2 : ∑ i, ∑ j, star (Y i) ⬝ᵥ (T i j *ᵥ (B *ᵥ X j)) =
      (C : ℂ) * ∑ j, star (X j) ⬝ᵥ (B *ᵥ X j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [star_dotProduct_mulVec_eq (T _ j)]
    rw [← sum_dotProduct, ← star_sum, hR' j, star_smul, hstar, smul_dotProduct, smul_eq_mul]
  exact mul_left_cancel₀ hC' (e2.symm.trans e1)

/-- **Moment identity for polynomial entries.** For `T_ij = p_ij(A)` and every polynomial `q`,
`Σ_j ⟨q(A) u_j, u_j⟩ = Σ_i ⟨q(A) v_i, v_i⟩`, i.e. `tr (q(A) ρ_x) = tr (q(A) ρ_y)`. -/
theorem moment_aeval_eq (A : Matrix n n ℂ) (p : ι → κ → ℂ[X]) (X : κ → n → ℂ)
    (Y : ι → n → ℂ) (C : ℝ) (hC : C ≠ 0)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = (C : ℂ) • Y i)
    (hR' : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j) (q : ℂ[X]) :
    ∑ j, star (X j) ⬝ᵥ (aeval A q *ᵥ X j) = ∑ i, star (Y i) ⬝ᵥ (aeval A q *ᵥ Y i) :=
  moment_eq_of_commute (fun i j => aeval A (p i j)) X Y C hC hR hR' _
    fun i j => by rw [← map_mul, ← map_mul, mul_comm]

/-- The first moment: `Σ_j ⟨A u_j, u_j⟩ = Σ_i ⟨A v_i, v_i⟩`. With `Ξ ⊥ H` this says that the
numerical ranges of the compressions of `A` to `Ξ` and to `H` (weighted by `ρ_x`, `ρ_y`)
share the point `tr (A ρ_x) = tr (A ρ_y)`. -/
theorem first_moment_eq (A : Matrix n n ℂ) (p : ι → κ → ℂ[X]) (X : κ → n → ℂ)
    (Y : ι → n → ℂ) (C : ℝ) (hC : C ≠ 0)
    (hR : ∀ i, ∑ j, aeval A (p i j) *ᵥ X j = (C : ℂ) • Y i)
    (hR' : ∀ j, ∑ i, (aeval A (p i j))ᴴ *ᵥ Y i = (C : ℂ) • X j) :
    ∑ j, star (X j) ⬝ᵥ (A *ᵥ X j) = ∑ i, star (Y i) ⬝ᵥ (A *ᵥ Y i) := by
  simpa using moment_aeval_eq A p X Y C hC hR hR' Polynomial.X

end Moment

section Blocks

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Block equations in `Ξ ⊕ H`.** Let `P` be a projection with `P u_j = u_j` and `P v_i = 0`.
Then the `Ξ → Ξ` and (adjoint) `H → H` blocks annihilate the Schmidt data, and the off-diagonal
blocks carry the extremal equations. -/
theorem block_equations (T : ι → κ → Matrix n n ℂ) (X : κ → n → ℂ) (Y : ι → n → ℂ) (C : ℂ)
    (P : Matrix n n ℂ) (hPX : ∀ j, P *ᵥ X j = X j) (hPY : ∀ i, P *ᵥ Y i = 0)
    (hR : ∀ i, ∑ j, T i j *ᵥ X j = C • Y i)
    (hR' : ∀ j, ∑ i, (T i j)ᴴ *ᵥ Y i = C • X j) :
    (∀ i, ∑ j, P *ᵥ (T i j *ᵥ X j) = 0) ∧
    (∀ i, ∑ j, (1 - P) *ᵥ (T i j *ᵥ X j) = C • Y i) ∧
    (∀ j, ∑ i, (1 - P) *ᵥ ((T i j)ᴴ *ᵥ Y i) = 0) ∧
    (∀ j, ∑ i, P *ᵥ ((T i j)ᴴ *ᵥ Y i) = C • X j) := by
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · rw [← mulVec_sum, hR i, mulVec_smul, hPY, smul_zero]
  · rw [← mulVec_sum, hR i, sub_mulVec, one_mulVec, mulVec_smul, hPY, smul_zero, sub_zero]
  · rw [← mulVec_sum, hR' j, sub_mulVec, one_mulVec, mulVec_smul, hPX, sub_self]
  · rw [← mulVec_sum, hR' j, mulVec_smul, hPX]

end Blocks

section Balance

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]

/-- Real part of the Hermitian form, `Re ⟨a, b⟩`. -/
def reInner (a b : n → ℂ) : ℝ := (star a ⬝ᵥ b).re

theorem sqn_add (a b : n → ℂ) : sqn (a + b) = sqn a + sqn b + 2 * reInner a b := by
  have h : (star b ⬝ᵥ a).re = (star a ⬝ᵥ b).re := by
    rw [star_dotProduct, Complex.star_def, Complex.conj_re]
  simp only [sqn, reInner, star_add, add_dotProduct, dotProduct_add, Complex.add_re, h]
  ring

theorem sqn_smul_sub (t : ℝ) (a b : n → ℂ) :
    sqn ((t : ℂ) • a - b) = t ^ 2 * sqn a - 2 * t * reInner a b + sqn b := by
  have h : (star b ⬝ᵥ a).re = (star a ⬝ᵥ b).re := by
    rw [star_dotProduct, Complex.star_def, Complex.conj_re]
  have hs : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  simp only [sqn, reInner, star_sub, star_smul, hs, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, h]
  ring

/-- Cauchy–Schwarz for families: `(Σ Re ⟨a_i, b_i⟩)² ≤ (Σ ‖a_i‖²)(Σ ‖b_i‖²)`. -/
theorem sum_reInner_sq_le (a b : ι → n → ℂ) :
    (∑ i, reInner (a i) (b i)) ^ 2 ≤ (∑ i, sqn (a i)) * (∑ i, sqn (b i)) := by
  set α := ∑ i, sqn (a i)
  set β := ∑ i, sqn (b i)
  set γ := ∑ i, reInner (a i) (b i)
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * α - 2 * t * γ + β := by
    intro t
    have : t ^ 2 * α - 2 * t * γ + β = ∑ i, sqn ((t : ℂ) • a i - b i) := by
      simp only [sqn_smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        α, β, γ]
    rw [this]
    exact Finset.sum_nonneg fun i _ => sqn_nonneg _
  have hα : 0 ≤ α := Finset.sum_nonneg fun i _ => sqn_nonneg _
  rcases hα.lt_or_eq with hα | hα
  · have h := hq (γ / α)
    have : (γ / α) ^ 2 * α - 2 * (γ / α) * γ + β = β - γ ^ 2 / α := by
      field_simp; ring
    rw [this] at h
    have h2 : γ ^ 2 / α ≤ β := by linarith
    rwa [div_le_iff₀ hα, mul_comm] at h2
  · have hγ : γ = 0 := by
      by_contra hne
      have := hq ((β + 1) / (2 * γ))
      rw [← hα] at this
      have e : ((β + 1) / (2 * γ)) ^ 2 * 0 - 2 * ((β + 1) / (2 * γ)) * γ + β = -1 := by
        field_simp; ring
      linarith
    rw [hγ, ← hα]; simp

/-- **Schmidt balance from the column bound.** Let `Σ_j T_ij u_j = C v_i` (`j ∈ {0, 1}`) with
`‖x‖² = Σ_j ‖u_j‖² = 1`, `‖y‖² = Σ_i ‖v_i‖² = 1`, and suppose each column satisfies
`Σ_i ‖T_ij h‖² ≤ 4 ‖h‖²` (hypothesis `hcol`: [ACV, Theorem 1.5] for the column `F e_j`,
`‖F e_j‖_{W(A)} ≤ 1`). If `C ≥ 2`, then `(C² − 4)² ≤ 64 ‖u_0‖² ‖u_1‖²`. -/
theorem schmidt_balance_of_column_bound (T : ι → Fin 2 → Matrix n n ℂ) (X : Fin 2 → n → ℂ)
    (Y : ι → n → ℂ) (C : ℝ) (hC : 2 ≤ C)
    (hR : ∀ i, ∑ j, T i j *ᵥ X j = (C : ℂ) • Y i)
    (hcol : ∀ j (h : n → ℂ), ∑ i, sqn (T i j *ᵥ h) ≤ 4 * sqn h)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1) :
    (C ^ 2 - 4) ^ 2 ≤ 64 * (sqn (X 0) * sqn (X 1)) := by
  set a : ι → n → ℂ := fun i => T i 0 *ᵥ X 0
  set b : ι → n → ℂ := fun i => T i 1 *ᵥ X 1
  have hsum : C ^ 2 = ∑ i, sqn (a i) + ∑ i, sqn (b i) + 2 * ∑ i, reInner (a i) (b i) := by
    have : C ^ 2 = ∑ i, sqn ((C : ℂ) • Y i) := by
      rw [sum_sqn_smul_ofReal C Y Finset.univ, hY1, mul_one]
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hR i, Fin.sum_univ_two, sqn_add]
  have ha := hcol 0 (X 0)
  have hb := hcol 1 (X 1)
  have hX := hX1
  rw [Fin.sum_univ_two] at hX
  have hcs := sum_reInner_sq_le a b
  have hα : 0 ≤ ∑ i, sqn (a i) := Finset.sum_nonneg fun i _ => sqn_nonneg _
  have hβ : 0 ≤ ∑ i, sqn (b i) := Finset.sum_nonneg fun i _ => sqn_nonneg _
  have h0 := sqn_nonneg (X 0)
  have h1 := sqn_nonneg (X 1)
  set γ := ∑ i, reInner (a i) (b i)
  have hle : C ^ 2 - 4 ≤ 2 * γ := by linarith
  have hC2 : 0 ≤ C ^ 2 - 4 := by nlinarith
  have hγ2 : γ ^ 2 ≤ 16 * (sqn (X 0) * sqn (X 1)) := by
    calc γ ^ 2 ≤ (∑ i, sqn (a i)) * (∑ i, sqn (b i)) := hcs
      _ ≤ (4 * sqn (X 0)) * (4 * sqn (X 1)) := mul_le_mul ha hb hβ (by linarith)
      _ = 16 * (sqn (X 0) * sqn (X 1)) := by ring
  nlinarith

/-- With the column bound, `C² ≤ 8`, i.e. `C ≤ 2√2`. -/
theorem sq_le_eight_of_column_bound (T : ι → Fin 2 → Matrix n n ℂ) (X : Fin 2 → n → ℂ)
    (Y : ι → n → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hR : ∀ i, ∑ j, T i j *ᵥ X j = (C : ℂ) • Y i)
    (hcol : ∀ j (h : n → ℂ), ∑ i, sqn (T i j *ᵥ h) ≤ 4 * sqn h)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1) : C ^ 2 ≤ 8 := by
  rcases le_or_gt 2 C with hC | hC
  · have hb := schmidt_balance_of_column_bound T X Y C hC hR hcol hX1 hY1
    have hX := hX1
    rw [Fin.sum_univ_two] at hX
    have h0 := sqn_nonneg (X 0)
    have h1 := sqn_nonneg (X 1)
    have hp : sqn (X 0) * sqn (X 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (sqn (X 0) - sqn (X 1))]
    nlinarith
  · nlinarith

/-- **Both input Schmidt weights are positive when `C > 2`**, quantitatively
`(C² − 4)² / 64 ≤ ‖u_0‖² ‖u_1‖²`. -/
theorem schmidt_weights_pos_of_column_bound (T : ι → Fin 2 → Matrix n n ℂ) (X : Fin 2 → n → ℂ)
    (Y : ι → n → ℂ) (C : ℝ) (hC : 2 < C)
    (hR : ∀ i, ∑ j, T i j *ᵥ X j = (C : ℂ) • Y i)
    (hcol : ∀ j (h : n → ℂ), ∑ i, sqn (T i j *ᵥ h) ≤ 4 * sqn h)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1) :
    0 < sqn (X 0) ∧ 0 < sqn (X 1) := by
  have hb := schmidt_balance_of_column_bound T X Y C hC.le hR hcol hX1 hY1
  have hpos : 0 < (C ^ 2 - 4) ^ 2 := by
    have : 0 < C ^ 2 - 4 := by nlinarith
    positivity
  have hprod : 0 < sqn (X 0) * sqn (X 1) := by linarith
  have h0 := sqn_nonneg (X 0)
  have h1 := sqn_nonneg (X 1)
  constructor
  · rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
  · rcases h1.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)

/-- **Row version.** If `Σ_i T_ijᴴ v_i = C u_j` (`i ∈ {0, 1}`) and each row satisfies
`Σ_j ‖T_ijᴴ h‖² ≤ 4 ‖h‖²` (hypothesis `hrow`: [ACV, Theorem 1.5] for the row `e_iᵀ F`), then
`(C² − 4)² ≤ 64 ‖v_0‖² ‖v_1‖²` for `C ≥ 2`. -/
theorem schmidt_balance_of_row_bound {κ : Type*} [Fintype κ] (T : Fin 2 → κ → Matrix n n ℂ)
    (X : κ → n → ℂ) (Y : Fin 2 → n → ℂ) (C : ℝ) (hC : 2 ≤ C)
    (hR' : ∀ j, ∑ i, (T i j)ᴴ *ᵥ Y i = (C : ℂ) • X j)
    (hrow : ∀ i (h : n → ℂ), ∑ j, sqn ((T i j)ᴴ *ᵥ h) ≤ 4 * sqn h)
    (hX1 : ∑ j, sqn (X j) = 1) (hY1 : ∑ i, sqn (Y i) = 1) :
    (C ^ 2 - 4) ^ 2 ≤ 64 * (sqn (Y 0) * sqn (Y 1)) :=
  schmidt_balance_of_column_bound (fun j i => (T i j)ᴴ) Y X C hC hR' hrow hY1 hX1

end Balance

section Example

/-- The nilpotent shift `S e_k = e_{k+1}` on `ℂ⁴`. -/
def shift4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- The polynomial entries of `F(z) = [[z², z], [z³, z²]] = (z, z²)ᵀ (z, 1)`. -/
noncomputable def examplePoly : Fin 2 → Fin 2 → ℂ[X] :=
  ![![X ^ 2, X], ![X ^ 3, X ^ 2]]

/-- Input Schmidt rows `e₀, e₁` (spanning `Ξ`). -/
def exampleX : Matrix (Fin 2) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0]

/-- Output Schmidt rows `e₂, e₃` (spanning `H = Ξ^⊥`). -/
def exampleY : Matrix (Fin 2) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1]

theorem shift4_sq : shift4 ^ 2 = !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0] := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [shift4, Matrix.mul_apply, Fin.sum_univ_four]

theorem shift4_cube : shift4 ^ 3 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  rw [pow_succ, shift4_sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [shift4, Matrix.mul_apply, Fin.sum_univ_four]

theorem example_aeval :
    (fun i j => aeval shift4 (examplePoly i j)) =
      ![![shift4 ^ 2, shift4], ![shift4 ^ 3, shift4 ^ 2]] := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [examplePoly]

/-- **The algebraic `2 × 2` conditions are consistent.** For `A = S`, `F(z) = [[z², z], [z³, z²]]`,
`u_j = e_j`, `v_i = e_{i+2}` and `C = 2`, the extremal equations hold, `Ξ ⊥ H`, and both Schmidt
ranks equal two. -/
theorem two_two_configuration_consistent :
    (∀ i, ∑ j, aeval shift4 (examplePoly i j) *ᵥ exampleX j = ((2 : ℝ) : ℂ) • exampleY i) ∧
    (∀ j, ∑ i, (aeval shift4 (examplePoly i j))ᴴ *ᵥ exampleY i =
      ((2 : ℝ) : ℂ) • exampleX j) ∧
    exampleX * exampleYᴴ = 0 ∧ exampleX.rank = 2 ∧ exampleY.rank = 2 := by
  have hA : ∀ i j, aeval shift4 (examplePoly i j) =
      ![![shift4 ^ 2, shift4], ![shift4 ^ 3, shift4 ^ 2]] i j := fun i j =>
    congrFun (congrFun example_aeval i) j
  simp only [hA, shift4_sq, shift4_cube]
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> ext k <;> fin_cases k <;>
      simp [Fin.sum_univ_two, shift4, exampleX, exampleY, mulVec,
        dotProduct, Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;> ext k <;> fin_cases k <;>
      simp [Fin.sum_univ_two, shift4, exampleX, exampleY, mulVec,
        dotProduct, Fin.sum_univ_four, conjTranspose_apply] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [exampleX, exampleY, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [← rank_self_mul_conjTranspose]
    have : exampleX * exampleXᴴ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleX, Matrix.mul_apply, Fin.sum_univ_four]
    rw [this, rank_one, Fintype.card_fin]
  · rw [← rank_self_mul_conjTranspose]
    have : exampleY * exampleYᴴ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleY, Matrix.mul_apply, Fin.sum_univ_four]
    rw [this, rank_one, Fintype.card_fin]

/-- Consequently the conclusions of `two_two_extremal_structure` hold for this configuration;
the structural obstruction is not contradictory. -/
theorem two_two_structure_of_example :
    (∀ (ω : Fin 4 → ℂ) (μ : ℂ), ω ᵥ* shift4 = μ • ω → exampleX *ᵥ ω = 0 → ω = 0) ∧
    (∀ (w : Fin 4 → ℂ) (μ : ℂ), shift4 *ᵥ w = μ • w → exampleY *ᵥ star w = 0 → w = 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := two_two_configuration_consistent
  have := two_two_extremal_structure shift4 examplePoly exampleX exampleY 2 (by norm_num)
    h1 h2 h3 h4 h5
  exact ⟨this.1, this.2.1⟩

end Example

end OperatorTheoryNotes.CompleteCrouzeixTwoTwoExclusion
