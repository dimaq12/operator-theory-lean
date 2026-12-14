import Mathlib
import OperatorTheoryNotes.SmallKreissAndSimilarity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-!
# Similarity, Kreiss-type bounds and polydisc von Neumann inequalities

Elementary results on power bounds of operators similar to contractions, resolvent lower bounds,
and von Neumann's inequality for several commuting contractions.

## Main results

Conjugation and power bounds:

* `conj_pow`, `norm_conj_pow_le`, `conj_norm_le`: in a normed ring, if `A = M C M⁻¹`, then
  `A ^ n = M C ^ n M⁻¹`, and `‖C ^ n‖ ≤ 1` implies `‖A ^ n‖ ≤ ‖M‖ · ‖M⁻¹‖`.
* `sup_pow_norm_le_cond`, `kreiss_diagonal_basis_bound`: if `A = S D S⁻¹` with `S` a continuous
  linear equivalence and `D` power-contractive, then `‖A ^ n‖ ≤ ‖S‖ · ‖S⁻¹‖` for all `n`
  (the elementary bound by the condition number `‖S‖·‖S⁻¹‖`; it does not address Nikolski's
  dimension-dependent question).
* `scalar_diagonal_power_bounded`: `c • 1` with `‖c‖ ≤ 1` is power-contractive.
* `cayley_pow_le_cond`, `yosida_norm_le_cond`: an operator similar to a contraction via `M` has
  all powers bounded by `‖M‖ · ‖M⁻¹‖`.
* `cayley_conj`: the Cayley transform `(L + 1)(L - 1)⁻¹` commutes with conjugation by a unit.

Resolvent and spectral lower bounds:

* `nilpotent_resolvent_lower_bound`: for nilpotent `N` with nontrivial kernel and `λ ≠ 0`, every
  left inverse of `λ - N` has norm at least `1 / ‖λ‖`.
* `semigroup_norm_ge_of_eigenvalue`, `semigroup_norm_ge_exp_neg_alpha`: an eigenvalue
  `e^{tλ}` of `S` forces `‖S‖ ≥ e^{t Re λ}`.

Kreiss condition and the gap to power boundedness:

* `one_sub_mul_tsum_pow`, `kreiss_resolvent_of_power_bounded`: if `‖A ^ n‖ ≤ M` for all `n`, then
  `‖(z - A)⁻¹‖ ≤ M / (‖z‖ - 1)` for `‖z‖ > 1`, i.e. the Kreiss constant is at most the power
  bound (easy half of the Kreiss matrix theorem).
* `square_zero_resolvent`, `square_zero_kreiss_bound`, `square_zero_kreiss_gap`,
  `square_zero_ratio_gt`, `two_by_two_power_vs_kreiss`: for `A² = 0` the Kreiss constant is at
  most `1 + ‖A‖/4` while the power bound is at least `‖A‖`; realized by `a E₂₁` on `ℂ²`, so the
  best constant `C₂` in `sup ‖A ^ n‖ ≤ C₂ K(A)` for `2 × 2` matrices is at least `4`.
* `nilpotent_resolvent_formula`: the finite Neumann series inverse of `λ - N` for nilpotent `N`.
* `not_similar_to_contraction_of_unbounded_powers`, `kreiss_of_similar_contraction`.
* `norm_pow_apply_sub_le`, `resolvent_lower_bound_of_power_lower_bound`: for a contraction `T`
  with `‖T ^ n x‖ ≥ m ‖x‖`, one has `‖(μ - T) x‖ ≥ m (1 - ‖μ‖) ‖x‖` for `‖μ‖ < 1` (discrete
  analogue of the known implication (ii) ⇒ (i) in OPSO Problem 26).

Status of the related open problems (not claimed here): the Kreiss–Spijker bound
`sup ‖A ^ n‖ ≤ e N K(A)` (Spijker 1991) is not formalized; Nikolski's question on sublinear
(in `N`) Kreiss-type bounds for restricted classes, OPSO Problems 15, 26 and 28(ii) in general,
and boundedness of the von Neumann constant for three commuting contractions remain OPEN.

Von Neumann's inequality for several contractions:

* `norm_sum_smul_contractions_le`, `abs_linear_le_on_polydisc`, `linear_polydisc_sup_attained`,
  `degree_one_von_neumann_sharp`: for linear polynomials von Neumann's inequality holds with
  constant `1` for any number of contractions, and the polydisc supremum is attained.
* `crabb_davie_three_contractions_break_von_neumann`: the Crabb–Davie example of three commuting
  contractions `T₁, T₂, T₃` on `ℂ⁸` and the polynomial `p(z) = z₁z₂z₃ - z₁³ - z₂³ - z₃³` with
  `‖p(T₁, T₂, T₃)‖ ≥ 4 > 199/50 ≥ sup_{𝔻̄³} |p|`, so von Neumann's inequality fails for three
  commuting contractions.

## References

* K. R. Madou et al. (eds.), *Open problems in one-parameter operator semigroups theory*,
  arXiv:2410.00416.
* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT 31 (1991), 551–555.
* N. Nikolski, *Operators, functions, and systems: an easy reading*, Vol. 2, AMS, 2002.

* M. J. Crabb, A. M. Davie, *von Neumann's inequality for Hilbert space operators*,
  Bull. London Math. Soc. 7 (1975), 49–50.
-/

namespace OperatorTheoryNotes
namespace SimilarityKreissAndPolydisk

open scoped BigOperators
open Finset

/-! ## Conjugation core -/

section Conjugation

variable {R : Type*} [NormedRing R]

/-- Powers of a conjugate: `(M C M⁻¹) ^ n = M C ^ n M⁻¹`. -/
theorem conj_pow (M Minv C : R) (hR : M * Minv = 1) (hL : Minv * M = 1) (n : ℕ) :
    (M * C * Minv) ^ n = M * C ^ n * Minv := by
  induction n with
  | zero => simp [hR]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      have h : M * C ^ k * Minv * (M * C * Minv)
          = M * C ^ k * (Minv * M) * C * Minv := by noncomm_ring
      rw [h, hL]
      noncomm_ring

/-- If `A = M C M⁻¹` and `‖C ^ n‖ ≤ 1`, then `‖A ^ n‖ ≤ ‖M‖ · ‖M⁻¹‖`. -/
theorem norm_conj_pow_le (M Minv C : R) (hR : M * Minv = 1) (hL : Minv * M = 1)
    (n : ℕ) (hC : ‖C ^ n‖ ≤ 1) :
    ‖(M * C * Minv) ^ n‖ ≤ ‖M‖ * ‖Minv‖ := by
  rw [conj_pow M Minv C hR hL n]
  calc ‖M * C ^ n * Minv‖
      ≤ ‖M * C ^ n‖ * ‖Minv‖ := norm_mul_le _ _
    _ ≤ (‖M‖ * ‖C ^ n‖) * ‖Minv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖M‖ * 1) * ‖Minv‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) (norm_nonneg _)
    _ = ‖M‖ * ‖Minv‖ := by rw [mul_one]

/-- Single-operator (Yosida / norm) version of the conjugation bound. -/
theorem conj_norm_le (M Minv C : R) (hR : M * Minv = 1) (hL : Minv * M = 1)
    (hC : ‖C‖ ≤ 1) :
    ‖M * C * Minv‖ ≤ ‖M‖ * ‖Minv‖ := by
  have h := norm_conj_pow_le M Minv C hR hL 1 (by simpa using hC)
  simpa using h

end Conjugation

/-! ## Nikolski's conjecture: the diagonalizable / basis case -/

section Nikolski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two inverse identities for a continuous linear equivalence, as ring identities in
`E →L[ℂ] E`. -/
theorem equiv_mul_symm (e : E ≃L[ℂ] E) :
    (e : E →L[ℂ] E) * (e.symm : E →L[ℂ] E) = 1 := by
  ext x; simp

theorem symm_mul_equiv (e : E ≃L[ℂ] E) :
    (e.symm : E →L[ℂ] E) * (e : E →L[ℂ] E) = 1 := by
  ext x; simp

/-- Conjugating a power-contractive operator by a continuous linear equivalence keeps all
powers bounded by the condition number `‖S‖ · ‖S⁻¹‖`. -/
theorem sup_pow_norm_le_cond (e : E ≃L[ℂ] E) (C : E →L[ℂ] E)
    (hC : ∀ n, ‖C ^ n‖ ≤ 1) (n : ℕ) :
    ‖((e : E →L[ℂ] E) * C * (e.symm : E →L[ℂ] E)) ^ n‖
      ≤ ‖(e : E →L[ℂ] E)‖ * ‖(e.symm : E →L[ℂ] E)‖ :=
  norm_conj_pow_le _ _ _ (equiv_mul_symm e) (symm_mul_equiv e) n (hC n)

/-- Diagonalizable case of Kreiss-type power bounds: if `A = S D S⁻¹` with `S` boundedly
invertible and `D` power-contractive (e.g. diagonal with eigenvalues in the closed unit disc), then
`‖A ^ n‖ ≤ ‖S‖ · ‖S⁻¹‖` for all `n`, independently of the dimension. -/
theorem kreiss_diagonal_basis_bound (S : E ≃L[ℂ] E) (D A : E →L[ℂ] E)
    (hD : ∀ n, ‖D ^ n‖ ≤ 1)
    (hA : A = (S : E →L[ℂ] E) * D * (S.symm : E →L[ℂ] E)) (n : ℕ) :
    ‖A ^ n‖ ≤ ‖(S : E →L[ℂ] E)‖ * ‖(S.symm : E →L[ℂ] E)‖ := by
  subst hA; exact sup_pow_norm_le_cond S D hD n

/-- A scalar diagonal block `c • 1` with `‖c‖ ≤ 1` is power-contractive: realizes the
hypothesis of `kreiss_diagonal_basis_bound`. -/
theorem scalar_diagonal_power_bounded (c : ℂ) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ‖(c • (1 : E →L[ℂ] E)) ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
      simp only [pow_zero]
      simpa [ContinuousLinearMap.one_def] using
        (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
  | succ k ih =>
      rw [pow_succ]
      calc ‖(c • (1 : E →L[ℂ] E)) ^ k * (c • (1 : E →L[ℂ] E))‖
          ≤ ‖(c • (1 : E →L[ℂ] E)) ^ k‖ * ‖c • (1 : E →L[ℂ] E)‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
              refine mul_le_mul ih ?_ (norm_nonneg _) (by norm_num)
              calc ‖c • (1 : E →L[ℂ] E)‖ = ‖c‖ * ‖(1 : E →L[ℂ] E)‖ := by rw [norm_smul]
                _ ≤ ‖c‖ * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                      simpa [ContinuousLinearMap.one_def] using
                        (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
                _ ≤ 1 := by rw [mul_one]; exact hc
        _ = 1 := by rw [mul_one]

end Nikolski

/-! ## OPSO Problem 28(ii): similarity to a contraction semigroup -/

section OPSO28

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Powers of a contraction stay `≤ 1`. -/
theorem norm_pow_le_one_of_norm_le_one (V : E →L[ℂ] E) (hV : ‖V‖ ≤ 1) (n : ℕ) :
    ‖V ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
      simp only [pow_zero]
      simpa [ContinuousLinearMap.one_def] using
        (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
  | succ k ih =>
      rw [pow_succ]
      calc ‖V ^ k * V‖ ≤ ‖V ^ k‖ * ‖V‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih hV (norm_nonneg _) (by norm_num)
        _ = 1 := by rw [mul_one]

/-- If `A = M V M⁻¹` with `M` boundedly invertible and `‖V‖ ≤ 1`, then
`‖A ^ n‖ ≤ ‖M‖ · ‖M⁻¹‖` for all `n` (e.g. for the cogenerator of a semigroup similar to a
contraction semigroup). -/
theorem cayley_pow_le_cond (M : E ≃L[ℂ] E) (V A : E →L[ℂ] E) (hV : ‖V‖ ≤ 1)
    (hA : A = (M : E →L[ℂ] E) * V * (M.symm : E →L[ℂ] E)) (n : ℕ) :
    ‖A ^ n‖ ≤ ‖(M : E →L[ℂ] E)‖ * ‖(M.symm : E →L[ℂ] E)‖ := by
  subst hA
  exact sup_pow_norm_le_cond M V (norm_pow_le_one_of_norm_le_one V hV) n

/-- A conjugate `M V M⁻¹` of a contraction `V` has norm at most `‖M‖ · ‖M⁻¹‖`. -/
theorem yosida_norm_le_cond (M : E ≃L[ℂ] E) (V : E →L[ℂ] E) (hV : ‖V‖ ≤ 1) :
    ‖(M : E →L[ℂ] E) * V * (M.symm : E →L[ℂ] E)‖
      ≤ ‖(M : E →L[ℂ] E)‖ * ‖(M.symm : E →L[ℂ] E)‖ :=
  conj_norm_le _ _ _ (equiv_mul_symm M) (symm_mul_equiv M) hV

end OPSO28

/-! ## Resolvent lower bounds vs semigroup vanishing (nilpotent model)

This nilpotent model illustrates resolvent versus semigroup lower bounds; it is not OPSO Problem 26
itself, which concerns contraction semigroups (see the section on the discrete analogue below). -/

section OPSO26

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Resolvent lower bound for a nilpotent operator.  For a
nilpotent `N` (`N ^ τ = 0`) with a kernel vector `v ≠ 0` and `λ ≠ 0`, any left inverse `U` of
`λ • 1 − N` (the resolvent `(λ − N)⁻¹`) has `‖U‖ ≥ 1/‖λ‖ > 0`.  The discrete semigroup
`{N ^ k}` vanishes for `k ≥ τ`, yet the resolvent stays bounded below. -/
theorem nilpotent_resolvent_lower_bound (N U : E →L[ℂ] E) (lam : ℂ) (hlam : lam ≠ 0)
    (v : E) (hv : v ≠ 0) (hNv : N v = 0)
    (τ : ℕ) (hNil : N ^ τ = 0)
    (hU : U * (lam • (1 : E →L[ℂ] E) - N) = 1) :
    1 / ‖lam‖ ≤ ‖U‖ := by
  -- `U (λ • v) = v`
  have key : lam • U v = v := by
    have happ : U ((lam • (1 : E →L[ℂ] E) - N) v) = v := by
      have := congrArg (fun T : E →L[ℂ] E => T v) hU
      simpa [ContinuousLinearMap.mul_apply] using this
    have hval : (lam • (1 : E →L[ℂ] E) - N) v = lam • v := by
      simp [hNv]
    rw [hval] at happ
    rw [map_smul] at happ
    exact happ
  have hlampos : 0 < ‖lam‖ := by
    simpa [norm_pos_iff] using hlam
  have hvpos : 0 < ‖v‖ := by simpa [norm_pos_iff] using hv
  -- `‖v‖ = ‖λ‖ · ‖U v‖ ≤ ‖λ‖ · ‖U‖ · ‖v‖`
  have h1 : ‖v‖ = ‖lam‖ * ‖U v‖ := by
    conv_lhs => rw [← key]
    rw [norm_smul]
  have h2 : ‖U v‖ ≤ ‖U‖ * ‖v‖ := U.le_opNorm v
  have h3 : ‖v‖ ≤ (‖lam‖ * ‖U‖) * ‖v‖ := by
    calc ‖v‖ = ‖lam‖ * ‖U v‖ := h1
      _ ≤ ‖lam‖ * (‖U‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 hlampos.le
      _ = (‖lam‖ * ‖U‖) * ‖v‖ := by ring
  have h5 : (1 : ℝ) ≤ ‖lam‖ * ‖U‖ := le_of_mul_le_mul_right (by simpa using h3) hvpos
  rw [div_le_iff₀ hlampos]
  linarith [mul_comm ‖lam‖ ‖U‖]

/-- Spectral lower bound.  If `S` carries an eigenvector `x ≠ 0` with
`S x = e^{t λ} • x`, then `‖S t‖ ≥ e^{t · Re λ}`: the semigroup norm is bounded below by the
spectral growth rate. -/
theorem semigroup_norm_ge_of_eigenvalue (S : E →L[ℂ] E) (x : E) (hx : x ≠ 0)
    (lam : ℂ) (t : ℝ) (hS : S x = Complex.exp ((t : ℂ) * lam) • x) :
    Real.exp (t * lam.re) ≤ ‖S‖ := by
  have hxpos : 0 < ‖x‖ := by simpa [norm_pos_iff] using hx
  have hnorm : ‖S x‖ = Real.exp (t * lam.re) * ‖x‖ := by
    rw [hS, norm_smul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have hle : ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
  rw [hnorm] at hle
  exact le_of_mul_le_mul_right hle hxpos

/-- Corollary: an eigenvalue with `Re λ ≥ −α` and `t ≥ 0` forces `‖S t‖ ≥ e^{−α t}`. -/
theorem semigroup_norm_ge_exp_neg_alpha (S : E →L[ℂ] E) (x : E) (hx : x ≠ 0)
    (lam : ℂ) (t α : ℝ) (ht : 0 ≤ t) (hα : -α ≤ lam.re)
    (hS : S x = Complex.exp ((t : ℂ) * lam) • x) :
    Real.exp (-α * t) ≤ ‖S‖ := by
  refine le_trans ?_ (semigroup_norm_ge_of_eigenvalue S x hx lam t hS)
  rw [Real.exp_le_exp]
  nlinarith

end OPSO26

/-! ## Three-contraction von Neumann probe: degree-1 exact constant -/

section VonNeumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For any contractions `T_j`
(`‖T_j‖ ≤ 1`) on a Hilbert space and any coefficients `c_j`,
`‖∑_j c_j • T_j‖ ≤ ∑_j |c_j|`. -/
theorem norm_sum_smul_contractions_le {d : ℕ} (c : Fin d → ℂ) (T : Fin d → (E →L[ℂ] E))
    (hT : ∀ j, ‖T j‖ ≤ 1) :
    ‖∑ j, c j • T j‖ ≤ ∑ j, ‖c j‖ := by
  calc ‖∑ j, c j • T j‖ ≤ ∑ j, ‖c j • T j‖ := norm_sum_le _ _
    _ = ∑ j, ‖c j‖ * ‖T j‖ := by simp [norm_smul]
    _ ≤ ∑ j, ‖c j‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_of_le_one_right (norm_nonneg _) (hT j)

/-- On the closed polydisc `𝔻̄^d`
(`‖z_j‖ ≤ 1`), `|∑_j c_j z_j| ≤ ∑_j |c_j|`. -/
theorem abs_linear_le_on_polydisc {d : ℕ} (c z : Fin d → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖∑ j, c j * z j‖ ≤ ∑ j, ‖c j‖ := by
  calc ‖∑ j, c j * z j‖ ≤ ∑ j, ‖c j * z j‖ := norm_sum_le _ _
    _ = ∑ j, ‖c j‖ * ‖z j‖ := by simp
    _ ≤ ∑ j, ‖c j‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_of_le_one_right (norm_nonneg _) (hz j)

/-- The value `∑_j |c_j|` is attained at a torus point
of `𝔻̄^d`, so the sup-norm of `p(z) = ∑_j c_j z_j` on `𝔻̄^d` equals `∑_j |c_j|`. -/
theorem linear_polydisc_sup_attained {d : ℕ} (c : Fin d → ℂ) :
    ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ 1) ∧ (∑ j, c j * z j) = ((∑ j, ‖c j‖ : ℝ) : ℂ) := by
  refine ⟨fun j => if c j = 0 then 0 else (starRingEnd ℂ) (c j) / (‖c j‖ : ℂ), ?_, ?_⟩
  · intro j
    by_cases h : c j = 0
    · simp [h]
    · have hcj : (‖c j‖ : ℝ) ≠ 0 := by
        simpa [norm_ne_zero_iff] using h
      simp only [h, if_false, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_norm]
      rw [div_self]
      simpa using h
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : c j = 0
    · simp [h]
    · have hcj : (‖c j‖ : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_ne_zero, norm_ne_zero_iff] using h
      simp only [h, if_false]
      rw [mul_div_assoc', Complex.mul_conj]
      rw [Complex.normSq_eq_norm_sq]
      push_cast
      field_simp

/-- Von Neumann's inequality for linear polynomials, with constant `1` for every `d`.
For contractions `T_1, …, T_d` and `p(z) = ∑_j c_j z_j`,
`‖p(T)‖ = ‖∑_j c_j T_j‖ ≤ ∑_j |c_j| = ‖p‖_{∞, 𝔻̄^d}`, and the right-hand sup is attained, so the
constant `1` is sharp. -/
theorem degree_one_von_neumann_sharp {d : ℕ} (c : Fin d → ℂ) (T : Fin d → (E →L[ℂ] E))
    (hT : ∀ j, ‖T j‖ ≤ 1) :
    ‖∑ j, c j • T j‖ ≤ ∑ j, ‖c j‖ ∧
      ∃ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ 1) ∧ (∑ j, c j * z j) = ((∑ j, ‖c j‖ : ℝ) : ℂ) :=
  ⟨norm_sum_smul_contractions_le c T hT, linear_polydisc_sup_attained c⟩

end VonNeumann

/-! ## Cayley transform and conjugation -/

section CayleyConj

variable {R : Type*} [Ring R]

/-- The Cayley transform `(L + 1)(L - 1)⁻¹` commutes with conjugation by a unit. -/
theorem cayley_conj (M : Rˣ) (L : R) (hL : IsUnit (L - 1)) :
    (↑M * L * ↑M⁻¹ + 1) * Ring.inverse (↑M * L * ↑M⁻¹ - 1)
      = ↑M * ((L + 1) * Ring.inverse (L - 1)) * ↑M⁻¹ := by
  obtain ⟨u, hu⟩ := hL
  have h1 : (↑M * L * ↑M⁻¹ - 1 : R) = ↑(M * u * M⁻¹) := by
    simp only [Units.val_mul, hu, mul_sub, sub_mul, mul_one, Units.mul_inv]
  have h2 : (↑M * L * ↑M⁻¹ + 1 : R) = ↑M * (L + 1) * ↑M⁻¹ := by
    simp only [mul_add, add_mul, mul_one, Units.mul_inv]
  rw [h1, Ring.inverse_unit, h2, ← hu, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end CayleyConj

/-! ## The Crabb–Davie example -/

section CrabbDavie

open WithLp

/-- Coordinate map underlying the first Crabb–Davie contraction. -/
noncomputable def crabbDavieLin₁ : EuclideanSpace ℂ (Fin 8) →ₗ[ℂ] EuclideanSpace ℂ (Fin 8) where
  toFun x := toLp 2 ![0, x 0, 0, 0, -x 1, x 3, x 2, x 4]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp

/-- Coordinate map underlying the second Crabb–Davie contraction. -/
noncomputable def crabbDavieLin₂ : EuclideanSpace ℂ (Fin 8) →ₗ[ℂ] EuclideanSpace ℂ (Fin 8) where
  toFun x := toLp 2 ![0, 0, x 0, 0, x 3, -x 2, x 1, x 5]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp

/-- Coordinate map underlying the third Crabb–Davie contraction. -/
noncomputable def crabbDavieLin₃ : EuclideanSpace ℂ (Fin 8) →ₗ[ℂ] EuclideanSpace ℂ (Fin 8) where
  toFun x := toLp 2 ![0, 0, 0, x 0, x 2, x 1, -x 3, x 6]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp

/-- The first Crabb–Davie operator on `ℂ⁸` (basis `e₀, f₁, f₂, f₃, g₁, g₂, g₃, h`). -/
noncomputable def crabbDavie₁ : EuclideanSpace ℂ (Fin 8) →L[ℂ] EuclideanSpace ℂ (Fin 8) :=
  LinearMap.toContinuousLinearMap crabbDavieLin₁

/-- The second Crabb–Davie operator. -/
noncomputable def crabbDavie₂ : EuclideanSpace ℂ (Fin 8) →L[ℂ] EuclideanSpace ℂ (Fin 8) :=
  LinearMap.toContinuousLinearMap crabbDavieLin₂

/-- The third Crabb–Davie operator. -/
noncomputable def crabbDavie₃ : EuclideanSpace ℂ (Fin 8) →L[ℂ] EuclideanSpace ℂ (Fin 8) :=
  LinearMap.toContinuousLinearMap crabbDavieLin₃

theorem crabbDavie₁_apply (x : EuclideanSpace ℂ (Fin 8)) :
    crabbDavie₁ x = toLp 2 ![0, x 0, 0, 0, -x 1, x 3, x 2, x 4] := rfl

theorem crabbDavie₂_apply (x : EuclideanSpace ℂ (Fin 8)) :
    crabbDavie₂ x = toLp 2 ![0, 0, x 0, 0, x 3, -x 2, x 1, x 5] := rfl

theorem crabbDavie₃_apply (x : EuclideanSpace ℂ (Fin 8)) :
    crabbDavie₃ x = toLp 2 ![0, 0, 0, x 0, x 2, x 1, -x 3, x 6] := rfl

/-- An operator whose output coordinates are, up to sign, five distinct input coordinates
is a contraction. -/
private theorem norm_le_one_of_sq_le (T : EuclideanSpace ℂ (Fin 8) →L[ℂ] EuclideanSpace ℂ (Fin 8))
    (hT : ∀ x, ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2) : ‖T‖ ≤ 1 := by
  refine T.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hT x)

private theorem norm_sq_eight (x : EuclideanSpace ℂ (Fin 8)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 + ‖x 5‖ ^ 2
      + ‖x 6‖ ^ 2 + ‖x 7‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]

theorem norm_crabbDavie₁_le : ‖crabbDavie₁‖ ≤ 1 := by
  refine norm_le_one_of_sq_le _ fun x => ?_
  rw [norm_sq_eight, norm_sq_eight x, crabbDavie₁_apply]
  simp only [Matrix.cons_val, norm_zero, norm_neg]
  nlinarith [sq_nonneg ‖x 5‖, sq_nonneg ‖x 6‖, sq_nonneg ‖x 7‖]

theorem norm_crabbDavie₂_le : ‖crabbDavie₂‖ ≤ 1 := by
  refine norm_le_one_of_sq_le _ fun x => ?_
  rw [norm_sq_eight, norm_sq_eight x, crabbDavie₂_apply]
  simp only [Matrix.cons_val, norm_zero, norm_neg]
  nlinarith [sq_nonneg ‖x 4‖, sq_nonneg ‖x 6‖, sq_nonneg ‖x 7‖]

theorem norm_crabbDavie₃_le : ‖crabbDavie₃‖ ≤ 1 := by
  refine norm_le_one_of_sq_le _ fun x => ?_
  rw [norm_sq_eight, norm_sq_eight x, crabbDavie₃_apply]
  simp only [Matrix.cons_val, norm_zero, norm_neg]
  nlinarith [sq_nonneg ‖x 4‖, sq_nonneg ‖x 5‖, sq_nonneg ‖x 7‖]

theorem crabbDavie₁_mul_crabbDavie₂ : crabbDavie₁ * crabbDavie₂ = crabbDavie₂ * crabbDavie₁ := by
  ext x i
  fin_cases i <;> simp [crabbDavie₁_apply, crabbDavie₂_apply]

theorem crabbDavie₁_mul_crabbDavie₃ : crabbDavie₁ * crabbDavie₃ = crabbDavie₃ * crabbDavie₁ := by
  ext x i
  fin_cases i <;> simp [crabbDavie₁_apply, crabbDavie₃_apply]

theorem crabbDavie₂_mul_crabbDavie₃ : crabbDavie₂ * crabbDavie₃ = crabbDavie₃ * crabbDavie₂ := by
  ext x i
  fin_cases i <;> simp [crabbDavie₂_apply, crabbDavie₃_apply]

/-- `p(T₁, T₂, T₃) e₀ = 4 h` for `p(z) = z₁z₂z₃ - z₁³ - z₂³ - z₃³`. -/
theorem crabbDavie_poly_apply_e0 :
    (crabbDavie₁ * crabbDavie₂ * crabbDavie₃ - crabbDavie₁ ^ 3 - crabbDavie₂ ^ 3
        - crabbDavie₃ ^ 3) (EuclideanSpace.single 0 1)
      = (4 : ℂ) • EuclideanSpace.single 7 1 := by
  ext i
  fin_cases i <;>
    simp [pow_succ, crabbDavie₁_apply, crabbDavie₂_apply, crabbDavie₃_apply]
  norm_num

/-- The Crabb–Davie operator polynomial has norm at least `4`. -/
theorem four_le_norm_crabbDavie_poly :
    4 ≤ ‖crabbDavie₁ * crabbDavie₂ * crabbDavie₃ - crabbDavie₁ ^ 3 - crabbDavie₂ ^ 3
        - crabbDavie₃ ^ 3‖ := by
  have h := (crabbDavie₁ * crabbDavie₂ * crabbDavie₃ - crabbDavie₁ ^ 3 - crabbDavie₂ ^ 3
        - crabbDavie₃ ^ 3).le_opNorm (EuclideanSpace.single 0 1)
  rw [crabbDavie_poly_apply_e0] at h
  simpa [norm_smul] using h

/-- The polynomial `z₁z₂z₃ - z₁³ - z₂³ - z₃³` is bounded by `199/50 < 4` on the closed polydisc. -/
theorem norm_crabbDavie_poly_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1)
    (h₃ : ‖z₃‖ ≤ 1) : ‖z₁ * z₂ * z₃ - z₁ ^ 3 - z₂ ^ 3 - z₃ ^ 3‖ ≤ 199 / 50 := by
  set X := z₁ * z₂ * z₃ with hXdef
  set A := -z₁ ^ 3 with hAdef
  set B := -z₂ ^ 3 with hBdef
  set C := -z₃ ^ 3 with hCdef
  have n0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖-z ^ 3‖ ≤ 1 := fun z hz => by
    rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hX : ‖X‖ ≤ 1 := by
    rw [hXdef, norm_mul, norm_mul]
    calc ‖z₁‖ * ‖z₂‖ * ‖z₃‖ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hA : ‖A‖ ≤ 1 := n0 z₁ h₁
  have hB : ‖B‖ ≤ 1 := n0 z₂ h₂
  have hC : ‖C‖ ≤ 1 := n0 z₃ h₃
  have hsum : z₁ * z₂ * z₃ - z₁ ^ 3 - z₂ ^ 3 - z₃ ^ 3 = X + A + B + C := by
    rw [hXdef, hAdef, hBdef, hCdef]; ring
  have hABC : A * B * C = -X ^ 3 := by rw [hXdef, hAdef, hBdef, hCdef]; ring
  rw [hsum]
  by_contra hcon'
  have hcon := not_le.mp hcon'
  -- each partial sum `X + Y` with `Y ∈ {A, B, C}` is large
  have tri : ∀ P Q R : ℂ, ‖P + Q + R‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ := fun P Q R => by
    linarith [norm_add_le (P + Q) R, norm_add_le P Q]
  have hX' : 49 / 50 < ‖X‖ := by
    linarith [tri (X + A) B C, norm_add_le X A]
  have hXA : 99 / 50 < ‖X + A‖ := by linarith [tri (X + A) B C]
  have hXB : 99 / 50 < ‖X + B‖ := by
    have e : X + A + B + C = (X + B) + A + C := by ring
    linarith [tri (X + B) A C, e ▸ hcon]
  have hXC : 99 / 50 < ‖X + C‖ := by
    have e : X + A + B + C = (X + C) + A + B := by ring
    linarith [tri (X + C) A B, e ▸ hcon]
  -- parallelogram law: `X - Y` is small
  have small : ∀ Y : ℂ, ‖Y‖ ≤ 1 → 99 / 50 < ‖X + Y‖ → ‖X - Y‖ < 3 / 10 := by
    intro Y hY hXY
    have hp := parallelogram_law_with_norm ℂ X Y
    have hXY2 : (99 / 50) ^ 2 < ‖X + Y‖ ^ 2 := by
      exact pow_lt_pow_left₀ hXY (by norm_num) (by norm_num)
    have hX2 : ‖X‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hX
    have hY2 : ‖Y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hY
    have h2 : ‖X - Y‖ ^ 2 < (3 / 10) ^ 2 := by nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp h2
  have sA := small A hA hXA
  have sB := small B hB hXB
  have sC := small C hC hXC
  -- `2 X³ = (X - A) X² + A (X - B) X + A B (X - C)`
  have hid : 2 * X ^ 3 = (X - A) * X ^ 2 + A * (X - B) * X + A * B * (X - C) := by
    linear_combination (-1 : ℂ) * hABC
  have hnorm : 2 * ‖X‖ ^ 3 ≤ ‖X - A‖ + ‖X - B‖ + ‖X - C‖ := by
    have e : ‖(2 : ℂ) * X ^ 3‖ = 2 * ‖X‖ ^ 3 := by simp [norm_pow]
    rw [← e, hid]
    refine (tri _ _ _).trans ?_
    have hX2 : ‖X‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hX
    gcongr
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [norm_pow] using hX2)
    · rw [norm_mul, norm_mul]
      calc ‖A‖ * ‖X - B‖ * ‖X‖ ≤ 1 * ‖X - B‖ * 1 := by gcongr
        _ = ‖X - B‖ := by ring
    · rw [norm_mul, norm_mul]
      calc ‖A‖ * ‖B‖ * ‖X - C‖ ≤ 1 * 1 * ‖X - C‖ := by gcongr
        _ = ‖X - C‖ := by ring
  have hX3 : (49 / 50 : ℝ) ^ 3 < ‖X‖ ^ 3 := pow_lt_pow_left₀ hX' (by norm_num) (by norm_num)
  nlinarith

/-- **Crabb–Davie (1975).**  The three operators `T₁, T₂, T₃` on `ℂ⁸` are pairwise commuting
contractions, and for `p(z) = z₁z₂z₃ - z₁³ - z₂³ - z₃³` one has `‖p(T)‖ ≥ 4`, whereas
`|p| ≤ 199/50 < 4` on the closed polydisc.  Hence von Neumann's inequality fails for three
commuting contractions. -/
theorem crabb_davie_three_contractions_break_von_neumann :
    (‖crabbDavie₁‖ ≤ 1 ∧ ‖crabbDavie₂‖ ≤ 1 ∧ ‖crabbDavie₃‖ ≤ 1) ∧
    (crabbDavie₁ * crabbDavie₂ = crabbDavie₂ * crabbDavie₁ ∧
      crabbDavie₁ * crabbDavie₃ = crabbDavie₃ * crabbDavie₁ ∧
      crabbDavie₂ * crabbDavie₃ = crabbDavie₃ * crabbDavie₂) ∧
    4 ≤ ‖crabbDavie₁ * crabbDavie₂ * crabbDavie₃ - crabbDavie₁ ^ 3 - crabbDavie₂ ^ 3
        - crabbDavie₃ ^ 3‖ ∧
    ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖z 0 * z 1 * z 2 - z 0 ^ 3 - z 1 ^ 3 - z 2 ^ 3‖ ≤ 199 / 50 :=
  ⟨⟨norm_crabbDavie₁_le, norm_crabbDavie₂_le, norm_crabbDavie₃_le⟩,
    ⟨crabbDavie₁_mul_crabbDavie₂, crabbDavie₁_mul_crabbDavie₃, crabbDavie₂_mul_crabbDavie₃⟩,
    four_le_norm_crabbDavie_poly,
    fun z hz => norm_crabbDavie_poly_le _ _ _ (hz 0) (hz 1) (hz 2)⟩

end CrabbDavie


/-! ## Kreiss condition from power boundedness

The easy half of the Kreiss matrix theorem: a power-bounded element satisfies the Kreiss resolvent
condition with the same constant.  The converse direction (Kreiss–Spijker, `sup ‖A ^ n‖ ≤ e N K(A)`
in dimension `N`, via Spijker's arc-length lemma) is a theorem in the literature but is not
formalized here; Nikolski's question whether the factor `N` can be improved for special classes
(e.g. sublinear growth `o(N)` under additional structure) remains OPEN. -/

section KreissPowerBounded

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- Two-sided geometric-series inverse of `1 - x` whenever `∑ x ^ n` is summable and
`x ^ n → 0`; no assumption `‖x‖ < 1` is needed. -/
theorem one_sub_mul_tsum_pow (x : 𝔸) (hs : Summable (fun n => x ^ n))
    (h0 : Filter.Tendsto (fun n => x ^ n) Filter.atTop (nhds 0)) :
    (1 - x) * ∑' n, x ^ n = 1 ∧ (∑' n, x ^ n) * (1 - x) = 1 := by
  have hT := hs.hasSum.tendsto_sum_nat
  have hlim : Filter.Tendsto (fun N : ℕ => (1 : 𝔸) - x ^ N) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : 𝔸))).sub h0
  constructor
  · have h1 := hT.const_mul (1 - x)
    have h2 : Filter.Tendsto (fun N : ℕ => (1 - x) * ∑ i ∈ range N, x ^ i) Filter.atTop
        (nhds 1) := by
      simpa only [mul_neg_geom_sum] using hlim
    exact tendsto_nhds_unique h1 h2
  · have h1 := hT.mul_const (1 - x)
    have h2 : Filter.Tendsto (fun N : ℕ => (∑ i ∈ range N, x ^ i) * (1 - x)) Filter.atTop
        (nhds 1) := by
      simpa only [geom_sum_mul_neg] using hlim
    exact tendsto_nhds_unique h1 h2

variable [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **Kreiss condition from power boundedness.**  If `‖A ^ n‖ ≤ M` for all `n` and `‖z‖ > 1`,
then `z - A` is invertible with `‖(z - A)⁻¹‖ ≤ M / (‖z‖ - 1)`.  Hence the Kreiss constant
`K(A) = sup_{‖z‖>1} (‖z‖ - 1) ‖(z - A)⁻¹‖` is at most `sup_n ‖A ^ n‖`. -/
theorem kreiss_resolvent_of_power_bounded (A : 𝔸) (M : ℝ) (hA : ∀ n, ‖A ^ n‖ ≤ M)
    (z : ℂ) (hz : 1 < ‖z‖) :
    ∃ R : 𝔸, (z • (1 : 𝔸) - A) * R = 1 ∧ R * (z • (1 : 𝔸) - A) = 1 ∧
      ‖R‖ ≤ M / (‖z‖ - 1) := by
  have hzpos : 0 < ‖z‖ := lt_trans one_pos hz
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hzpos; exact lt_irrefl _ hzpos
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hA 0)
  set r : ℝ := ‖z‖⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.mpr hzpos.le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hz
  set x : 𝔸 := z⁻¹ • A with hx
  have hxn : ∀ n, ‖x ^ n‖ ≤ M * r ^ n := by
    intro n
    rw [hx, smul_pow, norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA n) (pow_nonneg hr0 n)
  have hgeom : HasSum (fun n : ℕ => M * r ^ n) (M * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left M
  have hs : Summable (fun n => x ^ n) := Summable.of_norm_bounded hgeom.summable hxn
  have h0 : Filter.Tendsto (fun n => x ^ n) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm hxn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul M
  obtain ⟨hL, hR⟩ := one_sub_mul_tsum_pow x hs h0
  have hfac : z • (1 : 𝔸) - A = z • (1 - x) := by
    rw [hx, smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  refine ⟨z⁻¹ • ∑' n, x ^ n, ?_, ?_, ?_⟩
  · rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, hL]
  · rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, hR]
  · have hsn : ‖∑' n, x ^ n‖ ≤ M * (1 - r)⁻¹ := tsum_of_norm_bounded hgeom hxn
    rw [norm_smul, norm_inv]
    have hden : 0 < ‖z‖ - 1 := by linarith
    have hkey : ‖z‖⁻¹ * (M * (1 - r)⁻¹) = M / (‖z‖ - 1) := by
      rw [hr]; field_simp
    calc ‖z‖⁻¹ * ‖∑' n, x ^ n‖ ≤ ‖z‖⁻¹ * (M * (1 - r)⁻¹) :=
          mul_le_mul_of_nonneg_left hsn (inv_nonneg.mpr hzpos.le)
      _ = M / (‖z‖ - 1) := hkey

end KreissPowerBounded

/-! ## Square-zero elements: the gap between power bound and Kreiss constant -/

section SquareZero

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]

/-- The resolvent of a square-zero element: `(z - A)⁻¹ = z⁻¹ + z⁻² A` when `A² = 0`. -/
theorem square_zero_resolvent (A : 𝔸) (hA : A * A = 0) (z : ℂ) (hz : z ≠ 0) :
    (z • (1 : 𝔸) - A) * (z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A) = 1 ∧
      (z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A) * (z • (1 : 𝔸) - A) = 1 := by
  have e1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have e1' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have e2 : z * (z⁻¹) ^ 2 = z⁻¹ := by field_simp
  have e2' : (z⁻¹) ^ 2 * z = z⁻¹ := by rw [mul_comm]; exact e2
  constructor
  · simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA]
    abel_nf
    simp only [smul_add, smul_smul, e1', e2', one_smul, neg_one_zsmul, smul_neg,
      neg_add_cancel, add_zero]
    abel
  · simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA,
      smul_zero, one_smul]
    abel_nf
    simp only [smul_add, smul_smul, e1, e2, e1', e2', mul_neg_one, neg_one_mul, neg_smul,
      one_smul]
    abel

/-- Kreiss bound for a square-zero element: `(‖z‖ - 1) ‖(z - A)⁻¹‖ ≤ 1 + ‖A‖ / 4` for `‖z‖ > 1`. -/
theorem square_zero_kreiss_bound (A : 𝔸) (z : ℂ) (hz : 1 < ‖z‖) :
    (‖z‖ - 1) * ‖z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A‖ ≤ 1 + ‖A‖ / 4 := by
  have hzpos : 0 < ‖z‖ := lt_trans one_pos hz
  have hn : ‖z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A‖ ≤ ‖z‖⁻¹ + (‖z‖⁻¹) ^ 2 * ‖A‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_one, mul_one, norm_pow, norm_inv]
  have hd : 0 ≤ ‖z‖ - 1 := by linarith
  have h1 : (‖z‖ - 1) * ‖z‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hzpos]; linarith
  have h2 : (‖z‖ - 1) * (‖z‖⁻¹) ^ 2 ≤ 1 / 4 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖z‖ - 2)]
  calc (‖z‖ - 1) * ‖z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A‖
      ≤ (‖z‖ - 1) * (‖z‖⁻¹ + (‖z‖⁻¹) ^ 2 * ‖A‖) := mul_le_mul_of_nonneg_left hn hd
    _ = (‖z‖ - 1) * ‖z‖⁻¹ + ((‖z‖ - 1) * (‖z‖⁻¹) ^ 2) * ‖A‖ := by ring
    _ ≤ 1 + 1 / 4 * ‖A‖ := add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = 1 + ‖A‖ / 4 := by ring

/-- **Power bound versus Kreiss constant.**  For a square-zero element `A`, the power bound is at
least `‖A‖` while the Kreiss constant is at most `1 + ‖A‖ / 4`; the ratio
`‖A‖ / (1 + ‖A‖/4)` tends to `4` as `‖A‖ → ∞`.  In dimension `2` this shows that the factor
`e N = 2e` of the Kreiss–Spijker bound cannot be replaced by anything below `4`. -/
theorem square_zero_kreiss_gap (A : 𝔸) (hA : A * A = 0) :
    ‖A ^ 1‖ = ‖A‖ ∧
    ∀ z : ℂ, 1 < ‖z‖ →
      (z • (1 : 𝔸) - A) * (z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A) = 1 ∧
      (z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A) * (z • (1 : 𝔸) - A) = 1 ∧
      (‖z‖ - 1) * ‖z⁻¹ • (1 : 𝔸) + (z⁻¹) ^ 2 • A‖ ≤ 1 + ‖A‖ / 4 := by
  refine ⟨by rw [pow_one], fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  obtain ⟨h1, h2⟩ := square_zero_resolvent A hA z hz0
  exact ⟨h1, h2, square_zero_kreiss_bound A z hz⟩

/-- The ratio `a / (1 + a / 4)` exceeds `4 - ε` once `a > 16 / ε`: the constant `4` in
`square_zero_kreiss_gap` is approached. -/
theorem square_zero_ratio_gt (a ε : ℝ) (hε : 0 < ε) (hε4 : ε < 4) (ha : 16 / ε < a) :
    4 - ε < a / (1 + a / 4) := by
  have ha0 : 0 < a := lt_trans (by positivity) ha
  rw [lt_div_iff₀ (by positivity)]
  have : 16 < a * ε := by rwa [div_lt_iff₀ hε] at ha
  nlinarith

end SquareZero

/-! ### A concrete `2 × 2` realization -/

section SquareZeroTwo

open WithLp

/-- Coordinate map `x ↦ (0, a x₀)` on `ℂ²`. -/
noncomputable def jordanTwoLin (a : ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := toLp 2 ![0, a * x 0]
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [mul_left_comm]

/-- The nilpotent `2 × 2` matrix `a E₂₁` as an operator on `ℂ²`. -/
noncomputable def jordanTwo (a : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap (jordanTwoLin a)

theorem jordanTwo_apply (a : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    jordanTwo a x = toLp 2 ![0, a * x 0] := rfl

theorem jordanTwo_mul_self (a : ℂ) : jordanTwo a * jordanTwo a = 0 := by
  ext x i
  fin_cases i <;> simp [jordanTwo_apply]

theorem norm_le_norm_jordanTwo (a : ℂ) : ‖a‖ ≤ ‖jordanTwo a‖ := by
  have h := (jordanTwo a).le_opNorm (EuclideanSpace.single 0 1)
  have e : jordanTwo a (EuclideanSpace.single 0 1) = a • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [jordanTwo_apply]
  rw [e] at h
  simpa [norm_smul] using h

/-- **Dimension two.**  For every `a`, the `2 × 2` operator `A = a E₂₁` has `‖A‖ ≥ |a|`,
`A² = 0`, and Kreiss constant at most `1 + ‖A‖ / 4`.  Hence the best constant `C₂` in
`sup_n ‖A ^ n‖ ≤ C₂ K(A)` over `2 × 2` matrices is at least `4`
(compare the Kreiss–Spijker value `e · 2 ≈ 5.44`). -/
theorem two_by_two_power_vs_kreiss (a : ℂ) :
    ‖a‖ ≤ ‖jordanTwo a ^ 1‖ ∧
    ∀ z : ℂ, 1 < ‖z‖ →
      (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - jordanTwo a) *
          (z⁻¹ • 1 + (z⁻¹) ^ 2 • jordanTwo a) = 1 ∧
      (z⁻¹ • 1 + (z⁻¹) ^ 2 • jordanTwo a) *
          (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - jordanTwo a) = 1 ∧
      (‖z‖ - 1) * ‖z⁻¹ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          + (z⁻¹) ^ 2 • jordanTwo a‖ ≤ 1 + ‖jordanTwo a‖ / 4 := by
  obtain ⟨h1, h2⟩ := square_zero_kreiss_gap (jordanTwo a) (jordanTwo_mul_self a)
  exact ⟨h1 ▸ norm_le_norm_jordanTwo a, h2⟩

end SquareZeroTwo


/-! ## Explicit resolvent of a nilpotent element (OPSO Problem 26, discrete model) -/

section NilpotentResolvent

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- For `N ^ τ = 0` and `λ ≠ 0`, `λ - N` is invertible with the finite Neumann series
`(λ - N)⁻¹ = λ⁻¹ ∑_{k < τ} (λ⁻¹ N) ^ k`.  Thus the resolvent exists on all of `ℂ \ {0}` while the
discrete semigroup `N ^ k` vanishes for `k ≥ τ`; together with `nilpotent_resolvent_lower_bound`
this is the finite-dimensional model behind OPSO Problem 26 (the general problem is OPEN). -/
theorem nilpotent_resolvent_formula (N : 𝔸) (τ : ℕ) (hN : N ^ τ = 0) (lam : ℂ) (hlam : lam ≠ 0) :
    (lam • (1 : 𝔸) - N) * (lam⁻¹ • ∑ k ∈ range τ, (lam⁻¹ • N) ^ k) = 1 ∧
      (lam⁻¹ • ∑ k ∈ range τ, (lam⁻¹ • N) ^ k) * (lam • (1 : 𝔸) - N) = 1 := by
  have hxτ : (lam⁻¹ • N) ^ τ = 0 := by rw [smul_pow, hN, smul_zero]
  have hfac : lam • (1 : 𝔸) - N = lam • (1 - lam⁻¹ • N) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  rw [hfac]
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hlam, one_smul,
      mul_neg_geom_sum, hxτ, sub_zero]
  · rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      geom_sum_mul_neg, hxτ, sub_zero]

end NilpotentResolvent

/-! ## OPSO Problem 26: the easy implication, discrete version

OPSO Problem 26 (arXiv:2410.00416) asks whether, for a contraction semigroup on a Hilbert space,
the resolvent lower bound `‖(λ - A) x‖ ≥ m |Re λ| ‖x‖` (`Re λ < 0`) implies the lower bound
`‖T(t) x‖ ≥ m₁ ‖x‖`; the converse implication is known.  Below is the discrete-time analogue of
the known implication for a contraction `T` (the role of `Re λ < 0` is played by `‖μ‖ < 1`).
The continuous-time question remains OPEN. -/

section OPSO26Discrete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Perturbation estimate `‖T ^ n x - μ ^ n x‖ ≤ ‖μ x - T x‖ ∑_{i<n} ‖μ‖ ^ i` for a
contraction `T`. -/
theorem norm_pow_apply_sub_le (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) (μ : ℂ) (x : E) (n : ℕ) :
    ‖(T ^ n) x - μ ^ n • x‖ ≤ ‖μ • x - T x‖ * ∑ i ∈ range n, ‖μ‖ ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hid : (T ^ (n + 1)) x - μ ^ (n + 1) • x
          = T ((T ^ n) x - μ ^ n • x) - μ ^ n • (μ • x - T x) := by
        rw [pow_succ', ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul,
          pow_succ]
        abel
      rw [hid, Finset.sum_range_succ, mul_add]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (T.le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hT).trans ih)
      · rw [norm_smul, norm_pow, mul_comm]

/-- **Discrete analogue of the known half of OPSO Problem 26.**  If `T` is a contraction with
`‖T ^ n x‖ ≥ m ‖x‖` for all `n` and `x`, then `‖(μ - T) x‖ ≥ m (1 - ‖μ‖) ‖x‖` for `‖μ‖ < 1`. -/
theorem resolvent_lower_bound_of_power_lower_bound (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) (m : ℝ)
    (hm : ∀ (n : ℕ) (x : E), m * ‖x‖ ≤ ‖(T ^ n) x‖) (μ : ℂ) (hμ : ‖μ‖ < 1) (x : E) :
    m * (1 - ‖μ‖) * ‖x‖ ≤ ‖μ • x - T x‖ := by
  set r := ‖μ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 - r := by linarith
  have hgeom : ∀ n : ℕ, ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
    intro n
    rw [le_div_iff₀ h1r, geom_sum_mul_neg]
    linarith [pow_nonneg hr0 n]
  have hbound : ∀ n : ℕ, m * ‖x‖ ≤ r ^ n * ‖x‖ + ‖μ • x - T x‖ / (1 - r) := by
    intro n
    have h := norm_pow_apply_sub_le T hT μ x n
    have htri : ‖(T ^ n) x‖ ≤ ‖μ ^ n • x‖ + ‖(T ^ n) x - μ ^ n • x‖ := norm_le_insert' _ _
    have hs : ‖μ • x - T x‖ * ∑ i ∈ range n, r ^ i ≤ ‖μ • x - T x‖ / (1 - r) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hgeom n) (norm_nonneg _)
    rw [norm_smul, norm_pow] at htri
    linarith [hm n x]
  have hlim : Filter.Tendsto (fun n : ℕ => r ^ n * ‖x‖ + ‖μ • x - T x‖ / (1 - r))
      Filter.atTop (nhds (0 * ‖x‖ + ‖μ • x - T x‖ / (1 - r))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hμ).mul_const _).add_const _
  have hfin : m * ‖x‖ ≤ ‖μ • x - T x‖ / (1 - r) := by
    have := ge_of_tendsto' hlim hbound
    simpa using this
  rw [le_div_iff₀ h1r] at hfin
  linarith

end OPSO26Discrete

/-! ## OPSO Problem 28(ii): obstruction to similarity -/

section SimilarityObstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An operator with unbounded powers is not similar to a contraction. -/
theorem not_similar_to_contraction_of_unbounded_powers (A : E →L[ℂ] E)
    (hunb : ∀ C : ℝ, ∃ n : ℕ, C < ‖A ^ n‖) :
    ¬ ∃ (M : E ≃L[ℂ] E) (V : E →L[ℂ] E),
      ‖V‖ ≤ 1 ∧ A = (M : E →L[ℂ] E) * V * (M.symm : E →L[ℂ] E) := by
  rintro ⟨M, V, hV, hA⟩
  obtain ⟨n, hn⟩ := hunb (‖(M : E →L[ℂ] E)‖ * ‖(M.symm : E →L[ℂ] E)‖)
  exact absurd (cayley_pow_le_cond M V A hV hA n) (not_le.mpr hn)

/-- An operator similar to a contraction via `M` satisfies the Kreiss resolvent condition with
constant `‖M‖ · ‖M⁻¹‖`. -/
theorem kreiss_of_similar_contraction [CompleteSpace E] (M : E ≃L[ℂ] E) (V A : E →L[ℂ] E)
    (hV : ‖V‖ ≤ 1) (hA : A = (M : E →L[ℂ] E) * V * (M.symm : E →L[ℂ] E)) (z : ℂ)
    (hz : 1 < ‖z‖) :
    ∃ R : E →L[ℂ] E, (z • (1 : E →L[ℂ] E) - A) * R = 1 ∧ R * (z • (1 : E →L[ℂ] E) - A) = 1 ∧
      ‖R‖ ≤ ‖(M : E →L[ℂ] E)‖ * ‖(M.symm : E →L[ℂ] E)‖ / (‖z‖ - 1) :=
  kreiss_resolvent_of_power_bounded A _ (cayley_pow_le_cond M V A hV hA) z hz

end SimilarityObstruction

end SimilarityKreissAndPolydisk
end OperatorTheoryNotes
