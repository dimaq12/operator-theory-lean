import Mathlib

/-!
# Digraph algebras and the complete COR bound: finite sign averaging

This module formalizes parts of the proof of the complete
Clouâtre–Ostermann–Ransford (COR; J. Operator Theory 90(1) (2023) 209–221) bound for matrix algebras containing the
diagonal, following arXiv:2608.27346 (Lemma 8.6 and Theorem 1.4).  These are
known results of that paper; the module provides machine-checked versions of
their algebraic core, specialized to the antisymmetric (poset / triangular)
case, where `𝓑 ∩ 𝓑^* ` is the diagonal algebra.

Notation (as in the paper): `𝓑 ⊆ M_n(ℂ)` is a subalgebra containing all diagonal
matrices, `θ : 𝓑 → B(𝓗)` a unital homomorphism, `α : 𝓑 → 𝓑` an antilinear
unital contraction, and `Φ(b) = (θ(b) + θ(α(b))^*)/2` the symmetrized map.
Theorem 1.4 states: if `Φ` is completely contractive then `‖θ‖_cb ≤ 2`, and the
constant `2` is sharp.

The paper integrates over the compact unitary group `𝓤(D)` of
`D = 𝓑 ∩ 𝓑^*` with Haar measure.  When the digraph is antisymmetric, `D` is the
diagonal algebra and Haar integration may be replaced by the exact average over
the `2^n` diagonal sign unitaries `u_ε = diag(±1)`, which form a finite group
spanning `D`.  We verify that this replacement works.

## Contents

* `sum_sgn_mul_sgn`, `sign_average_eq_diagonal`: the sign group average is the
  diagonal pinching `x ↦ diag(x)` (the conditional expectation onto `D_n`).
* `walsh_expansion`: the sign vectors span `ℂ^n` (explicit Walsh–Hadamard
  inversion), hence the sign unitaries span the diagonal algebra.
* `pythagorean_correction`, `sq_add_sq_le_four`,
  `norm_le_two_of_extremal_orthogonal`: the norm step of Lemma 8.6
  (`c² + ‖Kx‖² ≤ 4`), given the orthogonality relation of the paper's Lemma 5.2.
* `avgZ_intertwine`, `norm_avgZ_le_one`, `corner_eq_half_theta`,
  `correction_identity`: the averaged intertwiner `Z` and the identity
  `Ω|_𝓑 = (θ + θ E_D)/2` from the proof of Theorem 1.4, starting from a
  Stinespring dilation `Φ(b) = V^* σ(b) V`.
* `symmetrization_T2`, `thetaT2_single`: the sharpness example on `T_2` (`‖θ(E₁₂)‖ = 2`; complete
  contractivity of `Φ` is not formalized).

## Not formalized here

The completely bounded framework (Arveson extension, Stinespring dilation,
complete positivity of `Ω`, the perturbation argument of Lemma 5.2, Lemma 8.7
on positive diagonal maps, and the finite-dimensional reduction to arbitrary
Hilbert spaces) is not available in Mathlib; these steps enter only as explicit
hypotheses of the statements below.
-/

open scoped InnerProduct InnerProductSpace ComplexConjugate
open Matrix

set_option linter.unusedSectionVars false

namespace OperatorTheoryNotes.DigraphCompleteCorTheorem

/-! ### Signs and the sign-group average -/

section Signs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign `±1` attached to `ε : n → Bool` at the coordinate `i`. -/
def sgn (ε : n → Bool) (i : n) : ℂ := if ε i then -1 else 1

/-- The diagonal sign unitary `u_ε = diag(sgn ε)`. -/
def signMat (ε : n → Bool) : Matrix n n ℂ := diagonal (sgn ε)

theorem sgn_mul_self (ε : n → Bool) (i : n) : sgn ε i * sgn ε i = 1 := by
  unfold sgn; split_ifs <;> norm_num

theorem sgn_xor (ε δ : n → Bool) :
    sgn (fun k => xor (ε k) (δ k)) = sgn ε * sgn δ := by
  funext i
  simp only [sgn, Pi.mul_apply]
  rcases Bool.eq_false_or_eq_true (ε i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (δ i) with h' | h' <;> simp [h, h']

theorem sgn_false : sgn (fun _ : n => false) = 1 := by
  funext i; simp [sgn]

theorem star_sgn (ε : n → Bool) : star (sgn ε) = sgn ε := by
  funext i; simp only [sgn, Pi.star_apply]; split_ifs <;> simp

/-- Flipping the sign at the coordinate `i`. -/
def flipAt (i : n) (ε : n → Bool) : n → Bool := Function.update ε i (!ε i)

theorem flipAt_involutive (i : n) : Function.Involutive (flipAt i) := by
  intro ε; funext k
  by_cases h : k = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

theorem sgn_flipAt_self (i : n) (ε : n → Bool) : sgn (flipAt i ε) i = -sgn ε i := by
  unfold sgn flipAt; cases ε i <;> simp

theorem sgn_flipAt_of_ne {i j : n} (h : j ≠ i) (ε : n → Bool) :
    sgn (flipAt i ε) j = sgn ε j := by
  simp [sgn, flipAt, Function.update_of_ne h]

/-- Orthogonality of the sign characters of `(ℤ/2)^n`. -/
theorem sum_sgn_mul_sgn (i j : n) :
    ∑ ε : n → Bool, sgn ε i * sgn ε j = if i = j then (2 : ℂ) ^ Fintype.card n else 0 := by
  split_ifs with hij
  · subst hij
    simp [sgn_mul_self, Fintype.card_fun, Fintype.card_bool]
  · have key : ∑ ε : n → Bool, sgn ε i * sgn ε j = -∑ ε : n → Bool, sgn ε i * sgn ε j := by
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [← Equiv.sum_comp (flipAt_involutive i).toPerm]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Function.Involutive.coe_toPerm]
      rw [sgn_flipAt_self, sgn_flipAt_of_ne (Ne.symm hij)]; ring
    have h2 : (2 : ℂ) * ∑ ε : n → Bool, sgn ε i * sgn ε j = 0 := by
      linear_combination key
    simpa using h2

theorem signMat_mul_self (ε : n → Bool) : signMat ε * signMat ε = 1 := by
  rw [signMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; exact sgn_mul_self ε i

theorem signMat_xor (ε δ : n → Bool) :
    signMat (fun k => xor (ε k) (δ k)) = signMat ε * signMat δ := by
  rw [signMat, signMat, signMat, diagonal_mul_diagonal, sgn_xor]; rfl

/-- **Finite pinching.** The average of `u_ε x u_ε` over the `2^n` diagonal sign
unitaries is the diagonal part of `x`.  This replaces Haar integration over the
torus `𝓤(D_n)` by a finite average. -/
theorem sign_average_eq_diagonal (x : Matrix n n ℂ) :
    ((2 : ℂ) ^ Fintype.card n)⁻¹ • ∑ ε : n → Bool, signMat ε * x * signMat ε =
      diagonal (fun i => x i i) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, signMat, mul_diagonal, diagonal_mul,
    smul_eq_mul]
  have h : ∑ ε : n → Bool, sgn ε i * x i j * sgn ε j = x i j * ∑ ε, sgn ε i * sgn ε j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ => by ring
  rw [h, sum_sgn_mul_sgn]
  by_cases hij : i = j
  · subst hij; simp only [if_true, diagonal_apply_eq]; field_simp
  · simp [hij]

/-- **Walsh–Hadamard inversion.** Every vector of `ℂ^n` is an explicit linear
combination of the `2^n` sign vectors; hence the sign unitaries span `D_n`. -/
theorem walsh_expansion (d : n → ℂ) :
    d = ∑ ε : n → Bool,
      (((2 : ℂ) ^ Fintype.card n)⁻¹ * ∑ k, d k * sgn ε k) • sgn ε := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∑ ε : n → Bool, ((2 : ℂ) ^ Fintype.card n)⁻¹ * (∑ k, d k * sgn ε k) * sgn ε i =
      ((2 : ℂ) ^ Fintype.card n)⁻¹ * ∑ k, d k * ∑ ε : n → Bool, sgn ε k * sgn ε i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ε _ => by ring
  rw [h]
  simp_rw [sum_sgn_mul_sgn]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

end Signs

/-! ### The norm step of Lemma 8.6 -/

section Correction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pythagoras for the orthogonal correction: if `Rx ⊥ Kx` then
`‖Rx‖² + ‖Kx‖² = ‖(R + K)x‖²`. -/
theorem pythagorean_correction (R K : E →L[ℂ] E) (x : E) (h : ⟪R x, K x⟫_ℂ = 0) :
    ‖R x‖ ^ 2 + ‖K x‖ ^ 2 = ‖(R + K) x‖ ^ 2 := by
  rw [add_apply, norm_add_sq (𝕜 := ℂ), h]
  simp

/-- The inequality `c² + ‖Kx‖² ≤ 4` of the proof of Lemma 8.6: if `(R + K)/2` is a
contraction, `‖x‖ ≤ 1` and `Rx ⊥ Kx`, then `‖Rx‖² + ‖Kx‖² ≤ 4`. -/
theorem sq_add_sq_le_four {R K : E →L[ℂ] E} {x : E} (hx : ‖x‖ ≤ 1)
    (hRK : ‖R + K‖ ≤ 2) (h : ⟪R x, K x⟫_ℂ = 0) : ‖R x‖ ^ 2 + ‖K x‖ ^ 2 ≤ 4 := by
  rw [pythagorean_correction R K x h]
  have h1 : ‖(R + K) x‖ ≤ 2 :=
    calc ‖(R + K) x‖ ≤ ‖R + K‖ * ‖x‖ := (R + K).le_opNorm x
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by norm_num
  have h0 : 0 ≤ ‖(R + K) x‖ := norm_nonneg _
  nlinarith

theorem norm_apply_le_two_of_orthogonal {R K : E →L[ℂ] E} {x : E} (hx : ‖x‖ ≤ 1)
    (hRK : ‖R + K‖ ≤ 2) (h : ⟪R x, K x⟫_ℂ = 0) : ‖R x‖ ≤ 2 := by
  have := sq_add_sq_le_four hx hRK h
  have h0 : 0 ≤ ‖R x‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖K x‖]

/-- In finite dimension the operator norm is attained on the unit sphere. -/
theorem exists_unit_norm_attained [FiniteDimensional ℂ E] [Nontrivial E] (R : E →L[ℂ] E) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖R x‖ = ‖R‖ := by
  obtain ⟨x0, hx0⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hS : (Metric.sphere (0 : E) 1).Nonempty := ⟨x0, by simpa using hx0⟩
  obtain ⟨x, hxS, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hS
    (continuous_norm.comp R.continuous).continuousOn
  have hx1 : ‖x‖ = 1 := by simpa using hxS
  refine ⟨x, hx1, le_antisymm (by simpa [hx1] using R.le_opNorm x) ?_⟩
  refine R.opNorm_le_bound (norm_nonneg _) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hyS : ((‖y‖⁻¹ : ℂ) • y) ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, hny.ne']
    have h2 : ‖R ((‖y‖⁻¹ : ℂ) • y)‖ ≤ ‖R x‖ := hmax hyS
    rw [map_smul, norm_smul] at h2
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h2
    rw [inv_mul_le_iff₀ hny] at h2
    linarith

/-- **Lemma 8.6, level-wise norm step.** Let `R = θ^{(m)}(F)` and
`K = θ^{(m)}(E^{(m)}(F))` act on a finite-dimensional space, with `(R + K)/2`
contractive.  If every norming unit vector `x` of `R` satisfies `⟪Rx, Kx⟫ = 0`
whenever `‖R‖ > 1` (this is the orthogonality relation of Lemma 5.2 of the paper),
then `‖R‖ ≤ 2`. -/
theorem norm_le_two_of_extremal_orthogonal [FiniteDimensional ℂ E] (R K : E →L[ℂ] E)
    (hRK : ‖R + K‖ ≤ 2)
    (horth : 1 < ‖R‖ → ∀ x : E, ‖x‖ = 1 → ‖R x‖ = ‖R‖ → ⟪R x, K x⟫_ℂ = 0) :
    ‖R‖ ≤ 2 := by
  by_cases hR' : ‖R‖ ≤ 1
  · linarith
  have hR : 1 < ‖R‖ := not_le.mp hR'
  have : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    have : R = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hR; linarith
  obtain ⟨x, hx1, hxR⟩ := exists_unit_norm_attained R
  rw [← hxR]
  exact norm_apply_le_two_of_orthogonal hx1.le hRK (horth hR x hx1 hxR)

end Correction


/-! ### The averaged intertwiner and the corner identity -/

section Intertwiner

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The finite average `Z = 2^{-n} ∑_ε σ(u_ε)^* V η(u_ε)` (note `σ(u_ε)^* = σ(u_ε)`),
replacing the Haar integral `∫_{𝓤(D)} σ(u)^* V η(u) du` of the paper. -/
noncomputable def avgZ (σ : Matrix n n ℂ →⋆ₐ[ℂ] (L →L[ℂ] L))
    (η : (n → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : H →L[ℂ] L) : H →L[ℂ] L :=
  ((2 : ℂ) ^ Fintype.card n)⁻¹ • ∑ ε : n → Bool, (σ (signMat ε)).comp (V.comp (η (sgn ε)))

variable (σ : Matrix n n ℂ →⋆ₐ[ℂ] (L →L[ℂ] L)) (η : (n → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
  (V : H →L[ℂ] L)

theorem avgZ_apply (v : H) :
    avgZ σ η V v = ((2 : ℂ) ^ Fintype.card n)⁻¹ •
      ∑ ε : n → Bool, σ (signMat ε) (V (η (sgn ε) v)) := by
  simp [avgZ]

theorem sgn_mul_sgn_self (ε : n → Bool) : sgn ε * sgn ε = 1 := by
  funext i; exact sgn_mul_self ε i

/-- The `xor` translation of the sign group. -/
def xorEquiv (δ : n → Bool) : (n → Bool) ≃ (n → Bool) where
  toFun ε k := xor (δ k) (ε k)
  invFun ε k := xor (δ k) (ε k)
  left_inv ε := by
    funext k; show xor (δ k) (xor (δ k) (ε k)) = ε k; cases δ k <;> cases ε k <;> rfl
  right_inv ε := by
    funext k; show xor (δ k) (xor (δ k) (ε k)) = ε k; cases δ k <;> cases ε k <;> rfl

/-- Intertwining by the sign unitaries (invariance of the finite average). -/
theorem avgZ_intertwine_sign (δ : n → Bool) :
    (σ (signMat δ)).comp (avgZ σ η V) = (avgZ σ η V).comp (η (sgn δ)) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, avgZ_apply, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (xorEquiv δ)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hs : signMat δ * signMat (xorEquiv δ ε) = signMat ε := by
    rw [← signMat_xor]; exact congrArg signMat ((xorEquiv δ).left_inv ε)
  have hv : sgn (xorEquiv δ ε) = sgn ε * sgn δ := by
    show sgn (fun k => xor (δ k) (ε k)) = _
    rw [sgn_xor, mul_comm]
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, hs, hv, map_mul, ContinuousLinearMap.mul_apply]

theorem diagonal_sum_smul {ι : Type*} [Fintype ι] (a : ι → ℂ) (v : ι → n → ℂ) :
    diagonal (∑ e, a e • v e) = ∑ e, a e • diagonal (v e) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.sum_apply, Finset.sum_apply]
  · simp [Matrix.sum_apply, h]

/-- Intertwining by the whole diagonal algebra: `σ(d) Z = Z η(d)`.  This uses that
the sign unitaries span `D_n` (`walsh_expansion`). -/
theorem avgZ_intertwine (d : n → ℂ) :
    (σ (diagonal d)).comp (avgZ σ η V) = (avgZ σ η V).comp (η d) := by
  rw [walsh_expansion d, diagonal_sum_smul]
  ext v
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  exact DFunLike.congr_fun (avgZ_intertwine_sign σ η V ε) v

theorem norm_le_one_of_selfAdjoint_involution {T : H →L[ℂ] H} (h1 : star T = T)
    (h2 : T * T = 1) : ‖T‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := T)
  rw [h1, h2] at h
  have h3 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg T]

theorem norm_sigma_signMat_le (ε : n → Bool) : ‖σ (signMat ε)‖ ≤ 1 := by
  apply norm_le_one_of_selfAdjoint_involution
  · rw [← map_star, signMat, star_eq_conjTranspose, diagonal_conjTranspose, star_sgn]
  · rw [← map_mul, signMat_mul_self, map_one]

theorem norm_eta_sgn_le (ε : n → Bool) : ‖η (sgn ε)‖ ≤ 1 := by
  apply norm_le_one_of_selfAdjoint_involution
  · rw [← map_star, star_sgn]
  · rw [← map_mul, sgn_mul_sgn_self, map_one]

/-- The finite average is a contraction when `V` is (for the Stinespring isometry,
`‖V‖ ≤ 1`). -/
theorem norm_avgZ_le_one (hV : ‖V‖ ≤ 1) : ‖avgZ σ η V‖ ≤ 1 := by
  unfold avgZ
  rw [norm_smul]
  have hterm : ∀ ε : n → Bool, ‖(σ (signMat ε)).comp (V.comp (η (sgn ε)))‖ ≤ 1 := by
    intro ε
    calc ‖(σ (signMat ε)).comp (V.comp (η (sgn ε)))‖
        ≤ ‖σ (signMat ε)‖ * (‖V‖ * ‖η (sgn ε)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * 1) := by
          gcongr
          · exact norm_sigma_signMat_le σ ε
          · exact norm_eta_sgn_le η ε
      _ = 1 := by norm_num
  have hsum : ‖∑ ε : n → Bool, (σ (signMat ε)).comp (V.comp (η (sgn ε)))‖ ≤
      (2 : ℝ) ^ Fintype.card n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ε _ => hterm ε).trans ?_
    simp [Fintype.card_bool]
  calc ‖((2 : ℂ) ^ Fintype.card n)⁻¹‖ * ‖∑ ε : n → Bool, (σ (signMat ε)).comp (V.comp (η (sgn ε)))‖
      ≤ ((2 : ℝ) ^ Fintype.card n)⁻¹ * (2 : ℝ) ^ Fintype.card n := by
        rw [norm_inv, norm_pow, Complex.norm_two]
        gcongr
    _ = 1 := by field_simp

/-- Restriction of the finite average to a column: if `x E_{jj} = x` then
`σ(x) Z = σ(x) V η(e_j)`. -/
theorem sigma_comp_avgZ_of_column (x : Matrix n n ℂ) (j : n)
    (hx : x * single j j 1 = x) :
    (σ x).comp (avgZ σ η V) = (σ x).comp (V.comp (η (Pi.single j 1))) := by
  have hF1 := avgZ_intertwine σ η V (Pi.single j 1)
  rw [diagonal_single] at hF1
  have step1 : (σ x).comp (avgZ σ η V) =
      (σ x).comp ((avgZ σ η V).comp (η (Pi.single j 1))) := by
    conv_lhs => rw [← hx]
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, hF1]
  rw [step1]
  have hvec : ∀ ε : n → Bool, sgn ε * Pi.single j 1 = sgn ε j • (Pi.single j 1 : n → ℂ) := by
    intro ε; funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hxε : ∀ ε : n → Bool, x * signMat ε = sgn ε j • x := by
    intro ε
    have hE : single j j (1 : ℂ) * signMat ε = sgn ε j • single j j 1 := by
      rw [← diagonal_single, signMat, diagonal_mul_diagonal, ← diagonal_smul]
      congr 1; funext k
      by_cases hk : k = j
      · subst hk; simp [mul_comm]
      · simp [hk]
    conv_lhs => rw [← hx]
    rw [mul_assoc, hE, mul_smul_comm, hx]
  ext v
  simp only [ContinuousLinearMap.comp_apply, avgZ_apply, map_smul, map_sum]
  have hterm : ∀ ε : n → Bool,
      σ x (σ (signMat ε) (V (η (sgn ε) (η (Pi.single j 1) v)))) =
        σ x (V (η (Pi.single j 1) v)) := by
    intro ε
    have h1 : η (sgn ε) (η (Pi.single j 1) v) = sgn ε j • η (Pi.single j 1) v := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, hvec, map_smul]; rfl
    have h2 : ∀ w, σ x (σ (signMat ε) w) = sgn ε j • σ x w := by
      intro w; rw [← ContinuousLinearMap.mul_apply, ← map_mul, hxε, map_smul]; rfl
    simp only [h1, map_smul, h2, smul_smul, sgn_mul_self, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

end Intertwiner

/-! ### Antisymmetric digraph algebras: the corner identity -/

section Corner

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable (B : Subalgebra ℂ (Matrix n n ℂ)) (hD : ∀ d : n → ℂ, diagonal d ∈ B)

include hD in
/-- In an algebra containing the diagonal, `E_{jj} c E_{ii} = c_{ji} E_{ji}`; hence if
`E_{ji} ∉ 𝓑`, every element of `𝓑` has vanishing `(j,i)` entry. -/
theorem entry_eq_zero_of_single_not_mem {i j : n} (hji : single j i (1 : ℂ) ∉ B) (c : B) :
    (c : Matrix n n ℂ) j i = 0 := by
  by_contra h
  apply hji
  have hmem : single j j (1 : ℂ) * (c : Matrix n n ℂ) * single i i 1 ∈ B := by
    rw [← diagonal_single, ← diagonal_single]
    exact B.mul_mem (B.mul_mem (hD _) c.2) (hD _)
  rw [single_mul_mul_single, one_mul, mul_one] at hmem
  have h2 := B.smul_mem hmem ((c : Matrix n n ℂ) j i)⁻¹
  rwa [smul_single, smul_eq_mul, inv_mul_cancel₀ h] at h2

include hD in
theorem single_mem_of_entry_ne_zero {i j : n} (b : B) (h : (b : Matrix n n ℂ) i j ≠ 0) :
    single i j (1 : ℂ) ∈ B := by
  by_contra hij
  exact h (entry_eq_zero_of_single_not_mem B hD hij b)

variable (σ : Matrix n n ℂ →⋆ₐ[ℂ] (L →L[ℂ] L)) (η : (n → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
  (V : H →L[ℂ] L)

theorem star_pi_single (k : n) : star (Pi.single k (1 : ℂ) : n → ℂ) = Pi.single k 1 := by
  funext m; by_cases hm : m = k
  · subst hm; simp
  · simp [hm]

theorem adjoint_eta_single (k : n) :
    (η (Pi.single k 1)).adjoint = η (Pi.single k 1) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_pi_single]

theorem adjoint_sigma_single_self (k : n) :
    (σ (single k k 1)).adjoint = σ (single k k 1) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
    conjTranspose_single, star_one]

include hD in
/-- **Corner identity** (proof of Theorem 1.4, antisymmetric case).  Let `E_{ij} ∈ 𝓑`,
`E_{ji} ∉ 𝓑`, let `θ` be a homomorphism on `𝓑` whose restriction to the diagonal is the
`*`-homomorphism `η`, and let `Φ(E_{ij}) = (θ(E_{ij}) + θ(α(E_{ij}))^*)/2 = V^* σ(E_{ij}) V`
(Stinespring form).  Then the finite average `Z` satisfies
`Z^* σ(E_{ij}) Z = θ(E_{ij})/2`.  No hypothesis on `α` other than `α(𝓑) ⊆ 𝓑` is used. -/
theorem corner_eq_half_theta (θ : B →ₐ[ℂ] (H →L[ℂ] H))
    (hθη : ∀ d, θ ⟨diagonal d, hD d⟩ = η d) (α : B → B)
    {i j : n} (hij : single i j (1 : ℂ) ∈ B) (hji : single j i (1 : ℂ) ∉ B)
    (hΦ : V.adjoint.comp ((σ (single i j 1)).comp V) =
      (1 / 2 : ℂ) • (θ ⟨_, hij⟩ + star (θ (α ⟨_, hij⟩)))) :
    (avgZ σ η V).adjoint.comp ((σ (single i j 1)).comp (avgZ σ η V)) =
      (1 / 2 : ℂ) • θ ⟨_, hij⟩ := by
  set Z := avgZ σ η V with hZ
  have hcol_ij : (σ (single i j 1)).comp Z =
      (σ (single i j 1)).comp (V.comp (η (Pi.single j 1))) :=
    sigma_comp_avgZ_of_column σ η V _ j (by simp)
  have hcol_ii : (σ (single i i 1)).comp Z =
      (σ (single i i 1)).comp (V.comp (η (Pi.single i 1))) :=
    sigma_comp_avgZ_of_column σ η V _ i (by simp)
  have hleft : Z.adjoint.comp (σ (single i i 1)) =
      (η (Pi.single i 1)).comp (V.adjoint.comp (σ (single i i 1))) := by
    have h := congrArg ContinuousLinearMap.adjoint hcol_ii
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_sigma_single_self,
      adjoint_eta_single] at h
    simpa [ContinuousLinearMap.comp_assoc] using h
  have hsplit : single i j (1 : ℂ) = single i i 1 * single i j 1 := by simp
  have hmul : ∀ W : H →L[ℂ] L,
      (σ (single i i 1)).comp ((σ (single i j 1)).comp W) = (σ (single i j 1)).comp W := by
    intro W
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, ← map_mul, ← hsplit]
  -- Step 1: `Z^* σ(E_ij) Z = P_i Φ(E_ij) P_j`.
  have step1 : Z.adjoint.comp ((σ (single i j 1)).comp Z) =
      η (Pi.single i 1) * (V.adjoint.comp ((σ (single i j 1)).comp V)) *
        η (Pi.single j 1) := by
    calc Z.adjoint.comp ((σ (single i j 1)).comp Z)
        = Z.adjoint.comp ((σ (single i i 1)).comp ((σ (single i j 1)).comp
            (V.comp (η (Pi.single j 1))))) := by rw [hmul, hcol_ij]
      _ = (Z.adjoint.comp (σ (single i i 1))).comp ((σ (single i j 1)).comp
            (V.comp (η (Pi.single j 1)))) := by rw [ContinuousLinearMap.comp_assoc]
      _ = (η (Pi.single i 1)).comp (V.adjoint.comp ((σ (single i i 1)).comp
            ((σ (single i j 1)).comp (V.comp (η (Pi.single j 1)))))) := by
            rw [hleft]; simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by
            rw [hmul]; simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  rw [step1, hΦ, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  congr 1
  -- Step 2: the two corners.
  have hPθ : ∀ k, η (Pi.single k 1) = θ ⟨single k k 1, by rw [← diagonal_single]; exact hD _⟩ := by
    intro k; rw [← hθη]; congr 1; exact Subtype.ext (diagonal_single k 1)
  have hfirst : η (Pi.single i 1) * θ ⟨_, hij⟩ * η (Pi.single j 1) = θ ⟨_, hij⟩ := by
    rw [hPθ i, hPθ j, ← map_mul, ← map_mul]
    congr 1; apply Subtype.ext; simp
  have hsecond : η (Pi.single i 1) * star (θ (α ⟨_, hij⟩)) * η (Pi.single j 1) = 0 := by
    have hzero : θ ⟨single j j 1, by rw [← diagonal_single]; exact hD _⟩ * θ (α ⟨_, hij⟩) *
        θ ⟨single i i 1, by rw [← diagonal_single]; exact hD _⟩ = 0 := by
      rw [← map_mul, ← map_mul]
      have : (⟨single j j 1, by rw [← diagonal_single]; exact hD _⟩ * α ⟨_, hij⟩ *
          ⟨single i i 1, by rw [← diagonal_single]; exact hD _⟩ : B) = 0 := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero]
        rw [single_mul_mul_single, entry_eq_zero_of_single_not_mem B hD hji, mul_zero,
          zero_mul, single_zero]
      rw [this, map_zero]
    have hst : ∀ k, star (η (Pi.single k 1)) = η (Pi.single k 1) := by
      intro k; rw [← map_star, star_pi_single]
    calc η (Pi.single i 1) * star (θ (α ⟨_, hij⟩)) * η (Pi.single j 1)
        = star (η (Pi.single j 1) * θ (α ⟨_, hij⟩) * η (Pi.single i 1)) := by
          rw [star_mul, star_mul, hst, hst, mul_assoc]
      _ = 0 := by rw [hPθ j, hPθ i, hzero, star_zero]
  rw [hfirst, hsecond, add_zero]

end Corner

/-! ### Assembly: `Ω|_𝓑 = (θ + θ E_D)/2` -/

section Assembly

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable (B : Subalgebra ℂ (Matrix n n ℂ)) (hD : ∀ d : n → ℂ, diagonal d ∈ B)
variable (σ : Matrix n n ℂ →⋆ₐ[ℂ] (L →L[ℂ] L)) (η : (n → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
  (V : H →L[ℂ] L)

/-- On the diagonal, `Ω₀(d) = Z^* σ(d) Z = (Z^* Z) η(d)`. -/
theorem omega0_diagonal (d : n → ℂ) :
    (avgZ σ η V).adjoint.comp ((σ (diagonal d)).comp (avgZ σ η V)) =
      (avgZ σ η V).adjoint.comp (avgZ σ η V) * η d := by
  rw [avgZ_intertwine, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

include hD in
/-- **The corrected map on `𝓑`** (proof of Theorem 1.4 for antisymmetric digraphs, i.e.
`𝓑 ∩ 𝓑^* = D_n`).  With the finite average `Z`, `b₀ = Z^* Z`, and any `S` commuting
with `η(D_n)` and satisfying `S² = 1 - b₀` (e.g. `S = (1 - b₀)^{1/2}`), the map
`Ω(x) = Z^* σ(x) Z + S η(E_D x) S` satisfies `Ω(b) = (θ(b) + θ(E_D b))/2` for all
`b ∈ 𝓑`, where `E_D` is the diagonal pinching (`sign_average_eq_diagonal`). -/
theorem correction_identity (θ : B →ₐ[ℂ] (H →L[ℂ] H))
    (hθη : ∀ d, θ ⟨diagonal d, hD d⟩ = η d) (α : B → B)
    (hanti : ∀ i j : n, single i j (1 : ℂ) ∈ B → single j i (1 : ℂ) ∈ B → i = j)
    (hΦ : ∀ b : B, V.adjoint.comp ((σ b).comp V) = (1 / 2 : ℂ) • (θ b + star (θ (α b))))
    (S : H →L[ℂ] H) (hS : ∀ d, Commute S (η d))
    (hSS : S * S = 1 - (avgZ σ η V).adjoint.comp (avgZ σ η V)) (b : B) :
    (avgZ σ η V).adjoint.comp ((σ b).comp (avgZ σ η V)) +
        S * η (fun k => (b : Matrix n n ℂ) k k) * S =
      (1 / 2 : ℂ) • (θ b + θ ⟨diagonal fun k => (b : Matrix n n ℂ) k k, hD _⟩) := by
  set Z := avgZ σ η V with hZ
  let F : Matrix n n ℂ →+ (H →L[ℂ] H) :=
    { toFun := fun x => Z.adjoint.comp ((σ x).comp Z) + S * η (fun k => x k k) * S
      map_zero' := by
        have h0 : (fun k => (0 : Matrix n n ℂ) k k) = 0 := rfl
        show Z.adjoint.comp ((σ 0).comp Z) + S * η (fun k => (0 : Matrix n n ℂ) k k) * S = 0
        rw [h0]; simp
      map_add' := by
        intro x y
        have hxy : (fun k => (x + y) k k) = (fun k => x k k) + fun k => y k k := rfl
        simp only [map_add, hxy, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          add_mul, mul_add]
        abel }
  have hdiag_mem : ∀ c : B, diagonal (fun k => (c : Matrix n n ℂ) k k) ∈ B := fun c => hD _
  let G : B →+ (H →L[ℂ] H) :=
    { toFun := fun c => (1 / 2 : ℂ) • (θ c + θ ⟨_, hdiag_mem c⟩)
      map_zero' := by
        have h0 : (⟨_, hdiag_mem 0⟩ : B) = 0 := by
          apply Subtype.ext; ext a c; simp [diagonal_apply]
        show (1 / 2 : ℂ) • (θ 0 + θ ⟨_, hdiag_mem 0⟩) = 0
        rw [h0]; simp
      map_add' := by
        intro x y
        have hxy : (⟨_, hdiag_mem (x + y)⟩ : B) = ⟨_, hdiag_mem x⟩ + ⟨_, hdiag_mem y⟩ := by
          apply Subtype.ext
          simp only [Subalgebra.coe_add, Matrix.add_apply]
          exact (diagonal_add _ _).symm
        rw [hxy, map_add, map_add, ← smul_add]
        congr 1; abel }
  -- pieces of `b`
  have hpc_mem : ∀ i j, single i j ((b : Matrix n n ℂ) i j) ∈ B := by
    intro i j
    have h := B.mul_mem (B.mul_mem (hD (Pi.single i 1)) b.2) (hD (Pi.single j 1))
    rwa [diagonal_single, diagonal_single, single_mul_mul_single, one_mul, mul_one] at h
  let pc : n → n → B := fun i j => ⟨_, hpc_mem i j⟩
  have hb : b = ∑ i, ∑ j, pc i j := by
    apply Subtype.ext
    rw [show ((∑ i, ∑ j, pc i j : B) : Matrix n n ℂ) = B.val (∑ i, ∑ j, pc i j) from rfl,
      map_sum]
    simp_rw [map_sum]
    exact matrix_eq_sum_single _
  have hFb : F b = ∑ i, ∑ j, F (single i j ((b : Matrix n n ℂ) i j)) := by
    conv_lhs => rw [matrix_eq_sum_single (b : Matrix n n ℂ)]
    simp only [map_sum]
  have hGb : G b = ∑ i, ∑ j, G (pc i j) := by
    conv_lhs => rw [hb]
    simp only [map_sum]
  have hpiece : ∀ i j, F (single i j ((b : Matrix n n ℂ) i j)) = G (pc i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      set d : n → ℂ := Pi.single i ((b : Matrix n n ℂ) i i) with hd
      have hsd : single i i ((b : Matrix n n ℂ) i i) = diagonal d := (diagonal_single _ _).symm
      have hdd : (fun k => diagonal d k k) = d := by funext k; simp
      have hpcd : pc i i = ⟨diagonal d, hD d⟩ := Subtype.ext hsd
      have hpcd' : (⟨_, hdiag_mem (pc i i)⟩ : B) = ⟨diagonal d, hD d⟩ := by
        apply Subtype.ext
        show diagonal (fun k => (pc i i : Matrix n n ℂ) k k) = diagonal d
        rw [show (pc i i : Matrix n n ℂ) = diagonal d from hsd, hdd]
      show Z.adjoint.comp ((σ _).comp Z) + S * η (fun k => single i i _ k k) * S =
        (1 / 2 : ℂ) • (θ (pc i i) + θ ⟨_, hdiag_mem (pc i i)⟩)
      rw [hpcd', hpcd, hsd, hdd, hθη, omega0_diagonal]
      have hcomm : S * η d * S = S * S * η d := by
        rw [mul_assoc, ← (hS d).eq, ← mul_assoc]
      rw [hcomm, hSS, ← add_mul, add_sub_cancel, one_mul, ← two_smul ℂ (η d), smul_smul]
      norm_num
    · by_cases hb0 : (b : Matrix n n ℂ) i j = 0
      · have hp0 : pc i j = 0 := Subtype.ext (by simp [pc, hb0])
        rw [hp0, map_zero, hb0, single_zero, map_zero]
      · have hmem : single i j (1 : ℂ) ∈ B := single_mem_of_entry_ne_zero B hD b hb0
        have hnot : single j i (1 : ℂ) ∉ B := fun h => hij (hanti i j hmem h)
        have hcorner := corner_eq_half_theta B hD σ η V θ hθη α hmem hnot (hΦ ⟨_, hmem⟩)
        set c := (b : Matrix n n ℂ) i j
        have hsc : single i j c = c • single i j (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
        have hpc : pc i j = c • (⟨_, hmem⟩ : B) := Subtype.ext hsc
        have hdz : (fun k => single i j c k k) = 0 := by
          funext k
          rw [single_apply, Pi.zero_apply]
          split_ifs with h
          · exact absurd (h.1.trans h.2.symm) hij
          · rfl
        have hdz' : (⟨_, hdiag_mem (pc i j)⟩ : B) = 0 := by
          apply Subtype.ext
          show diagonal (fun k => single i j c k k) = 0
          rw [hdz]; exact diagonal_zero
        show Z.adjoint.comp ((σ _).comp Z) + S * η (fun k => single i j c k k) * S =
          (1 / 2 : ℂ) • (θ (pc i j) + θ ⟨_, hdiag_mem (pc i j)⟩)
        rw [hdz', hdz, map_zero, map_zero, mul_zero, zero_mul, add_zero, add_zero, hpc, map_smul,
          hsc, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hcorner,
          smul_comm]
  show F b = G b
  rw [hFb, hGb]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpiece i j

/-- `b₀ = Z^* Z` commutes with `η(D_n)`. -/
theorem commute_adjoint_avgZ_eta (d : n → ℂ) :
    Commute ((avgZ σ η V).adjoint.comp (avgZ σ η V)) (η d) := by
  set Z := avgZ σ η V with hZ
  have h1 : Z.adjoint.comp Z * η d = Z.adjoint.comp ((σ (diagonal d)).comp Z) :=
    (omega0_diagonal σ η V d).symm
  have h2 : η d * Z.adjoint.comp Z = Z.adjoint.comp ((σ (diagonal d)).comp Z) := by
    have h := congrArg ContinuousLinearMap.adjoint (avgZ_intertwine σ η V (star d))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
    have hs1 : (σ (diagonal (star d))).adjoint = σ (diagonal d) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
        diagonal_conjTranspose, star_star]
    have hs2 : (η (star d)).adjoint = η d := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
    rw [hs1, hs2] at h
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ← h,
      ContinuousLinearMap.comp_assoc]
  show Z.adjoint.comp Z * η d = η d * Z.adjoint.comp Z
  rw [h1, h2]

omit [CompleteSpace L] in
theorem one_sub_adjoint_comp_self_nonneg {Z : H →L[ℂ] L} [CompleteSpace L] (hZ : ‖Z‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - Z.adjoint.comp Z := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one (H →L[ℂ] H)).sub
    (ContinuousLinearMap.isPositive_adjoint_comp_self Z).isSelfAdjoint, fun x => ?_⟩
  have hx : ‖Z x‖ ≤ ‖x‖ :=
    (Z.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have hre : ContinuousLinearMap.reApplyInnerSelf ((1 : H →L[ℂ] H) - Z.adjoint.comp Z) x =
      ‖x‖ ^ 2 - ‖Z x‖ ^ 2 := by
    simp only [ContinuousLinearMap.reApplyInnerSelf, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply, inner_sub_left, map_sub,
      ContinuousLinearMap.adjoint_inner_left]
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hre]
  nlinarith [norm_nonneg (Z x)]

/-- Existence of the correction root `S = (1 - b₀)^{1/2}` commuting with `η(D_n)`. -/
theorem exists_correction_root (hV : ‖V‖ ≤ 1) :
    ∃ S : H →L[ℂ] H, (∀ d, Commute S (η d)) ∧
      S * S = 1 - (avgZ σ η V).adjoint.comp (avgZ σ η V) := by
  set a := (1 : H →L[ℂ] H) - (avgZ σ η V).adjoint.comp (avgZ σ η V) with ha_def
  have ha : 0 ≤ a := one_sub_adjoint_comp_self_nonneg (norm_avgZ_le_one σ η V hV)
  refine ⟨CFC.sqrt a, fun d => ?_, CFC.sqrt_mul_sqrt_self a ha⟩
  rw [CFC.sqrt_eq_cfc]
  exact Commute.cfc_nnreal ((Commute.one_left _).sub_left (commute_adjoint_avgZ_eta σ η V d)) _

include hD in
/-- `correction_identity` with the root `S = (1 - Z^*Z)^{1/2}` supplied by the continuous
functional calculus: for an isometric (or contractive) Stinespring factor `V`, there is
`S` such that `Ω(b) = Z^* σ(b) Z + S η(E_D b) S = (θ(b) + θ(E_D b))/2` on `𝓑`. -/
theorem exists_correction (θ : B →ₐ[ℂ] (H →L[ℂ] H))
    (hθη : ∀ d, θ ⟨diagonal d, hD d⟩ = η d) (α : B → B)
    (hanti : ∀ i j : n, single i j (1 : ℂ) ∈ B → single j i (1 : ℂ) ∈ B → i = j)
    (hΦ : ∀ b : B, V.adjoint.comp ((σ b).comp V) = (1 / 2 : ℂ) • (θ b + star (θ (α b))))
    (hV : ‖V‖ ≤ 1) :
    ∃ S : H →L[ℂ] H, (∀ d, Commute S (η d)) ∧
      S * S = 1 - (avgZ σ η V).adjoint.comp (avgZ σ η V) ∧
      ∀ b : B, (avgZ σ η V).adjoint.comp ((σ b).comp (avgZ σ η V)) +
          S * η (fun k => (b : Matrix n n ℂ) k k) * S =
        (1 / 2 : ℂ) • (θ b + θ ⟨diagonal fun k => (b : Matrix n n ℂ) k k, hD _⟩) := by
  obtain ⟨S, hS, hSS⟩ := exists_correction_root σ η V hV
  exact ⟨S, hS, hSS, correction_identity B hD σ η V θ hθη α hanti hΦ S hS hSS⟩

end Assembly

/-! ### Sharpness on `T_2` -/

section Sharpness

/-- The similarity `L = diag(2, 1)`. -/
def simL : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]

/-- Its inverse `L⁻¹ = diag(1/2, 1)`. -/
noncomputable def simLinv : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, 1]

theorem simLinv_mul_simL : simLinv * simL = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [simL, simLinv, Matrix.mul_apply]

theorem simL_mul_simLinv : simL * simLinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [simL, simLinv, Matrix.mul_apply]

/-- The homomorphism `θ(b) = L b L⁻¹`. -/
noncomputable def thetaT2 (b : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  simL * b * simLinv

/-- The antilinear map `α(b) = conj(diag b)`. -/
noncomputable def alphaT2 (b : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (b 0 0), 0; 0, conj (b 1 1)]

theorem thetaT2_one : thetaT2 1 = 1 := by
  rw [thetaT2, mul_one, simL_mul_simLinv]

theorem thetaT2_mul (b b' : Matrix (Fin 2) (Fin 2) ℂ) :
    thetaT2 (b * b') = thetaT2 b * thetaT2 b' := by
  simp only [thetaT2, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc simLinv simL, simLinv_mul_simL, Matrix.one_mul]

theorem alphaT2_one : alphaT2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [alphaT2]

/-- The symmetrization `(θ(b) + θ(α(b))^*)/2` is the identity on `T_2`: it is the
(completely isometric) inclusion of `T_2` in `M_2(ℂ)`. -/
theorem symmetrization_T2 (a w c : ℂ) :
    (1 / 2 : ℂ) • (thetaT2 !![a, w; 0, c] + (thetaT2 (alphaT2 !![a, w; 0, c]))ᴴ) =
      !![a, w; 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thetaT2, alphaT2, simL, simLinv] <;> ring

/-- `θ(E_{12}) = 2 E_{12}`: the strictly upper corner is doubled, so `‖θ‖ ≥ 2` and the
constant `2` in Theorem 1.4 is attained. -/
theorem thetaT2_single : thetaT2 !![0, 1; 0, 0] = !![0, 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [thetaT2, simL, simLinv, Matrix.mul_apply, Fin.sum_univ_two]

end Sharpness

end OperatorTheoryNotes.DigraphCompleteCorTheorem
