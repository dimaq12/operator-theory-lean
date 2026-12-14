import Mathlib
import OperatorTheoryNotes.LpSpatialRangeAllDimComplete

/-!
# A dimension-free spatial numerical range bound for square-zero perturbations of scalars

Let `W(T) = {φ(T x) : ‖x‖ = 1, ‖φ‖ = 1, φ(x) = 1}` be the spatial numerical range. V. Müller
and Y. Tomilov (arXiv:2606.22693, Question 4.18) ask whether the best constant `C^W_{n,p}` in
`‖f(T)‖ ≤ C · sup_{W(T)} |f|` on `ℓ_p^n` satisfies `C^W_{n,p} ≤ C'_p n^{|1/p - 1/2|}`. That
question is OPEN and is not addressed here. We treat the special class of operators
`T = λ + N` with `N² = 0`, for which the bound holds with an absolute constant.

## Main result

`norm_aeval_le_of_sq_eq_zero`: let `E` be a complex normed space carrying a norming selection
`Φ` (`‖Φ x‖ ≤ 1`, `Φ x x = 1` for unit `x`) which is continuous along complex lines through
the unit sphere (`IsLineNormingSelection`). If `(T - λ)² = 0` and `|f| ≤ M` on `W(T)` then
`‖f(T)‖ ≤ 33 M`. The constant `33` depends on nothing (not on `E`, its dimension, or `p`).

Instances:
* `ℓ_p^n = WithLp p (Fin n → ℂ)`, `1 < p < ∞`, every `n` (`crouzeix_lp_fin_square_zero`);
* `ℓ_p(ι) = lp (fun _ : ι => ℂ) p`, `1 < p < ∞`, for every index type `ι`, in particular
  `ι = ℕ` (`crouzeix_lp_square_zero`). The duality map `lpDual` is built explicitly; norming
  uses Hölder's inequality for series, line continuity uses the Weierstrass M-test.

## Proof

`f(T) = f(λ) + f'(λ) N` (`aeval_smul_one_add_of_mul_self_eq_zero`). Choose `‖v‖ < 1` with
`a := ‖N v‖ > ‖N‖/2` and put `u = N v / a`, so `N u = 0`. For `ζ = e^{iθ}/4` and
`x = u + ζ v` let `y = x/‖x‖`. Then `Φ_y(T y) - λ = a ζ Φ_y(u)/‖x‖` and, since
`Φ_y(x) = ‖x‖`, `Φ_y(u) = ‖x‖ - ζ Φ_y(v)` with `|Φ_y(v)| ≤ ‖v‖ < 1`. Hence the closed curve
`θ ↦ Φ_y(T y) ∈ W(T)` lies within `a/12` of the circle `λ + (a/4) e^{iθ}`. The maximum
principle `norm_eval_le_of_near_circle` gives `|f| ≤ M` on `|z - λ| ≤ a/16`, and Cauchy's
estimate gives `|f'(λ)| ‖N‖ ≤ 16 M ‖N‖ / a ≤ 32 M`.

No modulus of smoothness of `ℓ_p` is used: the near-circle estimate is the elementary identity
`Φ_y(u) = ‖x‖ - ζ Φ_y(v)`, valid for every norming functional in every normed space. Smoothness
enters only qualitatively, through the continuity of the selection along the curve.
-/

open Complex Polynomial Metric Set
open scoped Real

namespace OperatorTheoryNotes.DimensionFreeSmoothNilpotentCrouzeix

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
open OperatorTheoryNotes.LpAlgebraRangeAllDimComplete
open OperatorTheoryNotes.LpSpatialRangeAllDimComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Polynomials of `λ + N` with `N² = 0` -/

theorem aeval_smul_one_add_of_mul_self_eq_zero {N : E →L[ℂ] E} (hN : N * N = 0) (lam : ℂ)
    (f : ℂ[X]) :
    aeval (lam • (1 : E →L[ℂ] E) + N) f
      = f.eval lam • (1 : E →L[ℂ] E) + (derivative f).eval lam • N := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add f g hf hg =>
    rw [map_add, hf, hg, derivative_add, eval_add, eval_add, add_smul, add_smul]
    abel
  | monomial n a ih =>
    have hd : derivative (C a * X ^ n * X) = derivative (C a * X ^ n) * X + C a * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [pow_succ, ← mul_assoc, map_mul, ih, aeval_X, hd]
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_pow, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, hN, smul_zero, add_smul]
    module

/-! ### Norming selections continuous along complex lines -/

/-- A selection of norming functionals of unit vectors that is continuous along every complex
line `ζ ↦ (a + ζ b)/‖a + ζ b‖`, `|ζ| ≤ 1`, `‖b‖ < ‖a‖`. -/
structure IsLineNormingSelection (Φ : E → StrongDual ℂ E) : Prop where
  norm_le : ∀ x : E, ‖x‖ = 1 → ‖Φ x‖ ≤ 1
  apply_self : ∀ x : E, ‖x‖ = 1 → Φ x x = 1
  continuousOn_line : ∀ a b y : E, ‖b‖ < ‖a‖ →
    ContinuousOn (fun ζ : ℂ => Φ (unitVec (a + ζ • b)) y) (closedBall 0 1)

theorem isLineNormingSelection_of_isNormingSelection {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) : IsLineNormingSelection Φ where
  norm_le := hΦ.norm_le
  apply_self := hΦ.apply_self
  continuousOn_line a b y hab := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa using hζ
    have hx : Continuous (fun ζ : ℂ => a + ζ • b) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : a + ζ • b ≠ 0 := by
      intro h
      have h1 : a = -(ζ • b) := eq_neg_of_add_eq_zero_left h
      have h2 : ‖a‖ ≤ ‖b‖ := by
        rw [h1, norm_neg, norm_smul]
        nlinarith [norm_nonneg b]
      linarith
    have hn : ((‖a + ζ • b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    have hinv : ContinuousAt (fun ζ : ℂ => ((‖a + ζ • b‖ : ℂ))⁻¹) ζ :=
      ((Complex.continuous_ofReal.comp (continuous_norm.comp hx)).continuousAt).inv₀ hn
    have hy : ContinuousAt (fun ζ : ℂ => unitVec (a + ζ • b)) ζ := hinv.smul hx.continuousAt
    exact ((hΦ.continuous.continuousAt.comp hy).clm_apply continuousAt_const).continuousWithinAt

theorem IsLineNormingSelection.norm_eq_one {Φ : E → StrongDual ℂ E}
    (hΦ : IsLineNormingSelection Φ) {x : E} (hx : ‖x‖ = 1) : ‖Φ x‖ = 1 := by
  refine le_antisymm (hΦ.norm_le x hx) ?_
  have h := (Φ x).le_opNorm x
  rw [hΦ.apply_self x hx, hx, mul_one, norm_one] at h
  exact h

theorem IsLineNormingSelection.apply_mem {Φ : E → StrongDual ℂ E}
    (hΦ : IsLineNormingSelection Φ) (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    Φ x (T x) ∈ spatialNumericalRange T :=
  ⟨x, Φ x, hx, hΦ.norm_eq_one hx, hΦ.apply_self x hx, rfl⟩

/-! ### The loop around `λ` -/

theorem IsLineNormingSelection.apply_unitVec_self {Φ : E → StrongDual ℂ E}
    (hΦ : IsLineNormingSelection Φ) {x : E} (hx : x ≠ 0) : Φ (unitVec x) x = ‖x‖ := by
  have hxC : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have e : x = ((‖x‖ : ℝ) : ℂ) • unitVec x := by
    simp only [unitVec, smul_smul, mul_inv_cancel₀ hxC, one_smul]
  calc Φ (unitVec x) x = Φ (unitVec x) (((‖x‖ : ℝ) : ℂ) • unitVec x) := congrArg _ e
    _ = ‖x‖ := by rw [map_smul, hΦ.apply_self _ (norm_unitVec hx), smul_eq_mul, mul_one]

/-- The value of the selected numerical range at `(u + ζ v)/‖u + ζ v‖` when `N u = 0` and
`N v = a u`. -/
theorem apply_loop_eq {Φ : E → StrongDual ℂ E} (hΦ : IsLineNormingSelection Φ)
    {N : E →L[ℂ] E} {u v : E} {a : ℝ} (hNu : N u = 0) (hNv : N v = (a : ℂ) • u) (lam ζ : ℂ)
    (hx0 : u + ζ • v ≠ 0) :
    Φ (unitVec (u + ζ • v)) ((lam • (1 : E →L[ℂ] E) + N) (unitVec (u + ζ • v)))
      = lam + ((‖u + ζ • v‖ : ℂ))⁻¹ * (ζ * a) * Φ (unitVec (u + ζ • v)) u := by
  set x := u + ζ • v with hx
  set Y := unitVec x with hY
  have hY1 : ‖Y‖ = 1 := norm_unitVec hx0
  have hNx : N x = (ζ * (a : ℂ)) • u := by
    rw [hx, map_add, map_smul, hNu, hNv, zero_add, smul_smul]
  have hNY : N Y = ((‖x‖ : ℂ))⁻¹ • (ζ * (a : ℂ)) • u := by
    rw [hY, unitVec, map_smul, hNx]
  calc Φ Y ((lam • (1 : E →L[ℂ] E) + N) Y) = Φ Y (lam • Y + N Y) := rfl
    _ = lam + ((‖x‖ : ℂ))⁻¹ * (ζ * a) * Φ Y u := by
      rw [map_add, map_smul, smul_eq_mul, hΦ.apply_self _ hY1, hNY, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_one]
      ring

theorem apply_loop_eq' {Φ : E → StrongDual ℂ E} (hΦ : IsLineNormingSelection Φ)
    {N : E →L[ℂ] E} {u v : E} {a : ℝ} (hNu : N u = 0) (hNv : N v = (a : ℂ) • u) (lam ζ : ℂ)
    (hx0 : u + ζ • v ≠ 0) :
    Φ (unitVec (u + ζ • v)) ((lam • (1 : E →L[ℂ] E) + N) (unitVec (u + ζ • v)))
      = lam + (a : ℂ) * ζ
        - ((‖u + ζ • v‖ : ℂ))⁻¹ * (a : ℂ) * ζ ^ 2 * Φ (unitVec (u + ζ • v)) v := by
  rw [apply_loop_eq hΦ hNu hNv lam ζ hx0]
  have hxC : ((‖u + ζ • v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx0
  set x := u + ζ • v with hx
  set Y := unitVec x with hY
  have h1 : Φ Y x = ‖x‖ := hΦ.apply_unitVec_self hx0
  have h2 : Φ Y x = Φ Y u + ζ * Φ Y v := by
    rw [hx, map_add, map_smul, smul_eq_mul]
  have hu' : Φ Y u = (‖x‖ : ℂ) - ζ * Φ Y v := by rw [← h1, h2]; ring
  rw [hu']
  field_simp
  ring

/-- **A loop in `W(T)` around `λ` of radius comparable to `‖N‖`.** If `N² = 0`, `N ≠ 0` and
`|f| ≤ M` on `W(λ + N)`, then `|f| ≤ M` on a closed disc around `λ` of radius `a/16`, where
`a > ‖N‖/2`. -/
theorem exists_disc_of_mul_self_eq_zero {Φ : E → StrongDual ℂ E} (hΦ : IsLineNormingSelection Φ)
    {N : E →L[ℂ] E} (hN : N * N = 0) (hN0 : N ≠ 0) (lam : ℂ) (f : ℂ[X]) {M : ℝ}
    (hfM : ∀ z ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N), ‖f.eval z‖ ≤ M) :
    ∃ a : ℝ, ‖N‖ / 2 < a ∧ ∀ z ∈ closedBall lam (a / 4 / 4), ‖f.eval z‖ ≤ M := by
  have hNpos : 0 < ‖N‖ := norm_pos_iff.mpr hN0
  obtain ⟨v, hv1, hvN⟩ := N.exists_lt_apply_of_lt_opNorm (r := ‖N‖ / 2) (by linarith)
  set a : ℝ := ‖N v‖ with ha
  have ha0 : 0 < a := by linarith
  refine ⟨a, hvN, ?_⟩
  set u : E := ((a : ℂ))⁻¹ • N v with hu
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hNv : N v = (a : ℂ) • u := by rw [hu, smul_smul, mul_inv_cancel₀ haC, one_smul]
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le, ← ha,
      inv_mul_cancel₀ ha0.ne']
  have hNu : N u = 0 := by
    have h0 : N (N v) = 0 := by rw [← clm_mul_apply, hN]; rfl
    rw [hu, map_smul, h0, smul_zero]
  -- the parametrisation
  set ζ : ℝ → ℂ := fun θ => ((1 / 4 : ℝ) : ℂ) * exp (θ * I) with hζ
  have hζn : ∀ θ, ‖ζ θ‖ = 1 / 4 := fun θ => by
    simp only [hζ]
    rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), mul_one]
  have hζc : Continuous ζ := continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const))
  have hxv : ∀ θ, ‖ζ θ • v‖ ≤ 1 / 4 := fun θ => by
    rw [norm_smul, hζn]; nlinarith [norm_nonneg v]
  have hxlow : ∀ θ, 3 / 4 ≤ ‖u + ζ θ • v‖ := fun θ => by
    have h := norm_sub_norm_le u (-(ζ θ • v))
    rw [sub_neg_eq_add, norm_neg, hu1] at h
    linarith [hxv θ]
  have hx0 : ∀ θ, u + ζ θ • v ≠ 0 := fun θ h => by
    have := hxlow θ; rw [h, norm_zero] at this; linarith
  set γ : ℝ → ℂ := fun θ => Φ (unitVec (u + ζ θ • v))
    ((lam • (1 : E →L[ℂ] E) + N) (unitVec (u + ζ θ • v))) with hγ
  have hγmem : ∀ θ, γ θ ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N) :=
    fun θ => hΦ.apply_mem _ (norm_unitVec (hx0 θ))
  -- distance to the circle
  have hnear : ∀ θ : ℝ, ‖γ θ - (lam + ((a / 4 : ℝ) : ℂ) * exp (θ * I))‖ ≤ (a / 4) / 2 := by
    intro θ
    have hcirc : ((a / 4 : ℝ) : ℂ) * exp (θ * I) = (a : ℂ) * ζ θ := by
      simp only [hζ]; push_cast; ring
    rw [hcirc]
    simp only [hγ]
    rw [apply_loop_eq' hΦ hNu hNv lam (ζ θ) (hx0 θ)]
    have hb : ‖Φ (unitVec (u + ζ θ • v)) v‖ ≤ 1 := by
      have := (Φ (unitVec (u + ζ θ • v))).le_opNorm v
      rw [hΦ.norm_eq_one (norm_unitVec (hx0 θ)), one_mul] at this
      linarith
    set c := Φ (unitVec (u + ζ θ • v)) v
    have e : lam + (a : ℂ) * ζ θ - ((‖u + ζ θ • v‖ : ℂ))⁻¹ * (a : ℂ) * ζ θ ^ 2 * c
        - (lam + (a : ℂ) * ζ θ) = -(((‖u + ζ θ • v‖ : ℂ))⁻¹ * (a : ℂ) * ζ θ ^ 2 * c) := by ring
    rw [e, norm_neg, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg ha0.le, hζn]
    have hxl := hxlow θ
    have hinv : ‖u + ζ θ • v‖⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖u + ζ θ • v‖⁻¹ * a * (1 / 4) ^ 2 * ‖c‖ ≤ 4 / 3 * a * (1 / 4) ^ 2 * 1 := by
          gcongr
      _ ≤ a / 4 / 2 := by nlinarith
  -- continuity and periodicity
  have hγc : Continuous γ := by
    have hg := hΦ.continuousOn_line u v u (by rw [hu1]; exact hv1)
    have hmem : ∀ θ, ζ θ ∈ closedBall (0 : ℂ) 1 := fun θ => by
      rw [mem_closedBall, dist_zero_right, hζn]; norm_num
    have hgc : Continuous (fun θ => Φ (unitVec (u + ζ θ • v)) u) :=
      hg.comp_continuous hζc hmem
    have hxn : Continuous (fun θ => ((‖u + ζ θ • v‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.comp
        (continuous_const.add (hζc.smul continuous_const)))
    have hxC : ∀ θ, ((‖u + ζ θ • v‖ : ℝ) : ℂ) ≠ 0 := fun θ => by
      exact_mod_cast norm_ne_zero_iff.mpr (hx0 θ)
    have hform : γ = fun θ => lam + ((‖u + ζ θ • v‖ : ℂ))⁻¹ * (ζ θ * (a : ℂ))
        * Φ (unitVec (u + ζ θ • v)) u := by
      funext θ
      exact apply_loop_eq hΦ hNu hNv lam (ζ θ) (hx0 θ)
    rw [hform]
    exact continuous_const.add (((hxn.inv₀ hxC).mul (hζc.mul continuous_const)).mul hgc)
  have hper : γ (2 * π) = γ 0 := by
    have : ζ (2 * π) = ζ 0 := by
      simp only [hζ]
      push_cast
      rw [exp_two_pi_mul_I]; simp
    simp only [hγ, this]
  intro z hz
  exact norm_eval_le_of_near_circle hγc hper (by positivity : (0 : ℝ) < a / 4) hnear f
    (fun θ => hfM _ (hγmem θ)) hz

/-! ### Main theorem -/

/-- **Dimension-free bound for square-zero perturbations of scalars.** If `Φ` is a norming
selection continuous along complex lines, `(T - λ)² = 0`, and `|f| ≤ M` on the spatial
numerical range `W(T)`, then `‖f(T)‖ ≤ 33 M`. -/
theorem norm_aeval_le_of_sq_eq_zero {Φ : E → StrongDual ℂ E} (hΦ : IsLineNormingSelection Φ)
    (T : E →L[ℂ] E) (lam : ℂ) (hT : (T - lam • 1) * (T - lam • 1) = 0) (f : ℂ[X]) {M : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ z ∈ spatialNumericalRange T, ‖f.eval z‖ ≤ M) :
    ‖aeval T f‖ ≤ 33 * M := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]; linarith
  set N : E →L[ℂ] E := T - lam • 1 with hNdef
  have hTN : T = lam • (1 : E →L[ℂ] E) + N := by rw [hNdef]; abel
  have hf := aeval_smul_one_add_of_mul_self_eq_zero hT lam f
  rw [← hTN] at hf
  rw [hTN] at hfM
  rw [hf]
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_one_clm_le
  by_cases hN0 : N = 0
  · -- `T = λ`: `λ ∈ W(T)`
    obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector ℂ x (by rw [hx]; norm_num)
    have hmem : lam ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N) := by
      refine ⟨x, φ, hx, hφ, by rw [hφx, hx]; simp, ?_⟩
      change φ (lam • x + N x) = lam
      rw [hN0, show (0 : E →L[ℂ] E) x = 0 from rfl, add_zero, map_smul, hφx, hx, smul_eq_mul]
      simp
    have := hfM lam hmem
    rw [hN0, smul_zero, add_zero, norm_smul]
    calc ‖f.eval lam‖ * ‖(1 : E →L[ℂ] E)‖ ≤ M * 1 := by gcongr
      _ ≤ 33 * M := by linarith
  obtain ⟨a, haN, hdisc⟩ := exists_disc_of_mul_self_eq_zero hΦ hT hN0 lam f hfM
  have hNpos : 0 < ‖N‖ := norm_pos_iff.mpr hN0
  have ha0 : 0 < a := by linarith
  have hR : 0 < a / 4 / 4 := by positivity
  have hflam : ‖f.eval lam‖ ≤ M := hdisc lam (mem_closedBall_self hR.le)
  have hderiv : ‖(derivative f).eval lam‖ ≤ M / (a / 4 / 4) := by
    rw [← Polynomial.deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
      (Polynomial.differentiable f).diffContOnCl fun z hz => hdisc z (sphere_subset_closedBall hz)
  calc ‖f.eval lam • (1 : E →L[ℂ] E) + (derivative f).eval lam • N‖
      ≤ ‖f.eval lam‖ * ‖(1 : E →L[ℂ] E)‖ + ‖(derivative f).eval lam‖ * ‖N‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ M * 1 + M / (a / 4 / 4) * (2 * a) := by
        gcongr
        linarith
    _ = 33 * M := by field_simp; ring

/-- The bound in the form `‖f(T)‖ ≤ 33 · sup_{z ∈ W(T)} |f(z)|` (with `sup ∅ = 0`). -/
theorem norm_aeval_le_sSup_of_sq_eq_zero {Φ : E → StrongDual ℂ E}
    (hΦ : IsLineNormingSelection Φ) (T : E →L[ℂ] E) (lam : ℂ)
    (hT : (T - lam • 1) * (T - lam • 1) = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ 33 * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) := by
  have hbdd : BddAbove ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) := by
    have hV : spatialNumericalRange T ⊆ closedBall 0 ‖T‖ := by
      rintro _ ⟨x, φ, hx, hφ, -, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      calc ‖φ (T x)‖ ≤ ‖φ‖ * ‖T x‖ := φ.le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖x‖) := by rw [hφ]; gcongr; exact T.le_opNorm x
        _ = ‖T‖ := by rw [hx]; ring
    exact ((isCompact_closedBall (0 : ℂ) ‖T‖).bddAbove_image
      (Polynomial.continuous f).norm.continuousOn).mono (Set.image_mono hV)
  rcases (spatialNumericalRange T).eq_empty_or_nonempty with hV | hV
  · have hsub : Subsingleton E := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
      have hmem := hΦ.apply_mem T hx
      rw [hV] at hmem
      exact hmem
    have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, hV, Set.image_empty, Real.sSup_empty, mul_zero]
  · obtain ⟨z0, hz0⟩ := hV
    have hM : 0 ≤ sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨z0, hz0, rfl⟩)
    exact norm_aeval_le_of_sq_eq_zero hΦ T lam hT f hM fun z hz =>
      le_csSup hbdd ⟨z, hz, rfl⟩

/-! ### `ℓ_p^n = WithLp p (Fin n → ℂ)`: a constant independent of `n` -/

section LpFin

open scoped ENNReal

/-- **Square-zero perturbations of scalars on `ℓ_p^n`.** For `1 < p < ∞`, every `n`, every
`T` on `ℓ_p^n` with `(T - λ)² = 0` and every polynomial `f`,
`‖f(T)‖ ≤ 33 · sup_{z ∈ W(T)} |f(z)|`. The constant does not depend on `n` or `p`. -/
theorem crouzeix_lp_fin_square_zero (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (lam : ℂ)
    (hT : (T - lam • 1) * (T - lam • 1) = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ 33 * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  norm_aeval_le_sSup_of_sq_eq_zero
    (isLineNormingSelection_of_isNormingSelection (isNormingSelection_lpDualSel hp)) T lam hT f

end LpFin

/-! ### `ℓ_p(ι)` for an arbitrary index type -/

section LpIota

open scoped ENNReal

theorem rpow_sub_one_mul_le {q s t : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ (q - 1) * t ≤ s ^ q + t ^ q := by
  have hq0 : q - 1 + 1 ≠ 0 := by linarith
  rcases le_total t s with h | h
  · have : s ^ (q - 1) * t ≤ s ^ (q - 1) * s := by gcongr
    have e : s ^ (q - 1) * s = s ^ q := by
      rw [← Real.rpow_add_one' hs hq0]; congr 1; ring
    linarith [Real.rpow_nonneg ht q]
  · have h1 : s ^ (q - 1) * t ≤ t ^ (q - 1) * t := by
      gcongr
    have e : t ^ (q - 1) * t = t ^ q := by
      rw [← Real.rpow_add_one' ht hq0]; congr 1; ring
    linarith [Real.rpow_nonneg hs q]

theorem add_rpow_le_two_rpow_mul {q s t : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ q ≤ 2 ^ q * (s ^ q + t ^ q) := by
  rcases le_total t s with h | h
  · calc (s + t) ^ q ≤ (2 * s) ^ q := by gcongr; linarith
      _ = 2 ^ q * s ^ q := Real.mul_rpow (by norm_num) hs
      _ ≤ 2 ^ q * (s ^ q + t ^ q) := by
        gcongr; linarith [Real.rpow_nonneg ht q]
  · calc (s + t) ^ q ≤ (2 * t) ^ q := by gcongr; linarith
      _ = 2 ^ q * t ^ q := Real.mul_rpow (by norm_num) ht
      _ ≤ 2 ^ q * (s ^ q + t ^ q) := by
        gcongr; linarith [Real.rpow_nonneg hs q]

theorem dualCoeff_ofReal_mul (q : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    dualCoeff q ((r : ℂ) * z) = ((r ^ (q - 1) : ℝ) : ℂ) * dualCoeff q z := by
  by_cases hz : z = 0
  · simp [dualCoeff, hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrz : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  simp only [dualCoeff, hrz, map_mul, Complex.conj_ofReal]
  rw [Real.mul_rpow hr.le hn.le]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem summable_norm_rpow (hp : 1 < p.toReal) (x : lp (fun _ : ι => ℂ) p) :
    Summable fun j => ‖x j‖ ^ p.toReal :=
  (lp.memℓp x).summable (by linarith)

omit [Fact (1 ≤ p)] in
theorem summable_dualCoeff_mul (hp : 1 < p.toReal) (x y : lp (fun _ : ι => ℂ) p) :
    Summable fun j => ‖dualCoeff p.toReal (x j) * y j‖ := by
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    ((summable_norm_rpow hp x).add (summable_norm_rpow hp y))
  rw [norm_mul, norm_dualCoeff hp]
  exact rpow_sub_one_mul_le hp.le (norm_nonneg _) (norm_nonneg _)

omit [Fact (1 ≤ p)] in
/-- Hölder's inequality for the pairing defining the duality map. -/
theorem norm_tsum_dualCoeff_mul_le (hp : 1 < p.toReal) (x y : lp (fun _ : ι => ℂ) p) :
    ‖∑' j, dualCoeff p.toReal (x j) * y j‖
      ≤ (∑' j, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal.conjExponent) * ‖y‖ := by
  set q := p.toReal with hq
  have hpq := Real.HolderConjugate.conjExponent hp
  have hpow : ∀ j, (‖x j‖ ^ (q - 1)) ^ q.conjExponent = ‖x j‖ ^ q := by
    intro j
    rw [← Real.rpow_mul (norm_nonneg _), Real.conjExponent]
    congr 1
    field_simp [show q - 1 ≠ 0 by linarith]
  have hH := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq (f := fun j => ‖y j‖)
    (g := fun j => ‖x j‖ ^ (q - 1)) (fun j => norm_nonneg _) (fun j => by positivity)
    (summable_norm_rpow hp y) (by simp only [hpow]; exact summable_norm_rpow hp x)
  simp only [hpow] at hH
  rw [← lp.norm_eq_tsum_rpow (by linarith : 0 < p.toReal) y] at hH
  calc ‖∑' j, dualCoeff q (x j) * y j‖ ≤ ∑' j, ‖dualCoeff q (x j) * y j‖ :=
        norm_tsum_le_tsum_norm (summable_dualCoeff_mul hp x y)
    _ = ∑' j, ‖y j‖ * ‖x j‖ ^ (q - 1) := by
        congr 1; funext j; rw [norm_mul, norm_dualCoeff hp, mul_comm]
    _ ≤ ‖y‖ * (∑' j, ‖x j‖ ^ q) ^ (1 / q.conjExponent) := hH
    _ = _ := mul_comm _ _

/-- The duality map of `ℓ_p(ι)`: `Φ_x(y) = ∑_j \bar x_j |x_j|^{p-2} y_j`. -/
noncomputable def lpDual (hp : 1 < p.toReal) (x : lp (fun _ : ι => ℂ) p) :
    StrongDual ℂ (lp (fun _ : ι => ℂ) p) :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' j, dualCoeff p.toReal (x j) * y j
      map_add' := fun y z => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_dualCoeff_mul hp x y).of_norm.tsum_add
          (summable_dualCoeff_mul hp x z).of_norm
      map_smul' := fun c y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        congr 1; funext j; ring }
    ((∑' j, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal.conjExponent))
    (fun y => norm_tsum_dualCoeff_mul_le hp x y)

theorem lpDual_apply (hp : 1 < p.toReal) (x y : lp (fun _ : ι => ℂ) p) :
    lpDual hp x y = ∑' j, dualCoeff p.toReal (x j) * y j := rfl

omit [Fact (1 ≤ p)] in
theorem tsum_norm_rpow_eq_one (hp : 1 < p.toReal) {x : lp (fun _ : ι => ℂ) p} (hx : ‖x‖ = 1) :
    ∑' j, ‖x j‖ ^ p.toReal = 1 := by
  rw [← lp.norm_rpow_eq_tsum (by linarith : 0 < p.toReal) x, hx, Real.one_rpow]

theorem lpDual_apply_self (hp : 1 < p.toReal) {x : lp (fun _ : ι => ℂ) p} (hx : ‖x‖ = 1) :
    lpDual hp x x = 1 := by
  rw [lpDual_apply]
  simp_rw [dualCoeff_mul_self hp]
  rw [← Complex.ofReal_tsum, tsum_norm_rpow_eq_one hp hx, Complex.ofReal_one]

theorem norm_lpDual_le (hp : 1 < p.toReal) {x : lp (fun _ : ι => ℂ) p} (hx : ‖x‖ = 1) :
    ‖lpDual hp x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  have h := norm_tsum_dualCoeff_mul_le hp x y
  rw [tsum_norm_rpow_eq_one hp hx, Real.one_rpow, one_mul] at h
  rw [one_mul]
  exact h

omit [Fact (1 ≤ p)] in
theorem continuousOn_tsum_dualCoeff (hp : 1 < p.toReal) (a b y : lp (fun _ : ι => ℂ) p) :
    ContinuousOn (fun ζ : ℂ => ∑' j, dualCoeff p.toReal (a j + ζ * b j) * y j)
      (closedBall 0 1) := by
  set q := p.toReal
  refine continuousOn_tsum (u := fun j => 2 ^ q * (‖a j‖ ^ q + ‖b j‖ ^ q) + ‖y j‖ ^ q)
    (fun j => ?_) ?_ (fun j ζ hζ => ?_)
  · exact (((continuous_dualCoeff hp).comp (continuous_const.add
      (continuous_id.mul continuous_const))).mul continuous_const).continuousOn
  · exact (((summable_norm_rpow hp a).add (summable_norm_rpow hp b)).mul_left _).add
      (summable_norm_rpow hp y)
  · have hζ1 : ‖ζ‖ ≤ 1 := by simpa using hζ
    have h1 : ‖a j + ζ * b j‖ ≤ ‖a j‖ + ‖b j‖ := by
      calc ‖a j + ζ * b j‖ ≤ ‖a j‖ + ‖ζ‖ * ‖b j‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖a j‖ + ‖b j‖ := by nlinarith [norm_nonneg (b j)]
    rw [norm_mul, norm_dualCoeff hp]
    refine (rpow_sub_one_mul_le hp.le (norm_nonneg _) (norm_nonneg _)).trans ?_
    have h2 : ‖a j + ζ * b j‖ ^ q ≤ (‖a j‖ + ‖b j‖) ^ q := by gcongr
    have h3 := add_rpow_le_two_rpow_mul (q := q) (by linarith) (norm_nonneg (a j))
      (norm_nonneg (b j))
    linarith

theorem lpDual_unitVec_apply (hp : 1 < p.toReal) {w : lp (fun _ : ι => ℂ) p} (hw : w ≠ 0)
    (y : lp (fun _ : ι => ℂ) p) :
    lpDual hp (unitVec w) y
      = (((‖w‖⁻¹) ^ (p.toReal - 1) : ℝ) : ℂ) * ∑' j, dualCoeff p.toReal (w j) * y j := by
  have hw0 : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  rw [lpDual_apply, ← tsum_mul_left]
  congr 1; funext j
  have e : (unitVec w) j = ((‖w‖⁻¹ : ℝ) : ℂ) * w j := by
    simp [unitVec, lp.coeFn_smul]
  rw [e, dualCoeff_ofReal_mul _ hw0, mul_assoc]

/-- For `1 < p < ∞` the duality map of `ℓ_p(ι)` is a norming selection continuous along complex
lines, for every index type `ι`. -/
theorem isLineNormingSelection_lpDual (hp : 1 < p.toReal) :
    IsLineNormingSelection (lpDual (ι := ι) hp) where
  norm_le _ hx := norm_lpDual_le hp hx
  apply_self _ hx := lpDual_apply_self hp hx
  continuousOn_line a b y hab := by
    have hne : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + ζ • b ≠ 0 := by
      intro ζ hζ h
      have hζ1 : ‖ζ‖ ≤ 1 := by simpa using hζ
      have h1 : a = -(ζ • b) := eq_neg_of_add_eq_zero_left h
      have h2 : ‖a‖ ≤ ‖b‖ := by
        rw [h1, norm_neg, norm_smul]
        nlinarith [norm_nonneg b]
      linarith
    have hform : EqOn (fun ζ : ℂ => lpDual hp (unitVec (a + ζ • b)) y)
        (fun ζ : ℂ => (((‖a + ζ • b‖⁻¹) ^ (p.toReal - 1) : ℝ) : ℂ)
          * ∑' j, dualCoeff p.toReal (a j + ζ * b j) * y j) (closedBall 0 1) := by
      intro ζ hζ
      show lpDual hp (unitVec (a + ζ • b)) y = _
      rw [lpDual_unitVec_apply hp (hne ζ hζ)]
      rfl
    have hcn : Continuous (fun ζ : ℂ => ‖a + ζ • b‖) :=
      continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hinv : ContinuousOn (fun ζ : ℂ => ‖a + ζ • b‖⁻¹) (closedBall 0 1) :=
      hcn.continuousOn.inv₀ (fun ζ hζ => norm_ne_zero_iff.mpr (hne ζ hζ))
    have hpow : ContinuousOn (fun ζ : ℂ => (‖a + ζ • b‖⁻¹) ^ (p.toReal - 1)) (closedBall 0 1) :=
      hinv.rpow_const (fun _ _ => Or.inr (by linarith))
    exact ((Complex.continuous_ofReal.comp_continuousOn hpow).mul
      (continuousOn_tsum_dualCoeff hp a b y)).congr hform

/-- **Square-zero perturbations of scalars on `ℓ_p(ι)`, any index type.** For `1 < p < ∞`, any
type `ι` (finite, or `ℕ`), every `T` on `ℓ_p(ι)` with `(T - λ)² = 0` and every polynomial `f`,
`‖f(T)‖ ≤ 33 · sup_{z ∈ W(T)} |f(z)|`. -/
theorem crouzeix_lp_square_zero (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (lam : ℂ)
    (hT : (T - lam • 1) * (T - lam • 1) = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ 33 * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  norm_aeval_le_sSup_of_sq_eq_zero (isLineNormingSelection_lpDual hp) T lam hT f

/-- The case `ι = ℕ`: infinite-dimensional `ℓ_p`. -/
theorem crouzeix_lp_nat_square_zero (hp : 1 < p.toReal)
    (T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p) (lam : ℂ)
    (hT : (T - lam • 1) * (T - lam • 1) = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ 33 * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  crouzeix_lp_square_zero hp T lam hT f

end LpIota

end OperatorTheoryNotes.DimensionFreeSmoothNilpotentCrouzeix
