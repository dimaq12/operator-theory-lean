import Mathlib
import OperatorTheoryNotes.CauchyProductCompleteQuadrant

/-!
# Products of generalized Cauchy transforms: the `(2,2)` corner

Question (Gomilko–Tomilov, J. Anal. Math. 155 (2025) 103–163, arXiv:2210.03474, final remarks): for `μⱼ ∈ M⁺_{αⱼ}(ℝ)`, i.e. positive
Borel measures with `∫ (1+|t|)^{-αⱼ} dμⱼ < ∞`, is there `ν ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[ν]` on `ℂ⁺`, where `C_α[μ](z) = ∫ (z+t)^{-α} μ(dt)`?

This file proves the answer is positive at `(α₁, α₂) = (2,2)`, completely and at measure level.

## Kernel identities
* `integral_quadratic_mul_inv_pow_four`: `∫_ℝ q(τ) (z+τ)^{-4} dτ = 0` for every quadratic `q`
  and `Im z > 0` (absolutely convergent, `integrable_quadratic_mul_inv_pow_four`).
* `integral_outerDensity_mul`, `integral_feynmanDensity_mul`: for atoms `s < t`,
  `(z+s)^{-2}(z+t)^{-2} = ∫ (z+τ)^{-4} ν(τ) dτ` both with the Feynman density
  `6(τ-s)(t-τ)/(t-s)³` on `[s,t]` and with the outer density `6(τ-s)(τ-t)/(t-s)³` off `[s,t]`;
  both densities are nonnegative and they differ by a quadratic polynomial, so positive
  representing measures are not unique (`outerDensity_ne_feynmanDensity`).
* `integral_feynman_param` (all real `s, t`) and `outer_param` (`s ≠ t`): parametrized forms.

## Measure-level theorems
* `cauchyTransform_two_mul_two`: finite positive measures, with the Feynman measure (image of
  `μ₁ ⊗ μ₂ ⊗ 6u(1-u)du` under `us + (1-u)t`).
* `cauchyTransform_two_mul_two_hybrid`, `exists_cauchyTransform_two_mul_two_eq`: all of `M⁺₂`.
  The representing measure `hybridMeasure μ₁ μ₂` uses the Feynman kernel when both atoms lie in
  `[-1,∞)` or both in `(-∞,1]`, and the outer kernel (pushed forward along the rays
  `t + v(t-s)`, `s + v(s-t)` with weight `6v(1+v)dv`) for `s < -1 < 1 < t` or `t < -1 < 1 < s`.
  The `M₄`-mass is controlled by `256 κ⁴` resp. `96 κ⁴` times `(1+|s|)^{-2}(1+|t|)^{-2}`
  (`feynman_norm_integral_le`, `outer_piece_le`, using `outer_mass_le_weight`), which justifies
  Fubini; `hybridMeasure_integrable_weightFour` gives `ν ∈ M⁺₄`.

## Open
Uniqueness of representing measures and the exclusion of non-even pairs with
`α₁ + α₂ ≥ 1` are open questions, not proved facts.  The negative side (homogeneous and
lacunary atomic obstructions off the even lattice) needs
uniqueness of representing measures modulo polynomial densities of degree `< α - 1` (a
Stieltjes–Perron type inversion for `C_α`) and the scale asymptotics of the renormalized
Feynman sums; neither is formalized here.  The kernel identity
`integral_quadratic_mul_inv_pow_four` is the annihilation half of that uniqueness statement at
`α = 4`.  The extension to all even corners `(2k, 2l)` is likewise not formalized.
-/

open Real MeasureTheory Set Filter Topology

namespace OperatorTheoryNotes.CauchyProductEvenLattice

/-- The generalized Cauchy transform of integer order, `C_n[μ](z) = ∫ (z+t)^{-n} μ(dt)`. -/
noncomputable def cauchyTransform (n : ℕ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t, ((z + (t : ℂ)) ^ n)⁻¹ ∂μ

section Kernel

variable {z : ℂ}

theorem add_ofReal_ne_zero (hz : 0 < z.im) (τ : ℝ) : z + (τ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem im_le_norm_add_ofReal (τ : ℝ) : z.im ≤ ‖z + (τ : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (z + (τ : ℂ))
  simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h
  exact (le_abs_self _).trans h

theorem norm_add_ofReal_sq (τ : ℝ) : ‖z + (τ : ℂ)‖ ^ 2 = (τ - (-z.re)) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem integrable_inv_norm_sq (hz : 0 < z.im) :
    Integrable (fun τ : ℝ => (‖z + (τ : ℂ)‖ ^ 2)⁻¹) := by
  have h := (ProbabilityTheory.integrable_cauchyPDFReal (-z.re) (γ := z.im.toNNReal)).const_mul
    (π / z.im)
  refine h.congr (Eventually.of_forall fun τ => ?_)
  dsimp only
  simp only [ProbabilityTheory.cauchyPDFReal, Real.coe_toNNReal _ hz.le, norm_add_ofReal_sq]
  have hπ := Real.pi_pos
  have hy := hz.ne'
  field_simp

theorem continuous_inv_pow (hz : 0 < z.im) (k : ℕ) :
    Continuous (fun τ : ℝ => (z + (τ : ℂ))⁻¹ ^ k) :=
  ((continuous_const.add Complex.continuous_ofReal).inv₀ (add_ofReal_ne_zero hz)).pow k

theorem integrable_inv_pow (hz : 0 < z.im) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun τ : ℝ => (z + (τ : ℂ))⁻¹ ^ k) := by
  refine Integrable.mono' ((integrable_inv_norm_sq hz).const_mul (z.im ^ (k - 2))⁻¹)
    (continuous_inv_pow hz k).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hu := im_le_norm_add_ofReal (z := z) τ
  have hy : 0 < z.im ^ (k - 2) := pow_pos hz _
  have hn : 0 < ‖z + (τ : ℂ)‖ := hz.trans_le hu
  rw [norm_pow, norm_inv, inv_pow, ← mul_inv]
  apply inv_anti₀ (by positivity)
  calc z.im ^ (k - 2) * ‖z + (τ : ℂ)‖ ^ 2 ≤ ‖z + (τ : ℂ)‖ ^ (k - 2) * ‖z + (τ : ℂ)‖ ^ 2 := by
        gcongr
    _ = ‖z + (τ : ℂ)‖ ^ k := by rw [← pow_add]; congr 1; omega

/-- The kernel `a₂ (z+τ)^{-2} + a₁ (z+τ)^{-3} + a₀ (z+τ)^{-4}`. -/
noncomputable def quadKernel (a₀ a₁ a₂ z : ℂ) (τ : ℝ) : ℂ :=
  a₂ * (z + (τ : ℂ))⁻¹ ^ 2 + a₁ * (z + (τ : ℂ))⁻¹ ^ 3 + a₀ * (z + (τ : ℂ))⁻¹ ^ 4

/-- A primitive of `quadKernel` in `τ`. -/
noncomputable def quadPrimitive (a₀ a₁ a₂ z : ℂ) (τ : ℝ) : ℂ :=
  -(a₂ * (z + (τ : ℂ))⁻¹ + a₁ / 2 * (z + (τ : ℂ))⁻¹ ^ 2 + a₀ / 3 * (z + (τ : ℂ))⁻¹ ^ 3)

theorem integrable_quadKernel (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) :
    Integrable (quadKernel a₀ a₁ a₂ z) :=
  (((integrable_inv_pow hz le_rfl).const_mul a₂).add
    ((integrable_inv_pow hz (by norm_num)).const_mul a₁)).add
    ((integrable_inv_pow hz (by norm_num)).const_mul a₀)

theorem hasDerivAt_quadPrimitive (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) (τ : ℝ) :
    HasDerivAt (quadPrimitive a₀ a₁ a₂ z) (quadKernel a₀ a₁ a₂ z τ) τ := by
  have hne := add_ofReal_ne_zero hz τ
  have hg : HasDerivAt (fun w : ℂ => (z + w)⁻¹) (-((z + τ)⁻¹ ^ 2)) (τ : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => (z + w)⁻¹) (-1 / (z + τ) ^ 2) τ := by
      have h2 := (hasDerivAt_inv hne).comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_add z)
      convert h2 using 1
      · rfl
      · ring
    convert h1 using 1
    rw [inv_pow, neg_div, one_div]
  have hH := (((hg.const_mul a₂).add ((hg.pow 2).const_mul (a₁ / 2))).add
    ((hg.pow 3).const_mul (a₀ / 3))).neg
  have := hH.comp_ofReal
  convert this using 1
  · funext x
    simp [quadPrimitive]
  · simp only [quadKernel]
    ring

theorem tendsto_inv_add_ofReal_atTop :
    Tendsto (fun τ : ℝ => (z + (τ : ℂ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_left _ z.re tendsto_id)
  have h := Complex.abs_re_le_norm (z + (τ : ℂ))
  simp only [Complex.add_re, Complex.ofReal_re] at h
  exact (le_abs_self _).trans h

theorem tendsto_inv_add_ofReal_atBot :
    Tendsto (fun τ : ℝ => (z + (τ : ℂ))⁻¹) atBot (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_left _ (-z.re)
    tendsto_neg_atBot_atTop)
  have h := Complex.abs_re_le_norm (z + (τ : ℂ))
  simp only [Complex.add_re, Complex.ofReal_re] at h
  have := neg_abs_le (z.re + τ)
  linarith

theorem tendsto_quadPrimitive {l : Filter ℝ}
    (hl : Tendsto (fun τ : ℝ => (z + (τ : ℂ))⁻¹) l (𝓝 0)) (a₀ a₁ a₂ : ℂ) :
    Tendsto (quadPrimitive a₀ a₁ a₂ z) l (𝓝 0) := by
  have := (((hl.const_mul a₂).add ((hl.pow 2).const_mul (a₁ / 2))).add
    ((hl.pow 3).const_mul (a₀ / 3))).neg
  rw [show (0 : ℂ) = -(a₂ * 0 + a₁ / 2 * 0 ^ 2 + a₀ / 3 * 0 ^ 3) by simp]
  exact this

/-- **Annihilation.**  The kernel integrates to zero over the whole line. -/
theorem integral_quadKernel (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) :
    ∫ τ, quadKernel a₀ a₁ a₂ z τ = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_quadPrimitive hz a₀ a₁ a₂)
    (integrable_quadKernel hz a₀ a₁ a₂) (tendsto_quadPrimitive tendsto_inv_add_ofReal_atBot _ _ _)
    (tendsto_quadPrimitive tendsto_inv_add_ofReal_atTop _ _ _)]
  simp

theorem setIntegral_Icc_quadKernel (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) {s t : ℝ} (hst : s ≤ t) :
    ∫ τ in Icc s t, quadKernel a₀ a₁ a₂ z τ =
      quadPrimitive a₀ a₁ a₂ z t - quadPrimitive a₀ a₁ a₂ z s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => hasDerivAt_quadPrimitive hz a₀ a₁ a₂ τ)
    ((integrable_quadKernel hz a₀ a₁ a₂).intervalIntegrable)

theorem setIntegral_compl_Icc_quadKernel (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) {s t : ℝ}
    (hst : s ≤ t) :
    ∫ τ in (Icc s t)ᶜ, quadKernel a₀ a₁ a₂ z τ =
      quadPrimitive a₀ a₁ a₂ z s - quadPrimitive a₀ a₁ a₂ z t := by
  have h := integral_add_compl (μ := volume) measurableSet_Icc (integrable_quadKernel hz a₀ a₁ a₂)
    (s := Icc s t)
  rw [integral_quadKernel hz, setIntegral_Icc_quadKernel hz a₀ a₁ a₂ hst] at h
  linear_combination h

/-- **Quadratic densities lie in the kernel of `C₄`.**  For every quadratic polynomial
`q(τ) = c₀ + c₁ τ + c₂ τ²` (complex coefficients), `∫_ℝ q(τ) (z+τ)^{-4} dτ = 0` for `Im z > 0`
(the integral converges absolutely). -/
theorem integral_quadratic_mul_inv_pow_four (hz : 0 < z.im) (c₀ c₁ c₂ : ℂ) :
    ∫ τ : ℝ, (c₀ + c₁ * τ + c₂ * τ ^ 2) * ((z + τ) ^ 4)⁻¹ = 0 := by
  have h := integral_quadKernel hz (c₀ - c₁ * z + c₂ * z ^ 2) (c₁ - 2 * c₂ * z) c₂
  rw [← h]
  congr 1
  funext τ
  have hne := add_ofReal_ne_zero hz τ
  simp only [quadKernel]
  field_simp
  ring

theorem integrable_quadratic_mul_inv_pow_four (hz : 0 < z.im) (c₀ c₁ c₂ : ℂ) :
    Integrable (fun τ : ℝ => (c₀ + c₁ * τ + c₂ * τ ^ 2) * ((z + τ) ^ 4)⁻¹) := by
  refine (integrable_quadKernel hz (c₀ - c₁ * z + c₂ * z ^ 2) (c₁ - 2 * c₂ * z) c₂).congr
    (Eventually.of_forall fun τ => ?_)
  have hne := add_ofReal_ne_zero hz τ
  simp only [quadKernel]
  field_simp
  ring

end Kernel

/-! ## Atoms: the Feynman and the outer representation at `(2,2)` -/

section Atoms

variable {z : ℂ} {s t : ℝ}

/-- The Feynman density `6 (τ-s)(t-τ)/(t-s)³` on `[s,t]`. -/
noncomputable def feynmanDensity (s t τ : ℝ) : ℝ :=
  (Icc s t).indicator (fun τ => 6 * (τ - s) * (t - τ) / (t - s) ^ 3) τ

/-- The outer density `6 (τ-s)(τ-t)/(t-s)³` off `[s,t]` (zero on `[s,t]`). -/
noncomputable def outerDensity (s t τ : ℝ) : ℝ :=
  (Icc s t)ᶜ.indicator (fun τ => 6 * (τ - s) * (τ - t) / (t - s) ^ 3) τ

theorem feynmanDensity_nonneg (hst : s < t) (τ : ℝ) : 0 ≤ feynmanDensity s t τ := by
  unfold feynmanDensity
  by_cases h : τ ∈ Icc s t
  · rw [indicator_of_mem h]
    have := h.1; have := h.2
    have : 0 < (t - s) ^ 3 := pow_pos (by linarith) 3
    apply div_nonneg _ this.le
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  · rw [indicator_of_notMem h]

theorem outerDensity_nonneg (hst : s < t) (τ : ℝ) : 0 ≤ outerDensity s t τ := by
  unfold outerDensity
  by_cases h : τ ∈ (Icc s t)ᶜ
  · rw [indicator_of_mem h]
    have h' : τ < s ∨ t < τ := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at h
      exact h
    have : 0 < (t - s) ^ 3 := pow_pos (by linarith) 3
    apply div_nonneg _ this.le
    rcases h' with h' | h'
    · nlinarith
    · nlinarith
  · rw [indicator_of_notMem h]

/-- The coefficients of the outer polynomial in the basis `(z+τ)^{-2}, (z+τ)^{-3}, (z+τ)^{-4}`. -/
theorem outer_poly_eq_quadKernel (hz : 0 < z.im) (hst : s ≠ t) (τ : ℝ) :
    ((6 * (τ - s) * (τ - t) / (t - s) ^ 3 : ℝ) : ℂ) * ((z + τ) ^ 4)⁻¹ =
      quadKernel (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z τ := by
  have hne := add_ofReal_ne_zero hz τ
  have hts : (t : ℂ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst.symm)
  simp only [quadKernel]
  push_cast
  field_simp
  ring

/-- **Outer representation of a pair of atoms at `(2,2)`.**  For `s < t` and `Im z > 0`,
`(z+s)^{-2} (z+t)^{-2} = ∫_ℝ (z+τ)^{-4} ν(τ) dτ` with the nonnegative outer density
`ν = 6 (τ-s)(τ-t)/(t-s)³ · 1_{ℝ∖[s,t]}`. -/
theorem integral_outerDensity_mul (hz : 0 < z.im) (hst : s < t) :
    ∫ τ : ℝ, (outerDensity s t τ : ℂ) * ((z + τ) ^ 4)⁻¹ = ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ := by
  have hfun : (fun τ : ℝ => (outerDensity s t τ : ℂ) * ((z + τ) ^ 4)⁻¹) =
      (Icc s t)ᶜ.indicator (quadKernel (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z) := by
    funext τ
    by_cases h : τ ∈ (Icc s t)ᶜ
    · rw [indicator_of_mem h, outerDensity, indicator_of_mem h]
      exact outer_poly_eq_quadKernel hz hst.ne τ
    · rw [indicator_of_notMem h, outerDensity, indicator_of_notMem h]
      simp
  rw [hfun, integral_indicator measurableSet_Icc.compl,
    setIntegral_compl_Icc_quadKernel hz _ _ _ hst.le]
  have hs := add_ofReal_ne_zero hz s
  have ht := add_ofReal_ne_zero hz t
  have hts : (t : ℂ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst.ne')
  simp only [quadPrimitive]
  field_simp
  ring

/-- **Feynman representation of a pair of atoms at `(2,2)`** (density form). -/
theorem integral_feynmanDensity_mul (hz : 0 < z.im) (hst : s < t) :
    ∫ τ : ℝ, (feynmanDensity s t τ : ℂ) * ((z + τ) ^ 4)⁻¹ = ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ := by
  have hfun : (fun τ : ℝ => (feynmanDensity s t τ : ℂ) * ((z + τ) ^ 4)⁻¹) =
      (Icc s t).indicator (fun τ => -quadKernel (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z τ) := by
    funext τ
    by_cases h : τ ∈ Icc s t
    · rw [indicator_of_mem h, feynmanDensity, indicator_of_mem h,
        ← outer_poly_eq_quadKernel hz hst.ne τ]
      push_cast
      ring
    · rw [indicator_of_notMem h, feynmanDensity, indicator_of_notMem h]
      simp
  rw [hfun, integral_indicator measurableSet_Icc, integral_neg,
    setIntegral_Icc_quadKernel hz _ _ _ hst.le]
  have hs := add_ofReal_ne_zero hz s
  have ht := add_ofReal_ne_zero hz t
  have hts : (t : ℂ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst.ne')
  simp only [quadPrimitive]
  field_simp
  ring

/-- **Non-uniqueness among positive measures.**  The Feynman and the outer densities of a pair
of distinct atoms both represent `(z+s)^{-2}(z+t)^{-2}`; they differ by the quadratic polynomial
`6 (τ-s)(τ-t)/(t-s)³` on all of `ℝ`, which `C₄` annihilates
(`integral_quadratic_mul_inv_pow_four`).  Thus positive representing measures in `M⁺₄` are not
unique; uniqueness can hold only modulo quadratic polynomial densities. -/
theorem outerDensity_sub_feynmanDensity (s t τ : ℝ) :
    outerDensity s t τ - feynmanDensity s t τ = 6 * (τ - s) * (τ - t) / (t - s) ^ 3 := by
  unfold outerDensity feynmanDensity
  by_cases h : τ ∈ Icc s t
  · rw [indicator_of_notMem (by simpa using h), indicator_of_mem h]
    ring
  · rw [indicator_of_mem (by simpa using h), indicator_of_notMem h]
    ring

theorem outerDensity_ne_feynmanDensity (hst : s < t) : outerDensity s t ≠ feynmanDensity s t := by
  intro h
  have := outerDensity_sub_feynmanDensity s t (t + 1)
  rw [h, sub_self] at this
  have hp : 0 < (t - s) ^ 3 := pow_pos (by linarith) 3
  have : 0 < 6 * (t + 1 - s) * (t + 1 - t) / (t - s) ^ 3 := by
    apply div_pos _ hp
    nlinarith
  linarith

end Atoms

/-! ## Finite measures: the Feynman parametrization -/

section Feynman

variable {z : ℂ}

theorem feynman_ne_zero (hz : 0 < z.im) (s t u : ℝ) :
    (z + t) + (u : ℂ) * ((z + s) - (z + t)) ≠ 0 := by
  have := add_ofReal_ne_zero hz (u * s + (1 - u) * t)
  convert this using 1
  push_cast
  ring

/-- **Feynman parametrization** (general form): if `z + us + (1-u)t ≠ 0` for `u ∈ [0,1]`, then
`∫₀¹ 6u(1-u) (z + us + (1-u)t)^{-4} du = (z+s)^{-2} (z+t)^{-2}` (also for `s = t`). -/
theorem integral_feynman_param_of_ne (s t : ℝ)
    (hw' : ∀ u ∈ Icc (0 : ℝ) 1, z + ((u * s + (1 - u) * t : ℝ) : ℂ) ≠ 0) :
    ∫ u in (0 : ℝ)..1, ((6 * u * (1 - u) : ℝ) : ℂ) * ((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹
      = ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ := by
  set A : ℂ := z + s with hA
  set B : ℂ := z + t with hB
  have hcast : ∀ u : ℝ, z + ((u * s + (1 - u) * t : ℝ) : ℂ) = B + (u : ℂ) * (A - B) := by
    intro u
    rw [hA, hB]
    push_cast
    ring
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, B + (u : ℂ) * (A - B) ≠ 0 := fun u hu => hcast u ▸ hw' u hu
  have hAne : A ≠ 0 := by
    have := hw 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hBne : B ≠ 0 := by
    have := hw 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => (x : ℂ) ^ 2 * (3 * B + (A - 3 * B) * x) / (B ^ 2 * (B + (x : ℂ) * (A - B)) ^ 3))
      (((6 * u * (1 - u) : ℝ) : ℂ) * ((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹) u := by
    intro u hu
    have h1 : HasDerivAt (fun v : ℂ => v) 1 (u : ℂ) := hasDerivAt_id' _
    have hnum := (h1.pow 2).mul ((h1.const_mul (A - 3 * B)).const_add (3 * B))
    have hden := (((h1.mul_const (A - B)).const_add B).pow 3).const_mul (B ^ 2)
    have hq := hnum.div hden (mul_ne_zero (pow_ne_zero _ hBne) (pow_ne_zero _ (hw u hu)))
    have := hq.comp_ofReal
    convert this using 1
    rw [hcast u]
    have hwu := hw u hu
    push_cast
    simp only [Pi.pow_apply, Pi.mul_apply, pow_one, mul_one, one_mul]
    clear_value A B
    clear hq this hnum hden h1 hcast hw hA hB hw'
    generalize (u : ℂ) = U at hwu ⊢
    field_simp
    ring
  have hcont : ContinuousOn (fun u : ℝ =>
      ((6 * u * (1 - u) : ℝ) : ℂ) * ((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹) (Icc 0 1) := by
    refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
    refine ContinuousOn.inv₀ ((continuous_const.add (Complex.continuous_ofReal.comp
      (by fun_prop))).pow 4).continuousOn (fun u hu => pow_ne_zero _ (hw' u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hderiv u (by rwa [uIcc_of_le zero_le_one] at hu))
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  push_cast
  have e1 : B + (A - B) = A := by ring
  have e2 : 3 * B + (A - 3 * B) = A := by ring
  simp only [one_pow, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, mul_zero, add_zero, zero_div, sub_zero, e1, e2]
  field_simp

/-- **Feynman parametrization** for `Im z > 0` and all real `s, t`. -/
theorem integral_feynman_param (hz : 0 < z.im) (s t : ℝ) :
    ∫ u in (0 : ℝ)..1, ((6 * u * (1 - u) : ℝ) : ℂ) * ((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹
      = ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ :=
  integral_feynman_param_of_ne s t (fun _ _ => add_ofReal_ne_zero hz _)

/-- Real form of the Feynman parametrization. -/
theorem integral_feynman_param_real {a s t : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + (u * s + (1 - u) * t) ≠ 0) :
    ∫ u in (0 : ℝ)..1, 6 * u * (1 - u) * ((a + (u * s + (1 - u) * t)) ^ 4)⁻¹
      = ((a + s) ^ 2)⁻¹ * ((a + t) ^ 2)⁻¹ := by
  have hc := integral_feynman_param_of_ne (z := (a : ℂ)) s t
    (fun u hu => by exact_mod_cast h u hu)
  have key : ((∫ u in (0 : ℝ)..1, 6 * u * (1 - u) * ((a + (u * s + (1 - u) * t)) ^ 4)⁻¹ : ℝ) : ℂ)
      = (((((a + s) ^ 2)⁻¹ * ((a + t) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    calc _ = ∫ u in (0 : ℝ)..1, ((6 * u * (1 - u) : ℝ) : ℂ) *
          (((a : ℂ) + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹ := by
          rw [← intervalIntegral.integral_ofReal]
          congr 1
          funext u
          push_cast
          ring
      _ = _ := by
          rw [hc]
          push_cast
          ring
  exact_mod_cast key

/-- The Beta(2,2) weight `6u(1-u) du` on `(0,1]`. -/
noncomputable def betaWeight : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    (fun u => (((6 * u * (1 - u)).toNNReal : NNReal) : ENNReal))

instance : IsFiniteMeasure betaWeight := by
  have hc : Continuous (fun u : ℝ => 6 * u * (1 - u)) := by fun_prop
  have hi : IntegrableOn (fun u : ℝ => 6 * u * (1 - u)) (Ioc 0 1) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem integral_betaWeight (g : ℝ → ℂ) :
    ∫ u, g u ∂betaWeight = ∫ u in (0 : ℝ)..1, ((6 * u * (1 - u) : ℝ) : ℂ) * g u := by
  have hm : Measurable (fun u : ℝ => (6 * u * (1 - u)).toNNReal) :=
    Measurable.real_toNNReal (by fun_prop)
  rw [betaWeight, integral_withDensity_eq_integral_smul hm,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  have h0 : 0 ≤ 6 * u * (1 - u) := by
    have := hu.1; have := hu.2
    apply mul_nonneg (by linarith) (by linarith)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

/-- The Feynman map `((s,t),u) ↦ us + (1-u)t`. -/
def feynmanMap (p : (ℝ × ℝ) × ℝ) : ℝ := p.2 * p.1.1 + (1 - p.2) * p.1.2

theorem continuous_feynmanMap : Continuous feynmanMap := by
  unfold feynmanMap
  fun_prop

/-- The Feynman measure of `μ₁, μ₂`: the image of `μ₁ ⊗ μ₂ ⊗ 6u(1-u)du` under
`((s,t),u) ↦ us + (1-u)t`.  It is a positive measure, finite when `μ₁, μ₂` are. -/
noncomputable def feynmanMeasure (μ₁ μ₂ : Measure ℝ) : Measure ℝ :=
  ((μ₁.prod μ₂).prod betaWeight).map feynmanMap

instance (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsFiniteMeasure (feynmanMeasure μ₁ μ₂) := by
  unfold feynmanMeasure
  infer_instance

theorem norm_inv_pow_le (hz : 0 < z.im) (n : ℕ) (τ : ℝ) :
    ‖((z + (τ : ℂ)) ^ n)⁻¹‖ ≤ (z.im ^ n)⁻¹ := by
  rw [norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hz n) (pow_le_pow_left₀ hz.le (im_le_norm_add_ofReal τ) n)

/-- **The `(2,2)` product theorem for finite measures.**  For finite positive Borel measures
`μ₁, μ₂` on `ℝ` and `Im z > 0`, `C₂[μ₁](z) C₂[μ₂](z) = C₄[ν](z)` with `ν` the (finite, positive)
Feynman measure. -/
theorem cauchyTransform_two_mul_two (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hz : 0 < z.im) :
    cauchyTransform 2 μ₁ z * cauchyTransform 2 μ₂ z =
      cauchyTransform 4 (feynmanMeasure μ₁ μ₂) z := by
  have hcF : Continuous (fun τ : ℝ => ((z + (τ : ℂ)) ^ 4)⁻¹) := by
    have := continuous_inv_pow hz 4
    simpa [inv_pow] using this
  unfold cauchyTransform feynmanMeasure
  rw [integral_map continuous_feynmanMap.measurable.aemeasurable hcF.aestronglyMeasurable]
  have hint : Integrable (fun p : (ℝ × ℝ) × ℝ => ((z + (feynmanMap p : ℂ)) ^ 4)⁻¹)
      ((μ₁.prod μ₂).prod betaWeight) :=
    Integrable.of_bound (hcF.comp continuous_feynmanMap).aestronglyMeasurable (z.im ^ 4)⁻¹
      (Eventually.of_forall fun p => norm_inv_pow_le hz 4 _)
  rw [integral_prod _ hint]
  have hinner : ∀ q : ℝ × ℝ, ∫ u, ((z + (feynmanMap (q, u) : ℂ)) ^ 4)⁻¹ ∂betaWeight =
      ((z + (q.1 : ℂ)) ^ 2)⁻¹ * ((z + (q.2 : ℂ)) ^ 2)⁻¹ := by
    intro q
    rw [integral_betaWeight]
    exact integral_feynman_param hz q.1 q.2
  simp_rw [hinner]
  exact (integral_prod_mul (fun s : ℝ => ((z + (s : ℂ)) ^ 2)⁻¹)
    (fun t : ℝ => ((z + (t : ℂ)) ^ 2)⁻¹)).symm

end Feynman

/-! ## Measures in `M⁺₂` of infinite mass: the hybrid Feynman/outer measure -/

section Hybrid

variable {z : ℂ}

/-- `κ(z) = 1 + (1 + |Re z|)/Im z`, so that `1 + |τ| ≤ κ(z) |z + τ|`. -/
noncomputable def kappa (z : ℂ) : ℝ := 1 + (1 + |z.re|) / z.im

theorem kappa_pos (hz : 0 < z.im) : 0 < kappa z := by
  unfold kappa
  positivity

theorem one_add_abs_le (hz : 0 < z.im) (τ : ℝ) : 1 + |τ| ≤ kappa z * ‖z + (τ : ℂ)‖ := by
  have h1 := Complex.abs_re_le_norm (z + (τ : ℂ))
  simp only [Complex.add_re, Complex.ofReal_re] at h1
  have h2 := im_le_norm_add_ofReal (z := z) τ
  have h3 : |τ| ≤ |z.re + τ| + |z.re| := by
    have := le_abs_self (z.re + τ); have := neg_abs_le (z.re + τ)
    have := le_abs_self z.re; have := neg_abs_le z.re
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : (1 + |z.re|) ≤ (1 + |z.re|) / z.im * ‖z + (τ : ℂ)‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold kappa
  rw [add_mul, one_mul]
  linarith

theorem norm_inv_pow_le_kappa (hz : 0 < z.im) (n : ℕ) (τ : ℝ) :
    ‖((z + (τ : ℂ)) ^ n)⁻¹‖ ≤ kappa z ^ n * ((1 + |τ|) ^ n)⁻¹ := by
  have hk := kappa_pos hz
  have hn : 0 < ‖z + (τ : ℂ)‖ := hz.trans_le (im_le_norm_add_ofReal τ)
  have h := pow_le_pow_left₀ (by positivity) (one_add_abs_le hz τ) n
  rw [mul_pow] at h
  rw [norm_inv, norm_pow]
  calc (‖z + (τ : ℂ)‖ ^ n)⁻¹ = kappa z ^ n * (kappa z ^ n * ‖z + (τ : ℂ)‖ ^ n)⁻¹ := by
        field_simp
    _ ≤ kappa z ^ n * ((1 + |τ|) ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by positivity)

/-- The `M₂`-weight `(1+|t|)^{-2}`. -/
noncomputable def weightTwo (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

theorem weightTwo_nonneg (t : ℝ) : 0 ≤ weightTwo t := by
  unfold weightTwo
  positivity

theorem continuous_weightTwo : Continuous weightTwo := by
  unfold weightTwo
  exact ((continuous_const.add continuous_abs).pow 2).inv₀
    (fun t => (pow_pos (by positivity : (0 : ℝ) < 1 + |t|) 2).ne')

/-- The region where the Feynman representation is used: both atoms in `[-1,∞)` or both in
`(-∞,1]`.  Its complement is `{s < -1, t > 1} ∪ {s > 1, t < -1}`. -/
def feynmanRegion : Set (ℝ × ℝ) := {q | (-1 ≤ q.1 ∧ -1 ≤ q.2) ∨ (q.1 ≤ 1 ∧ q.2 ≤ 1)}

theorem measurableSet_feynmanRegion : MeasurableSet feynmanRegion := by
  have h1 : MeasurableSet {q : ℝ × ℝ | -1 ≤ q.1 ∧ -1 ≤ q.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have h2 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 1 ∧ q.2 ≤ 1} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  exact h1.union h2

theorem mem_compl_feynmanRegion {q : ℝ × ℝ} (hq : q ∈ feynmanRegionᶜ) :
    (q.1 < -1 ∧ 1 < q.2) ∨ (1 < q.1 ∧ q.2 < -1) := by
  simp only [feynmanRegion, mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and_or, not_le] at hq
  rcases hq with ⟨h1 | h1, h2 | h2⟩
  · exfalso; linarith
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exfalso; linarith

theorem continuousOn_feynman_real {a s t : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + (u * s + (1 - u) * t) ≠ 0) :
    ContinuousOn (fun u : ℝ => 6 * u * (1 - u) * ((a + (u * s + (1 - u) * t)) ^ 4)⁻¹)
      (Icc 0 1) := by
  have h1 : Continuous (fun u : ℝ => 6 * u * (1 - u)) := by fun_prop
  have h2 : Continuous (fun u : ℝ => (a + (u * s + (1 - u) * t)) ^ 4) := by fun_prop
  exact h1.continuousOn.mul (h2.continuousOn.inv₀ (fun u hu => pow_ne_zero 4 (h u hu)))

/-- Pointwise Feynman bound with weight: on the Feynman region,
`∫₀¹ 6u(1-u) |z + τ_u|^{-4} du ≤ 256 κ⁴ (1+|s|)^{-2} (1+|t|)^{-2}`. -/
theorem feynman_norm_integral_le (hz : 0 < z.im) {s t : ℝ} (hq : (s, t) ∈ feynmanRegion) :
    ∫ u in (0 : ℝ)..1, 6 * u * (1 - u) * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹‖
      ≤ 256 * kappa z ^ 4 * (weightTwo s * weightTwo t) := by
  have hk := kappa_pos hz
  -- choose the real comparison point `a = ±2`
  obtain ⟨a, ha_ne, ha_abs, ha_s, ha_t⟩ : ∃ a : ℝ, (∀ u ∈ Icc (0 : ℝ) 1,
      a + (u * s + (1 - u) * t) ≠ 0) ∧ (∀ τ : ℝ, |a + τ| ≤ 2 * (1 + |τ|)) ∧
      1 + |s| ≤ 2 * |a + s| ∧ 1 + |t| ≤ 2 * |a + t| := by
    rcases hq with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · refine ⟨2, fun u hu => ?_, fun τ => ?_, ?_, ?_⟩
      · have := hu.1; have := hu.2
        have : -1 ≤ u * s + (1 - u) * t := by nlinarith
        linarith
      · have := abs_add_le (2 : ℝ) τ
        rw [abs_two] at this; linarith [abs_nonneg τ]
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + s)]
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + t)]
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
    · refine ⟨-2, fun u hu => ?_, fun τ => ?_, ?_, ?_⟩
      · have := hu.1; have := hu.2
        have : u * s + (1 - u) * t ≤ 1 := by nlinarith
        linarith
      · have := abs_add_le (-2 : ℝ) τ
        rw [abs_neg, abs_two] at this; linarith [abs_nonneg τ]
      · rw [abs_of_nonpos (by linarith : -2 + s ≤ 0)]
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      · rw [abs_of_nonpos (by linarith : -2 + t ≤ 0)]
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, 6 * u * (1 - u) * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹‖
      ≤ 16 * kappa z ^ 4 * (6 * u * (1 - u) * ((a + (u * s + (1 - u) * t)) ^ 4)⁻¹) := by
    intro u hu
    set τ := u * s + (1 - u) * t
    have h6 : 0 ≤ 6 * u * (1 - u) := by
      have := hu.1; have := hu.2
      exact mul_nonneg (by linarith) (by linarith)
    have hb := norm_inv_pow_le_kappa hz 4 τ
    have hat : 0 < |a + τ| := abs_pos.2 (ha_ne u hu)
    have h1 : ((1 + |τ|) ^ 4)⁻¹ ≤ 16 * ((a + τ) ^ 4)⁻¹ := by
      have e : (a + τ) ^ 4 = |a + τ| ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      have hle : |a + τ| ^ 4 ≤ 16 * (1 + |τ|) ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (ha_abs τ) 4
        linarith [show (2 * (1 + |τ|)) ^ 4 = 16 * (1 + |τ|) ^ 4 by ring]
      have hp : 0 < 1 + |τ| := by positivity
      rw [e]
      calc ((1 + |τ|) ^ 4)⁻¹ = 16 * (16 * (1 + |τ|) ^ 4)⁻¹ := by field_simp
        _ ≤ 16 * (|a + τ| ^ 4)⁻¹ := by gcongr
    calc 6 * u * (1 - u) * ‖((z + (τ : ℂ)) ^ 4)⁻¹‖
        ≤ 6 * u * (1 - u) * (kappa z ^ 4 * (16 * ((a + τ) ^ 4)⁻¹)) := by
          gcongr
          exact hb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = _ := by ring
  have hcf : Continuous (fun u : ℝ =>
      6 * u * (1 - u) * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ 4)⁻¹‖) := by
    refine (by fun_prop : Continuous fun u : ℝ => 6 * u * (1 - u)).mul (Continuous.norm ?_)
    refine Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.comp
      (by fun_prop))).pow 4) (fun u => pow_ne_zero _ (add_ofReal_ne_zero hz _))
  have hcg : ContinuousOn (fun u : ℝ =>
      16 * kappa z ^ 4 * (6 * u * (1 - u) * ((a + (u * s + (1 - u) * t)) ^ 4)⁻¹)) (Icc 0 1) := by
    exact continuousOn_const.mul (continuousOn_feynman_real ha_ne)
  refine (intervalIntegral.integral_mono_on zero_le_one (hcf.intervalIntegrable _ _)
    (hcg.intervalIntegrable_of_Icc zero_le_one) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_feynman_param_real ha_ne]
  have hw : ∀ r : ℝ, 1 + |r| ≤ 2 * |a + r| → ((a + r) ^ 2)⁻¹ ≤ 4 * weightTwo r := by
    intro r hr
    unfold weightTwo
    have hpos : 0 < |a + r| := by
      have := abs_nonneg r
      linarith
    have hne : a + r ≠ 0 := abs_pos.1 hpos
    have hle : (1 + |r|) ^ 2 ≤ 4 * (a + r) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hr 2
      rw [mul_pow, sq_abs] at this
      linarith
    have hp : 0 < 1 + |r| := by positivity
    calc ((a + r) ^ 2)⁻¹ = 4 * (4 * (a + r) ^ 2)⁻¹ := by field_simp
      _ ≤ 4 * ((1 + |r|) ^ 2)⁻¹ := by gcongr
  have h1 := hw s ha_s
  have h2 := hw t ha_t
  have hsq : 0 ≤ ((a + s) ^ 2)⁻¹ := by positivity
  have hk4 : 0 ≤ 16 * kappa z ^ 4 := by positivity
  calc 16 * kappa z ^ 4 * (((a + s) ^ 2)⁻¹ * ((a + t) ^ 2)⁻¹)
      ≤ 16 * kappa z ^ 4 * ((4 * weightTwo s) * (4 * weightTwo t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity)
          (by linarith [weightTwo_nonneg s])) hk4
    _ = _ := by ring

theorem integral_betaWeight_real (g : ℝ → ℝ) :
    ∫ u, g u ∂betaWeight = ∫ u in (0 : ℝ)..1, 6 * u * (1 - u) * g u := by
  have hm : Measurable (fun u : ℝ => (6 * u * (1 - u)).toNNReal) :=
    Measurable.real_toNNReal (by fun_prop)
  rw [betaWeight, integral_withDensity_eq_integral_smul hm,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  have h0 : 0 ≤ 6 * u * (1 - u) := by
    have := hu.1; have := hu.2
    apply mul_nonneg (by linarith) (by linarith)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]

/-- The weight `6v(1+v) dv` on `(0,∞)` (infinite measure). -/
noncomputable def gammaWeight : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun v => (((6 * v * (1 + v)).toNNReal : NNReal) : ENNReal))

instance : SFinite gammaWeight := by
  unfold gammaWeight
  infer_instance

theorem measurable_gammaDensity : Measurable (fun v : ℝ => (6 * v * (1 + v)).toNNReal) :=
  Measurable.real_toNNReal (by fun_prop)

theorem integral_gammaWeight (g : ℝ → ℂ) :
    ∫ v, g v ∂gammaWeight = ∫ v in Ioi (0 : ℝ), ((6 * v * (1 + v) : ℝ) : ℂ) * g v := by
  rw [gammaWeight, integral_withDensity_eq_integral_smul measurable_gammaDensity]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have h0 : 0 ≤ 6 * v * (1 + v) := by
    have : (0 : ℝ) < v := hv
    positivity
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

theorem integral_gammaWeight_real (g : ℝ → ℝ) :
    ∫ v, g v ∂gammaWeight = ∫ v in Ioi (0 : ℝ), 6 * v * (1 + v) * g v := by
  rw [gammaWeight, integral_withDensity_eq_integral_smul measurable_gammaDensity]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have h0 : 0 ≤ 6 * v * (1 + v) := by
    have : (0 : ℝ) < v := hv
    positivity
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]

theorem integrable_gammaWeight_of {g : ℝ → ℂ}
    (h : IntegrableOn (fun v => ((6 * v * (1 + v) : ℝ) : ℂ) * g v) (Ioi 0)) :
    Integrable g gammaWeight := by
  rw [gammaWeight, integrable_withDensity_iff_integrable_smul measurable_gammaDensity]
  refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
  have h0 : 0 ≤ 6 * v * (1 + v) := by
    have : (0 : ℝ) < v := hv
    positivity
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

theorem tendsto_inv_affine (hz : 0 < z.im) (c e : ℝ) (he : e ≠ 0) :
    Tendsto (fun v : ℝ => (z + ((c + v * e : ℝ) : ℂ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  have hk := kappa_pos hz
  have hlin : Tendsto (fun v : ℝ => (id v * |e| + -|c|) / kappa z) atTop atTop :=
    Tendsto.atTop_div_const hk (tendsto_atTop_add_const_right _ (-|c|)
      (tendsto_id.atTop_mul_const (abs_pos.2 he)))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with v hv
  have h1 := one_add_abs_le hz (c + v * e)
  have h2 : v * |e| - |c| ≤ |c + v * e| := by
    have := abs_sub_abs_le_abs_sub (v * e) (-c)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg hv, add_comm (v * e)] at this
    exact this
  rw [div_le_iff₀ hk]
  simp only [id]
  nlinarith [abs_nonneg (c + v * e)]

/-- The kernel along an affine ray `τ = c + v e`, `v > 0`, integrates to `-H(c)`. -/
theorem affine_quadKernel (hz : 0 < z.im) (a₀ a₁ a₂ : ℂ) (c e : ℝ) (he : e ≠ 0) :
    IntegrableOn (fun v : ℝ => (e : ℂ) * quadKernel a₀ a₁ a₂ z (c + v * e)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), (e : ℂ) * quadKernel a₀ a₁ a₂ z (c + v * e) =
        -quadPrimitive a₀ a₁ a₂ z c := by
  have hint : Integrable (fun v : ℝ => (e : ℂ) * quadKernel a₀ a₁ a₂ z (c + v * e)) :=
    (((integrable_quadKernel hz a₀ a₁ a₂).comp_add_left c).comp_mul_right' he).const_mul _
  refine ⟨hint.integrableOn, ?_⟩
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun v : ℝ => quadPrimitive a₀ a₁ a₂ z (c + v * e))
      ((e : ℂ) * quadKernel a₀ a₁ a₂ z (c + v * e)) v := by
    intro v _
    have h := (hasDerivAt_quadPrimitive hz a₀ a₁ a₂ (c + v * e)).scomp v
      (((hasDerivAt_id v).mul_const e).const_add c)
    convert h using 1
    · rfl
    · rw [Complex.real_smul]
      push_cast
      ring
  have htend : Tendsto (fun v : ℝ => quadPrimitive a₀ a₁ a₂ z (c + v * e)) atTop (𝓝 0) := by
    have hl := tendsto_inv_affine hz c e he
    have := (((hl.const_mul a₂).add ((hl.pow 2).const_mul (a₁ / 2))).add
      ((hl.pow 3).const_mul (a₀ / 3))).neg
    rw [show (0 : ℂ) = -(a₂ * 0 + a₁ / 2 * 0 ^ 2 + a₀ / 3 * 0 ^ 3) by simp]
    exact this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn htend]
  simp

theorem quadPrimitive_outer_sub (hz : 0 < z.im) {s t : ℝ} (hst : s ≠ t) :
    quadPrimitive (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z s -
      quadPrimitive (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z t =
      ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ := by
  have hs := add_ofReal_ne_zero hz s
  have ht := add_ofReal_ne_zero hz t
  have hts : (t : ℂ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst.symm)
  simp only [quadPrimitive]
  field_simp
  ring

/-- **Outer representation, parametrized form.**  For `s ≠ t` and `Im z > 0`,
`∫₀^∞ 6v(1+v) [(z + t + v(t-s))^{-4} + (z + s + v(s-t))^{-4}] dv = (z+s)^{-2}(z+t)^{-2}`;
both integrals converge absolutely. -/
theorem outer_param (hz : 0 < z.im) {s t : ℝ} (hst : s ≠ t) :
    IntegrableOn (fun v : ℝ => ((6 * v * (1 + v) : ℝ) : ℂ) *
        ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ 4)⁻¹) (Ioi 0) ∧
    IntegrableOn (fun v : ℝ => ((6 * v * (1 + v) : ℝ) : ℂ) *
        ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ 4)⁻¹) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), ((6 * v * (1 + v) : ℝ) : ℂ) * ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ 4)⁻¹)
      + (∫ v in Ioi (0 : ℝ), ((6 * v * (1 + v) : ℝ) : ℂ) *
          ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ 4)⁻¹)
      = ((z + s) ^ 2)⁻¹ * ((z + t) ^ 2)⁻¹ := by
  have hts : (t : ℂ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst.symm)
  have hR : (fun v : ℝ => ((6 * v * (1 + v) : ℝ) : ℂ) *
      ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ 4)⁻¹) = fun v : ℝ => ((t - s : ℝ) : ℂ) *
      quadKernel (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z
        (t + v * (t - s)) := by
    funext v
    rw [← outer_poly_eq_quadKernel hz hst]
    push_cast
    field_simp
    ring
  have hL : (fun v : ℝ => ((6 * v * (1 + v) : ℝ) : ℂ) *
      ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ 4)⁻¹) = fun v : ℝ => -(((s - t : ℝ) : ℂ) *
      quadKernel (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
        (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) z
        (s + v * (s - t))) := by
    funext v
    rw [← outer_poly_eq_quadKernel hz hst]
    push_cast
    field_simp
    ring
  obtain ⟨iR, eR⟩ := affine_quadKernel hz (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
    (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) t (t - s)
    (sub_ne_zero.2 hst.symm)
  obtain ⟨iL, eL⟩ := affine_quadKernel hz (6 / ((t : ℂ) - s) ^ 3 * ((z + s) * (z + t)))
    (-(6 / ((t : ℂ) - s) ^ 3) * (2 * z + s + t)) (6 / ((t : ℂ) - s) ^ 3) s (s - t)
    (sub_ne_zero.2 hst)
  refine ⟨hR ▸ iR, hL ▸ iL.neg, ?_⟩
  rw [hR, hL, integral_neg, eR, eL, ← quadPrimitive_outer_sub hz hst]
  ring

/-- Closed-form outer mass: `∫₀^∞ 6v(1+v) (P + v(P+Q))^{-4} dv = (3P+Q)/(P²(P+Q)³)`. -/
theorem outer_mass_integral {P Q : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) :
    IntegrableOn (fun v : ℝ => 6 * v * (1 + v) * ((P + v * (P + Q)) ^ 4)⁻¹) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), 6 * v * (1 + v) * ((P + v * (P + Q)) ^ 4)⁻¹ =
        (3 * P + Q) / (P ^ 2 * (P + Q) ^ 3) := by
  have hPQ : 0 < P + Q := by linarith
  set G : ℝ → ℝ := fun v => 6 / (P + Q) ^ 3 * (-(P + v * (P + Q))⁻¹ -
    (Q - P) / 2 * (P + v * (P + Q))⁻¹ ^ 2 + P * Q / 3 * (P + v * (P + Q))⁻¹ ^ 3) with hG
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt G
      (6 * v * (1 + v) * ((P + v * (P + Q)) ^ 4)⁻¹) v := by
    intro v hv
    have hv0 : (0 : ℝ) ≤ v := hv
    have hτ : P + v * (P + Q) ≠ 0 := by positivity
    have hlin : HasDerivAt (fun x : ℝ => P + x * (P + Q)) (P + Q) v := by
      simpa using ((hasDerivAt_id v).mul_const (P + Q)).const_add P
    have hi := (hasDerivAt_inv hτ).comp v hlin
    have := (((hi.neg.sub ((hi.pow 2).const_mul ((Q - P) / 2))).add
      ((hi.pow 3).const_mul (P * Q / 3)))).const_mul (6 / (P + Q) ^ 3)
    convert this using 1
    · funext y
      simp only [hG, Function.comp_apply, Pi.pow_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
    · simp only [Function.comp_apply]
      generalize hX : P + v * (P + Q) = X at hτ ⊢
      have hv' : v = (X - P) / (P + Q) := by
        rw [eq_div_iff hPQ.ne']
        linarith
      rw [hv']
      simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, pow_one,
        Nat.cast_ofNat]
      field_simp
      ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ 6 * v * (1 + v) * ((P + v * (P + Q)) ^ 4)⁻¹ := by
    intro v hv
    have : (0 : ℝ) < v := hv
    positivity
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hτ : Tendsto (fun v : ℝ => P + v * (P + Q)) atTop atTop :=
      tendsto_atTop_add_const_left _ P (tendsto_id.atTop_mul_const hPQ)
    have hi := tendsto_inv_atTop_zero.comp hτ
    have := ((((hi.neg.sub ((hi.pow 2).const_mul ((Q - P) / 2))).add
      ((hi.pow 3).const_mul (P * Q / 3)))).const_mul (6 / (P + Q) ^ 3))
    simpa [hG, Function.comp_def] using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp only [hG]
  field_simp
  ring

theorem abs_affine_of {a b v : ℝ} (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) (hv : 0 ≤ v) :
    |b + v * (b - a)| = |b| + v * (|b| + |a|) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos (by nlinarith : 0 < b + v * (b - a)), abs_of_pos (by linarith : 0 < b),
      abs_of_neg (by linarith : a < 0)]
    ring
  · rw [abs_of_neg (by nlinarith : b + v * (b - a) < 0), abs_of_neg (by linarith : b < 0),
      abs_of_pos (by linarith : 0 < a)]
    ring

/-- Outer piece bound with weight. -/
theorem outer_norm_integral_le (hz : 0 < z.im) {a b : ℝ}
    (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) :
    ∫ v, ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ 4)⁻¹‖ ∂gammaWeight ≤
      kappa z ^ 4 * ((3 * |b| + |a|) / (|b| ^ 2 * (|b| + |a|) ^ 3)) := by
  have hb1 : 1 ≤ |b| := by
    rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨hI, hE⟩ := outer_mass_integral (P := |b|) (Q := |a|) (by linarith) (abs_nonneg a)
  rw [integral_gammaWeight_real, ← hE, ← integral_const_mul]
  have hk := kappa_pos hz
  have hab : a ≠ b := by
    intro e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hC : IntegrableOn (fun v : ℝ => ‖((6 * v * (1 + v) : ℝ) : ℂ) *
      ((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ 4)⁻¹‖) (Ioi 0) := (outer_param hz hab).1.norm
  refine setIntegral_mono_on (IntegrableOn.congr_fun hC (fun v hv => ?_) measurableSet_Ioi)
    (hI.const_mul _) measurableSet_Ioi (fun v hv => ?_)
  · have : (0 : ℝ) < v := hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · have hv0 : (0 : ℝ) < v := hv
    have hb := norm_inv_pow_le_kappa hz 4 (b + v * (b - a))
    rw [abs_affine_of h hv0.le] at hb
    have hX : 0 < |b| + v * (|b| + |a|) := by positivity
    have h1 : ((1 + (|b| + v * (|b| + |a|))) ^ 4)⁻¹ ≤ ((|b| + v * (|b| + |a|)) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hX.le (by linarith) 4)
    have h6 : 0 ≤ 6 * v * (1 + v) := by positivity
    calc 6 * v * (1 + v) * ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ 4)⁻¹‖
        ≤ 6 * v * (1 + v) * (kappa z ^ 4 * ((|b| + v * (|b| + |a|)) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) h6
      _ = _ := by ring

theorem outer_piece_le (hz : 0 < z.im) {a b : ℝ} (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) :
    ∫ v, ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ 4)⁻¹‖ ∂gammaWeight ≤
      96 * kappa z ^ 4 * (weightTwo a * weightTwo b) := by
  have hab1 : 1 ≤ |a| ∧ 1 ≤ |b| := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_neg (by linarith : a < 0), abs_of_pos (by linarith : 0 < b)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith : 0 < a), abs_of_neg (by linarith : b < 0)]
      constructor <;> linarith
  have hm := CauchyProductCompleteQuadrant.outer_mass_le_weight hab1.1 hab1.2
  have hpos : 0 ≤ (3 * |a| + |b|) / (|a| ^ 2 * (|a| + |b|) ^ 3) := by positivity
  have hk : 0 ≤ kappa z ^ 4 := by positivity
  refine (outer_norm_integral_le hz h).trans ?_
  rw [add_comm |b| |a|]
  calc kappa z ^ 4 * ((3 * |b| + |a|) / (|b| ^ 2 * (|a| + |b|) ^ 3))
      ≤ kappa z ^ 4 * (96 / ((1 + |a|) ^ 2 * (1 + |b|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hk
    _ = 96 * kappa z ^ 4 * (weightTwo a * weightTwo b) := by
        unfold weightTwo
        rw [div_eq_mul_inv, mul_inv]
        ring

/-- The outer rays `((s,t),v) ↦ t + v(t-s)` and `((s,t),v) ↦ s + v(s-t)`. -/
def outerMapRight (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.2 + p.2 * (p.1.2 - p.1.1)

/-- See `outerMapRight`. -/
def outerMapLeft (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.1 + p.2 * (p.1.1 - p.1.2)

theorem continuous_outerMapRight : Continuous outerMapRight := by
  unfold outerMapRight
  fun_prop

theorem continuous_outerMapLeft : Continuous outerMapLeft := by
  unfold outerMapLeft
  fun_prop

/-- **The hybrid representing measure at `(2,2)`.**  The Feynman measure of `μ₁ ⊗ μ₂` restricted
to the Feynman region, plus the outer measures (pushed forward along the two outer rays) of
`μ₁ ⊗ μ₂` restricted to the complement `{s < -1, t > 1} ∪ {s > 1, t < -1}`. -/
noncomputable def hybridMeasure (μ₁ μ₂ : Measure ℝ) : Measure ℝ :=
  (((μ₁.prod μ₂).restrict feynmanRegion).prod betaWeight).map feynmanMap +
  (((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod gammaWeight).map outerMapRight +
  (((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod gammaWeight).map outerMapLeft

theorem continuous_inv_pow_four (hz : 0 < z.im) :
    Continuous (fun τ : ℝ => ((z + (τ : ℂ)) ^ 4)⁻¹) := by
  have := continuous_inv_pow hz 4
  simpa [inv_pow] using this

theorem map_prod_piece (hz : 0 < z.im) {m : Measure (ℝ × ℝ)} [SFinite m] {ρ : Measure ℝ}
    [SFinite ρ] {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ)
    (hi : ∀ᵐ q ∂m, Integrable (fun v => ((z + (φ (q, v) : ℂ)) ^ 4)⁻¹) ρ)
    (hK : Integrable (fun q => ∫ v, ‖((z + (φ (q, v) : ℂ)) ^ 4)⁻¹‖ ∂ρ) m) :
    Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ 4)⁻¹) ((m.prod ρ).map φ) ∧
    ∫ τ, ((z + (τ : ℂ)) ^ 4)⁻¹ ∂((m.prod ρ).map φ) =
      ∫ q, ∫ v, ((z + (φ (q, v) : ℂ)) ^ 4)⁻¹ ∂ρ ∂m ∧
    Integrable (fun q => ∫ v, ((z + (φ (q, v) : ℂ)) ^ 4)⁻¹ ∂ρ) m := by
  have hcF := continuous_inv_pow_four hz
  have hF : Integrable (fun p => ((z + (φ p : ℂ)) ^ 4)⁻¹) (m.prod ρ) :=
    (integrable_prod_iff (f := fun p => ((z + (φ p : ℂ)) ^ 4)⁻¹)
      (hcF.comp hφ).aestronglyMeasurable).2 ⟨hi, hK⟩
  refine ⟨(integrable_map_measure hcF.aestronglyMeasurable hφ.measurable.aemeasurable).2 hF,
    ?_, hF.integral_prod_left⟩
  rw [integral_map hφ.measurable.aemeasurable hcF.aestronglyMeasurable, integral_prod _ hF]

theorem integrable_norm_integral_of_bound (hz : 0 < z.im) {μ₁ μ₂ : Measure ℝ} [SFinite μ₁]
    [SFinite μ₂] (h₁ : Integrable weightTwo μ₁) (h₂ : Integrable weightTwo μ₂)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {ρ : Measure ℝ} [SFinite ρ]
    {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ) (C : ℝ)
    (hb : ∀ q ∈ S, ∫ v, ‖((z + (φ (q, v) : ℂ)) ^ 4)⁻¹‖ ∂ρ ≤ C * (weightTwo q.1 * weightTwo q.2)) :
    Integrable (fun q => ∫ v, ‖((z + (φ (q, v) : ℂ)) ^ 4)⁻¹‖ ∂ρ) ((μ₁.prod μ₂).restrict S) := by
  have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => ‖((z + (φ p : ℂ)) ^ 4)⁻¹‖)
      (((μ₁.prod μ₂).restrict S).prod ρ) :=
    ((continuous_inv_pow_four hz).comp hφ).norm.aestronglyMeasurable
  refine Integrable.mono' (((h₁.mul_prod h₂).const_mul C).restrict (s := S))
    hm.integral_prod_right' ?_
  refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun q hq => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb q hq

theorem ne_of_mem_compl_feynmanRegion {q : ℝ × ℝ} (hq : q ∈ feynmanRegionᶜ) : q.1 ≠ q.2 := by
  intro e
  rcases mem_compl_feynmanRegion hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- **The `(2,2)` product theorem on `M⁺₂`.**  Let `μ₁, μ₂` be positive (s-finite) Borel measures
on `ℝ` with `∫ (1+|t|)^{-2} dμᵢ < ∞`.  For every `z` with `Im z > 0`, `(z+τ)^{-4}` is integrable
for the positive hybrid measure `ν = hybridMeasure μ₁ μ₂`, and
`C₂[μ₁](z) C₂[μ₂](z) = C₄[ν](z)`. -/
theorem cauchyTransform_two_mul_two_hybrid (μ₁ μ₂ : Measure ℝ) [SFinite μ₁] [SFinite μ₂]
    (h₁ : Integrable weightTwo μ₁) (h₂ : Integrable weightTwo μ₂) (hz : 0 < z.im) :
    Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ 4)⁻¹) (hybridMeasure μ₁ μ₂) ∧
    cauchyTransform 2 μ₁ z * cauchyTransform 2 μ₂ z =
      cauchyTransform 4 (hybridMeasure μ₁ μ₂) z := by
  have hSc : MeasurableSet feynmanRegionᶜ := measurableSet_feynmanRegion.compl
  -- Feynman piece
  obtain ⟨iF, eF, -⟩ := map_prod_piece hz (m := (μ₁.prod μ₂).restrict feynmanRegion)
    (ρ := betaWeight) continuous_feynmanMap
    (Eventually.of_forall fun q => Integrable.of_bound
      ((continuous_inv_pow_four hz).comp (continuous_feynmanMap.comp
        (by fun_prop : Continuous fun v : ℝ => (q, v)))).aestronglyMeasurable (z.im ^ 4)⁻¹
      (Eventually.of_forall fun v => norm_inv_pow_le hz 4 _))
    (integrable_norm_integral_of_bound hz h₁ h₂ measurableSet_feynmanRegion continuous_feynmanMap
      (256 * kappa z ^ 4) (fun q hq => by
        rw [integral_betaWeight_real]
        exact feynman_norm_integral_le hz (s := q.1) (t := q.2) hq))
  -- right outer piece
  obtain ⟨iR, eR, iR'⟩ := map_prod_piece hz (m := (μ₁.prod μ₂).restrict feynmanRegionᶜ)
    (ρ := gammaWeight) continuous_outerMapRight
    ((ae_restrict_iff' hSc).2 (Eventually.of_forall fun q hq =>
      integrable_gammaWeight_of (outer_param hz (ne_of_mem_compl_feynmanRegion hq)).1))
    (integrable_norm_integral_of_bound hz h₁ h₂ hSc continuous_outerMapRight
      (96 * kappa z ^ 4) (fun q hq => outer_piece_le hz (a := q.1) (b := q.2)
        (mem_compl_feynmanRegion hq)))
  -- left outer piece
  obtain ⟨iL, eL, iL'⟩ := map_prod_piece hz (m := (μ₁.prod μ₂).restrict feynmanRegionᶜ)
    (ρ := gammaWeight) continuous_outerMapLeft
    ((ae_restrict_iff' hSc).2 (Eventually.of_forall fun q hq =>
      integrable_gammaWeight_of (outer_param hz (ne_of_mem_compl_feynmanRegion hq)).2.1))
    (integrable_norm_integral_of_bound hz h₁ h₂ hSc continuous_outerMapLeft
      (96 * kappa z ^ 4) (fun q hq => by
        have := outer_piece_le hz (a := q.2) (b := q.1)
          (by rcases mem_compl_feynmanRegion hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩)
        rw [mul_comm (weightTwo q.2)] at this
        exact this))
  refine ⟨(iF.add_measure iR).add_measure iL, ?_⟩
  -- the product function
  have hf : ∀ (μ : Measure ℝ), Integrable weightTwo μ →
      Integrable (fun s : ℝ => ((z + (s : ℂ)) ^ 2)⁻¹) μ := by
    intro μ hμ
    refine Integrable.mono' (hμ.const_mul (kappa z ^ 2))
      (continuous_inv_pow_four hz |> fun _ => ?_) (Eventually.of_forall fun s => ?_)
    · have := continuous_inv_pow hz 2
      simpa [inv_pow] using this.aestronglyMeasurable
    · exact norm_inv_pow_le_kappa hz 2 s
  have hG := (hf μ₁ h₁).mul_prod (hf μ₂ h₂)
  unfold cauchyTransform hybridMeasure
  rw [integral_add_measure (iF.add_measure iR) iL, integral_add_measure iF iR, eF, eR, eL,
    add_assoc, ← integral_add iR' iL']
  have hinF : ∀ q : ℝ × ℝ, ∫ v, ((z + (feynmanMap (q, v) : ℂ)) ^ 4)⁻¹ ∂betaWeight =
      ((z + (q.1 : ℂ)) ^ 2)⁻¹ * ((z + (q.2 : ℂ)) ^ 2)⁻¹ := by
    intro q
    rw [integral_betaWeight]
    exact integral_feynman_param hz q.1 q.2
  simp_rw [hinF]
  have hO : ∫ q in feynmanRegionᶜ, ((∫ v, ((z + (outerMapRight (q, v) : ℂ)) ^ 4)⁻¹ ∂gammaWeight) +
      ∫ v, ((z + (outerMapLeft (q, v) : ℂ)) ^ 4)⁻¹ ∂gammaWeight) ∂(μ₁.prod μ₂) =
      ∫ q in feynmanRegionᶜ, ((z + (q.1 : ℂ)) ^ 2)⁻¹ * ((z + (q.2 : ℂ)) ^ 2)⁻¹ ∂(μ₁.prod μ₂) := by
    refine setIntegral_congr_fun hSc (fun q hq => ?_)
    rw [integral_gammaWeight, integral_gammaWeight]
    exact (outer_param hz (ne_of_mem_compl_feynmanRegion hq)).2.2
  rw [hO, integral_add_compl measurableSet_feynmanRegion hG]
  exact (integral_prod_mul (fun s : ℝ => ((z + (s : ℂ)) ^ 2)⁻¹)
    (fun t : ℝ => ((z + (t : ℂ)) ^ 2)⁻¹)).symm

/-- The hybrid measure lies in `M⁺₄`: `∫ (1+|τ|)^{-4} dν < ∞`. -/
theorem hybridMeasure_integrable_weightFour (μ₁ μ₂ : Measure ℝ) [SFinite μ₁] [SFinite μ₂]
    (h₁ : Integrable weightTwo μ₁) (h₂ : Integrable weightTwo μ₂) :
    Integrable (fun τ : ℝ => ((1 + |τ|) ^ 4)⁻¹) (hybridMeasure μ₁ μ₂) := by
  have hI := (cauchyTransform_two_mul_two_hybrid μ₁ μ₂ h₁ h₂
    (z := Complex.I) (by simp)).1
  have hc : Continuous (fun τ : ℝ => ((1 + |τ|) ^ 4)⁻¹) :=
    ((continuous_const.add continuous_abs).pow 4).inv₀
      (fun t => (pow_pos (by positivity : (0 : ℝ) < 1 + |t|) 4).ne')
  refine Integrable.mono' hI.norm hc.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
  have hn : ‖Complex.I + (τ : ℂ)‖ ≤ 1 + |τ| :=
    (norm_add_le _ _).trans (by simp)
  have hp : 0 < ‖Complex.I + (τ : ℂ)‖ := by
    have := im_le_norm_add_ofReal (z := Complex.I) τ
    simp at this
    linarith
  rw [Real.norm_of_nonneg (by positivity), norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hp 4) (pow_le_pow_left₀ hp.le hn 4)

/-- Measures in `M⁺₂` are locally finite (hence σ-finite). -/
theorem isLocallyFiniteMeasure_of_integrable_weightTwo {μ : Measure ℝ}
    (h : Integrable weightTwo μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  have hfin : ∫⁻ y, ENNReal.ofReal (weightTwo y) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ weightTwo_nonneg)).1 h.2
  set c : ℝ := (2 + |x|) ^ 2
  calc μ (Icc (x - 1) (x + 1)) = ∫⁻ _ in Icc (x - 1) (x + 1), 1 ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ y in Icc (x - 1) (x + 1), ENNReal.ofReal c * ENNReal.ofReal (weightTwo y) ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc (fun y hy => ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.one_le_ofReal.2 ?_
        have hy' : |y| ≤ 1 + |x| := by
          have := hy.1; have := hy.2
          have := le_abs_self x; have := neg_abs_le x
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hp : 0 < (1 + |y|) ^ 2 := by positivity
        unfold weightTwo
        rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (weightTwo y) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (weightTwo y) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Positive answer at `(2,2)` on all of `M⁺₂`.**  For all positive Borel measures `μ₁, μ₂` on
`ℝ` with `∫ (1+|t|)^{-2} dμᵢ < ∞` there is a positive Borel measure `ν` with
`∫ (1+|τ|)^{-4} dν < ∞` such that `C₂[μ₁](z) C₂[μ₂](z) = C₄[ν](z)` for every `z` with
`Im z > 0` (all integrals absolutely convergent).  One may take `ν = hybridMeasure μ₁ μ₂`. -/
theorem exists_cauchyTransform_two_mul_two_eq (μ₁ μ₂ : Measure ℝ)
    (h₁ : Integrable weightTwo μ₁) (h₂ : Integrable weightTwo μ₂) :
    ∃ ν : Measure ℝ, Integrable (fun τ : ℝ => ((1 + |τ|) ^ 4)⁻¹) ν ∧
      ∀ z : ℂ, 0 < z.im → Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ 4)⁻¹) ν ∧
        cauchyTransform 2 μ₁ z * cauchyTransform 2 μ₂ z = cauchyTransform 4 ν z := by
  have := isLocallyFiniteMeasure_of_integrable_weightTwo h₁
  have := isLocallyFiniteMeasure_of_integrable_weightTwo h₂
  exact ⟨hybridMeasure μ₁ μ₂, hybridMeasure_integrable_weightFour μ₁ μ₂ h₁ h₂,
    fun z hz => cauchyTransform_two_mul_two_hybrid μ₁ μ₂ h₁ h₂ hz⟩

end Hybrid

end OperatorTheoryNotes.CauchyProductEvenLattice
