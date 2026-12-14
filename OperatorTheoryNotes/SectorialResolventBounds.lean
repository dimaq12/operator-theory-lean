import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import OperatorTheoryNotes.SectorialScalarCalculus

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Sectorial / resolvent theory

Companion to `SectorialScalarCalculus.lean`. This file connects the Gomilko-style sectorial
bound of that file to Mathlib's genuine resolvent / spectrum API, and — crucially — proves
a *non-vacuous* scalar sectorial instance: a strictly positive real number `a > 0`, seen as
an element of the Banach algebra `ℂ`, satisfies the sectorial resolvent-growth bound
`‖z‖‖(z-a)⁻¹‖ ≤ 1/sin ω` off every sector of half-angle `ω < π/2`. The constant `1/sin ω`
is the honest, geometrically sharp resolvent bound for a positive scalar generator.
-/

namespace OperatorTheoryNotes

/-! ## Wrappers around Mathlib's resolvent / spectrum theory -/

section Wrappers

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Resolvent set is open.** The resolvent set of an element `a` of a complex Banach
    algebra is open. (Wraps `spectrum.isOpen_resolventSet`.) -/
theorem resolventSet_isOpen (a : A) : IsOpen (resolventSet ℂ a) :=
  spectrum.isOpen_resolventSet a

/-- **Resolvent is holomorphic on the resolvent set.** `z ↦ (z - a)⁻¹` is complex
    differentiable at every point of the resolvent set, with derivative `-(z-a)⁻²`.
    (Wraps `spectrum.hasDerivAt_resolvent_const_left`.) -/
theorem resolvent_hasDerivAt {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    HasDerivAt (resolvent a) (-resolvent a z ^ 2) z :=
  spectrum.hasDerivAt_resolvent_const_left hz

end Wrappers

/-- **Spectrum is contained in the closed norm ball.** For an element `a` of a complex
    unital (`NormOneClass`) Banach algebra, `spectrum ℂ a ⊆ closedBall 0 ‖a‖`.
    (Wraps `spectrum.subset_closedBall_norm`.) -/
theorem spectrum_subset_closedBall {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormOneClass A] (a : A) :
    spectrum ℂ a ⊆ Metric.closedBall (0 : ℂ) ‖a‖ :=
  spectrum.subset_closedBall_norm a

/-! ## The genuine scalar sectorial instance -/

/-- **Non-vacuous scalar sectorial bound.** A strictly positive real `a > 0`, viewed as the
    element `(a : ℂ)` of the Banach algebra `ℂ`, is sectorially bounded for every half-angle
    `0 < ω < π/2` with the explicit constant `M = 1/sin ω`:
    for every spectral parameter `z` off the sector, `‖z‖‖(z-a)⁻¹‖ ≤ 1/sin ω`.

    The bound is geometrically sharp: off the sector `|arg z| ≥ ω`, so writing
    `z.re = ‖z‖ cos(arg z) ≤ ‖z‖ cos ω`, one gets
    `‖z-a‖² = ‖z‖² - 2a·z.re + a² ≥ (‖z‖ cos ω - a)² + ‖z‖² sin²ω ≥ ‖z‖² sin²ω`. -/
theorem scalar_sectorial {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : 0 < ω)
    (hω2 : ω < Real.pi / 2) :
    IsSectorialBounded (a : ℂ) ω (Real.sin ω)⁻¹ := by
  intro z hz
  -- Unfold "off the sector": `z ≠ 0` and `ω ≤ |arg z|`.
  simp only [mem_sector, not_or, not_lt] at hz
  obtain ⟨hz0, harg⟩ := hz
  have hz0' : z ≠ 0 := hz0
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
  have hs : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω (by linarith [Real.pi_pos])
  -- The scalar resolvent reduces to an honest inverse.
  have hmap : algebraMap ℂ ℂ z - (a : ℂ) = z - (a : ℂ) := by simp
  have hza : z - (a : ℂ) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at harg
    simp only [Complex.arg_ofReal_of_nonneg ha.le, abs_zero] at harg
    exact absurd harg (not_le.mpr hω)
  have hdpos : 0 < ‖z - (a : ℂ)‖ := norm_pos_iff.mpr hza
  rw [hmap, Ring.inverse_eq_inv, norm_inv]
  -- Geometry: real part bound off the sector.
  have hre : z.re ≤ ‖z‖ * Real.cos ω := by
    have hcos : z.re / ‖z‖ ≤ Real.cos ω := by
      rw [← Complex.cos_arg hz0', ← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hω.le (Complex.abs_arg_le_pi z) harg
    rw [div_le_iff₀ hnpos, mul_comm] at hcos
    exact hcos
  -- Norm-squared expansion of `z - a`.
  have hd : ‖z - (a : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * a * z.re + a ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Key squared inequality `(‖z‖ sin ω)² ≤ ‖z-a‖²`.
  have hpyth : Real.sin ω ^ 2 = 1 - Real.cos ω ^ 2 := by
    have := Real.sin_sq_add_cos_sq ω; linarith
  have hexpand : (‖z‖ * Real.sin ω) ^ 2 = ‖z‖ ^ 2 - ‖z‖ ^ 2 * Real.cos ω ^ 2 := by
    rw [mul_pow, hpyth]; ring
  have key : (‖z‖ * Real.sin ω) ^ 2 ≤ ‖z - (a : ℂ)‖ ^ 2 := by
    rw [hexpand, hd]
    have h2a : 0 ≤ 2 * a * (‖z‖ * Real.cos ω - z.re) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (‖z‖ * Real.cos ω - a), h2a]
  -- Take square roots.
  have hle : ‖z‖ * Real.sin ω ≤ ‖z - (a : ℂ)‖ := by
    have h := Real.sqrt_le_sqrt key
    rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg z) hs.le), Real.sqrt_sq (norm_nonneg _)] at h
  -- Convert to the resolvent-growth bound.
  rw [← div_eq_mul_inv, div_le_iff₀ hdpos, inv_mul_eq_div, le_div_iff₀ hs]
  exact hle

end OperatorTheoryNotes
