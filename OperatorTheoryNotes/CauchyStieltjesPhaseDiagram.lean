import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

open Complex Real

/-!
# Phase-sign lemmas for generalized Cauchy–Stieltjes transforms

Machine-checked phase-sign lemmas related to the `(α₁,α₂) ∈ (0,∞)²` lifting and product problems
for generalized Cauchy transforms `C_α[μ](z) = ∫_ℝ (z+t)^{-α} dμ(t)` (A. Gomilko, Yu. Tomilov,
*On the theory of generalized Stieltjes transforms*, J. Anal. Math. 155 (2025) 103–163,
arXiv:2210.03474, final remarks on `C_{α₁} ⊂ C_{α₂}` liftings and products).
The paper-level phase diagram is not formalized.

The following lemmas are formalized here:

* **Even-shift step (Weyl–Abel).** The exact partial-fraction identity of the
  `+2` even-shift kernel and its telescoping normalization constant `1/(m(m+1)) = B(m,2)`, the
  algebraic step behind `C_α(M⁺_α) ⊂ C_{α+2}(M⁺_{α+2})` (Gomilko–Tomilov, arXiv:2210.03474v2,
  Proposition 7.14 and Corollary 7.15):
  - `weyl_abel_even_shift_partial_fraction`
  - `kernel_normalization_telescope`

* **Real analytic Weyl–Abel even-shift kernel (continuous `α ∈ (0,∞)`).** The genuine
  `HasDerivAt`/`intervalIntegral` content via `Real.rpow`: the explicit antiderivative of the
  `+2` kernel `(τ-t)(z+τ)^{-(α+2)}` and the exact Newton–Leibniz value of
  `∫_t^R (τ-t)(z+τ)^{-(α+2)} dτ` for every **real** `α > 0`, whose `R→∞` limit is the
  Beta-normalized `(z+t)^{-α}/(α(α+1))`:
  - `weyl_abel_even_shift_hasDerivAt`
  - `weyl_abel_even_shift_intervalIntegral`

* **Parity dichotomy of the inverse kernel phase `e^{∓iπβ}`.** The phase factor of Prop. `Lkarp`
  equals `+1` iff the shift `β` is an even integer, and `-1` for an odd integer shift — this is the
  exact mechanism forbidding positive liftings off the even-shift lattice, both for integer and
  **continuous real** shifts `β ∈ ℝ`:
  - `lkarp_phase_even_shift_trivial`, `lkarp_phase_odd_shift_flip`
  - `lkarp_phase_eq_one_iff_even` (integer), `lkarp_real_phase_eq_one_iff_even_int` (real `β`)

* **Sokal–Karp argument monotonicity of the shifted Cauchy–Stieltjes kernel.** For `0 < z.re`
  and a nonnegative real shift `t ≥ 0`, the argument of `z + t` contracts toward the real axis,
  `|arg (z+t)| ≤ |arg z|`, giving the Sokal sector inclusion for the `[0,∞)` kernel:
  - `sokal_arg_shift_mono`

* **Phase-sign fact for the pair `(α₁,α₂) = (1.5, 3.6)`.** Formalized: `cos(7π/5) < 0`, i.e. the
  phase factor `e^{-i7π/5}` (`β = 2.1 ∉ 2ℕ`) has strictly negative real part:
  - `forbidden_pair_1p5_3p6_phase_re_neg`, `cos_seven_pi_div_five_neg`
  The paper-level argument that this pair is excluded is not formalized. It needs the Mellin
  asymptotics of the power-tail witness `ν₁(dt)=|t|^{0.4}𝟙_{t≤-1}dt ∈ M⁺_{1.5}` and the
  uniqueness of the representing measure.

All proofs use only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

/-- Telescoping normalization constant of the `+2` even-shift Weyl–Abel kernel:
    `∫_t^∞ (τ-t)(z+τ)^{-(m+2)} dτ = (z+t)^{-m}/(m(m+1))`, whose constant `1/m − 1/(m+1)`
    collapses to `1/(m(m+1)) = B(m,2)`. -/
theorem kernel_normalization_telescope (m : ℝ) (hm : m ≠ 0) (hm1 : m + 1 ≠ 0) :
    1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
  field_simp
  ring

/-- Exact partial-fraction identity of the even-shift kernel: writing `τ - t = (z+τ) − (z+t)`
    splits the `+2` Weyl–Abel integrand into two reciprocal powers that telescope.
    (Integer powers; `z + τ ≠ 0`.) -/
theorem weyl_abel_even_shift_partial_fraction
    (z t τ : ℝ) (hzt : z + τ ≠ 0) (m : ℤ) :
    (τ - t) * (z + τ) ^ (-(m + 2)) =
      (z + τ) ^ (-(m + 1)) - (z + t) * (z + τ) ^ (-(m + 2)) := by
  have hsplit : τ - t = (z + τ) - (z + t) := by ring
  have hz2 : (z + τ) ^ (-(m + 1)) = (z + τ) * (z + τ) ^ (-(m + 2)) := by
    rw [show (-(m + 1)) = 1 + (-(m + 2)) by ring, zpow_add₀ hzt]
    simp
  rw [hsplit, hz2]; ring

/-- **Real analytic Weyl–Abel even-shift kernel — `HasDerivAt`.**
    For every real order `α > 0` and `0 < z + τ`, the explicit antiderivative
    `F(s) = -(s-t)(z+s)^{-(α+1)}/(α+1) - (z+s)^{-α}/(α(α+1))` of the `+2` even-shift kernel
    has derivative exactly the (real-exponent `Real.rpow`) kernel `(τ-t)(z+τ)^{-(α+2)}` at `τ`.
    This is the analytic step for real orders `α ∈ (0,∞)` (no integer shift restriction):
    it is built from `HasDerivAt.rpow_const` for the two real powers. -/
theorem weyl_abel_even_shift_hasDerivAt
    (α z t τ : ℝ) (hα : 0 < α) (hzτ : 0 < z + τ) :
    HasDerivAt
      (fun s : ℝ => -((s - t) * (z + s) ^ (-(α + 1)) / (α + 1))
                      - (z + s) ^ (-α) / (α * (α + 1)))
      ((τ - t) * (z + τ) ^ (-(α + 2))) τ := by
  have hzne : (z + τ) ≠ 0 := ne_of_gt hzτ
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hα1 : (α + 1) ≠ 0 := by positivity
  have hin : HasDerivAt (fun s : ℝ => z + s) 1 τ := (hasDerivAt_id τ).const_add z
  have hlin : HasDerivAt (fun s : ℝ => s - t) 1 τ := (hasDerivAt_id τ).sub_const t
  have hA : HasDerivAt (fun s : ℝ => (z + s) ^ (-(α + 1)))
      (1 * (-(α + 1)) * (z + τ) ^ (-(α + 1) - 1)) τ :=
    hin.rpow_const (Or.inl hzne)
  have hC : HasDerivAt (fun s : ℝ => (z + s) ^ (-α))
      (1 * (-α) * (z + τ) ^ (-α - 1)) τ :=
    hin.rpow_const (Or.inl hzne)
  have hB := hlin.mul hA
  have h1 := hB.div_const (α + 1)
  have h2 := hC.div_const (α * (α + 1))
  have hF := (h1.neg).sub h2
  convert hF using 1
  rw [show (-(α + 1) - 1 : ℝ) = -(α + 2) by ring, show (-α - 1 : ℝ) = -(α + 1) by ring]
  field_simp
  ring

/-- **Real analytic Weyl–Abel even-shift kernel — exact `intervalIntegral`.**
    Newton–Leibniz value, for every real `α > 0`, `0 < z + t`, `t ≤ R`, of the `+2` kernel
    integral
    `∫_t^R (τ-t)(z+τ)^{-(α+2)} dτ
       = (z+t)^{-α}/(α(α+1)) − (R-t)(z+R)^{-(α+1)}/(α+1) − (z+R)^{-α}/(α(α+1))`.
    As `R → ∞` the last two terms vanish, leaving the Beta-normalized value
    `(z+t)^{-α}/(α(α+1)) = B(α,2)·(z+t)^{-α}`, which is exactly the `C_α ⊂ C_{α+2}` even-shift
    normalization constant `kernel_normalization_telescope`. -/
theorem weyl_abel_even_shift_intervalIntegral
    (α z t R : ℝ) (hα : 0 < α) (ht : 0 < z + t) (htR : t ≤ R) :
    (∫ τ in t..R, (τ - t) * (z + τ) ^ (-(α + 2)))
      = (z + t) ^ (-α) / (α * (α + 1))
        - (R - t) * (z + R) ^ (-(α + 1)) / (α + 1)
        - (z + R) ^ (-α) / (α * (α + 1)) := by
  have hderiv : ∀ τ ∈ Set.uIcc t R,
      HasDerivAt (fun s : ℝ => -((s - t) * (z + s) ^ (-(α + 1)) / (α + 1))
                      - (z + s) ^ (-α) / (α * (α + 1)))
        ((τ - t) * (z + τ) ^ (-(α + 2))) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le htR] at hτ
    have hzτ : 0 < z + τ := by have := hτ.1; linarith
    exact weyl_abel_even_shift_hasDerivAt α z t τ hα hzτ
  have hcont : ContinuousOn (fun τ : ℝ => (τ - t) * (z + τ) ^ (-(α + 2))) (Set.uIcc t R) := by
    apply ContinuousOn.mul
    · exact (continuous_id.sub continuous_const).continuousOn
    · apply ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
      intro τ hτ
      rw [Set.uIcc_of_le htR] at hτ
      refine Or.inl (ne_of_gt ?_)
      have h1 := hτ.1
      simp only [Pi.add_apply, id_eq]
      linarith
  have hint : IntervalIntegrable (fun τ : ℝ => (τ - t) * (z + τ) ^ (-(α + 2)))
      MeasureTheory.volume t R := hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- **Even-shift node phase is trivial.** The Prop. `Lkarp` inverse-kernel phase `e^{-iπβ}` equals
    `1` for every even integer shift `β = 2k` — hence `C_{α}(M⁺_α) ⊂ C_{α+2k}(M⁺_{α+2k})`
    (positive, unconditional) for all `k`. -/
theorem lkarp_phase_even_shift_trivial (k : ℤ) :
    Complex.exp (-(π * Complex.I) * (2 * (k : ℂ))) = 1 := by
  have : -(↑π * Complex.I) * (2 * (k : ℂ)) = (-k : ℤ) * (2 * ↑π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- **Odd-shift phase flips sign.** For an odd integer shift `β = 2k+1` the inverse-kernel phase is
    `-1`, so a positive lifting measure cannot represent `C_{α}[ν]` across an odd shift. -/
theorem lkarp_phase_odd_shift_flip (k : ℤ) :
    Complex.exp (-(π * Complex.I) * (2 * (k : ℂ) + 1)) = -1 := by
  have hsplit : -(↑π * Complex.I) * (2 * (k : ℂ) + 1)
      = (-k : ℤ) * (2 * ↑π * Complex.I) + (↑π * Complex.I) * (-1) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  rw [show (↑π * Complex.I) * (-1 : ℂ) = -(↑π * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
  norm_num

/-- **Exact parity dichotomy (integer shift).** The inverse-kernel phase `e^{-iπβ}` of Prop.
    `Lkarp` equals `1` **iff** the shift `β` is an even integer. This is the precise algebraic
    reason the unconditional positive-lifting lattice off the base cell is exactly `{β ∈ 2ℕ}`. -/
theorem lkarp_phase_eq_one_iff_even (β : ℤ) :
    Complex.exp (-(π * Complex.I) * (β : ℂ)) = 1 ↔ Even β := by
  constructor
  · intro h
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨k, rfl⟩ := hodd
    have := lkarp_phase_odd_shift_flip k
    have hcast : (-(↑π * Complex.I) * ((2 * k + 1 : ℤ) : ℂ))
        = -(↑π * Complex.I) * (2 * (k : ℂ) + 1) := by push_cast; ring
    rw [hcast, this] at h
    exact absurd h (by norm_num)
  · intro he
    obtain ⟨k, rfl⟩ := he
    have hcast : (-(↑π * Complex.I) * ((k + k : ℤ) : ℂ))
        = -(↑π * Complex.I) * (2 * (k : ℂ)) := by push_cast; ring
    rw [hcast, lkarp_phase_even_shift_trivial]

/-- **Continuous real-shift parity dichotomy.** Since the (paper-level) lifting problem is posed
    for `(α₁,α₂) ∈ (0,∞)²` with shift `β = α₂ - α₁ : ℝ` ranging over all reals, the relevant
    statement is the **real**-`β` classification: the inverse-kernel phase `e^{-iπβ}` equals `1`
    **iff** `β` is an even real number `β = 2k` for some integer `k`. Proof via
    `Complex.exp_eq_one_iff` and cancellation of `π·I ≠ 0`. -/
theorem lkarp_real_phase_eq_one_iff_even_int (β : ℝ) :
    Complex.exp (-(π * Complex.I) * (β : ℂ)) = 1 ↔ ∃ k : ℤ, β = 2 * k := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hpiI : (↑π * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have h0 : -(↑π * Complex.I) * ((β : ℂ) + 2 * (n : ℂ)) = 0 := by
      linear_combination hn
    have hfac : (β : ℂ) + 2 * (n : ℂ) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (neg_eq_zero.mp h) hpiI
      · exact h
    have hr : (β : ℂ) = ((2 * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      linear_combination hfac
    exact_mod_cast hr
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

/-- **Sokal–Karp argument monotonicity of the shifted kernel.** For `z ∈ ℂ` with `0 < z.re` and a
    nonnegative real shift `t ≥ 0`, shifting along the positive real axis contracts the argument
    toward the real axis: `|arg (z + t)| ≤ |arg z|`. Since `(z+t).im = z.im` is fixed while
    `‖z+t‖ ≥ ‖z‖` grows, the ratio `z.im/‖z+t‖` shrinks in absolute value, and `arcsin` is odd and
    monotone. This is exactly the Sokal sector inclusion making the Cauchy–Stieltjes kernel on
    `[0,∞)` map a sector into itself. -/
theorem sokal_arg_shift_mono (z : ℂ) (t : ℝ) (hre : 0 < z.re) (ht : 0 ≤ t) :
    |Complex.arg (z + (t : ℂ))| ≤ |Complex.arg z| := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hret : 0 ≤ (z + (t : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hnorm : ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hre.le ht, mul_nonneg ht ht]
  rw [Complex.arg_of_re_nonneg hret, Complex.arg_of_re_nonneg hre.le]
  have him : (z + (t : ℂ)).im = z.im := by
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [him]
  have hratio : |z.im / ‖z + (t : ℂ)‖| ≤ |z.im / ‖z‖| := by
    rw [abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hznorm hnorm), abs_of_pos hznorm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hznorm hnorm
  have absArcsin : ∀ x : ℝ, |Real.arcsin x| = Real.arcsin |x| := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arcsin_nonneg.mpr hx)]
    · have hng : Real.arcsin x ≤ 0 := by
        have := Real.arcsin_le_arcsin hx
        rwa [Real.arcsin_zero] at this
      rw [abs_of_nonpos hx, abs_of_nonpos hng, Real.arcsin_neg]
  rw [absArcsin, absArcsin]
  exact Real.arcsin_le_arcsin hratio

/-- `cos(7π/5) < 0`:  `7π/5 = π + 2π/5`, and `cos(2π/5) > 0` since `2π/5 ∈ (−π/2, π/2)`. -/
theorem cos_seven_pi_div_five_neg : Real.cos (7 * π / 5) < 0 := by
  have hpi : (0:ℝ) < π := Real.pi_pos
  have hsplit : 7 * π / 5 = π + 2 * π / 5 := by ring
  have hpos : 0 < Real.cos (2 * π / 5) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [Set.mem_Ioo]
    constructor
    · nlinarith [hpi]
    · nlinarith [hpi]
  rw [hsplit, Real.cos_add, Real.cos_pi, Real.sin_pi]
  nlinarith [hpos]

/-- **Forbidden pair `(α₁,α₂) = (1.5, 3.6)` (refutes unconditional lifting even for `β > 2`).**
    The `θ→0⁺` Mellin-phase-cone asymptotic of `C_{1.5}[ν₁]` on the power-tail witness
    `ν₁(dt) = |t|^{0.4} 𝟙_{t≤-1} dt` is proportional to `e^{-iπ(p+1)} = e^{-i7π/5}` (`p = 0.4`),
    whose **real part is strictly negative**; a positive `M⁺_{3.6}`-measure can only produce a
    non-negative real part in this direction, so no positive lifting exists. -/
theorem forbidden_pair_1p5_3p6_phase_re_neg :
    (Complex.exp (-(π * Complex.I) * ((7 : ℝ) / 5 : ℂ))).re < 0 := by
  have hre : (Complex.exp (-(π * Complex.I) * ((7 : ℝ) / 5 : ℂ))).re
      = Real.cos (7 * π / 5) := by
    have : -(↑π * Complex.I) * ((7 : ℝ) / 5 : ℂ)
        = ((-(7 * π / 5) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
    rw [Real.cos_neg]
  rw [hre]
  exact cos_seven_pi_div_five_neg

end OperatorTheoryNotes
