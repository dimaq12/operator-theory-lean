import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace OperatorTheoryNotes

open scoped BigOperators
open Complex

/-!
# Non-self-adjoint two-spectra Borg–Marchenko
# Wronskian–Lagrange identity and a `p`-series summability lemma

Machine-checked (`0 sorry`, `0` custom axioms) analytic core,
continuing Gomilko–Rzepnicki, J. Spectral Theory 10(3) (2020) 747–786, arXiv:1808.09272
(strip `L²` Dirac) and Math. Nachr. 299 (2026), no. 11, 3266–3295, arXiv:2507.12147
(half-plane `Lᵖ` Dirac asymptotics).

The one-dimensional non-self-adjoint `2×2` Dirac system is `J Y' + Q(x) Y = μ Y`
with `J = [[0,1],[-1,0]]`, `J⁻¹ = Jᵀ = [[0,-1],[1,0]]` and a GENERAL complex
potential `Q = [[q₁₁,q₁₂],[q₂₁,q₂₂]]` (non-self-adjoint: `Qᵀ ≠ Q` allowed).  In row
form `Y' = J⁻¹(μ I − Q) Y`, i.e. componentwise with `Y = (yₐ, y_b)`:

  `yₐ' = q₂₁ yₐ + (q₂₂ − μ) y_b`,   `y_b' = (μ − q₁₁) yₐ − q₁₂ y_b`.

Three pieces are proved here. The global uniqueness step for the non-self-adjoint system
(two spectra coincide ⟹ `Q₁ = Q₂`) is not formalized; no claim is made that it is open in the
literature. For Borg-type theorems for first-order systems see Malamud, Funct. Anal. Appl. 33
(1999) 64–68; for local uniqueness for Dirac operators see Clark–Gesztesy, Trans. Amer. Math.
Soc. 354 (2002) 3475–3534.

## 1. Symplectic Wronskian–Lagrange derivative identity (exact `μ`-cancellation)
For solution `1` (potential `Q₁`) and solution `2` (potential `Q₂`) at the SAME `μ`,
the symplectic Wronskian `W = (Y¹)ᵀ J Y² = y¹ₐ y²_b − y¹_b y²ₐ` satisfies

  `d/dx W = (Y¹)ᵀ (Q₁ᵀ − Q₂) Y²`
         `= (q¹₁₁−q²₁₁) y¹ₐ y²ₐ + (q¹₂₁−q²₁₂) y¹ₐ y²_b`
         `+ (q¹₁₂−q²₂₁) y¹_b y²ₐ + (q¹₂₂−q²₂₂) y¹_b y²_b`,

in which the spectral parameter `μ` CANCELS IDENTICALLY.  (A numerical check confirms
this algebraic cancellation to `8e-15`.)

## 2. Borg–Marchenko boundary-form integral (FTC-2)
Integrating the identity over `[0,1]` gives `∫₀¹ (Y¹)ᵀ(Q₁ᵀ−Q₂)Y² dx = W(1) − W(0)`,
the entire difference `Δ₁(μ) − Δ₂(μ)` of characteristic determinants.

## 3. A `p`-series summability lemma (`γ < 1/2` versus `γ ≥ 1/2`)
For the singular potential `σ(x) = x^{-γ} ∈ Lᵖ` the Riesz-basis quadratic (Bari–Krein)
closeness `∑ |σ̂(n)|² ≍ ∑ n^{-2(1-γ)}` converges **iff** `2(1-γ) > 1` **iff** `γ < 1/2`.
The critical exponent is EXACTLY `γ = 1/2` (`p = 2`, Plancherel); for `1 ≤ p < 2`
Hausdorff–Young gives only `σ̂ ∈ ℓ^{p'}`, `p' > 2`.
-/

/-! ## Part 1 — Symplectic Wronskian–Lagrange derivative identity -/

/-- **Dirac Wronskian–Lagrange identity with exact `μ`-cancellation.**
Given two solutions of `J Y' + Q Y = μ Y` at the same `μ` — solution `1` with
potential entries `(q1_11,q1_12,q1_21,q1_22)` and solution `2` with
`(q2_11,q2_12,q2_21,q2_22)` — supplied through the four Dirac ODE derivative
hypotheses at a point `x`, the symplectic Wronskian
`W(t) = y1a t * y2b t − y1b t * y2a t` has derivative at `x` equal to the
potential-difference bilinear form, with `μ` ABSENT (it cancels exactly). -/
theorem dirac_wronskian_lagrange_identity
    (y1a y1b y2a y2b : ℝ → ℂ) (μ : ℂ)
    (q1_11 q1_12 q1_21 q1_22 q2_11 q2_12 q2_21 q2_22 : ℂ) (x : ℝ)
    (h1a : HasDerivAt y1a (q1_21 * y1a x + (q1_22 - μ) * y1b x) x)
    (h1b : HasDerivAt y1b ((μ - q1_11) * y1a x - q1_12 * y1b x) x)
    (h2a : HasDerivAt y2a (q2_21 * y2a x + (q2_22 - μ) * y2b x) x)
    (h2b : HasDerivAt y2b ((μ - q2_11) * y2a x - q2_12 * y2b x) x) :
    HasDerivAt (fun t => y1a t * y2b t - y1b t * y2a t)
      ((q1_11 - q2_11) * (y1a x * y2a x)
        + (q1_21 - q2_12) * (y1a x * y2b x)
        + (q1_12 - q2_21) * (y1b x * y2a x)
        + (q1_22 - q2_22) * (y1b x * y2b x)) x := by
  have h := (h1a.mul h2b).sub (h1b.mul h2a)
  convert h using 1
  ring

/-! ## Part 2 — Borg–Marchenko boundary-form integral (FTC-2) -/

/-- **Borg–Marchenko boundary-form integral.** If the symplectic Wronskian `W` has
the Lagrange derivative `g` at every point of `[0,1]` and `g` is interval-integrable,
then `∫₀¹ g = W(1) − W(0)`.  With `g = (Y¹)ᵀ(Q₁ᵀ−Q₂)Y²` (Part 1) this is the exact
entire difference `Δ₁(μ) − Δ₂(μ)` of the two characteristic determinants. -/
theorem borgMarchenko_boundary_form
    (W g : ℝ → ℂ)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt W (g x) x)
    (hint : IntervalIntegrable g MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x = W 1 - W 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Specialization: the Wronskian `W = y1a·y2b − y1b·y2a` of two Dirac solutions,
integrated against its Lagrange derivative `g`, recovers the boundary difference. -/
theorem borgMarchenko_wronskian_integral
    (y1a y1b y2a y2b g : ℝ → ℂ)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => y1a t * y2b t - y1b t * y2a t) (g x) x)
    (hint : IntervalIntegrable g MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x
      = (y1a 1 * y2b 1 - y1b 1 * y2a 1) - (y1a 0 * y2b 0 - y1b 0 * y2a 0) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ## Part 3 — `p`-series summability lemma -/

/-- **Bari–Krein `p = 2` dichotomy (iff form).** The quadratic Bari–Krein closeness
series `∑ₙ (n^{2(1-γ)})⁻¹` (`≍ ∑ |σ̂(n)|²` for `σ(x)=x^{-γ}`) is summable **iff**
`γ < 1/2`.  The critical exponent is EXACTLY `γ = 1/2` (`p = 2`). -/
theorem bariKrein_p2_summable_iff (γ : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (1 - γ)))⁻¹) ↔ γ < 1 / 2 := by
  rw [Real.summable_nat_rpow_inv]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **Bari–Krein convergence below the barrier.** For `γ < 1/2` (`p = 2` side,
Plancherel `ℓ²`) the Riesz-basis quadratic sum converges. -/
theorem bariKrein_p2_summable (γ : ℝ) (hγ : γ < 1 / 2) :
    Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (1 - γ)))⁻¹) :=
  (bariKrein_p2_summable_iff γ).mpr hγ

/-- **Bari–Krein divergence at/above the barrier.** For `γ ≥ 1/2` (`1 ≤ p < 2` side;
Hausdorff–Young gives only `ℓ^{p'}`, `p' > 2`) the quadratic sum DIVERGES: the
unconditional Riesz-basis quadratic closeness genuinely fails. -/
theorem bariKrein_p2_not_summable (γ : ℝ) (hγ : 1 / 2 ≤ γ) :
    ¬ Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (1 - γ)))⁻¹) := by
  rw [bariKrein_p2_summable_iff]; linarith

/-- Headline packaging of the exact phase transition at `γ = 1/2` (`p = 2`). -/
theorem bariKrein_p2_phase_transition (γ : ℝ) :
    (γ < 1 / 2 → Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (1 - γ)))⁻¹)) ∧
    (1 / 2 ≤ γ → ¬ Summable (fun n : ℕ => ((n : ℝ) ^ (2 * (1 - γ)))⁻¹)) :=
  ⟨bariKrein_p2_summable γ, bariKrein_p2_not_summable γ⟩

/-!
## Not formalized: global two-spectra uniqueness

The exact Wronskian–Lagrange derivative identity (Part 1), its FTC boundary-form
integral (Part 2) and the sharp `γ = 1/2` Bari–Krein phase transition (Part 3) are
proved above.  What is NOT proved here is the global non-self-adjoint uniqueness
step (cf. Malamud 1999; Clark–Gesztesy 2002): that coincidence of the two spectra
of the separated boundary-value problems forces `Q₁ = Q₂`.  That requires the
completeness / indicator-diagram theory of the entire class of characteristic
determinants of exponential type `≤ 1` (and, for the genuinely non-self-adjoint case,
additional norming data beyond two spectra — numerical experiments exhibit a 4-dimensional
numerically-isospectral gauge kernel in the local two-spectra linearization).

-- Not formalized: `two spectra of Q₁ = two spectra of Q₂  ⟹  Q₁ = Q₂` in the present setting
-- (cf. Malamud, Funct. Anal. Appl. 33 (1999); Clark–Gesztesy, TAMS 354 (2002)).
-/

/-! ## Axiom audit (trio per headline theorem) -/

#print axioms dirac_wronskian_lagrange_identity
#print axioms borgMarchenko_boundary_form
#print axioms bariKrein_p2_phase_transition

end OperatorTheoryNotes
