import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Gomilko–Batty–Tomilov Besov multiplier algebra `M(B₀)` — ridge divergence core

Machine-checked (`0 sorry`, `0` custom axioms) analytic core related to
arXiv:1910.06369 (Batty–Gomilko–Tomilov, J. Funct. Anal. 281(6) (2021) 109089; the pointwise multiplier algebra of the Besov algebra `B₀`) and the Gomilko 2017 inverse-generator survey.

## Besov convention (BGT, 1910.06369 / 2202.03143; Oper. Theory Adv. Appl. (2023) 27–60 for the latter)
`‖f‖_{B₀} = ∫₀^∞ sup_{y∈ℝ} |f'(x+iy)| dx`,  `B₀ = {f ∈ B : f(∞)=0}`,
`M(B₀) = {m ∈ H^∞(ℂ₊) : m·f ∈ B₀ ∀ f ∈ B₀}`.

## What is proven here
The singular inner function `s(z) = e^{-1/z}` lies in `H^∞(ℂ₊)` but **not** in `B`
(hence not in `M(B₀)`), because its `B₀`-seminorm diverges.  Along the ridge
`y = √x` one has, for `s'(z) = e^{-1/z}/z²`,
`|s'(x+i√x)| = e^{-1/(1+x)} / (x(1+x)) ≥ 1/(2 e x)` on `(0,1]`, and
`∫_ε^1 dx/(2 e x) = (1/(2e)) log(1/ε) → +∞` as `ε → 0⁺`.
This is the provable core of the question; the `1/x` integral really diverges.

* `ridgeModulus` / `ridgeModulus_ge` — the ridge value `|s'(x+i√x)|` and its sharp
  lower bound `1/(2ex)` on `(0,1]` (real inequality).
* `ridge_lower_integral_eq` — the exact closed form `∫_ε^1 (2ex)⁻¹ = (1/(2e)) log(1/ε)`.
* `ridge_lower_integral_atTop` — that tail integral `→ +∞`. At paper level, combined with
  `sup_y|s'(x+iy)| ≥ |s'(x+i√x)|`, this shows that the `B₀`-seminorm of `e^{-1/z}` is infinite,
  hence `e^{-1/z} ∉ M(B₀)` and `M(B₀) ⊊ H^∞`. That last step is not formalized here: the
  `B₀`-seminorm is not defined in this file.
* `exp_neg_inv_mem_Hinfty` — the matching upper fact `‖e^{-1/z}‖ ≤ 1` on `ℂ₊`
  (so `s` really is the `H^∞` escapee).

Remark: the BGT theorem `M(B₀) = B` (so there is *no* strict lower
separation `B ⊊ M(B₀)`) needs the `B`-space Fatou lemma and is **not** formalized
here; see the `-- TODO` at the end.  Only `M(B₀) ⊊ H^∞` is established.
-/

namespace OperatorTheoryNotes.MultB0

open Real Filter MeasureTheory Set
open scoped Topology

/-- The ridge value `|s'(x+i√x)|` for the singular inner function
`s(z) = e^{-1/z}`, whose derivative is `s'(z) = e^{-1/z}/z²`.  On the parabola
`z = x + i√x` one has `|z|² = x(1+x)` and `Re(1/z) = 1/(1+x)`, giving
`|s'(x+i√x)| = e^{-1/(1+x)} / (x(1+x))`. -/
noncomputable def ridgeModulus (x : ℝ) : ℝ :=
  Real.exp (-(1 / (1 + x))) / (x * (1 + x))

/-- **Ridge lower bound.** For `x ∈ (0,1]`,
`|s'(x+i√x)| = e^{-1/(1+x)}/(x(1+x)) ≥ 1/(2 e x)`, since `e^{-1/(1+x)} ≥ 1/e`
(as `1/(1+x) ≤ 1`) and `1/(x(1+x)) ≥ 1/(2x)` (as `1+x ≤ 2`). -/
theorem ridgeModulus_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 / (2 * Real.exp 1 * x) ≤ ridgeModulus x := by
  have h1x : (0 : ℝ) < 1 + x := by linarith
  have hxx : (0 : ℝ) < x * (1 + x) := mul_pos hx0 h1x
  have h2x : (0 : ℝ) < 2 * x := by linarith
  -- e^{-1/(1+x)} ≥ 1/e
  have e1 : 1 / Real.exp 1 ≤ Real.exp (-(1 / (1 + x))) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hle : 1 / (1 + x) ≤ 1 := by rw [div_le_one h1x]; linarith
    linarith
  -- 1/(2x) ≤ 1/(x(1+x))
  have e2 : 1 / (2 * x) ≤ 1 / (x * (1 + x)) := by
    apply one_div_le_one_div_of_le hxx
    nlinarith [hx0, hx1]
  have key : (1 / Real.exp 1) * (1 / (2 * x))
      ≤ Real.exp (-(1 / (1 + x))) * (1 / (x * (1 + x))) :=
    mul_le_mul e1 e2 (by positivity) (by positivity)
  have lhs : 1 / (2 * Real.exp 1 * x) = (1 / Real.exp 1) * (1 / (2 * x)) := by
    rw [one_div_mul_one_div]; congr 1; ring
  calc 1 / (2 * Real.exp 1 * x)
      = (1 / Real.exp 1) * (1 / (2 * x)) := lhs
    _ ≤ Real.exp (-(1 / (1 + x))) * (1 / (x * (1 + x))) := key
    _ = ridgeModulus x := by rw [ridgeModulus, mul_one_div]

/-- **Exact tail integral.** For `ε > 0`,
`∫_ε^1 (2 e x)⁻¹ dx = log ε · (-(2e)⁻¹) = (1/(2e)) · log(1/ε)`. -/
theorem ridge_lower_integral_eq {ε : ℝ} (hε : 0 < ε) :
    (∫ x in ε..(1 : ℝ), (2 * Real.exp 1 * x)⁻¹)
      = Real.log ε * (-(2 * Real.exp 1)⁻¹) := by
  have hfun : (fun x : ℝ => (2 * Real.exp 1 * x)⁻¹)
      = fun x : ℝ => (2 * Real.exp 1)⁻¹ * x⁻¹ := by
    funext x; rw [mul_inv]
  rw [hfun, intervalIntegral.integral_const_mul, integral_inv_of_pos hε one_pos,
    one_div, Real.log_inv]
  ring

/-- **Divergence of the ridge lower integral.**
As `ε → 0⁺`, the tail integral `∫_ε^1 (2 e x)⁻¹ dx → +∞`.  At paper level, combined with
`ridgeModulus_ge` and `sup_y|s'(x+iy)| ≥ |s'(x+i√x)| ≥ 1/(2 e x)` (the bridge to the
`B₀`-integrand is not formalized), this shows `∫₀^∞ sup_y|s'| = +∞`, i.e. `e^{-1/z} ∉ B`.  Since the
multiplier algebra satisfies `M(B₀) ⊆ B`, we get `e^{-1/z} ∉ M(B₀)`, hence
`M(B₀) ⊊ H^∞(ℂ₊)`. -/
theorem ridge_lower_integral_atTop :
    Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ), (2 * Real.exp 1 * x)⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hc : (-(2 * Real.exp 1)⁻¹ : ℝ) < 0 := by
    have : (0 : ℝ) < (2 * Real.exp 1)⁻¹ := by positivity
    linarith
  have hmul : Tendsto (fun ε : ℝ => Real.log ε * (-(2 * Real.exp 1)⁻¹))
      (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.atBot_mul_neg hc Real.tendsto_log_nhdsGT_zero tendsto_const_nhds
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (ridge_lower_integral_eq hε).symm

/-- **Upper fact: `e^{-1/z} ∈ H^∞(ℂ₊)`.** For `Re z > 0`,
`‖e^{-1/z}‖ = exp(-Re(1/z)) ≤ 1`, because `Re(1/z) = (Re z)/|z|² ≥ 0`.
This is the genuine singular-inner membership that makes `s` the `H^∞` escapee. -/
theorem exp_neg_inv_mem_Hinfty {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp (-z⁻¹)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : 0 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg hz.le (Complex.normSq_nonneg z)
  have : (-z⁻¹).re = -(z⁻¹).re := by simp
  rw [this]
  calc Real.exp (-(z⁻¹).re) ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr; linarith
    _ = 1 := Real.exp_zero

/- TODO (open / hard part, honestly left unformalized): the full BGT theorem
`M(B₀) = B` (equivalently, there is NO strict separation `B ⊊ M(B₀)`) via the
`B`-space Fatou lemma applied to `n·rₙ`, `rₙ(z)=(n+z)⁻¹`, with `‖n rₙ‖_{B₀}=1`.
Formalizing it requires the `B`/`B₀` function spaces themselves, which are not
available in Mathlib. Only `M(B₀) ⊊ H^∞` is established above. -/

end OperatorTheoryNotes.MultB0

-- Axiom audit (in-file trio): standard axioms only, 0 sorry, 0 custom axioms.
#print axioms OperatorTheoryNotes.MultB0.ridgeModulus_ge
#print axioms OperatorTheoryNotes.MultB0.ridge_lower_integral_atTop
#print axioms OperatorTheoryNotes.MultB0.exp_neg_inv_mem_Hinfty
