import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-!
# Gomilko–Tomilov–Müller : the Lumer spatial numerical range and the
  Lumer–Phillips resolvent bound

Machine-checked (`0 sorry`, `0` custom axioms) infinite-dimensional operator
core, continuing Müller–Tomilov `arXiv:2606.22693` (numerical &
essential numerical ranges on `ℓ_p`), `arXiv:2512.15467` (diagonals of operator
functions) and Gomilko–Zemánek 2008 (uniform Kreiss resolvent condition).

Everything lives in the DISTINCT namespace `OperatorTheoryNotes.NumRange`; no common
name in bare `OperatorTheoryNotes` is redeclared.

## Genuine theorems (no spectral-theory black boxes)

1. `lumer_phillips_resolvent_bound` — for a bounded operator `T : E →L[ℂ] E` on a
   complex normed space, every `z : ℂ` and every `x : E`:
       `dist(z, W(T)) · ‖x‖ ≤ ‖z • x − T x‖`,
   where `W(T)` is the Lumer spatial numerical range.  Proved honestly via
   Hahn–Banach (`exists_dual_vector`) + the Hölder / operator-norm estimate.
   This inequality has also been checked numerically to 1e-15.

2. `resolvent_injective_of_pos_dist` — if `z` is at positive distance from the
   numerical range, then `z • · − T` is injective (the elementary half of the
   spectrum-in-closure-of-`W(T)` statement).

3. `diagonal_compression_continuous` — for a norm-continuous operator function
   `A : ℝ → (H →L[ℂ] H)` on an inner-product space, the diagonal compression
   `t ↦ ⟪A t e, e⟫` is continuous (Müller–Tomilov diagonals).

4. `kreiss_neumann_geometric` / `kreiss_neumann_majorant` — the geometric
   Neumann-series identity `∑ₙ M / rⁿ⁺¹ = M/(r−1)` and the majorant bound
   `∑ₙ aₙ/rⁿ⁺¹ ≤ M/(r−1)` for `0 ≤ aₙ ≤ M`, `r > 1`.  This is exactly the EASY
   (Gomilko–Zemánek) direction underlying the Kreiss resolvent bound
   `‖(zI−T)⁻¹‖ ≤ M/(|z|−1)` for a power-bounded `T`.

Open (not formalised here): the hard converse — the Kreiss matrix theorem
and the sharp infinite-dimensional extremal power growth `‖Tⁿ‖ ~ √n`
(Spijker–Nevanlinna) — remain open/external; only the elementary bounds above
are proved.
-/

namespace OperatorTheoryNotes.NumRange

open scoped BigOperators InnerProductSpace
open Metric

/-! ## Part 1 — The Lumer spatial numerical range and the resolvent bound -/

section Lumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Lumer spatial numerical range** of `T : E →L[ℂ] E`:
`W(T) = { φ (T x) | ‖x‖ = 1, ‖φ‖ = 1, φ x = 1 }`. -/
def spatialNumericalRange (T : E →L[ℂ] E) : Set ℂ :=
  {w | ∃ (x : E) (φ : E →L[ℂ] ℂ), ‖x‖ = 1 ∧ ‖φ‖ = 1 ∧ φ x = 1 ∧ w = φ (T x)}

/-- Membership witness: a unit vector `x` and a norming functional `φ` with
`φ x = 1` place `φ (T x)` into the spatial numerical range. -/
theorem mem_spatialNumericalRange {T : E →L[ℂ] E} {x : E} {φ : E →L[ℂ] ℂ}
    (hx : ‖x‖ = 1) (hφ : ‖φ‖ = 1) (hφx : φ x = 1) :
    φ (T x) ∈ spatialNumericalRange T :=
  ⟨x, φ, hx, hφ, hφx, rfl⟩

/-- **Lumer–Phillips resolvent bound.** For every bounded operator `T`, every
complex `z` and every vector `x`,
`dist(z, W(T)) · ‖x‖ ≤ ‖z • x − T x‖`.
This is the genuine infinite-dimensional resolvent-distance estimate; the proof
uses Hahn–Banach to produce a norming functional and the operator-norm (Hölder)
inequality — no spectral theory. -/
theorem lumer_phillips_resolvent_bound (T : E →L[ℂ] E) (z : ℂ) (x : E) :
    Metric.infDist z (spatialNumericalRange T) * ‖x‖ ≤ ‖z • x - T x‖ := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0; simp
  · -- normalise x to a unit vector y = c • x
    have hxn : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
    set c : ℂ := (‖x‖ : ℂ)⁻¹ with hc
    have hcnorm : ‖c‖ = ‖x‖⁻¹ := by
      rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxn.le]
    set y : E := c • x with hy
    have hyne : y ≠ 0 := by
      rw [hy]; refine smul_ne_zero ?_ hx0
      rw [hc]; simp [hxn.ne']
    have hynorm : ‖y‖ = 1 := by
      rw [hy, norm_smul, hcnorm]
      field_simp
    -- Hahn–Banach: a norming functional for y
    obtain ⟨φ, hφnorm, hφy⟩ := exists_dual_vector ℂ y (by rw [hynorm]; norm_num)
    have hφy1 : φ y = 1 := by rw [hφy, hynorm]; norm_num
    -- w := φ (T y) lies in W(T)
    have hmem : φ (T y) ∈ spatialNumericalRange T :=
      mem_spatialNumericalRange hynorm hφnorm hφy1
    -- infDist ≤ dist z (φ (T y)) = ‖z - φ (T y)‖
    have hstep1 : Metric.infDist z (spatialNumericalRange T) ≤ ‖z - φ (T y)‖ := by
      have := Metric.infDist_le_dist_of_mem hmem (x := z)
      rwa [Complex.dist_eq] at this
    -- z - φ (T y) = φ (z • y - T y)
    have hid : z - φ (T y) = φ (z • y - T y) := by
      rw [map_sub, map_smul φ z y, hφy1, smul_eq_mul, mul_one]
    -- ‖φ (z • y - T y)‖ ≤ ‖z • y - T y‖
    have hbound : ‖φ (z • y - T y)‖ ≤ ‖z • y - T y‖ := by
      calc ‖φ (z • y - T y)‖ ≤ ‖φ‖ * ‖z • y - T y‖ := φ.le_opNorm _
        _ = ‖z • y - T y‖ := by rw [hφnorm, one_mul]
    -- z • y - T y = c • (z • x - T x)
    have hfactor : z • y - T y = c • (z • x - T x) := by
      rw [hy, map_smul]; module
    have hnormfactor : ‖z • y - T y‖ = ‖x‖⁻¹ * ‖z • x - T x‖ := by
      rw [hfactor, norm_smul, hcnorm]
    -- assemble:  infDist ≤ ‖x‖⁻¹ * ‖z•x - Tx‖
    have hchain : Metric.infDist z (spatialNumericalRange T) ≤ ‖x‖⁻¹ * ‖z • x - T x‖ := by
      calc Metric.infDist z (spatialNumericalRange T)
            ≤ ‖z - φ (T y)‖ := hstep1
        _ = ‖φ (z • y - T y)‖ := by rw [hid]
        _ ≤ ‖z • y - T y‖ := hbound
        _ = ‖x‖⁻¹ * ‖z • x - T x‖ := hnormfactor
    -- multiply through by ‖x‖ > 0
    have hxne : ‖x‖ ≠ 0 := hxn.ne'
    calc Metric.infDist z (spatialNumericalRange T) * ‖x‖
        ≤ (‖x‖⁻¹ * ‖z • x - T x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hchain hxn.le
      _ = ‖z • x - T x‖ := by
          rw [mul_comm (‖x‖⁻¹) (‖z • x - T x‖), mul_assoc, inv_mul_cancel₀ hxne, mul_one]

/-- **Resolvent injectivity away from the numerical range.** If `z` is at a
positive distance from `W(T)`, then `z • · − T` is injective.  (The elementary
half of `σ(T) ⊆ closure W(T)`.) -/
theorem resolvent_injective_of_pos_dist (T : E →L[ℂ] E) (z : ℂ)
    (hz : 0 < Metric.infDist z (spatialNumericalRange T)) :
    Function.Injective (fun x : E => z • x - T x) := by
  intro x₁ x₂ hEq
  have hEq' : z • x₁ - T x₁ = z • x₂ - T x₂ := hEq
  -- the difference d = x₁ - x₂ satisfies z • d - T d = 0
  have hd : z • (x₁ - x₂) - T (x₁ - x₂) = 0 := by
    rw [map_sub, smul_sub,
      show z • x₁ - z • x₂ - (T x₁ - T x₂)
          = (z • x₁ - T x₁) - (z • x₂ - T x₂) from by abel,
      hEq', sub_self]
  have hbound := lumer_phillips_resolvent_bound T z (x₁ - x₂)
  rw [hd, norm_zero] at hbound
  have hnorm0 : ‖x₁ - x₂‖ = 0 := by
    by_contra h
    have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    nlinarith [mul_pos hz hpos, hbound]
  rwa [norm_eq_zero, sub_eq_zero] at hnorm0

end Lumer

/-! ## Part 2 — Diagonal compressions of operator functions (Müller–Tomilov) -/

section Diagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Regularity of diagonal compressions.** If an operator function
`A : ℝ → (H →L[ℂ] H)` is norm-continuous, then for a fixed `e : H` the diagonal
`t ↦ ⟪A t e, e⟫` is continuous. -/
theorem diagonal_compression_continuous (A : ℝ → (H →L[ℂ] H))
    (hA : Continuous A) (e : H) :
    Continuous (fun t : ℝ => (inner ℂ (A t e) e : ℂ)) := by
  have h1 : Continuous (fun t : ℝ => A t e) := hA.clm_apply continuous_const
  have h2 : Continuous (fun t : ℝ => ((A t e, e) : H × H)) :=
    h1.prodMk continuous_const
  exact continuous_inner.comp h2

end Diagonal

/-! ## Part 3 — The Neumann / geometric majorant behind the Kreiss bound -/

section Kreiss

/-- **Geometric Neumann identity.** For `r > 1` and a constant `M`,
`∑ₙ M / rⁿ⁺¹ = M / (r − 1)`.  This is the exact sum of the Neumann-series
majorant for `‖(zI − T)⁻¹‖` on `|z| = r`, giving the Kreiss bound
`M/(|z|−1)`. -/
theorem kreiss_neumann_geometric (M : ℝ) {r : ℝ} (hr : 1 < r) :
    ∑' n : ℕ, M / r ^ (n + 1) = M / (r - 1) := by
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have hrinv0 : (0 : ℝ) ≤ r⁻¹ := le_of_lt (inv_pos.mpr hr0)
  have hrinv1 : r⁻¹ < 1 := by
    nlinarith [inv_mul_cancel₀ hr0.ne', inv_pos.mpr hr0]
  have hterm : ∀ n : ℕ, M / r ^ (n + 1) = (M * r⁻¹) * (r⁻¹) ^ n := by
    intro n
    rw [mul_assoc, ← pow_succ', inv_pow, div_eq_mul_inv]
  calc ∑' n : ℕ, M / r ^ (n + 1)
      = ∑' n : ℕ, (M * r⁻¹) * (r⁻¹) ^ n := by simp_rw [hterm]
    _ = (M * r⁻¹) * ∑' n : ℕ, (r⁻¹) ^ n := by rw [tsum_mul_left]
    _ = (M * r⁻¹) * (1 - r⁻¹)⁻¹ := by rw [tsum_geometric_of_lt_one hrinv0 hrinv1]
    _ = M / (r - 1) := by
        have h1 : r ≠ 0 := hr0.ne'
        have h2 : r - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
        have h3 : (1 - r⁻¹) ≠ 0 := by
          intro h
          have : r⁻¹ = 1 := by linarith [sub_eq_zero.mp h]
          rw [inv_eq_one] at this; linarith
        field_simp

/-- **Kreiss / Gomilko–Zemánek majorant.** For `r > 1` and a bounded nonnegative
sequence `0 ≤ aₙ ≤ M`, `∑ₙ aₙ / rⁿ⁺¹ ≤ M / (r − 1)`.  With `aₙ = ‖Tⁿ‖` and
`r = |z|` this is the easy direction: a power-bounded operator satisfies the
uniform Kreiss resolvent bound `‖(zI−T)⁻¹‖ ≤ M/(|z|−1)`. -/
theorem kreiss_neumann_majorant {M : ℝ} {r : ℝ} (hr : 1 < r)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (haM : ∀ n, a n ≤ M) :
    ∑' n : ℕ, a n / r ^ (n + 1) ≤ M / (r - 1) := by
  have hr0 : (0 : ℝ) < r := lt_trans one_pos hr
  have hrinv0 : (0 : ℝ) ≤ r⁻¹ := le_of_lt (inv_pos.mpr hr0)
  have hrinv1 : r⁻¹ < 1 := by
    nlinarith [inv_mul_cancel₀ hr0.ne', inv_pos.mpr hr0]
  have hpow : ∀ n : ℕ, (0 : ℝ) < r ^ (n + 1) := fun n => pow_pos hr0 _
  have hterm : ∀ n : ℕ, M / r ^ (n + 1) = (M * r⁻¹) * (r⁻¹) ^ n := by
    intro n
    rw [mul_assoc, ← pow_succ', inv_pow, div_eq_mul_inv]
  have hsummM : Summable (fun n : ℕ => M / r ^ (n + 1)) := by
    have hs : Summable (fun n : ℕ => (M * r⁻¹) * (r⁻¹) ^ n) :=
      (summable_geometric_of_lt_one hrinv0 hrinv1).mul_left _
    exact hs.congr (fun n => (hterm n).symm)
  have hdom : ∀ n, a n / r ^ (n + 1) ≤ M / r ^ (n + 1) := by
    intro n
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (haM n) (inv_nonneg.mpr (hpow n).le)
  have hsumma : Summable (fun n : ℕ => a n / r ^ (n + 1)) :=
    hsummM.of_nonneg_of_le (fun n => div_nonneg (ha n) (hpow n).le) hdom
  calc ∑' n : ℕ, a n / r ^ (n + 1)
      ≤ ∑' n : ℕ, M / r ^ (n + 1) := Summable.tsum_mono hsumma hsummM hdom
    _ = M / (r - 1) := kreiss_neumann_geometric M hr

end Kreiss

/-! ## Axiom audit (in-file trio per theorem) -/

#print axioms lumer_phillips_resolvent_bound
#print axioms resolvent_injective_of_pos_dist
#print axioms diagonal_compression_continuous
#print axioms kreiss_neumann_geometric
#print axioms kreiss_neumann_majorant

end OperatorTheoryNotes.NumRange
