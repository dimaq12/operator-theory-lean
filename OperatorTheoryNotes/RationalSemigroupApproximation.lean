import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Scalar lemmas: backward-Euler A-stability, consistency defect and the Cayley transform

Machine-checked proofs (`0 sorry`) of classical scalar facts on rational approximation
(see Hairer–Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer 1996). We do NOT claim the full unbounded-operator
theorems (sectorial / Besov H∞ calculus is not in Mathlib); we formalise the
exact scalar/diagonal kernels that those theorems specialise to.

1. `backward_euler_A_stable`: A-acceptability of the (0,1)-Padé /
   backward-Euler rational approximant `r(z) = (1+z)⁻¹`: `normSq r(z) ≤ 1` on the
   closed right half-plane `Re z ≥ 0`. (Context: Batty–Gomilko–Tomilov, J. Lond. Math. Soc. (2)
   111 (2025) e70066, arXiv:2403.15894; Gomilko–Tomilov, J. Funct. Anal. 287 (2024) 110426,
   arXiv:2403.14411.)
2. `euler_consistency_defect`: exact first-order consistency/logarithmic
   defect identity `r(z) - (1 - z) = z² · r(z)` — the defect-calculus coordinate.
3. `cayley_maps_rhp_to_disc`: the Cayley transform `c(z) = (z-1)/(z+1)`
   maps the right half-plane into the closed unit disc (`normSq c(z) ≤ 1`),
   cf. A. M. Gomilko, "Cayley transform of the generator of a uniformly bounded C₀-semigroup of
   operators", Ukrainian Math. J. 56(8) (2004) 1212–1226, and A. Gomilko, H. Zwart, Semigroup
   Forum 74 (2007) 140–148.
4. `cayley_boundary_iff`: boundary characterisation — `normSq c(z) = 1`
   iff `Re z = 0` (the imaginary axis maps exactly onto the unit circle).
-/

namespace OperatorTheoryNotes

open Complex

/-! ## 1.1 Backward-Euler / (0,1)-Padé A-stability -/

/-- `normSq (1 + z) = (1 + Re z)² + (Im z)²`, expanded to real coordinates. -/
lemma normSq_one_add (z : ℂ) : normSq (1 + z) = (1 + z.re)^2 + z.im^2 := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring

/--
**A-stability of backward Euler (scalar).**
For every `z` in the closed right half-plane, the resolvent / (0,1)-Padé
approximant `(1+z)⁻¹` is a contraction: `normSq (1+z)⁻¹ ≤ 1`.
-/
theorem backward_euler_A_stable (z : ℂ) (hz : 0 ≤ z.re) :
    normSq (1 + z)⁻¹ ≤ 1 := by
  rw [Complex.normSq_inv]
  have hden : (1 : ℝ) ≤ normSq (1 + z) := by
    rw [normSq_one_add]; nlinarith [sq_nonneg z.re, sq_nonneg z.im, hz]
  have hpos : 0 < normSq (1 + z) := lt_of_lt_of_le one_pos hden
  rw [inv_le_one_iff₀]
  right; exact hden

/-! ## 1.2 First-order consistency / logarithmic defect -/

/--
**Exact first-order consistency defect of backward Euler.**
The approximant minus its first-order Taylor jet equals `z²·(1+z)⁻¹`; this is the
leading logarithmic-defect coordinate `δ(z) = log r(z) + z = O(z²)`.
-/
theorem euler_consistency_defect (z : ℂ) (hz : z ≠ -1) :
    (1 + z)⁻¹ - (1 - z) = z^2 * (1 + z)⁻¹ := by
  have h1 : (1 : ℂ) + z ≠ 0 := by
    intro h; apply hz; linear_combination h
  field_simp
  ring

/-! ## 1.3 Cayley transform: right half-plane → unit disc -/

lemma normSq_sub_one (z : ℂ) : normSq (z - 1) = (z.re - 1)^2 + z.im^2 := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

lemma normSq_add_one (z : ℂ) : normSq (z + 1) = (z.re + 1)^2 + z.im^2 := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring

/--
**Cayley transform maps the right half-plane into the disc (scalar).**
The Cayley transform `c(z) = (z-1)/(z+1)` maps the closed right half-plane
`Re z ≥ 0` into the closed unit disc: `normSq ((z-1)/(z+1)) ≤ 1`.
-/
theorem cayley_maps_rhp_to_disc (z : ℂ) (hz : 0 ≤ z.re) (hne : z ≠ -1) :
    normSq ((z - 1) / (z + 1)) ≤ 1 := by
  have h1 : z + 1 ≠ 0 := by intro h; apply hne; linear_combination h
  rw [Complex.normSq_div]
  have hpos : 0 < normSq (z + 1) := by
    rw [normSq_add_one]; nlinarith [sq_nonneg (z.re + 1), sq_nonneg z.im, hz]
  rw [div_le_one hpos, normSq_sub_one, normSq_add_one]
  nlinarith [hz, sq_nonneg z.im]

/--
**Boundary characterisation.** The imaginary axis maps exactly onto the unit
circle: `normSq c(z) = 1 ↔ Re z = 0`.
-/
theorem cayley_boundary_iff (z : ℂ) (hne : z ≠ -1) :
    normSq ((z - 1) / (z + 1)) = 1 ↔ z.re = 0 := by
  have h1 : z + 1 ≠ 0 := by intro h; apply hne; linear_combination h
  have hpos : 0 < normSq (z + 1) := Complex.normSq_pos.mpr h1
  rw [Complex.normSq_div, div_eq_one_iff_eq (ne_of_gt hpos),
    normSq_sub_one, normSq_add_one]
  constructor
  · intro h; nlinarith [h]
  · intro h; rw [h]; ring

end OperatorTheoryNotes
