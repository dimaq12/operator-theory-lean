import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Kreiss Resolvent Condition & Mean-Ergodic Rates (scalar kernels)

Machine-checked (`0 sorry`) scalar facts; the operator results cited below are context only:

1. `kreiss_resolvent_bound`: the Kreiss resolvent condition — for a power
   bounded scalar `μ` (`‖μ‖ ≤ 1`) and `‖z‖ > 1`, the resolvent obeys
   `‖(z - μ)⁻¹‖ ≤ (‖z‖ - 1)⁻¹` (trivial in the scalar case). (Context: Gomilko–Zemánek,
   Funct. Anal. Appl. 42 (2008) 230–233; Gomilko–Zemánek, Complex Anal. Oper. Theory 7 (2013)
   421–435.)
2. `cesaro_geom` / `cesaro_ergodic_rate`: the Cesàro mean of a
   power-bounded scalar is `O(1/n)` — the scalar kernel of a quantified mean
   ergodic theorem (context: Gomilko–Haase–Tomilov, J. Anal. Math. 118 (2012) 545–576;
   Gomilko–Tomilov, Ann. Sc. Norm. Super. Pisa Cl. Sci. (2015) 1305–1336).
-/

namespace OperatorTheoryNotes

open Complex Finset

/-! ## 2.1 Kreiss resolvent condition -/

/--
**Scalar Kreiss resolvent bound (trivial).**
If `‖μ‖ ≤ 1` (power-bounded) and `‖z‖ > 1`, then `z - μ ≠ 0` and
`‖(z - μ)⁻¹‖ ≤ (‖z‖ - 1)⁻¹`.
-/
theorem kreiss_resolvent_bound (μ z : ℂ) (hμ : ‖μ‖ ≤ 1) (hz : 1 < ‖z‖) :
    ‖(z - μ)⁻¹‖ ≤ (‖z‖ - 1)⁻¹ := by
  have hlow : ‖z‖ - 1 ≤ ‖z - μ‖ := by
    have h := norm_sub_norm_le z μ
    linarith [h, hμ]
  have hzpos : 0 < ‖z‖ - 1 := by linarith
  rw [norm_inv]
  simpa [one_div] using one_div_le_one_div_of_le hzpos hlow

/-! ## 2.2 Mean-ergodic rate -/

/-- Finite geometric sum (Cesàro kernel), `μ ≠ 1`. -/
theorem cesaro_geom (μ : ℂ) (hμ : μ ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, μ ^ k = (μ ^ n - 1) / (μ - 1) :=
  geom_sum_eq hμ n

/--
**Scalar mean-ergodic `O(1/n)` rate.**
For a power-bounded scalar `‖μ‖ ≤ 1` with `μ ≠ 1`, the Cesàro average of the
orbit obeys `‖(1/n) ∑_{k<n} μ^k‖ ≤ 2 / (n ‖μ - 1‖)` for `n ≥ 1` — an explicit
mean-ergodic convergence rate.
-/
theorem cesaro_ergodic_rate (μ : ℂ) (hμ1 : μ ≠ 1) (hμ : ‖μ‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℂ)⁻¹ * ∑ k ∈ range n, μ ^ k‖ ≤ 2 / (n * ‖μ - 1‖) := by
  have hd : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hdn : (0 : ℝ) < ‖μ - 1‖ := norm_pos_iff.mpr hd
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [cesaro_geom μ hμ1 n]
  have hμn : ‖μ ^ n‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hμ
  have hnum : ‖μ ^ n - 1‖ ≤ 2 := by
    calc ‖μ ^ n - 1‖ ≤ ‖μ ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div,
      show ((n : ℝ))⁻¹ * (‖μ ^ n - 1‖ / ‖μ - 1‖)
        = ‖μ ^ n - 1‖ / ((n : ℝ) * ‖μ - 1‖) by ring]
  gcongr

end OperatorTheoryNotes
