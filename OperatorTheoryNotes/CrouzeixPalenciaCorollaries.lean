import Mathlib
import OperatorTheoryNotes.CrouzeixPalenciaGeneral
import OperatorTheoryNotes.UpperOnesHilbertInclusion

/-!
# Unconditional consequences of the Crouzeix–Palencia theorem

With the Crouzeix–Palencia inequality proved for every matrix
(`OperatorTheoryNotes.crouzeixPalenciaBound`), the `ℓ_p` bounds that were stated under the
hypothesis `CrouzeixPalenciaBound` hold unconditionally. In particular, for the strictly upper
triangular all-ones matrix `U_n` on `ℓ_p^n`,
`‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(U_n)} |f|` for every polynomial `f`.
After the proof of Crouzeix's conjecture, the constant `1 + √2` in
`upperOnes_lp_bound_unconditional` can be replaced by `2`; in Lean this is done in
`CrouzeixSharpTwo` (`upperOnes_hasWBoundFor_two`).
-/

namespace OperatorTheoryNotes.CrouzeixPalenciaCorollaries
open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.UpperOnesHilbertInclusion OperatorTheoryNotes.CrouzeixPalenciaGeneral

/-- `ℓ_p` bound for every matrix whose Hilbert numerical range lies in its `ℓ_p` numerical range. -/
theorem lp_bound_of_hilbert_subset {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 1 ≤ p)
    (T : Matrix ι ι ℂ) (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T)
    (f : Polynomial ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((Polynomial.aeval T f).mulVec x)
      ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * M) * lpN p x :=
  lp_bound_of_crouzeixPalencia hp T (crouzeixPalenciaBound T) hincl f hM0 hM x

/-- **Unconditional `ℓ_p` bound for `U_n`:** for every `n`, `1 < p < ∞` and polynomial `f`,
`‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(U_n)} |f|`. -/
theorem upperOnes_lp_bound_unconditional {p : ℝ} (hp : 1 < p) (n : ℕ) (f : Polynomial ℂ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p (upperOnes n), ‖f.eval z‖ ≤ M) (x : Fin n → ℂ) :
    lpN p ((Polynomial.aeval (upperOnes n) f).mulVec x)
      ≤ (n : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * M) * lpN p x :=
  upperOnes_lp_bound hp n (crouzeixPalenciaBound _) f hM0 hM x

end OperatorTheoryNotes.CrouzeixPalenciaCorollaries
