import Mathlib
import OperatorTheoryNotes.LpGrowthClassClosures
import OperatorTheoryNotes.ComplexShiftSharpEulerBound

/-!
# Direct sums of normal blocks and complex weighted shifts: the constant `e · n^{|1/p-1/2|}`

Let `1 < p < ∞`, `α_p = |1/p - 1/2|`, and let `W_p(T)` be the spatial numerical range of a matrix
on `ℓ_p^ι` (`spatialRangeN`). `LpGrowthClassClosures.blockDiagonal'_normal_or_weightedShift`
gives `‖f(T)‖_{p→p} ≤ e (1 + √2) n^{α_p} sup_{W_p(T)} |f|` for block-diagonal matrices whose
blocks are normal or weighted shifts with nonnegative weights. Combining the closure properties
of `LpGrowthClassClosures` with the bound `e m^{α_p}` for complex weighted shifts of size `m`
(`ComplexShiftSharpEulerBound.complexWeightedShift_hasWBoundFor_euler`) removes the factor
`1 + √2` and enlarges the class of admissible blocks.

## Main results

* `blockDiagonal'_normal_or_complexShift_euler`: if every block `T_k` of `T = ⊕_k T_k` is normal,
  or is of the form `c P S_w P^{-1} + μ I` with `P` a coordinate permutation and `S_w` a
  weighted shift with arbitrary complex weights (here `c = 0` is allowed, so scalar blocks are
  included), then `‖f(T)‖_{p→p} ≤ e n^{α_p} sup_{W_p(T)} |f|` with `n = ∑ n_k` the total size.
  The blockwise constants are `e n_k^{α_p}`; they are raised to `e n^{α_p}` by monotonicity of
  `t ↦ t^{α_p}`.
* `upperWeightedShift_eq_reindex`: the shift with complex weights on the superdiagonal is the
  subdiagonal shift `complexWeightedShift` conjugated by the reversal permutation.
* `jordanMatrix_euler`: in particular, for every block-diagonal matrix
  `⊕_k (μ_k I + N_k)` whose blocks are upper bidiagonal with constant diagonal `μ_k` and
  arbitrary complex superdiagonal entries (this contains every matrix in Jordan normal form,
  with any eigenvalues and any block sizes), the constant `e n^{α_p}` is admissible.

Since `complexWeightedShift_growth_two_sided_euler` shows that no constant below
`n^{α_p}/2` is admissible already for the truncated shift, the order `n^{α_p}` is attained on
this class. Nothing here concerns matrices that are only similar to such a direct sum: `W_p` is
not a similarity invariant, so Question 4.18 of Müller–Tomilov (arXiv:2606.22693) for general
matrices remains open.
-/

open Real Complex Set Polynomial

namespace OperatorTheoryNotes.LpDirectSumSharpEulerClosure

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.LpWeightedCrouzeixTransfer OperatorTheoryNotes.LpGrowthClassClosures
  OperatorTheoryNotes.ComplexShiftAndUpperOnesComplete OperatorTheoryNotes.ComplexShiftSharpEulerBound

noncomputable section

/-- A block of size `m` is a permuted affine image `c P S_w P^{-1} + μ I` of a complex weighted
shift. -/
theorem affine_reindex_complexShift_euler {p : ℝ} (hp : 1 < p) {κ : Type} [Fintype κ]
    [DecidableEq κ] {m : ℕ} (e : Fin m ≃ κ) (w : ℕ → ℂ) (c μ : ℂ) :
    HasWBoundFor p (c • Matrix.reindex e e (complexWeightedShift m w) + μ • (1 : Matrix κ κ ℂ))
      (Real.exp 1 * (Fintype.card κ : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have hm : Fintype.card κ = m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [hm]
  exact hasWBoundFor_affine hp0
    (hasWBoundFor_reindex e (complexWeightedShift_hasWBoundFor_euler hp m w)) c μ

/-- **Direct sums of normal blocks and complex weighted shifts, constant `e`.** Let `1 < p`.
If every block `T_k` is normal, or equals `c P S_w P^{-1} + μ I` for a coordinate permutation
`P : Fin m ≃ κ k`, complex weights `w`, and `c, μ ∈ ℂ`, then
`‖f(⊕_k T_k)‖_{p→p} ≤ e n^{|1/p-1/2|} sup_{W_p(⊕_k T_k)} |f|`, `n = ∑_k card (κ k)`. -/
theorem blockDiagonal'_normal_or_complexShift_euler {p : ℝ} (hp : 1 < p) {K : Type} [Fintype K]
    [DecidableEq K] {κ : K → Type} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (T : ∀ k, Matrix (κ k) (κ k) ℂ)
    (hT : ∀ k, IsStarNormal (T k) ∨
      ∃ (m : ℕ) (e : Fin m ≃ κ k) (w : ℕ → ℂ) (c μ : ℂ),
        T k = c • Matrix.reindex e e (complexWeightedShift m w) + μ • (1 : Matrix (κ k) (κ k) ℂ)) :
    HasWBoundFor p (Matrix.blockDiagonal' T)
      (Real.exp 1 * (Fintype.card (Σ k, κ k) : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  refine blockDiagonal'_hasWBoundFor_growth hp0 (abs_nonneg _) (by linarith) T fun k => ?_
  rcases hT k with hN | ⟨m, e, w, c, μ, hTk⟩
  · have := hN
    refine HasWBoundFor.mono hp0 (normal_hasWBoundFor hp.le (T k)) (by positivity) ?_
    have h0 : 0 ≤ (Fintype.card (κ k) : ℝ) ^ |1 / p - 1 / 2| := by positivity
    nlinarith
  · rw [hTk]
    exact affine_reindex_complexShift_euler hp e w c μ

/-! ## Superdiagonal shifts and Jordan matrices -/

/-- The weighted shift with complex weights on the superdiagonal: entry `(i, i+1)` is `w i`. -/
def upperWeightedShift (m : ℕ) (w : ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then w i else 0

/-- The superdiagonal shift is the subdiagonal one conjugated by the reversal of coordinates. -/
theorem upperWeightedShift_eq_reindex (m : ℕ) (w : ℕ → ℂ) :
    upperWeightedShift m w =
      Matrix.reindex Fin.revPerm Fin.revPerm (complexWeightedShift m fun k => w (m - 2 - k)) := by
  ext i j
  simp only [upperWeightedShift, complexWeightedShift, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h1 h2 h2
  all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

/-- An upper bidiagonal block with constant diagonal `μ` and superdiagonal `w`; for `w ≡ 1` it
is the Jordan block `J_m(μ)`. -/
def bidiagonalBlock (m : ℕ) (μ : ℂ) (w : ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  μ • (1 : Matrix (Fin m) (Fin m) ℂ) + upperWeightedShift m w

/-- **Jordan matrices.** For block sizes `s k`, eigenvalues `μ k` and arbitrary complex
superdiagonal entries `w k` (in particular `w k ≡ 1`, the Jordan normal form), the direct sum
`⊕_k (μ_k I + N_{w_k})` satisfies `‖f(T)‖_{p→p} ≤ e n^{|1/p-1/2|} sup_{W_p(T)} |f|`,
`n = ∑_k s k`. -/
theorem jordanMatrix_euler {p : ℝ} (hp : 1 < p) {K : Type} [Fintype K] [DecidableEq K]
    (s : K → ℕ) (μ : K → ℂ) (w : K → ℕ → ℂ) :
    HasWBoundFor p (Matrix.blockDiagonal' fun k => bidiagonalBlock (s k) (μ k) (w k))
      (Real.exp 1 * (∑ k, s k : ℕ) ^ |1 / p - 1 / 2|) := by
  have h := blockDiagonal'_normal_or_complexShift_euler hp
    (fun k => bidiagonalBlock (s k) (μ k) (w k)) fun k => Or.inr
      ⟨s k, Fin.revPerm, fun j => w k (s k - 2 - j), 1, μ k, by
        rw [bidiagonalBlock, upperWeightedShift_eq_reindex, one_smul, add_comm]⟩
  simpa [Fintype.card_sigma, Fintype.card_fin] using h

end

end OperatorTheoryNotes.LpDirectSumSharpEulerClosure
