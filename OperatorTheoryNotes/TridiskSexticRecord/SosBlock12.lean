import OperatorTheoryNotes.TridiskSexticRecord.Basic

/-!
# Sextic record on the tridisc: certificate block 12

Block 12 of the sum-of-squares certificate for the supremum bound of the sextic.
-/

namespace OperatorTheoryNotes
namespace TridiskSexticRecord

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open TridiskQuinticRecord (CoeffList evalL evalR evalR_eq evalRem remPairs evalRem_eq remPairs_re_ge)
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Weighted certificate polynomials, block 12. -/
def sosChunk12 : List (ℚ × CoeffList) :=
  [((38057/100000000 : ℚ), [((1 : ℚ), (0 : ℚ), 6, 6)])]

/-- Expansion of block 12. -/
def sosChunkPoly12 : CoeffList :=
  [((38057/100000000 : ℚ), (0 : ℚ), 6, 6)]

set_option maxHeartbeats 4000000 in
theorem sosPart_sosChunk12 (u v : ℂ) : sosPart sosChunk12 u v = evalL sosChunkPoly12 u v := by
  simp only [sosPart, evalL, evalR, sosChunk12, sosChunkPoly12, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  linear_combination (0) * I_sq

theorem sosChunk12_valid : ∀ t ∈ sosChunk12, 0 ≤ t.1 ∧ ∀ s ∈ t.2, s.2.2.1 ≤ 6 ∧ s.2.2.2 ≤ 6 := by
  simp only [sosChunk12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

end

end TridiskSexticRecord
end OperatorTheoryNotes
