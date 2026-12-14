import OperatorTheoryNotes.TridiskSexticRecord.Basic

/-!
# Sextic record on the tridisc: certificate block 11

Block 11 of the sum-of-squares certificate for the supremum bound of the sextic.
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

/-- Weighted certificate polynomials, block 11. -/
def sosChunk11 : List (ℚ × CoeffList) :=
  [((4587/10000000 : ℚ), [((1 : ℚ), (0 : ℚ), 6, 2), ((128501/1000000 : ℚ), (-22683/500000 : ℚ), 6, 3),
      ((-146129/1000000 : ℚ), (-28487/500000 : ℚ), 6, 4),
      ((13423/250000 : ℚ), (-107213/500000 : ℚ), 6, 5),
      ((265981/1000000 : ℚ), (-40621/250000 : ℚ), 6, 6)]), ((21209/50000000 : ℚ), [((1 : ℚ), (0 : ℚ), 6, 3), ((48327/500000 : ℚ), (-39547/500000 : ℚ), 6, 4),
      ((-23851/200000 : ℚ), (-6459/40000 : ℚ), 6, 5), ((4087/50000 : ℚ), (-249851/1000000 : ℚ), 6, 6)]), ((4917/12500000 : ℚ), [((1 : ℚ), (0 : ℚ), 6, 4), ((2503/200000 : ℚ), (-32041/200000 : ℚ), 6, 5),
      ((-150231/1000000 : ℚ), (-185467/1000000 : ℚ), 6, 6)]), ((18229/50000000 : ℚ), [((1 : ℚ), (0 : ℚ), 6, 5), ((22793/1000000 : ℚ), (-12129/100000 : ℚ), 6, 6)])]

/-- Expansion of block 11. -/
def sosChunkPoly11 : CoeffList :=
  [((1220054847/10000000000000 : ℚ), (186328527/2500000000000 : ℚ), 6, 2),
    ((6268800989743/80000000000000000 : ℚ), (1041907316901553/5000000000000000000 : ℚ), 6, 3),
    ((-8546569561379489/50000000000000000000 : ℚ), (4219106983317593/25000000000000000000 : ℚ), 6, 4),
    ((154739158819089/1000000000000000000 : ℚ), (1328252994999479/10000000000000000000 : ℚ), 6, 5),
    ((90936899879476533/50000000000000000000 : ℚ), (0 : ℚ), 6, 6),
    ((154739158819089/1000000000000000000 : ℚ), (-1328252994999479/10000000000000000000 : ℚ), 6, 7),
    ((-8546569561379489/50000000000000000000 : ℚ), (-4219106983317593/25000000000000000000 : ℚ), 6, 8),
    ((6268800989743/80000000000000000 : ℚ), (-1041907316901553/5000000000000000000 : ℚ), 6, 9),
    ((1220054847/10000000000000 : ℚ), (-186328527/2500000000000 : ℚ), 6, 10)]

set_option maxHeartbeats 4000000 in
theorem sosPart_sosChunk11 (u v : ℂ) : sosPart sosChunk11 u v = evalL sosChunkPoly11 u v := by
  simp only [sosPart, evalL, evalR, sosChunk11, sosChunkPoly11, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  linear_combination (((-4587/10000000 : ℂ)) * ((-22683/500000 : ℂ) * u ^ 6 * v ^ 3 + (-28487/500000 : ℂ) * u ^ 6 * v ^ 4 +
        (-107213/500000 : ℂ) * u ^ 6 * v ^ 5 + (-40621/250000 : ℂ) * u ^ 6 * v ^ 6) * ((-22683/500000 : ℂ) * v ^ 3 + (-28487/500000 : ℂ) * v ^ 2 + (-107213/500000 : ℂ) * v +
        (-40621/250000 : ℂ) * 1) + ((-21209/50000000 : ℂ)) * ((-39547/500000 : ℂ) * u ^ 6 * v ^ 4 + (-6459/40000 : ℂ) * u ^ 6 * v ^ 5 +
        (-249851/1000000 : ℂ) * u ^ 6 * v ^ 6) * ((-39547/500000 : ℂ) * v ^ 2 + (-6459/40000 : ℂ) * v + (-249851/1000000 : ℂ) * 1) + ((-4917/12500000 : ℂ)) * ((-32041/200000 : ℂ) * u ^ 6 * v ^ 5 + (-185467/1000000 : ℂ) * u ^ 6 * v ^ 6) * ((-32041/200000 : ℂ) * v + (-185467/1000000 : ℂ) * 1) + ((-18229/50000000 : ℂ)) * ((-12129/100000 : ℂ) * u ^ 6 * v ^ 6) * ((-12129/100000 : ℂ) * 1)) * I_sq

theorem sosChunk11_valid : ∀ t ∈ sosChunk11, 0 ≤ t.1 ∧ ∀ s ∈ t.2, s.2.2.1 ≤ 6 ∧ s.2.2.2 ≤ 6 := by
  simp only [sosChunk11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

end

end TridiskSexticRecord
end OperatorTheoryNotes
