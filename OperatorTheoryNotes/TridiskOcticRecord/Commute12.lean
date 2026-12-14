import OperatorTheoryNotes.TridiskOcticRecord.Commute12R0
import OperatorTheoryNotes.TridiskOcticRecord.Commute12R1
import OperatorTheoryNotes.TridiskOcticRecord.Commute12R2
import OperatorTheoryNotes.TridiskOcticRecord.Commute12R3

/-!
# Octic record on the tridisc: `T_2 T_3 = T_3 T_2`

Assembly of the entrywise verification of the commutation relation.
-/

namespace OperatorTheoryNotes
namespace TridiskOcticRecord

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open TridiskQuinticRecord (CoeffList evalL evalR evalR_eq evalRem remPairs evalRem_eq remPairs_re_ge)
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem opT1_mul_opT2 : opT1 * opT2 = opT2 * opT1 := by
  ext a c
  fin_cases a
  · exact opT1_mul_opT2_row0 c
  · exact opT1_mul_opT2_row1 c
  · exact opT1_mul_opT2_row2 c
  · exact opT1_mul_opT2_row3 c
  · exact opT1_mul_opT2_row4 c
  · exact opT1_mul_opT2_row5 c
  · exact opT1_mul_opT2_row6 c
  · exact opT1_mul_opT2_row7 c
  · exact opT1_mul_opT2_row8 c
  · exact opT1_mul_opT2_row9 c
  · exact opT1_mul_opT2_row10 c
  · exact opT1_mul_opT2_row11 c
  · exact opT1_mul_opT2_row12 c
  · exact opT1_mul_opT2_row13 c
  · exact opT1_mul_opT2_row14 c
  · exact opT1_mul_opT2_row15 c
  · exact opT1_mul_opT2_row16 c
  · exact opT1_mul_opT2_row17 c
  · exact opT1_mul_opT2_row18 c
  · exact opT1_mul_opT2_row19 c
  · exact opT1_mul_opT2_row20 c
  · exact opT1_mul_opT2_row21 c
  · exact opT1_mul_opT2_row22 c

end

end TridiskOcticRecord
end OperatorTheoryNotes
