import OperatorTheoryNotes.TridiskOcticRecord.Commute01R0
import OperatorTheoryNotes.TridiskOcticRecord.Commute01R1
import OperatorTheoryNotes.TridiskOcticRecord.Commute01R2
import OperatorTheoryNotes.TridiskOcticRecord.Commute01R3

/-!
# Octic record on the tridisc: `T_1 T_2 = T_2 T_1`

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

theorem opT0_mul_opT1 : opT0 * opT1 = opT1 * opT0 := by
  ext a c
  fin_cases a
  · exact opT0_mul_opT1_row0 c
  · exact opT0_mul_opT1_row1 c
  · exact opT0_mul_opT1_row2 c
  · exact opT0_mul_opT1_row3 c
  · exact opT0_mul_opT1_row4 c
  · exact opT0_mul_opT1_row5 c
  · exact opT0_mul_opT1_row6 c
  · exact opT0_mul_opT1_row7 c
  · exact opT0_mul_opT1_row8 c
  · exact opT0_mul_opT1_row9 c
  · exact opT0_mul_opT1_row10 c
  · exact opT0_mul_opT1_row11 c
  · exact opT0_mul_opT1_row12 c
  · exact opT0_mul_opT1_row13 c
  · exact opT0_mul_opT1_row14 c
  · exact opT0_mul_opT1_row15 c
  · exact opT0_mul_opT1_row16 c
  · exact opT0_mul_opT1_row17 c
  · exact opT0_mul_opT1_row18 c
  · exact opT0_mul_opT1_row19 c
  · exact opT0_mul_opT1_row20 c
  · exact opT0_mul_opT1_row21 c
  · exact opT0_mul_opT1_row22 c

end

end TridiskOcticRecord
end OperatorTheoryNotes
