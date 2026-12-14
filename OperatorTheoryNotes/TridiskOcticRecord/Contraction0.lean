import OperatorTheoryNotes.TridiskOcticRecord.Contraction0R0
import OperatorTheoryNotes.TridiskOcticRecord.Contraction0R1
import OperatorTheoryNotes.TridiskOcticRecord.Contraction0R2
import OperatorTheoryNotes.TridiskOcticRecord.Contraction0R3

/-!
# Octic record on the tridisc: `T_1` is a contraction

An exact factorisation `1 - Tᴴ T = Bᴴ diag(d) B` with `d ≥ 0`.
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

theorem one_sub_opT0 : 1 - (opT0)ᴴ * opT0 = (cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0 := by
  ext a c
  fin_cases a
  · exact one_sub_opT0_row0 c
  · exact one_sub_opT0_row1 c
  · exact one_sub_opT0_row2 c
  · exact one_sub_opT0_row3 c
  · exact one_sub_opT0_row4 c
  · exact one_sub_opT0_row5 c
  · exact one_sub_opT0_row6 c
  · exact one_sub_opT0_row7 c
  · exact one_sub_opT0_row8 c
  · exact one_sub_opT0_row9 c
  · exact one_sub_opT0_row10 c
  · exact one_sub_opT0_row11 c
  · exact one_sub_opT0_row12 c
  · exact one_sub_opT0_row13 c
  · exact one_sub_opT0_row14 c
  · exact one_sub_opT0_row15 c
  · exact one_sub_opT0_row16 c
  · exact one_sub_opT0_row17 c
  · exact one_sub_opT0_row18 c
  · exact one_sub_opT0_row19 c
  · exact one_sub_opT0_row20 c
  · exact one_sub_opT0_row21 c
  · exact one_sub_opT0_row22 c


theorem isContraction_opT0 : IsContraction opT0 := by
  unfold IsContraction
  rw [one_sub_opT0]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD0])) _

end

end TridiskOcticRecord
end OperatorTheoryNotes
