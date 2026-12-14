import OperatorTheoryNotes.TridiskOcticRecord.Contraction2R0
import OperatorTheoryNotes.TridiskOcticRecord.Contraction2R1
import OperatorTheoryNotes.TridiskOcticRecord.Contraction2R2
import OperatorTheoryNotes.TridiskOcticRecord.Contraction2R3

/-!
# Octic record on the tridisc: `T_3` is a contraction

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

theorem one_sub_opT2 : 1 - (opT2)ᴴ * opT2 = (cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2 := by
  ext a c
  fin_cases a
  · exact one_sub_opT2_row0 c
  · exact one_sub_opT2_row1 c
  · exact one_sub_opT2_row2 c
  · exact one_sub_opT2_row3 c
  · exact one_sub_opT2_row4 c
  · exact one_sub_opT2_row5 c
  · exact one_sub_opT2_row6 c
  · exact one_sub_opT2_row7 c
  · exact one_sub_opT2_row8 c
  · exact one_sub_opT2_row9 c
  · exact one_sub_opT2_row10 c
  · exact one_sub_opT2_row11 c
  · exact one_sub_opT2_row12 c
  · exact one_sub_opT2_row13 c
  · exact one_sub_opT2_row14 c
  · exact one_sub_opT2_row15 c
  · exact one_sub_opT2_row16 c
  · exact one_sub_opT2_row17 c
  · exact one_sub_opT2_row18 c
  · exact one_sub_opT2_row19 c
  · exact one_sub_opT2_row20 c
  · exact one_sub_opT2_row21 c
  · exact one_sub_opT2_row22 c


theorem isContraction_opT2 : IsContraction opT2 := by
  unfold IsContraction
  rw [one_sub_opT2]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD2])) _

end

end TridiskOcticRecord
end OperatorTheoryNotes
