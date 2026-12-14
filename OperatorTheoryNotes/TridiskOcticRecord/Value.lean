import OperatorTheoryNotes.TridiskOcticRecord.Poly
import OperatorTheoryNotes.TridiskOcticRecord.Operators
import OperatorTheoryNotes.TridiskOcticRecord.Commute01
import OperatorTheoryNotes.TridiskOcticRecord.Commute02
import OperatorTheoryNotes.TridiskOcticRecord.Commute12
import OperatorTheoryNotes.TridiskOcticRecord.Steps0
import OperatorTheoryNotes.TridiskOcticRecord.Steps1
import OperatorTheoryNotes.TridiskOcticRecord.Steps2
import OperatorTheoryNotes.TridiskOcticRecord.Steps3
import OperatorTheoryNotes.TridiskOcticRecord.Steps4
import OperatorTheoryNotes.TridiskOcticRecord.Steps5
import OperatorTheoryNotes.TridiskOcticRecord.Steps6
import OperatorTheoryNotes.TridiskOcticRecord.Steps7
import OperatorTheoryNotes.TridiskOcticRecord.Steps8
import OperatorTheoryNotes.TridiskOcticRecord.Steps9

/-!
# Octic record on the tridisc: the value `p(T) e₀`

The exact identity `p(T) e₀ = valC · e₂₂`.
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

theorem opT_pairwiseCommute : PairwiseCommute opT := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact opT0_mul_opT1
  · exact opT0_mul_opT2
  · exact opT0_mul_opT1.symm
  · exact Commute.refl _
  · exact opT1_mul_opT2
  · exact opT0_mul_opT2.symm
  · exact opT1_mul_opT2.symm
  · exact Commute.refl _


set_option maxHeartbeats 8000000 in
theorem polyEval_octicMv_vecE0 : polyEval opT octicMv *ᵥ vecE0 = valC • vecTop := by
  have hT := opT_pairwiseCommute
  have h0 : opT 0 = opT0 := rfl
  have h1 : opT 1 = opT1 := rfl
  have h2 : opT 2 = opT2 := rfl
  simp only [octicMv, polyEval_add hT, polyEval_C_mul hT]
  simp only [polyEval_mul hT, polyEval_X hT, add_mulVec, smul_mulVec, ← mulVec_mulVec, h0, h1, h2]
  simp only [step_0, step_00, step_000, step_0000, step_00000, step_000000, step_0000000, step_00000000,
    step_1, step_01, step_001, step_0001, step_00001, step_000001, step_0000001, step_00000001,
    step_2, step_02, step_002, step_0002, step_00002, step_000002, step_0000002, step_00000002,
    step_11, step_011, step_0011, step_00011, step_000011, step_0000011, step_00000011,
    step_12, step_012, step_0012, step_00012, step_000012, step_0000012, step_00000012,
    step_22, step_022, step_0022, step_00022, step_000022, step_0000022, step_00000022,
    step_111, step_0111, step_00111, step_000111, step_0000111, step_00000111, step_112,
    step_0112, step_00112, step_000112, step_0000112, step_00000112, step_122, step_0122,
    step_00122, step_000122, step_0000122, step_00000122, step_222, step_0222, step_00222,
    step_000222, step_0000222, step_00000222, step_1111, step_01111, step_001111, step_0001111,
    step_00001111, step_1112, step_01112, step_001112, step_0001112, step_00001112, step_1122,
    step_01122, step_001122, step_0001122, step_00001122, step_1222, step_01222, step_001222,
    step_0001222, step_00001222, step_2222, step_02222, step_002222, step_0002222,
    step_00002222, step_11111, step_011111, step_0011111, step_00011111, step_11112,
    step_011112, step_0011112, step_00011112, step_11122, step_011122, step_0011122,
    step_00011122, step_11222, step_011222, step_0011222, step_00011222, step_12222,
    step_012222, step_0012222, step_00012222, step_22222, step_022222, step_0022222,
    step_00022222, step_111111, step_0111111, step_00111111, step_111112, step_0111112,
    step_00111112, step_111122, step_0111122, step_00111122, step_111222, step_0111222,
    step_00111222, step_112222, step_0112222, step_00112222, step_122222, step_0122222,
    step_00122222, step_222222, step_0222222, step_00222222, step_1111111, step_01111111,
    step_1111112, step_01111112, step_1111122, step_01111122, step_1111222, step_01111222,
    step_1112222, step_01112222, step_1122222, step_01122222, step_1222222, step_01222222,
    step_2222222, step_02222222, step_11111111, step_11111112, step_11111122, step_11111222,
    step_11112222, step_11122222, step_11222222, step_12222222, step_22222222]
  funext a
  fin_cases a <;> norm_num [vecTop, valC, coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11,
      coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22,
      coef23, coef24, coef25, coef26, coef27, coef28, coef29, coef30, coef31, coef32, coef33,
      coef34, coef35, coef36, coef37, coef38, coef39, coef40, coef41, coef42, coef43, coef44, Complex.ext_iff]

end

end TridiskOcticRecord
end OperatorTheoryNotes
