import OperatorTheoryNotes.TridiskOcticRecord.Operators

/-!
# Octic record on the tridisc: `T_2 T_3 = T_3 T_2`, rows 18–22

Entrywise verification, row by row.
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

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row18 (c : Fin 23) : (opT1 * opT2) 18 c = (opT2 * opT1) 18 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row19 (c : Fin 23) : (opT1 * opT2) 19 c = (opT2 * opT1) 19 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row20 (c : Fin 23) : (opT1 * opT2) 20 c = (opT2 * opT1) 20 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row21 (c : Fin 23) : (opT1 * opT2) 21 c = (opT2 * opT1) 21 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row22 (c : Fin 23) : (opT1 * opT2) 22 c = (opT2 * opT1) 22 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
