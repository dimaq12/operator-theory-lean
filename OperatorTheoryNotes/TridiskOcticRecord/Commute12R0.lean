import OperatorTheoryNotes.TridiskOcticRecord.Operators

/-!
# Octic record on the tridisc: `T_2 T_3 = T_3 T_2`, rows 0–5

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
theorem opT1_mul_opT2_row0 (c : Fin 23) : (opT1 * opT2) 0 c = (opT2 * opT1) 0 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row1 (c : Fin 23) : (opT1 * opT2) 1 c = (opT2 * opT1) 1 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row2 (c : Fin 23) : (opT1 * opT2) 2 c = (opT2 * opT1) 2 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row3 (c : Fin 23) : (opT1 * opT2) 3 c = (opT2 * opT1) 3 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row4 (c : Fin 23) : (opT1 * opT2) 4 c = (opT2 * opT1) 4 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row5 (c : Fin 23) : (opT1 * opT2) 5 c = (opT2 * opT1) 5 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
