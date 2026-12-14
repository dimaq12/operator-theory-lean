import OperatorTheoryNotes.TridiskOcticRecord.Operators

/-!
# Octic record on the tridisc: `T_1 T_2 = T_2 T_1`, rows 0–5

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
theorem opT0_mul_opT1_row0 (c : Fin 23) : (opT0 * opT1) 0 c = (opT1 * opT0) 0 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row1 (c : Fin 23) : (opT0 * opT1) 1 c = (opT1 * opT0) 1 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row2 (c : Fin 23) : (opT0 * opT1) 2 c = (opT1 * opT0) 2 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row3 (c : Fin 23) : (opT0 * opT1) 3 c = (opT1 * opT0) 3 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row4 (c : Fin 23) : (opT0 * opT1) 4 c = (opT1 * opT0) 4 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row5 (c : Fin 23) : (opT0 * opT1) 5 c = (opT1 * opT0) 5 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
