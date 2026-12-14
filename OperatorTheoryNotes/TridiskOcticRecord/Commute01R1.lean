import OperatorTheoryNotes.TridiskOcticRecord.Operators

/-!
# Octic record on the tridisc: `T_1 T_2 = T_2 T_1`, rows 6–11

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
theorem opT0_mul_opT1_row6 (c : Fin 23) : (opT0 * opT1) 6 c = (opT1 * opT0) 6 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row7 (c : Fin 23) : (opT0 * opT1) 7 c = (opT1 * opT0) 7 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row8 (c : Fin 23) : (opT0 * opT1) 8 c = (opT1 * opT0) 8 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row9 (c : Fin 23) : (opT0 * opT1) 9 c = (opT1 * opT0) 9 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row10 (c : Fin 23) : (opT0 * opT1) 10 c = (opT1 * opT0) 10 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row11 (c : Fin 23) : (opT0 * opT1) 11 c = (opT1 * opT0) 11 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
