import OperatorTheoryNotes.TridiskOcticRecord.Operators

/-!
# Octic record on the tridisc: `T_1 T_3 = T_3 T_1`, rows 12–17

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
theorem opT0_mul_opT2_row12 (c : Fin 23) : (opT0 * opT2) 12 c = (opT2 * opT0) 12 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT2_row13 (c : Fin 23) : (opT0 * opT2) 13 c = (opT2 * opT0) 13 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT2_row14 (c : Fin 23) : (opT0 * opT2) 14 c = (opT2 * opT0) 14 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT2_row15 (c : Fin 23) : (opT0 * opT2) 15 c = (opT2 * opT0) 15 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT2_row16 (c : Fin 23) : (opT0 * opT2) 16 c = (opT2 * opT0) 16 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT2_row17 (c : Fin 23) : (opT0 * opT2) 17 c = (opT2 * opT0) 17 c := by
  fin_cases c <;>
    simp [opT0, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
