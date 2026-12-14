import OperatorTheoryNotes.TridiskSexticRecord.Operators

/-!
# Sextic record on the tridisc: `T_2 T_3 = T_3 T_2`

Entrywise verification of the commutation relation.
-/

namespace OperatorTheoryNotes
namespace TridiskSexticRecord

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open TridiskQuinticRecord (CoeffList evalL evalR evalR_eq evalRem remPairs evalRem_eq remPairs_re_ge)
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row0 (c : Fin 17) : (opT1 * opT2) 0 c = (opT2 * opT1) 0 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row1 (c : Fin 17) : (opT1 * opT2) 1 c = (opT2 * opT1) 1 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row2 (c : Fin 17) : (opT1 * opT2) 2 c = (opT2 * opT1) 2 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row3 (c : Fin 17) : (opT1 * opT2) 3 c = (opT2 * opT1) 3 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row4 (c : Fin 17) : (opT1 * opT2) 4 c = (opT2 * opT1) 4 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row5 (c : Fin 17) : (opT1 * opT2) 5 c = (opT2 * opT1) 5 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row6 (c : Fin 17) : (opT1 * opT2) 6 c = (opT2 * opT1) 6 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row7 (c : Fin 17) : (opT1 * opT2) 7 c = (opT2 * opT1) 7 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row8 (c : Fin 17) : (opT1 * opT2) 8 c = (opT2 * opT1) 8 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row9 (c : Fin 17) : (opT1 * opT2) 9 c = (opT2 * opT1) 9 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row10 (c : Fin 17) : (opT1 * opT2) 10 c = (opT2 * opT1) 10 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row11 (c : Fin 17) : (opT1 * opT2) 11 c = (opT2 * opT1) 11 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row12 (c : Fin 17) : (opT1 * opT2) 12 c = (opT2 * opT1) 12 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row13 (c : Fin 17) : (opT1 * opT2) 13 c = (opT2 * opT1) 13 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row14 (c : Fin 17) : (opT1 * opT2) 14 c = (opT2 * opT1) 14 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row15 (c : Fin 17) : (opT1 * opT2) 15 c = (opT2 * opT1) 15 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT1_mul_opT2_row16 (c : Fin 17) : (opT1 * opT2) 16 c = (opT2 * opT1) 16 c := by
  fin_cases c <;>
    simp [opT1, opT2, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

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

end

end TridiskSexticRecord
end OperatorTheoryNotes
