import OperatorTheoryNotes.TridiskSexticRecord.Operators

/-!
# Sextic record on the tridisc: `T_1 T_2 = T_2 T_1`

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
theorem opT0_mul_opT1_row0 (c : Fin 17) : (opT0 * opT1) 0 c = (opT1 * opT0) 0 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row1 (c : Fin 17) : (opT0 * opT1) 1 c = (opT1 * opT0) 1 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row2 (c : Fin 17) : (opT0 * opT1) 2 c = (opT1 * opT0) 2 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row3 (c : Fin 17) : (opT0 * opT1) 3 c = (opT1 * opT0) 3 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row4 (c : Fin 17) : (opT0 * opT1) 4 c = (opT1 * opT0) 4 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row5 (c : Fin 17) : (opT0 * opT1) 5 c = (opT1 * opT0) 5 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row6 (c : Fin 17) : (opT0 * opT1) 6 c = (opT1 * opT0) 6 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row7 (c : Fin 17) : (opT0 * opT1) 7 c = (opT1 * opT0) 7 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row8 (c : Fin 17) : (opT0 * opT1) 8 c = (opT1 * opT0) 8 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row9 (c : Fin 17) : (opT0 * opT1) 9 c = (opT1 * opT0) 9 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row10 (c : Fin 17) : (opT0 * opT1) 10 c = (opT1 * opT0) 10 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row11 (c : Fin 17) : (opT0 * opT1) 11 c = (opT1 * opT0) 11 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row12 (c : Fin 17) : (opT0 * opT1) 12 c = (opT1 * opT0) 12 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row13 (c : Fin 17) : (opT0 * opT1) 13 c = (opT1 * opT0) 13 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row14 (c : Fin 17) : (opT0 * opT1) 14 c = (opT1 * opT0) 14 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row15 (c : Fin 17) : (opT0 * opT1) 15 c = (opT1 * opT0) 15 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem opT0_mul_opT1_row16 (c : Fin 17) : (opT0 * opT1) 16 c = (opT1 * opT0) 16 c := by
  fin_cases c <;>
    simp [opT0, opT1, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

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

end

end TridiskSexticRecord
end OperatorTheoryNotes
