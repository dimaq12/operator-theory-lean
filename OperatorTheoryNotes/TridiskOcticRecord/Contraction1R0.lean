import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_2ᴴ T_2 = Bᴴ diag(d) B`, rows 0–5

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
theorem one_sub_opT1_row0 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 0 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 0 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row1 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 1 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 1 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row2 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 2 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 2 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row3 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 3 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 3 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row4 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 4 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 4 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row5 (c : Fin 23) : (1 - (opT1)ᴴ * opT1) 5 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 5 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
