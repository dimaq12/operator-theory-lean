import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_3ᴴ T_3 = Bᴴ diag(d) B`, rows 0–5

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
theorem one_sub_opT2_row0 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 0 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 0 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row1 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 1 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 1 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row2 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 2 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 2 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row3 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 3 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 3 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row4 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 4 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 4 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row5 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 5 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 5 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
