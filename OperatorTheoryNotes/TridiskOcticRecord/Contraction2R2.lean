import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_3ᴴ T_3 = Bᴴ diag(d) B`, rows 12–17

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
theorem one_sub_opT2_row12 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 12 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 12 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row13 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 13 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 13 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row14 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 14 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 14 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row15 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 15 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 15 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row16 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 16 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 16 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row17 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 17 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 17 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
