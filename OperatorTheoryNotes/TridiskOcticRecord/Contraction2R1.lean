import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_3ᴴ T_3 = Bᴴ diag(d) B`, rows 6–11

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
theorem one_sub_opT2_row6 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 6 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 6 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row7 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 7 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 7 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row8 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 8 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 8 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row9 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 9 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 9 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row10 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 10 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 10 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row11 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 11 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 11 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
