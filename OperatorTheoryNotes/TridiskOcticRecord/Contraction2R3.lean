import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_3ᴴ T_3 = Bᴴ diag(d) B`, rows 18–22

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
theorem one_sub_opT2_row18 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 18 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 18 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row19 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 19 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 19 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row20 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 20 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 20 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row21 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 21 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 21 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row22 (c : Fin 23) : (1 - (opT2)ᴴ * opT2) 22 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 22 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
