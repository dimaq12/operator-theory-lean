import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_1ᴴ T_1 = Bᴴ diag(d) B`, rows 12–17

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
theorem one_sub_opT0_row12 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 12 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 12 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row13 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 13 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 13 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row14 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 14 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 14 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row15 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 15 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 15 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row16 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 16 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 16 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row17 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 17 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 17 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
