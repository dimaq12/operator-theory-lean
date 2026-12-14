import OperatorTheoryNotes.TridiskOcticRecord.Factors

/-!
# Octic record on the tridisc: `1 - T_1ᴴ T_1 = Bᴴ diag(d) B`, rows 18–22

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
theorem one_sub_opT0_row18 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 18 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 18 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row19 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 19 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 19 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row20 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 20 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 20 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row21 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 21 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 21 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row22 (c : Fin 23) : (1 - (opT0)ᴴ * opT0) 22 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 22 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

end

end TridiskOcticRecord
end OperatorTheoryNotes
