import OperatorTheoryNotes.TridiskSexticRecord.Operators

/-!
# Sextic record on the tridisc: `T_2` is a contraction

An exact factorisation `1 - Tᴴ T = Bᴴ diag(d) B` with `d ≥ 0`.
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

/-- Factor of the certificate `1 - T_2ᴴ T_2 = Bᴴ diag(d) B`. -/
def cholB1 : Matrix (Fin 17) (Fin 17) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨-27343307861982372898403640680/7232111526686041783147429826303, 7361301557688363541821616675/7232111526686041783147429826303⟩, ⟨-13682093752418024761549959438490666/28702348604085381408323181206552289311, 111088505363322442145218064790368693/28702348604085381408323181206552289311⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, ⟨-3329874357569291804805713121208506858317/12176894854476573128316320153268312961050, 472210650062685285142524203092795895317/6088447427238286564158160076634156480525⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, ⟨-762788660045101693989553/1332653102499210378355842066, 2497179670034587995322027/666326551249605189177921033⟩, ⟨8246969568022489736995047415277/5283209939140944600265250961712380, 18770300342740986768131977916969/5283209939140944600265250961712380⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, ⟨-9277748838595725665872334010452569/44350302225806869487464535277477340, 3056726446013973507686059954899231/25343029843318211135694020158558480⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, ⟨144615823167358238600925464/44900540168523183758565111231, 29932654035664462552293358/14966846722841061252855037077⟩, ⟨434628033490387065877485482138854/133360396470195595253643235255418799, 305969788975869661788243821592401/133360396470195595253643235255418799⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-25006966732130340427159535206428913525/144218116923501557559504592544415902004, 11810037866597762178510114002310275507/72109058461750778779752296272207951002⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨4087678500878843186150212/1265389559472817166486623809, -792481958913124878145660178/358105245330807258115714537947⟩, ⟨17748934054654916727829668925081043/4249655358339673588072897017545711979, 279852831487134550540042358468817/1416551786113224529357632339181903993⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-259407259197094975713142727032915919149/1509978961148173187737852950295629447514, 721659546028341028100091585462002865305/3019957922296346375475705900591258895028⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨14143448033688325286362971835693765850/410281994043854214028005772120609215903, -1605068780137119394793744042437594600/64781367480608560109685121913780402511⟩, ⟨-2482549679834387373811440312180233157873785/1620922818814739167633785888222813221556424959, -608069669567129573835964145949861395523534230/14588305369332652508704072994005318994007824631⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-3684454362608646522827417067784142726838407384127650/6541257768381412628582220260121549354126923805749673, 1848382803343281976408041260907983813018228198083300/2180419256127137542860740086707183118042307935249891⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_2ᴴ T_2`. -/
def cholD1 : Fin 17 → ℝ := ![620984731905121723/302231454903657293676544, 606824770947406655616179/611098598742886201688064, 1022734676420279560669327979595550/86191994194248598471754393330396622971, 43006620705474881342539781138859028038167/9665378630814158281510945499224324915219738770, 223882973728013753379/225460128762522763264, 22374112911973156033762500676/1983139072645958703371436382282491, 53475647874276695447084923471603243381/12659304143019997987357609986486443353166400, 37754738556645455114499/38020735154471896612864, 12139044880163585281944369465469/1067976410113587964507299425371602780, 1924199531296105768043457492272810324389/428346411399882757652653815949353458603238516, 150711543060240073581051/151773340152292679090176, 254482465391069274840064044572404/21272319977869878339674374161806321475, 160114124070442511589370618388757350187629/35838012801492313329513604037552803009054292596, 103715876146194372206937742747371/104083237926392132777321112272896, 551899664729011796703246213242686424092396547/1123618372706207299393583979812334308523535047, 1263977892014407897833381115353584237399807490683915462/77528681256618513259827277318007974426395019819010813561307, 1]

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row0 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 0 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 0 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row1 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 1 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 1 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row2 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 2 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 2 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row3 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 3 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 3 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row4 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 4 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 4 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row5 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 5 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 5 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row6 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 6 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 6 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row7 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 7 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 7 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row8 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 8 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 8 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row9 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 9 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 9 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row10 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 10 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 10 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row11 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 11 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 11 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row12 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 12 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 12 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row13 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 13 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 13 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row14 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 14 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 14 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row15 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 15 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 15 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT1_row16 (c : Fin 17) : (1 - (opT1)ᴴ * opT1) 16 c = ((cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1) 16 c := by
  fin_cases c <;>
    simp [opT1, cholB1, cholD1, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

theorem one_sub_opT1 : 1 - (opT1)ᴴ * opT1 = (cholB1)ᴴ * diagonal (fun k => ((cholD1 k : ℝ) : ℂ)) * cholB1 := by
  ext a c
  fin_cases a
  · exact one_sub_opT1_row0 c
  · exact one_sub_opT1_row1 c
  · exact one_sub_opT1_row2 c
  · exact one_sub_opT1_row3 c
  · exact one_sub_opT1_row4 c
  · exact one_sub_opT1_row5 c
  · exact one_sub_opT1_row6 c
  · exact one_sub_opT1_row7 c
  · exact one_sub_opT1_row8 c
  · exact one_sub_opT1_row9 c
  · exact one_sub_opT1_row10 c
  · exact one_sub_opT1_row11 c
  · exact one_sub_opT1_row12 c
  · exact one_sub_opT1_row13 c
  · exact one_sub_opT1_row14 c
  · exact one_sub_opT1_row15 c
  · exact one_sub_opT1_row16 c

theorem isContraction_opT1 : IsContraction opT1 := by
  unfold IsContraction
  rw [one_sub_opT1]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD1])) _

end

end TridiskSexticRecord
end OperatorTheoryNotes
