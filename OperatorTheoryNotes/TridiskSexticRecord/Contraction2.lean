import OperatorTheoryNotes.TridiskSexticRecord.Operators

/-!
# Sextic record on the tridisc: `T_3` is a contraction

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

/-- Factor of the certificate `1 - T_3ᴴ T_3 = Bᴴ diag(d) B`. -/
def cholB2 : Matrix (Fin 17) (Fin 17) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨-673818771416988962331775/33061223262751214067712, 6308293627111642705747/66122446525502428135424⟩, ⟨13540820395627286992450479233/262422600056282930130898239488, 15935386275491782444815050633/262422600056282930130898239488⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, ⟨-55996510963791810666866188469414231/2662937587660802511201979241273910420, 44529409936177122515204935053335279/10651750350643210044807916965095641680⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, ⟨-789321070324815846659/88168642184298676224, 61314319127714312323/3148880078010667008⟩, ⟨351212417134878961041827/4462192469804670650843136, -5539234106137409485553435/209723046080819520589627392⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, ⟨-4484279555952659854746985621367653/275345829777889209938114701113824526, -4248575460630567105388016179004419/458909716296482016563524501856374210⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, ⟨103000033884493174150759/7022824022628591206400, 3397797956848260467381/206553647724370329600⟩, ⟨32198014589709862836599189/9270530351780371098343833600, -1827410955142134550687334419/20858693291505834971273625600⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-553689054072522994235349154895418145/71878891573696075617540621745047436932, -610499196794476424588509482543111079/35939445786848037808770310872523718466⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨377070330957780455289/18145301689607016448, -6580004952499068275899/943555687859564855296⟩, ⟨-2818570349437356940039797743/33591687391510992398983151616, -418161951585391393296499457/11197229130503664132994383872⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨2005991610409135117802488034932122866/407314550402366865493502928121299639079, -8078658803993470799243944757674668200/407314550402366865493502928121299639079⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨3410890445377009626106154275615/45874957787052477996160509853696, -434893687349990870789232066805915/4679245694279352755608372005076992⟩, ⟨20090282429609384695755208120788868369765/55459631893233707211834127572521824124928, 6460824246418033332604549285929993756545/6932453986654213401479265946565228015616⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨1269454504608739327129365511032108341532461119298230/21265473972769437008030768246692499361061140784243641, -2189949954431507124799526613997121290576881444536935/21265473972769437008030768246692499361061140784243641⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_3ᴴ T_3`. -/
def cholD2 : Fin 17 → ℝ := ![1253094195943918133/604462909807314587353088, 338631348923/142282480081284, 1621531611571541794968554605595/806957541811955038119499170578432, 2524239030119722802071603294936871465231865418943/329087340311605883156805840753546600014361583775907840, 1808123793/839904430369, 578783981929914283470164061235/275156716405127848910784401768448, 683947358990311222164201549970803811849229699/91569144658089565900659024370529048197924808294400, 18021118920/8852392238209, 6050148964379667988961137861777/2736792175433312513374329765888000, 7054535863506873029069645220061886091524647099063/916930765643838263649815617325751715616656161912127488, 72711764931/35337484477156, 2019007697985553202367662345191/864296416149908192884571085209600, 59869247432542025180855166567436181129902227736943/7785097964392120761012313844214780409006740359199326208, 12032820621906304893711/24233767279980735102976, 1794212729638243393772509379578399304390930099/1819634893216174537466658389833780295865729024, 4163561424364112020337415234761439654857007394073878114/252043905283022314703365745228775395784631155410318752235019, 1]

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row0 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 0 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 0 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row1 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 1 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 1 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row2 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 2 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 2 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row3 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 3 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 3 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row4 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 4 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 4 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row5 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 5 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 5 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row6 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 6 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 6 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row7 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 7 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 7 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row8 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 8 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 8 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row9 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 9 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 9 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row10 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 10 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 10 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row11 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 11 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 11 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row12 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 12 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 12 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row13 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 13 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 13 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row14 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 14 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 14 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row15 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 15 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 15 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT2_row16 (c : Fin 17) : (1 - (opT2)ᴴ * opT2) 16 c = ((cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2) 16 c := by
  fin_cases c <;>
    simp [opT2, cholB2, cholD2, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

theorem one_sub_opT2 : 1 - (opT2)ᴴ * opT2 = (cholB2)ᴴ * diagonal (fun k => ((cholD2 k : ℝ) : ℂ)) * cholB2 := by
  ext a c
  fin_cases a
  · exact one_sub_opT2_row0 c
  · exact one_sub_opT2_row1 c
  · exact one_sub_opT2_row2 c
  · exact one_sub_opT2_row3 c
  · exact one_sub_opT2_row4 c
  · exact one_sub_opT2_row5 c
  · exact one_sub_opT2_row6 c
  · exact one_sub_opT2_row7 c
  · exact one_sub_opT2_row8 c
  · exact one_sub_opT2_row9 c
  · exact one_sub_opT2_row10 c
  · exact one_sub_opT2_row11 c
  · exact one_sub_opT2_row12 c
  · exact one_sub_opT2_row13 c
  · exact one_sub_opT2_row14 c
  · exact one_sub_opT2_row15 c
  · exact one_sub_opT2_row16 c

theorem isContraction_opT2 : IsContraction opT2 := by
  unfold IsContraction
  rw [one_sub_opT2]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD2])) _

end

end TridiskSexticRecord
end OperatorTheoryNotes
