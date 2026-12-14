import OperatorTheoryNotes.TridiskSexticRecord.Operators

/-!
# Sextic record on the tridisc: `T_1` is a contraction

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

/-- Factor of the certificate `1 - T_1ᴴ T_1 = Bᴴ diag(d) B`. -/
def cholB0 : Matrix (Fin 17) (Fin 17) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, ⟨-1814800608340922972029851292/2017759034510717837792922355, -646297346325383040688605673/2017759034510717837792922355⟩, ⟨20382966316053724136324487363928156/8007954937346962779408769288415635, 157584470043331604213729317111314667/8007954937346962779408769288415635⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, ⟨-26368418041520959283158184554806446934436879483/2445735912057082902879682048796498391730478516, -79532812902165401886570918511682700509410542143/7337207736171248708639046146389495175191435548⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, ⟨-289964001851092110490821/304139322413729770761529, 215930680638445913526567/1216557289654919083046116⟩, ⟨321301384368473192863287274594153/24114781079133254302002568269400, 77105713921827414496585739504889/4822956215826650860400513653880⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, ⟨-15874727359536742592197808440561776320103933/1801397189413518549894070168674763486595710, -21060828734639864826074386387255928373614799/1801397189413518549894070168674763486595710⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, ⟨-125640066560275089259320592/161968299468064916596664445, 20196047397795865273742117/32393659893612983319332889⟩, ⟨863641937250309270718051034587277/42761488296069705125896388565636, 394847997708522305286814433002387/56596087450680492078392278983930⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-131695319541054466959912611868404637596051607325/18918466514144575351795980154334003002587548436, -119431495265946729553784567881521061833974771827/9459233257072287675897990077167001501293774218⟩, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-310019580277214419772760600/782967240346510165234874647, 737460826900555059473733870/782967240346510165234874647⟩, ⟨193420750479147530580703003691076795/9291516870324735881921675823803879, -39987939480675206261876335982814855/9291516870324735881921675823803879⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-75308096120973514901848416030698745967786807729/14548070528594178787956711854766939369847357633, -200723232312692131019906613936049014829535199282/14548070528594178787956711854766939369847357633⟩, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨-585055631749870611562558361829546020160/613388810277319441442923644215126899969, 177015506485175770121602867632102302280/613388810277319441442923644215126899969⟩, ⟨-1266591370702671404067199918677599424536335/142549863668797095014056171538461485025483921, -347914498679753490971090598243269416639369210/2423347682369550615238954916153845245433226657⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨2804879208698495950685108929850551322945175991685680/1762320836243546276692508063479922787619829432113509, -3957516658085672870006265236173978467897600991836920/587440278747848758897502687826640929206609810704503⟩, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Diagonal of the certificate for `1 - T_1ᴴ T_1`. -/
def cholD0 : Fin 17 → ℝ := ![1201702580405886005/604462909807314587353088, 169304104261386229015/67899844304765133520896, 154062609342536611954866374919558690317/6455219186431976343985926988360115720028160, 3336666616150131721977916359135722784209324138827104205623/2605564084607653934115173095697687743039032255550323427377152, 510947791303771135/225460128762522763264, 454389960073331739971211540795212297/15551005639534571792320400337166791606272, 97469414894580172048377075771705658681825256094214791719/86266589161087397183194859944718212380834182681440813056000, 81714885093985422943/38020735154471896612864, 1592394346688693938192245198300646453621/49638795267802722499239187004398408355020800, 353014771056554273707064303349182879520455586863382612497557/321780587797674027501493766009328985492237905925078781244997632, 329518214259144372151/151773340152292679090176, 1225920675075056839109874660142522225169/39951917017661475366834968519433838206648320, 877385748338581169868981648667722880296272855069622377218635/741495103451679774878781334787181336620667108386650873162366976, 51686530077476390852928717566311/104083237926392132777321112272896, 148690712567414049650155979841473493586313751/7279378824801072647615626046326489967717208151, 16455130120669792744761524805993775313466722079316690106/20887482992255097549845268927952486178872211965232226066831, 1]

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row0 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 0 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 0 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row1 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 1 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 1 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row2 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 2 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 2 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row3 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 3 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 3 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row4 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 4 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 4 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row5 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 5 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 5 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row6 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 6 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 6 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row7 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 7 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 7 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row8 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 8 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 8 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row9 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 9 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 9 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row10 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 10 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 10 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row11 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 11 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 11 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row12 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 12 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 12 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row13 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 13 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 13 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row14 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 14 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 14 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row15 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 15 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 15 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 40000000 in
theorem one_sub_opT0_row16 (c : Fin 17) : (1 - (opT0)ᴴ * opT0) 16 c = ((cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0) 16 c := by
  fin_cases c <;>
    simp [opT0, cholB0, cholD0, Matrix.one_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

theorem one_sub_opT0 : 1 - (opT0)ᴴ * opT0 = (cholB0)ᴴ * diagonal (fun k => ((cholD0 k : ℝ) : ℂ)) * cholB0 := by
  ext a c
  fin_cases a
  · exact one_sub_opT0_row0 c
  · exact one_sub_opT0_row1 c
  · exact one_sub_opT0_row2 c
  · exact one_sub_opT0_row3 c
  · exact one_sub_opT0_row4 c
  · exact one_sub_opT0_row5 c
  · exact one_sub_opT0_row6 c
  · exact one_sub_opT0_row7 c
  · exact one_sub_opT0_row8 c
  · exact one_sub_opT0_row9 c
  · exact one_sub_opT0_row10 c
  · exact one_sub_opT0_row11 c
  · exact one_sub_opT0_row12 c
  · exact one_sub_opT0_row13 c
  · exact one_sub_opT0_row14 c
  · exact one_sub_opT0_row15 c
  · exact one_sub_opT0_row16 c

theorem isContraction_opT0 : IsContraction opT0 := by
  unfold IsContraction
  rw [one_sub_opT0]
  refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun k =>
    Complex.zero_le_real.mpr (by fin_cases k <;> norm_num [cholD0])) _

end

end TridiskSexticRecord
end OperatorTheoryNotes
