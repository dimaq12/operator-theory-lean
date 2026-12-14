import OperatorTheoryNotes.TridiskSexticRecord.Basic
import OperatorTheoryNotes.TridiskSexticRecord.Commute01
import OperatorTheoryNotes.TridiskSexticRecord.Commute02
import OperatorTheoryNotes.TridiskSexticRecord.Commute12
import OperatorTheoryNotes.TridiskSexticRecord.Steps0
import OperatorTheoryNotes.TridiskSexticRecord.Steps1
import OperatorTheoryNotes.TridiskSexticRecord.Steps2

/-!
# Sextic record on the tridisc: the value `p(T) e₀`

The sextic as a multivariate polynomial and the exact identity `p(T) e₀ = valC · e₁₆`.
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

theorem opT_pairwiseCommute : PairwiseCommute opT := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact opT0_mul_opT1
  · exact opT0_mul_opT2
  · exact opT0_mul_opT1.symm
  · exact Commute.refl _
  · exact opT1_mul_opT2
  · exact opT0_mul_opT2.symm
  · exact opT1_mul_opT2.symm
  · exact Commute.refl _



/-- The coefficient of `z₁ ^ 6`. -/
def coef0 : ℂ := ⟨-489/1250, -43/500⟩

theorem coef0_eq : coef0 = ((-489/1250 : ℂ) - 43/500 * I) := by apply Complex.ext <;> norm_num [coef0]

/-- The coefficient of `z₁ ^ 5 * z₂`. -/
def coef1 : ℂ := ⟨2221/10000, -341/625⟩

theorem coef1_eq : coef1 = ((2221/10000 : ℂ) - 341/625 * I) := by apply Complex.ext <;> norm_num [coef1]

/-- The coefficient of `z₁ ^ 5 * z₃`. -/
def coef2 : ℂ := ⟨-3613/10000, 4661/10000⟩

theorem coef2_eq : coef2 = ((-3613/10000 : ℂ) + 4661/10000 * I) := by apply Complex.ext <;> norm_num [coef2]

/-- The coefficient of `z₁ ^ 4 * z₂ ^ 2`. -/
def coef3 : ℂ := ⟨509/1250, -321/1000⟩

theorem coef3_eq : coef3 = ((509/1250 : ℂ) - 321/1000 * I) := by apply Complex.ext <;> norm_num [coef3]

/-- The coefficient of `z₁ ^ 4 * z₂ * z₃`. -/
def coef4 : ℂ := ⟨1199/10000, 131/1000⟩

theorem coef4_eq : coef4 = ((1199/10000 : ℂ) + 131/1000 * I) := by apply Complex.ext <;> norm_num [coef4]

/-- The coefficient of `z₁ ^ 4 * z₃ ^ 2`. -/
def coef5 : ℂ := ⟨-3557/10000, 1891/5000⟩

theorem coef5_eq : coef5 = ((-3557/10000 : ℂ) + 1891/5000 * I) := by apply Complex.ext <;> norm_num [coef5]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 3`. -/
def coef6 : ℂ := ⟨1, 0⟩

theorem coef6_eq : coef6 = (1 : ℂ) := by apply Complex.ext <;> norm_num [coef6]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 2 * z₃`. -/
def coef7 : ℂ := ⟨23/5000, 927/2500⟩

theorem coef7_eq : coef7 = ((23/5000 : ℂ) + 927/2500 * I) := by apply Complex.ext <;> norm_num [coef7]

/-- The coefficient of `z₁ ^ 3 * z₂ * z₃ ^ 2`. -/
def coef8 : ℂ := ⟨1393/5000, 243/1000⟩

theorem coef8_eq : coef8 = ((1393/5000 : ℂ) + 243/1000 * I) := by apply Complex.ext <;> norm_num [coef8]

/-- The coefficient of `z₁ ^ 3 * z₃ ^ 3`. -/
def coef9 : ℂ := ⟨-323/500, 7629/10000⟩

theorem coef9_eq : coef9 = ((-323/500 : ℂ) + 7629/10000 * I) := by apply Complex.ext <;> norm_num [coef9]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 4`. -/
def coef10 : ℂ := ⟨479/5000, 69/125⟩

theorem coef10_eq : coef10 = ((479/5000 : ℂ) + 69/125 * I) := by apply Complex.ext <;> norm_num [coef10]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 3 * z₃`. -/
def coef11 : ℂ := ⟨41/1250, 131/2000⟩

theorem coef11_eq : coef11 = ((41/1250 : ℂ) + 131/2000 * I) := by apply Complex.ext <;> norm_num [coef11]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2`. -/
def coef12 : ℂ := ⟨-851/10000, -6749/10000⟩

theorem coef12_eq : coef12 = ((-851/10000 : ℂ) - 6749/10000 * I) := by apply Complex.ext <;> norm_num [coef12]

/-- The coefficient of `z₁ ^ 2 * z₂ * z₃ ^ 3`. -/
def coef13 : ℂ := ⟨-73/5000, 9/125⟩

theorem coef13_eq : coef13 = ((-73/5000 : ℂ) + 9/125 * I) := by apply Complex.ext <;> norm_num [coef13]

/-- The coefficient of `z₁ ^ 2 * z₃ ^ 4`. -/
def coef14 : ℂ := ⟨461/10000, 2797/5000⟩

theorem coef14_eq : coef14 = ((461/10000 : ℂ) + 2797/5000 * I) := by apply Complex.ext <;> norm_num [coef14]

/-- The coefficient of `z₁ * z₂ ^ 5`. -/
def coef15 : ℂ := ⟨101/10000, 1193/2000⟩

theorem coef15_eq : coef15 = ((101/10000 : ℂ) + 1193/2000 * I) := by apply Complex.ext <;> norm_num [coef15]

/-- The coefficient of `z₁ * z₂ ^ 4 * z₃`. -/
def coef16 : ℂ := ⟨3179/10000, -2213/5000⟩

theorem coef16_eq : coef16 = ((3179/10000 : ℂ) - 2213/5000 * I) := by apply Complex.ext <;> norm_num [coef16]

/-- The coefficient of `z₁ * z₂ ^ 3 * z₃ ^ 2`. -/
def coef17 : ℂ := ⟨-4199/10000, 87/2000⟩

theorem coef17_eq : coef17 = ((-4199/10000 : ℂ) + 87/2000 * I) := by apply Complex.ext <;> norm_num [coef17]

/-- The coefficient of `z₁ * z₂ ^ 2 * z₃ ^ 3`. -/
def coef18 : ℂ := ⟨3763/10000, 1877/10000⟩

theorem coef18_eq : coef18 = ((3763/10000 : ℂ) + 1877/10000 * I) := by apply Complex.ext <;> norm_num [coef18]

/-- The coefficient of `z₁ * z₂ * z₃ ^ 4`. -/
def coef19 : ℂ := ⟨-88/625, -1053/2000⟩

theorem coef19_eq : coef19 = ((-88/625 : ℂ) - 1053/2000 * I) := by apply Complex.ext <;> norm_num [coef19]

/-- The coefficient of `z₁ * z₃ ^ 5`. -/
def coef20 : ℂ := ⟨-273/1250, 2767/5000⟩

theorem coef20_eq : coef20 = ((-273/1250 : ℂ) + 2767/5000 * I) := by apply Complex.ext <;> norm_num [coef20]

/-- The coefficient of `z₂ ^ 6`. -/
def coef21 : ℂ := ⟨-807/2000, -617/10000⟩

theorem coef21_eq : coef21 = ((-807/2000 : ℂ) - 617/10000 * I) := by apply Complex.ext <;> norm_num [coef21]

/-- The coefficient of `z₂ ^ 5 * z₃`. -/
def coef22 : ℂ := ⟨-5411/10000, -129/500⟩

theorem coef22_eq : coef22 = ((-5411/10000 : ℂ) - 129/500 * I) := by apply Complex.ext <;> norm_num [coef22]

/-- The coefficient of `z₂ ^ 4 * z₃ ^ 2`. -/
def coef23 : ℂ := ⟨-559/1000, 4023/10000⟩

theorem coef23_eq : coef23 = ((-559/1000 : ℂ) + 4023/10000 * I) := by apply Complex.ext <;> norm_num [coef23]

/-- The coefficient of `z₂ ^ 3 * z₃ ^ 3`. -/
def coef24 : ℂ := ⟨-1533/5000, 5793/10000⟩

theorem coef24_eq : coef24 = ((-1533/5000 : ℂ) + 5793/10000 * I) := by apply Complex.ext <;> norm_num [coef24]

/-- The coefficient of `z₂ ^ 2 * z₃ ^ 4`. -/
def coef25 : ℂ := ⟨-12/625, 3441/5000⟩

theorem coef25_eq : coef25 = ((-12/625 : ℂ) + 3441/5000 * I) := by apply Complex.ext <;> norm_num [coef25]

/-- The coefficient of `z₂ * z₃ ^ 5`. -/
def coef26 : ℂ := ⟨2577/5000, 3021/10000⟩

theorem coef26_eq : coef26 = ((2577/5000 : ℂ) + 3021/10000 * I) := by apply Complex.ext <;> norm_num [coef26]

/-- The coefficient of `z₃ ^ 6`. -/
def coef27 : ℂ := ⟨693/2500, 2983/10000⟩

theorem coef27_eq : coef27 = ((693/2500 : ℂ) + 2983/10000 * I) := by apply Complex.ext <;> norm_num [coef27]

set_option maxHeartbeats 4000000 in
/-- The sextic as an element of `ℂ[z₀, z₁, z₂]`. -/
def sexticMv : MvPolynomial (Fin 3) ℂ :=
    C coef0 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0)
    + C coef1 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 1)
    + C coef2 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 2)
    + C coef3 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 1)
    + C coef4 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 2)
    + C coef5 * (X 0 * X 0 * X 0 * X 0 * X 2 * X 2)
    + C coef6 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 1)
    + C coef7 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 2)
    + C coef8 * (X 0 * X 0 * X 0 * X 1 * X 2 * X 2)
    + C coef9 * (X 0 * X 0 * X 0 * X 2 * X 2 * X 2)
    + C coef10 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 1)
    + C coef11 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 2)
    + C coef12 * (X 0 * X 0 * X 1 * X 1 * X 2 * X 2)
    + C coef13 * (X 0 * X 0 * X 1 * X 2 * X 2 * X 2)
    + C coef14 * (X 0 * X 0 * X 2 * X 2 * X 2 * X 2)
    + C coef15 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef16 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef17 * (X 0 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef18 * (X 0 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef19 * (X 0 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef20 * (X 0 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef21 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef22 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef23 * (X 1 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef24 * (X 1 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef25 * (X 1 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef26 * (X 1 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef27 * (X 2 * X 2 * X 2 * X 2 * X 2 * X 2)

set_option maxHeartbeats 4000000 in
theorem eval_sexticMv (z : Fin 3 → ℂ) : eval z sexticMv = sexticPoly (z 0) (z 1) (z 2) := by
  simp only [sexticMv, sexticPoly, coef0_eq, coef1_eq, coef2_eq, coef3_eq, coef4_eq, coef5_eq, coef6_eq, coef7_eq, coef8_eq,
    coef9_eq, coef10_eq, coef11_eq, coef12_eq, coef13_eq, coef14_eq, coef15_eq, coef16_eq,
    coef17_eq, coef18_eq, coef19_eq, coef20_eq, coef21_eq, coef22_eq, coef23_eq, coef24_eq,
    coef25_eq, coef26_eq, coef27_eq, map_add, map_mul, eval_X, eval_C]
  ring

set_option maxHeartbeats 4000000 in
/-- `sexticMv` is homogeneous of degree `6`. -/
theorem sexticMv_isHomogeneous : sexticMv.IsHomogeneous 6 := by
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun i => isHomogeneous_X ℂ i
  have h6 : ∀ i j k l m o : Fin 3,
      (X i * X j * X k * X l * X m * X o : MvPolynomial (Fin 3) ℂ).IsHomogeneous 6 :=
    fun i j k l m o => (((((hX i).mul (hX j)).mul (hX k)).mul (hX l)).mul (hX m)).mul (hX o)
  have hC : ∀ c : ℂ, (C c : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := fun c => isHomogeneous_C _ _
  have hCm : ∀ (c : ℂ) (q : MvPolynomial (Fin 3) ℂ), q.IsHomogeneous 6 →
      (C c * q).IsHomogeneous 6 := fun c q hq => by simpa using (hC c).mul hq
  unfold sexticMv
  exact ((((((((((((((((((((((((((((hCm _ _ (h6 0 0 0 0 0 0)).add (hCm _ _ (h6 0 0 0 0 0 1))).add (hCm _ _ (h6 0 0 0 0 0 2))).add (hCm _ _ (h6 0 0 0 0 1 1))).add (hCm _ _ (h6 0 0 0 0 1 2))).add (hCm _ _ (h6 0 0 0 0 2 2))).add (hCm _ _ (h6 0 0 0 1 1 1))).add (hCm _ _ (h6 0 0 0 1 1 2))).add (hCm _ _ (h6 0 0 0 1 2 2))).add (hCm _ _ (h6 0 0 0 2 2 2))).add (hCm _ _ (h6 0 0 1 1 1 1))).add (hCm _ _ (h6 0 0 1 1 1 2))).add (hCm _ _ (h6 0 0 1 1 2 2))).add (hCm _ _ (h6 0 0 1 2 2 2))).add (hCm _ _ (h6 0 0 2 2 2 2))).add (hCm _ _ (h6 0 1 1 1 1 1))).add (hCm _ _ (h6 0 1 1 1 1 2))).add (hCm _ _ (h6 0 1 1 1 2 2))).add (hCm _ _ (h6 0 1 1 2 2 2))).add (hCm _ _ (h6 0 1 2 2 2 2))).add (hCm _ _ (h6 0 2 2 2 2 2))).add (hCm _ _ (h6 1 1 1 1 1 1))).add (hCm _ _ (h6 1 1 1 1 1 2))).add (hCm _ _ (h6 1 1 1 1 2 2))).add (hCm _ _ (h6 1 1 1 2 2 2))).add (hCm _ _ (h6 1 1 2 2 2 2))).add (hCm _ _ (h6 1 2 2 2 2 2))).add (hCm _ _ (h6 2 2 2 2 2 2)))

set_option maxHeartbeats 8000000 in
theorem polyEval_sexticMv_vecE0 : polyEval opT sexticMv *ᵥ vecE0 = valC • vecTop := by
  have hT := opT_pairwiseCommute
  have h0 : opT 0 = opT0 := rfl
  have h1 : opT 1 = opT1 := rfl
  have h2 : opT 2 = opT2 := rfl
  simp only [sexticMv, polyEval_add hT, polyEval_C_mul hT]
  simp only [polyEval_mul hT, polyEval_X hT, add_mulVec, smul_mulVec, ← mulVec_mulVec, h0, h1, h2]
  simp only [step_0, step_00, step_000, step_0000, step_00000, step_000000, step_1, step_01, step_001,
    step_0001, step_00001, step_000001, step_2, step_02, step_002, step_0002, step_00002,
    step_000002, step_11, step_011, step_0011, step_00011, step_000011, step_12, step_012,
    step_0012, step_00012, step_000012, step_22, step_022, step_0022, step_00022, step_000022,
    step_111, step_0111, step_00111, step_000111, step_112, step_0112, step_00112, step_000112,
    step_122, step_0122, step_00122, step_000122, step_222, step_0222, step_00222, step_000222,
    step_1111, step_01111, step_001111, step_1112, step_01112, step_001112, step_1122,
    step_01122, step_001122, step_1222, step_01222, step_001222, step_2222, step_02222,
    step_002222, step_11111, step_011111, step_11112, step_011112, step_11122, step_011122,
    step_11222, step_011222, step_12222, step_012222, step_22222, step_022222, step_111111,
    step_111112, step_111122, step_111222, step_112222, step_122222, step_222222]
  funext a
  fin_cases a <;> norm_num [vecTop, valC, coef0, coef1, coef2, coef3, coef4, coef5, coef6, coef7, coef8, coef9, coef10, coef11,
      coef12, coef13, coef14, coef15, coef16, coef17, coef18, coef19, coef20, coef21, coef22,
      coef23, coef24, coef25, coef26, coef27, Complex.ext_iff]

end

end TridiskSexticRecord
end OperatorTheoryNotes
