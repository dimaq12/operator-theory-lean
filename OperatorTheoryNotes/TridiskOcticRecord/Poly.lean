import OperatorTheoryNotes.TridiskOcticRecord.Basic

/-!
# Octic record on the tridisc: the octic as a multivariate polynomial

The coefficients, the octic as an element of `ℂ[z₀, z₁, z₂]`, its evaluation and homogeneity.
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

/-- The coefficient of `z₁ ^ 8`. -/
def coef0 : ℂ := ⟨-173773/1000000, 102123/250000⟩

theorem coef0_eq : coef0 = ((-173773/1000000 : ℂ) + 102123/250000 * I) := by apply Complex.ext <;> norm_num [coef0]

/-- The coefficient of `z₁ ^ 7 * z₂`. -/
def coef1 : ℂ := ⟨-423911/1000000, -50321/500000⟩

theorem coef1_eq : coef1 = ((-423911/1000000 : ℂ) - 50321/500000 * I) := by apply Complex.ext <;> norm_num [coef1]

/-- The coefficient of `z₁ ^ 7 * z₃`. -/
def coef2 : ℂ := ⟨148231/1000000, 26921/62500⟩

theorem coef2_eq : coef2 = ((148231/1000000 : ℂ) + 26921/62500 * I) := by apply Complex.ext <;> norm_num [coef2]

/-- The coefficient of `z₁ ^ 6 * z₂ ^ 2`. -/
def coef3 : ℂ := ⟨-459589/1000000, -619997/1000000⟩

theorem coef3_eq : coef3 = ((-459589/1000000 : ℂ) - 619997/1000000 * I) := by apply Complex.ext <;> norm_num [coef3]

/-- The coefficient of `z₁ ^ 6 * z₂ * z₃`. -/
def coef4 : ℂ := ⟨4811/15625, -201687/1000000⟩

theorem coef4_eq : coef4 = ((4811/15625 : ℂ) - 201687/1000000 * I) := by apply Complex.ext <;> norm_num [coef4]

/-- The coefficient of `z₁ ^ 6 * z₃ ^ 2`. -/
def coef5 : ℂ := ⟨379819/1000000, 7993/12500⟩

theorem coef5_eq : coef5 = ((379819/1000000 : ℂ) + 7993/12500 * I) := by apply Complex.ext <;> norm_num [coef5]

/-- The coefficient of `z₁ ^ 5 * z₂ ^ 3`. -/
def coef6 : ℂ := ⟨6468/15625, -112743/125000⟩

theorem coef6_eq : coef6 = ((6468/15625 : ℂ) - 112743/125000 * I) := by apply Complex.ext <;> norm_num [coef6]

/-- The coefficient of `z₁ ^ 5 * z₂ ^ 2 * z₃`. -/
def coef7 : ℂ := ⟨539/3125, 152473/500000⟩

theorem coef7_eq : coef7 = ((539/3125 : ℂ) + 152473/500000 * I) := by apply Complex.ext <;> norm_num [coef7]

/-- The coefficient of `z₁ ^ 5 * z₂ * z₃ ^ 2`. -/
def coef8 : ℂ := ⟨-26109/200000, -234197/1000000⟩

theorem coef8_eq : coef8 = ((-26109/200000 : ℂ) - 234197/1000000 * I) := by apply Complex.ext <;> norm_num [coef8]

/-- The coefficient of `z₁ ^ 5 * z₃ ^ 3`. -/
def coef9 : ℂ := ⟨185163/250000, 2076/3125⟩

theorem coef9_eq : coef9 = ((185163/250000 : ℂ) + 2076/3125 * I) := by apply Complex.ext <;> norm_num [coef9]

/-- The coefficient of `z₁ ^ 4 * z₂ ^ 4`. -/
def coef10 : ℂ := ⟨77689/100000, -430199/1000000⟩

theorem coef10_eq : coef10 = ((77689/100000 : ℂ) - 430199/1000000 * I) := by apply Complex.ext <;> norm_num [coef10]

/-- The coefficient of `z₁ ^ 4 * z₂ ^ 3 * z₃`. -/
def coef11 : ℂ := ⟨-36887/250000, 37217/250000⟩

theorem coef11_eq : coef11 = ((-36887/250000 : ℂ) + 37217/250000 * I) := by apply Complex.ext <;> norm_num [coef11]

/-- The coefficient of `z₁ ^ 4 * z₂ ^ 2 * z₃ ^ 2`. -/
def coef12 : ℂ := ⟨38559/125000, -7799/1000000⟩

theorem coef12_eq : coef12 = ((38559/125000 : ℂ) - 7799/1000000 * I) := by apply Complex.ext <;> norm_num [coef12]

/-- The coefficient of `z₁ ^ 4 * z₂ * z₃ ^ 3`. -/
def coef13 : ℂ := ⟨60693/500000, -40971/500000⟩

theorem coef13_eq : coef13 = ((60693/500000 : ℂ) - 40971/500000 * I) := by apply Complex.ext <;> norm_num [coef13]

/-- The coefficient of `z₁ ^ 4 * z₃ ^ 4`. -/
def coef14 : ℂ := ⟨474943/1000000, 163049/250000⟩

theorem coef14_eq : coef14 = ((474943/1000000 : ℂ) + 163049/250000 * I) := by apply Complex.ext <;> norm_num [coef14]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 5`. -/
def coef15 : ℂ := ⟨103161/125000, 6201/200000⟩

theorem coef15_eq : coef15 = ((103161/125000 : ℂ) + 6201/200000 * I) := by apply Complex.ext <;> norm_num [coef15]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 4 * z₃`. -/
def coef16 : ℂ := ⟨9891/200000, -31737/500000⟩

theorem coef16_eq : coef16 = ((9891/200000 : ℂ) - 31737/500000 * I) := by apply Complex.ext <;> norm_num [coef16]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 3 * z₃ ^ 2`. -/
def coef17 : ℂ := ⟨-62523/1000000, 92329/250000⟩

theorem coef17_eq : coef17 = ((-62523/1000000 : ℂ) + 92329/250000 * I) := by apply Complex.ext <;> norm_num [coef17]

/-- The coefficient of `z₁ ^ 3 * z₂ ^ 2 * z₃ ^ 3`. -/
def coef18 : ℂ := ⟨39071/200000, -103251/500000⟩

theorem coef18_eq : coef18 = ((39071/200000 : ℂ) - 103251/500000 * I) := by apply Complex.ext <;> norm_num [coef18]

/-- The coefficient of `z₁ ^ 3 * z₂ * z₃ ^ 4`. -/
def coef19 : ℂ := ⟨40361/200000, -34659/250000⟩

theorem coef19_eq : coef19 = ((40361/200000 : ℂ) - 34659/250000 * I) := by apply Complex.ext <;> norm_num [coef19]

/-- The coefficient of `z₁ ^ 3 * z₃ ^ 5`. -/
def coef20 : ℂ := ⟨243963/500000, 185029/250000⟩

theorem coef20_eq : coef20 = ((243963/500000 : ℂ) + 185029/250000 * I) := by apply Complex.ext <;> norm_num [coef20]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 6`. -/
def coef21 : ℂ := ⟨43981/1000000, 590043/1000000⟩

theorem coef21_eq : coef21 = ((43981/1000000 : ℂ) + 590043/1000000 * I) := by apply Complex.ext <;> norm_num [coef21]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 5 * z₃`. -/
def coef22 : ℂ := ⟨-119887/1000000, 2197/15625⟩

theorem coef22_eq : coef22 = ((-119887/1000000 : ℂ) + 2197/15625 * I) := by apply Complex.ext <;> norm_num [coef22]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 4 * z₃ ^ 2`. -/
def coef23 : ℂ := ⟨-137021/500000, -305043/1000000⟩

theorem coef23_eq : coef23 = ((-137021/500000 : ℂ) - 305043/1000000 * I) := by apply Complex.ext <;> norm_num [coef23]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 3 * z₃ ^ 3`. -/
def coef24 : ℂ := ⟨-16713/125000, -47081/100000⟩

theorem coef24_eq : coef24 = ((-16713/125000 : ℂ) - 47081/100000 * I) := by apply Complex.ext <;> norm_num [coef24]

/-- The coefficient of `z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 4`. -/
def coef25 : ℂ := ⟨-405327/1000000, -104477/250000⟩

theorem coef25_eq : coef25 = ((-405327/1000000 : ℂ) - 104477/250000 * I) := by apply Complex.ext <;> norm_num [coef25]

/-- The coefficient of `z₁ ^ 2 * z₂ * z₃ ^ 5`. -/
def coef26 : ℂ := ⟨-13937/125000, 5363/1000000⟩

theorem coef26_eq : coef26 = ((-13937/125000 : ℂ) + 5363/1000000 * I) := by apply Complex.ext <;> norm_num [coef26]

/-- The coefficient of `z₁ ^ 2 * z₃ ^ 6`. -/
def coef27 : ℂ := ⟨1, 0⟩

theorem coef27_eq : coef27 = (1 : ℂ) := by apply Complex.ext <;> norm_num [coef27]

/-- The coefficient of `z₁ * z₂ ^ 7`. -/
def coef28 : ℂ := ⟨169/40000, 9403/12500⟩

theorem coef28_eq : coef28 = ((169/40000 : ℂ) + 9403/12500 * I) := by apply Complex.ext <;> norm_num [coef28]

/-- The coefficient of `z₁ * z₂ ^ 6 * z₃`. -/
def coef29 : ℂ := ⟨397049/1000000, -204577/500000⟩

theorem coef29_eq : coef29 = ((397049/1000000 : ℂ) - 204577/500000 * I) := by apply Complex.ext <;> norm_num [coef29]

/-- The coefficient of `z₁ * z₂ ^ 5 * z₃ ^ 2`. -/
def coef30 : ℂ := ⟨-53591/500000, -137097/1000000⟩

theorem coef30_eq : coef30 = ((-53591/500000 : ℂ) - 137097/1000000 * I) := by apply Complex.ext <;> norm_num [coef30]

/-- The coefficient of `z₁ * z₂ ^ 4 * z₃ ^ 3`. -/
def coef31 : ℂ := ⟨-14653/1000000, 254627/1000000⟩

theorem coef31_eq : coef31 = ((-14653/1000000 : ℂ) + 254627/1000000 * I) := by apply Complex.ext <;> norm_num [coef31]

/-- The coefficient of `z₁ * z₂ ^ 3 * z₃ ^ 4`. -/
def coef32 : ℂ := ⟨-112081/1000000, 21057/125000⟩

theorem coef32_eq : coef32 = ((-112081/1000000 : ℂ) + 21057/125000 * I) := by apply Complex.ext <;> norm_num [coef32]

/-- The coefficient of `z₁ * z₂ ^ 2 * z₃ ^ 5`. -/
def coef33 : ℂ := ⟨83291/1000000, 128521/1000000⟩

theorem coef33_eq : coef33 = ((83291/1000000 : ℂ) + 128521/1000000 * I) := by apply Complex.ext <;> norm_num [coef33]

/-- The coefficient of `z₁ * z₂ * z₃ ^ 6`. -/
def coef34 : ℂ := ⟨-172633/250000, -190997/1000000⟩

theorem coef34_eq : coef34 = ((-172633/250000 : ℂ) - 190997/1000000 * I) := by apply Complex.ext <;> norm_num [coef34]

/-- The coefficient of `z₁ * z₃ ^ 7`. -/
def coef35 : ℂ := ⟨87399/250000, 18077/50000⟩

theorem coef35_eq : coef35 = ((87399/250000 : ℂ) + 18077/50000 * I) := by apply Complex.ext <;> norm_num [coef35]

/-- The coefficient of `z₂ ^ 8`. -/
def coef36 : ℂ := ⟨-435533/1000000, -491/6250⟩

theorem coef36_eq : coef36 = ((-435533/1000000 : ℂ) - 491/6250 * I) := by apply Complex.ext <;> norm_num [coef36]

/-- The coefficient of `z₂ ^ 7 * z₃`. -/
def coef37 : ℂ := ⟨-80921/125000, -90859/250000⟩

theorem coef37_eq : coef37 = ((-80921/125000 : ℂ) - 90859/250000 * I) := by apply Complex.ext <;> norm_num [coef37]

/-- The coefficient of `z₂ ^ 6 * z₃ ^ 2`. -/
def coef38 : ℂ := ⟨-77949/125000, 455789/1000000⟩

theorem coef38_eq : coef38 = ((-77949/125000 : ℂ) + 455789/1000000 * I) := by apply Complex.ext <;> norm_num [coef38]

/-- The coefficient of `z₂ ^ 5 * z₃ ^ 3`. -/
def coef39 : ℂ := ⟨-174209/500000, 541717/1000000⟩

theorem coef39_eq : coef39 = ((-174209/500000 : ℂ) + 541717/1000000 * I) := by apply Complex.ext <;> norm_num [coef39]

/-- The coefficient of `z₂ ^ 4 * z₃ ^ 4`. -/
def coef40 : ℂ := ⟨82341/1000000, 845023/1000000⟩

theorem coef40_eq : coef40 = ((82341/1000000 : ℂ) + 845023/1000000 * I) := by apply Complex.ext <;> norm_num [coef40]

/-- The coefficient of `z₂ ^ 3 * z₃ ^ 5`. -/
def coef41 : ℂ := ⟨728873/1000000, 64077/125000⟩

theorem coef41_eq : coef41 = ((728873/1000000 : ℂ) + 64077/125000 * I) := by apply Complex.ext <;> norm_num [coef41]

/-- The coefficient of `z₂ ^ 2 * z₃ ^ 6`. -/
def coef42 : ℂ := ⟨148819/250000, 149267/1000000⟩

theorem coef42_eq : coef42 = ((148819/250000 : ℂ) + 149267/1000000 * I) := by apply Complex.ext <;> norm_num [coef42]

/-- The coefficient of `z₂ * z₃ ^ 7`. -/
def coef43 : ℂ := ⟨155701/250000, -271649/1000000⟩

theorem coef43_eq : coef43 = ((155701/250000 : ℂ) - 271649/1000000 * I) := by apply Complex.ext <;> norm_num [coef43]

/-- The coefficient of `z₃ ^ 8`. -/
def coef44 : ℂ := ⟨398383/1000000, -195373/1000000⟩

theorem coef44_eq : coef44 = ((398383/1000000 : ℂ) - 195373/1000000 * I) := by apply Complex.ext <;> norm_num [coef44]

set_option maxHeartbeats 4000000 in
/-- The octic as an element of `ℂ[z₀, z₁, z₂]`. -/
def octicMv : MvPolynomial (Fin 3) ℂ :=
    C coef0 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 0)
    + C coef1 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 1)
    + C coef2 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 2)
    + C coef3 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 1 * X 1)
    + C coef4 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 1 * X 2)
    + C coef5 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 0 * X 2 * X 2)
    + C coef6 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 1 * X 1 * X 1)
    + C coef7 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 1 * X 1 * X 2)
    + C coef8 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 1 * X 2 * X 2)
    + C coef9 * (X 0 * X 0 * X 0 * X 0 * X 0 * X 2 * X 2 * X 2)
    + C coef10 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 1 * X 1 * X 1)
    + C coef11 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 1 * X 1 * X 2)
    + C coef12 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 1 * X 2 * X 2)
    + C coef13 * (X 0 * X 0 * X 0 * X 0 * X 1 * X 2 * X 2 * X 2)
    + C coef14 * (X 0 * X 0 * X 0 * X 0 * X 2 * X 2 * X 2 * X 2)
    + C coef15 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef16 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef17 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef18 * (X 0 * X 0 * X 0 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef19 * (X 0 * X 0 * X 0 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef20 * (X 0 * X 0 * X 0 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef21 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef22 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef23 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef24 * (X 0 * X 0 * X 1 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef25 * (X 0 * X 0 * X 1 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef26 * (X 0 * X 0 * X 1 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef27 * (X 0 * X 0 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef28 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef29 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef30 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef31 * (X 0 * X 1 * X 1 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef32 * (X 0 * X 1 * X 1 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef33 * (X 0 * X 1 * X 1 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef34 * (X 0 * X 1 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef35 * (X 0 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef36 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1)
    + C coef37 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 2)
    + C coef38 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 1 * X 2 * X 2)
    + C coef39 * (X 1 * X 1 * X 1 * X 1 * X 1 * X 2 * X 2 * X 2)
    + C coef40 * (X 1 * X 1 * X 1 * X 1 * X 2 * X 2 * X 2 * X 2)
    + C coef41 * (X 1 * X 1 * X 1 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef42 * (X 1 * X 1 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef43 * (X 1 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)
    + C coef44 * (X 2 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2 * X 2)

set_option maxHeartbeats 4000000 in
theorem eval_octicMv (z : Fin 3 → ℂ) : eval z octicMv = octicPoly (z 0) (z 1) (z 2) := by
  simp only [octicMv, octicPoly, coef0_eq, coef1_eq, coef2_eq, coef3_eq, coef4_eq, coef5_eq, coef6_eq, coef7_eq, coef8_eq,
    coef9_eq, coef10_eq, coef11_eq, coef12_eq, coef13_eq, coef14_eq, coef15_eq, coef16_eq,
    coef17_eq, coef18_eq, coef19_eq, coef20_eq, coef21_eq, coef22_eq, coef23_eq, coef24_eq,
    coef25_eq, coef26_eq, coef27_eq, coef28_eq, coef29_eq, coef30_eq, coef31_eq, coef32_eq,
    coef33_eq, coef34_eq, coef35_eq, coef36_eq, coef37_eq, coef38_eq, coef39_eq, coef40_eq,
    coef41_eq, coef42_eq, coef43_eq, coef44_eq, map_add, map_mul, eval_X, eval_C]
  ring

set_option maxHeartbeats 4000000 in
/-- `octicMv` is homogeneous of degree `8`. -/
theorem octicMv_isHomogeneous : octicMv.IsHomogeneous 8 := by
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun i => isHomogeneous_X ℂ i
  have h8 : ∀ i j k l m o s t : Fin 3,
      (X i * X j * X k * X l * X m * X o * X s * X t : MvPolynomial (Fin 3) ℂ).IsHomogeneous 8 :=
    fun i j k l m o s t =>
      (((((((hX i).mul (hX j)).mul (hX k)).mul (hX l)).mul (hX m)).mul (hX o)).mul (hX s)).mul (hX t)
  have hC : ∀ c : ℂ, (C c : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := fun c => isHomogeneous_C _ _
  have hCm : ∀ (c : ℂ) (q : MvPolynomial (Fin 3) ℂ), q.IsHomogeneous 8 →
      (C c * q).IsHomogeneous 8 := fun c q hq => by simpa using (hC c).mul hq
  unfold octicMv
  exact (((((((((((((((((((((((((((((((((((((((((((((hCm _ _ (h8 0 0 0 0 0 0 0 0)).add (hCm _ _ (h8 0 0 0 0 0 0 0 1))).add (hCm _ _ (h8 0 0 0 0 0 0 0 2))).add (hCm _ _ (h8 0 0 0 0 0 0 1 1))).add (hCm _ _ (h8 0 0 0 0 0 0 1 2))).add (hCm _ _ (h8 0 0 0 0 0 0 2 2))).add (hCm _ _ (h8 0 0 0 0 0 1 1 1))).add (hCm _ _ (h8 0 0 0 0 0 1 1 2))).add (hCm _ _ (h8 0 0 0 0 0 1 2 2))).add (hCm _ _ (h8 0 0 0 0 0 2 2 2))).add (hCm _ _ (h8 0 0 0 0 1 1 1 1))).add (hCm _ _ (h8 0 0 0 0 1 1 1 2))).add (hCm _ _ (h8 0 0 0 0 1 1 2 2))).add (hCm _ _ (h8 0 0 0 0 1 2 2 2))).add (hCm _ _ (h8 0 0 0 0 2 2 2 2))).add (hCm _ _ (h8 0 0 0 1 1 1 1 1))).add (hCm _ _ (h8 0 0 0 1 1 1 1 2))).add (hCm _ _ (h8 0 0 0 1 1 1 2 2))).add (hCm _ _ (h8 0 0 0 1 1 2 2 2))).add (hCm _ _ (h8 0 0 0 1 2 2 2 2))).add (hCm _ _ (h8 0 0 0 2 2 2 2 2))).add (hCm _ _ (h8 0 0 1 1 1 1 1 1))).add (hCm _ _ (h8 0 0 1 1 1 1 1 2))).add (hCm _ _ (h8 0 0 1 1 1 1 2 2))).add (hCm _ _ (h8 0 0 1 1 1 2 2 2))).add (hCm _ _ (h8 0 0 1 1 2 2 2 2))).add (hCm _ _ (h8 0 0 1 2 2 2 2 2))).add (hCm _ _ (h8 0 0 2 2 2 2 2 2))).add (hCm _ _ (h8 0 1 1 1 1 1 1 1))).add (hCm _ _ (h8 0 1 1 1 1 1 1 2))).add (hCm _ _ (h8 0 1 1 1 1 1 2 2))).add (hCm _ _ (h8 0 1 1 1 1 2 2 2))).add (hCm _ _ (h8 0 1 1 1 2 2 2 2))).add (hCm _ _ (h8 0 1 1 2 2 2 2 2))).add (hCm _ _ (h8 0 1 2 2 2 2 2 2))).add (hCm _ _ (h8 0 2 2 2 2 2 2 2))).add (hCm _ _ (h8 1 1 1 1 1 1 1 1))).add (hCm _ _ (h8 1 1 1 1 1 1 1 2))).add (hCm _ _ (h8 1 1 1 1 1 1 2 2))).add (hCm _ _ (h8 1 1 1 1 1 2 2 2))).add (hCm _ _ (h8 1 1 1 1 2 2 2 2))).add (hCm _ _ (h8 1 1 1 2 2 2 2 2))).add (hCm _ _ (h8 1 1 2 2 2 2 2 2))).add (hCm _ _ (h8 1 2 2 2 2 2 2 2))).add (hCm _ _ (h8 2 2 2 2 2 2 2 2)))

end

end TridiskOcticRecord
end OperatorTheoryNotes
