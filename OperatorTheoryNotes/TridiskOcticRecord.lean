import OperatorTheoryNotes.TridiskOcticRecord.SosIdentity
import OperatorTheoryNotes.TridiskOcticRecord.Value
import OperatorTheoryNotes.TridiskOcticRecord.Contraction0
import OperatorTheoryNotes.TridiskOcticRecord.Contraction1
import OperatorTheoryNotes.TridiskOcticRecord.Contraction2

/-!
# A homogeneous octic with von Neumann ratio at least `1.3443` on the tridisc

Let `p = octicPoly` (`octicMv` as an element of `ℂ[z₀, z₁, z₂]`) be the explicit homogeneous
polynomial of degree `8` in three variables with the forty-five Gaussian-rational coefficients
`coef₀, …, coef₄₄` below (no symmetry is imposed).

* **Supremum bound.** `sup_{𝔻̄³} |p| ≤ 166651/25000` (`norm_octicPoly_le`).  By homogeneity and the
  maximum modulus principle it suffices to bound `q(u, v) = p(u, v, 1)` on the two-torus.  There
  `(166651/25000)² - |q|² = Σₖ dₖ |hₖ|² + r₀ + Σ_γ 2 Re(ρ_γ u^γ₁ v^γ₂)` with 81 polynomials `hₖ` of
  bidegree `≤ (8, 8)`, rational weights `dₖ ≥ 0` and `r₀ ≥ Σ_γ 2(|Re ρ_γ| + |Im ρ_γ|)`.  After
  multiplication by `u⁸v⁸` this is an identity of polynomials (`sos_identity`), checked by
  `linear_combination` modulo `i² = -1` in 35 blocks; the passage back to the torus uses
  `u⁸ \overline{u^a} = u^{8-a}` for `|u| = 1` (`evalR_eq`, `sosPart_eq`, `evalRem_eq`).
* **Operators.** Three commuting contractions `opT 0, opT 1, opT 2` on
  `ℂ²³ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` with Gaussian-rational entries.  They realise, in an
  orthonormal basis, the graded Gorenstein algebra `ℂ[z]/Ann(τ)` of a functional
  `τ = Σ_{j=1}^{3} λⱼ ev_{ξⱼ}` on octics of Waring rank `3` (Hilbert function
  `1, 3, 3, 3, 3, 3, 3, 3, 1`).  Commutation is checked entrywise and contractivity through exact
  certificates `1 - Tᴴ T = Bᴴ diag(d) B` with `d ≥ 0` (`isContraction_opT`).
* **Value.** `p(T) e₀ = valC · e₂₂` exactly (`polyEval_octicMv_vecE0`) with
  `‖valC‖ ≥ 13443/10000 · 166651/25000`, hence the von Neumann ratio is at least `13443/10000` (`octic_ratio_ge`).

Consequently `C(3) = vonNeumannConstant 3 ≥ 13443/10000`
(`vonNeumannConstant_three_ge_octic_bound`), which improves the sextic bound `2633/2000` of
`TridiskSexticRecord` (`sextic_bound_lt_octic_bound`), and `C(3m) ≥ (13443/10000)^m`.  This is the largest lower bound for `C(3)` we are aware of.  The data were found numerically
(not formalized) by a direct search over Waring-rank-`3` functionals combined with a Gram
semidefinite program, in the spirit of the graded-operator/SDP method of Hartz and Wang
[M. Hartz, Y. Wang, *On the Schur–Agler norm*, arXiv:2602.14047 (2026)]; the exact ratio of the
certificate is `≈ 1.34435`.  Whether `C(3) < ∞` remains OPEN.
-/

namespace OperatorTheoryNotes
namespace TridiskOcticRecord

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open TridiskQuinticRecord (CoeffList evalL evalR evalR_eq evalRem remPairs evalRem_eq remPairs_re_ge)
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ### Supremum bound on the closed tridisc -/

/-- `|p(u, v, 1)| ≤ 166651/25000` on the two-torus. -/
theorem norm_octicPoly_dehom_le (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖octicPoly u v 1‖ ≤ 166651/25000 := by
  have hq : ∀ t ∈ qList, t.2.2.1 ≤ 8 ∧ t.2.2.2 ≤ 8 := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    norm_num
  have key := sos_identity u v
  rw [evalR_eq 8 qList hq hu hv, sosPart_eq sosChunk0 sosChunk0_valid hu hv, sosPart_eq sosChunk1 sosChunk1_valid hu hv,
    sosPart_eq sosChunk2 sosChunk2_valid hu hv, sosPart_eq sosChunk3 sosChunk3_valid hu hv,
    sosPart_eq sosChunk4 sosChunk4_valid hu hv, sosPart_eq sosChunk5 sosChunk5_valid hu hv,
    sosPart_eq sosChunk6 sosChunk6_valid hu hv, sosPart_eq sosChunk7 sosChunk7_valid hu hv,
    sosPart_eq sosChunk8 sosChunk8_valid hu hv, sosPart_eq sosChunk9 sosChunk9_valid hu hv,
    sosPart_eq sosChunk10 sosChunk10_valid hu hv, sosPart_eq sosChunk11 sosChunk11_valid hu hv,
    sosPart_eq sosChunk12 sosChunk12_valid hu hv, sosPart_eq sosChunk13 sosChunk13_valid hu hv,
    sosPart_eq sosChunk14 sosChunk14_valid hu hv, sosPart_eq sosChunk15 sosChunk15_valid hu hv,
    sosPart_eq sosChunk16 sosChunk16_valid hu hv, sosPart_eq sosChunk17 sosChunk17_valid hu hv,
    sosPart_eq sosChunk18 sosChunk18_valid hu hv, sosPart_eq sosChunk19 sosChunk19_valid hu hv,
    sosPart_eq sosChunk20 sosChunk20_valid hu hv, sosPart_eq sosChunk21 sosChunk21_valid hu hv,
    sosPart_eq sosChunk22 sosChunk22_valid hu hv, sosPart_eq sosChunk23 sosChunk23_valid hu hv,
    sosPart_eq sosChunk24 sosChunk24_valid hu hv, sosPart_eq sosChunk25 sosChunk25_valid hu hv,
    sosPart_eq sosChunk26 sosChunk26_valid hu hv, sosPart_eq sosChunk27 sosChunk27_valid hu hv,
    sosPart_eq sosChunk28 sosChunk28_valid hu hv, sosPart_eq sosChunk29 sosChunk29_valid hu hv,
    sosPart_eq sosChunk30 sosChunk30_valid hu hv, sosPart_eq sosChunk31 sosChunk31_valid hu hv,
    sosPart_eq sosChunk32 sosChunk32_valid hu hv, sosPart_eq sosChunk33 sosChunk33_valid hu hv,
    sosPart_eq sosChunk34 sosChunk34_valid hu hv,
    evalRem_eq 8 remList (by simpa using remList_valid) hu hv] at key
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hW : u ^ 8 * v ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hv0)
  have key2 : (((166651/25000 : ℚ) ^ 2 : ℚ) : ℂ) - evalL qList u v * conj (evalL qList u v)
      = sosSq sosChunk0 u v + sosSq sosChunk1 u v + sosSq sosChunk2 u v + sosSq sosChunk3 u v +
        sosSq sosChunk4 u v + sosSq sosChunk5 u v + sosSq sosChunk6 u v + sosSq sosChunk7 u v +
        sosSq sosChunk8 u v + sosSq sosChunk9 u v + sosSq sosChunk10 u v + sosSq sosChunk11 u v +
        sosSq sosChunk12 u v + sosSq sosChunk13 u v + sosSq sosChunk14 u v + sosSq sosChunk15 u v +
        sosSq sosChunk16 u v + sosSq sosChunk17 u v + sosSq sosChunk18 u v + sosSq sosChunk19 u v +
        sosSq sosChunk20 u v + sosSq sosChunk21 u v + sosSq sosChunk22 u v + sosSq sosChunk23 u v +
        sosSq sosChunk24 u v + sosSq sosChunk25 u v + sosSq sosChunk26 u v + sosSq sosChunk27 u v +
        sosSq sosChunk28 u v + sosSq sosChunk29 u v + sosSq sosChunk30 u v + sosSq sosChunk31 u v +
        sosSq sosChunk32 u v + sosSq sosChunk33 u v + sosSq sosChunk34 u v + (remConst : ℂ)
        + remPairs 8 remList u v := by
    apply mul_left_cancel₀ hW
    linear_combination key
  rw [mul_conj] at key2
  have hre := congrArg Complex.re key2
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ratCast_re] at hre
  have s0 := sosSq_re_nonneg sosChunk0 sosChunk0_valid u v
  have s1 := sosSq_re_nonneg sosChunk1 sosChunk1_valid u v
  have s2 := sosSq_re_nonneg sosChunk2 sosChunk2_valid u v
  have s3 := sosSq_re_nonneg sosChunk3 sosChunk3_valid u v
  have s4 := sosSq_re_nonneg sosChunk4 sosChunk4_valid u v
  have s5 := sosSq_re_nonneg sosChunk5 sosChunk5_valid u v
  have s6 := sosSq_re_nonneg sosChunk6 sosChunk6_valid u v
  have s7 := sosSq_re_nonneg sosChunk7 sosChunk7_valid u v
  have s8 := sosSq_re_nonneg sosChunk8 sosChunk8_valid u v
  have s9 := sosSq_re_nonneg sosChunk9 sosChunk9_valid u v
  have s10 := sosSq_re_nonneg sosChunk10 sosChunk10_valid u v
  have s11 := sosSq_re_nonneg sosChunk11 sosChunk11_valid u v
  have s12 := sosSq_re_nonneg sosChunk12 sosChunk12_valid u v
  have s13 := sosSq_re_nonneg sosChunk13 sosChunk13_valid u v
  have s14 := sosSq_re_nonneg sosChunk14 sosChunk14_valid u v
  have s15 := sosSq_re_nonneg sosChunk15 sosChunk15_valid u v
  have s16 := sosSq_re_nonneg sosChunk16 sosChunk16_valid u v
  have s17 := sosSq_re_nonneg sosChunk17 sosChunk17_valid u v
  have s18 := sosSq_re_nonneg sosChunk18 sosChunk18_valid u v
  have s19 := sosSq_re_nonneg sosChunk19 sosChunk19_valid u v
  have s20 := sosSq_re_nonneg sosChunk20 sosChunk20_valid u v
  have s21 := sosSq_re_nonneg sosChunk21 sosChunk21_valid u v
  have s22 := sosSq_re_nonneg sosChunk22 sosChunk22_valid u v
  have s23 := sosSq_re_nonneg sosChunk23 sosChunk23_valid u v
  have s24 := sosSq_re_nonneg sosChunk24 sosChunk24_valid u v
  have s25 := sosSq_re_nonneg sosChunk25 sosChunk25_valid u v
  have s26 := sosSq_re_nonneg sosChunk26 sosChunk26_valid u v
  have s27 := sosSq_re_nonneg sosChunk27 sosChunk27_valid u v
  have s28 := sosSq_re_nonneg sosChunk28 sosChunk28_valid u v
  have s29 := sosSq_re_nonneg sosChunk29 sosChunk29_valid u v
  have s30 := sosSq_re_nonneg sosChunk30 sosChunk30_valid u v
  have s31 := sosSq_re_nonneg sosChunk31 sosChunk31_valid u v
  have s32 := sosSq_re_nonneg sosChunk32 sosChunk32_valid u v
  have s33 := sosSq_re_nonneg sosChunk33 sosChunk33_valid u v
  have s34 := sosSq_re_nonneg sosChunk34 sosChunk34_valid u v
  have hr := remPairs_re_ge 8 remList hu hv
  have hb := remList_bound
  have hns : ‖octicPoly u v 1‖ ^ 2 ≤ (166651/25000) ^ 2 := by
    rw [octicPoly_dehom, ← Complex.normSq_eq_norm_sq]
    push_cast at hre hb ⊢
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hns

/-- `|p| ≤ 166651/25000` on the three-torus (homogeneity). -/
theorem norm_octicPoly_le_of_torus (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) : ‖octicPoly z₁ z₂ z₃‖ ≤ 166651/25000 := by
  have hz₃ : z₃ ≠ 0 := by rintro rfl; simp at h₃
  have hfac : octicPoly z₁ z₂ z₃ = z₃ ^ 8 * octicPoly (z₁ / z₃) (z₂ / z₃) 1 := by
    unfold octicPoly; field_simp
  rw [hfac, norm_mul, norm_pow, h₃, one_pow, one_mul]
  exact norm_octicPoly_dehom_le _ _ (by rw [norm_div, h₁, h₃, div_one])
    (by rw [norm_div, h₂, h₃, div_one])

/-- `|p| ≤ 166651/25000` on the closed tridisc (maximum modulus in each variable). -/
theorem norm_octicPoly_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖octicPoly z₁ z₂ z₃‖ ≤ 166651/25000 := by
  have hd : ∀ (b c : ℂ), Differentiable ℂ (fun ζ => octicPoly ζ b c) ∧
      Differentiable ℂ (fun ζ => octicPoly b ζ c) ∧
      Differentiable ℂ (fun ζ => octicPoly b c ζ) := by
    intro b c; unfold octicPoly; refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have s₁ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ ≤ 1 → ‖octicPoly b c d‖ ≤ 166651/25000 :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b c).2.2
      (fun ζ hζ => norm_octicPoly_le_of_torus b c ζ hb hc hζ) hd'
  have s₂ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ‖octicPoly b c d‖ ≤ 166651/25000 :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b d).2.1
      (fun ζ hζ => s₁ b ζ d hb hζ hd') hc
  exact norm_le_of_norm_le_on_circle (hd z₂ z₃).1 (fun ζ hζ => s₂ ζ z₂ z₃ hζ h₂ h₃) h₁

/-! ### Contractivity -/

theorem isContraction_opT (i : Fin 3) : IsContraction (opT i) := by
  fin_cases i
  · exact isContraction_opT0
  · exact isContraction_opT1
  · exact isContraction_opT2

/-! ### The von Neumann ratio -/

theorem vecNorm_vecE0 : vecNorm vecE0 = 1 := by
  simp [vecNorm, vecE0, Fin.sum_univ_succ]

theorem vecNorm_smul_vecTop (c : ℂ) : vecNorm (c • vecTop) = ‖c‖ := by
  simp [vecNorm, vecTop, Fin.sum_univ_succ]

theorem norm_valC_ge : (13443/10000 * 166651/25000 : ℝ) ≤ ‖valC‖ := by
  have h : (13443/10000 * 166651/25000 : ℝ) ^ 2 ≤ ‖valC‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [valC]
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp h

/-- The von Neumann ratio `‖valC‖ / (166651/25000)` is attained by the octic `octicMv` and an explicit
commuting triple of contractions on `ℂ²³`. -/
theorem octic_ratio_mem_vonNeumannRatios : ‖valC‖ / (166651/25000) ∈ vonNeumannRatios 3 := by
  refine ⟨Fin 23, inferInstance, inferInstance, opT, C (((25000/166651 : ℝ)) : ℂ) * octicMv, vecE0,
    opT_pairwiseCommute, isContraction_opT, fun z hz => ?_, vecNorm_vecE0.le, ?_⟩
  · rw [eval_mul, eval_C, eval_octicMv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    have := norm_octicPoly_le _ _ _ (hz 0) (hz 1) (hz 2)
    linarith
  · rw [polyEval_C_mul opT_pairwiseCommute, smul_mulVec, polyEval_octicMv_vecE0, smul_smul,
      vecNorm_smul_vecTop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

theorem octic_ratio_ge : (13443/10000 : ℝ) ≤ ‖valC‖ / (166651/25000) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith [norm_valC_ge]

/-- **`C(3) ≥ 13443/10000 = 1.3443`.**  The tridisc von Neumann constant is at least `1.3443`, via the
homogeneous octic `octicMv` and the commuting contractions `opT` on `ℂ²³`. -/
theorem vonNeumannConstant_three_ge_octic_bound :
    ENNReal.ofReal (13443/10000) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal octic_ratio_ge).trans
    (le_vonNeumannConstant octic_ratio_mem_vonNeumannRatios)

/-- The octic bound improves the sextic bound `2633/2000` of `TridiskSexticRecord`. -/
theorem sextic_bound_lt_octic_bound : (2633 / 2000 : ℝ) < 13443/10000 := by norm_num

/-- Tensor tower: `C(3m) ≥ (13443/10000)^m`. -/
theorem octic_bound_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((13443/10000 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) octic_ratio_ge m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three octic_ratio_mem_vonNeumannRatios m))

end

end TridiskOcticRecord
end OperatorTheoryNotes
