import OperatorTheoryNotes.TridiskSexticRecord.SosIdentity
import OperatorTheoryNotes.TridiskSexticRecord.Value
import OperatorTheoryNotes.TridiskSexticRecord.Contraction0
import OperatorTheoryNotes.TridiskSexticRecord.Contraction1
import OperatorTheoryNotes.TridiskSexticRecord.Contraction2

/-!
# A homogeneous sextic with von Neumann ratio at least `1.3165` on the tridisc

Let `p = sexticPoly` (`sexticMv` as an element of `ℂ[z₀, z₁, z₂]`) be the explicit homogeneous
polynomial of degree `6` in three variables with the twenty-eight Gaussian-rational coefficients
`coef₀, …, coef₂₇` below (no symmetry is imposed).

* **Supremum bound.** `sup_{𝔻̄³} |p| ≤ 2787/625` (`norm_sexticPoly_le`).  By homogeneity and the
  maximum modulus principle it suffices to bound `q(u, v) = p(u, v, 1)` on the two-torus.  There
  `(2787/625)² - |q|² = Σₖ dₖ |hₖ|² + r₀ + Σ_γ 2 Re(ρ_γ u^γ₁ v^γ₂)` with 49 polynomials `hₖ` of
  bidegree `≤ (6, 6)`, rational weights `dₖ ≥ 0` and `r₀ ≥ Σ_γ 2(|Re ρ_γ| + |Im ρ_γ|)`.  After
  multiplication by `u⁶v⁶` this is an identity of polynomials (`sos_identity`), checked by
  `linear_combination` modulo `i² = -1` in 13 blocks; the passage back to the torus uses
  `u⁶ \overline{u^a} = u^{6-a}` for `|u| = 1` (`evalR_eq`, `sosPart_eq`, `evalRem_eq`).
* **Operators.** Three commuting contractions `opT 0, opT 1, opT 2` on
  `ℂ¹⁷ = ℂ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ³ ⊕ ℂ` with Gaussian-rational entries.  They realise, in an
  orthonormal basis, the graded Gorenstein algebra `ℂ[z]/Ann(τ)` of a functional
  `τ = Σ_{j=1}^{3} λⱼ ev_{ξⱼ}` on sextics of Waring rank `3` (Hilbert function
  `1, 3, 3, 3, 3, 3, 1`).  Commutation is checked entrywise and contractivity through exact
  certificates `1 - Tᴴ T = Bᴴ diag(d) B` with `d ≥ 0` (`isContraction_opT`).
* **Value.** `p(T) e₀ = valC · e₁₆` exactly (`polyEval_sexticMv_vecE0`) with
  `‖valC‖ ≥ 2633/2000 · 2787/625`, hence the von Neumann ratio is at least `2633/2000` (`sextic_ratio_ge`).

Consequently `C(3) = vonNeumannConstant 3 ≥ 2633/2000`
(`vonNeumannConstant_three_ge_sextic_bound`), which improves the quintic bound `6433/5000` of
`TridiskQuinticRecord` (`quintic_bound_lt_sextic_bound`), and `C(3m) ≥ (2633/2000)^m`.  The data were
found numerically by a semidefinite search over Gram matrices of graded cyclic modules, using the
semidefinite method of Hartz–Wang (arXiv:2602.14047, Lemma 3.4 and §8) (not
formalized; the exact ratio of the certificate is `≈ 1.31659`).  Whether `C(3) < ∞` remains OPEN.
This is a lower bound for `C(3)` (and for the homogeneous constant `C(3,6)`); the degree-two bound
`C(3,2) ≥ 1.2313` of Grinshpan–Kaliuzhnyi-Verbovetskyi–Woerdeman (Complex Anal. Oper. Theory 7
(2013), Prop. 6.1) is not improved by this certificate.
-/

namespace OperatorTheoryNotes
namespace TridiskSexticRecord

open PolydiskSchurAglerAndHolbrook Matrix MvPolynomial Complex
open TridiskQuinticRecord (CoeffList evalL evalR evalR_eq evalRem remPairs evalRem_eq remPairs_re_ge)
open scoped ENNReal ComplexConjugate ComplexOrder

noncomputable section

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ### Supremum bound on the closed tridisc -/

/-- `|p(u, v, 1)| ≤ 2787/625` on the two-torus. -/
theorem norm_sexticPoly_dehom_le (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖sexticPoly u v 1‖ ≤ 2787/625 := by
  have hq : ∀ t ∈ qList, t.2.2.1 ≤ 6 ∧ t.2.2.2 ≤ 6 := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    norm_num
  have key := sos_identity u v
  rw [evalR_eq 6 qList hq hu hv, sosPart_eq sosChunk0 sosChunk0_valid hu hv, sosPart_eq sosChunk1 sosChunk1_valid hu hv,
    sosPart_eq sosChunk2 sosChunk2_valid hu hv, sosPart_eq sosChunk3 sosChunk3_valid hu hv,
    sosPart_eq sosChunk4 sosChunk4_valid hu hv, sosPart_eq sosChunk5 sosChunk5_valid hu hv,
    sosPart_eq sosChunk6 sosChunk6_valid hu hv, sosPart_eq sosChunk7 sosChunk7_valid hu hv,
    sosPart_eq sosChunk8 sosChunk8_valid hu hv, sosPart_eq sosChunk9 sosChunk9_valid hu hv,
    sosPart_eq sosChunk10 sosChunk10_valid hu hv, sosPart_eq sosChunk11 sosChunk11_valid hu hv,
    sosPart_eq sosChunk12 sosChunk12_valid hu hv,
    evalRem_eq 6 remList (by simpa using remList_valid) hu hv] at key
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hW : u ^ 6 * v ^ 6 ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ hv0)
  have key2 : (((2787/625 : ℚ) ^ 2 : ℚ) : ℂ) - evalL qList u v * conj (evalL qList u v)
      = sosSq sosChunk0 u v + sosSq sosChunk1 u v + sosSq sosChunk2 u v + sosSq sosChunk3 u v +
        sosSq sosChunk4 u v + sosSq sosChunk5 u v + sosSq sosChunk6 u v + sosSq sosChunk7 u v +
        sosSq sosChunk8 u v + sosSq sosChunk9 u v + sosSq sosChunk10 u v + sosSq sosChunk11 u v +
        sosSq sosChunk12 u v + (remConst : ℂ)
        + remPairs 6 remList u v := by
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
  have hr := remPairs_re_ge 6 remList hu hv
  have hb := remList_bound
  have hns : ‖sexticPoly u v 1‖ ^ 2 ≤ (2787/625) ^ 2 := by
    rw [sexticPoly_dehom, ← Complex.normSq_eq_norm_sq]
    push_cast at hre hb ⊢
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hns

/-- `|p| ≤ 2787/625` on the three-torus (homogeneity). -/
theorem norm_sexticPoly_le_of_torus (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) : ‖sexticPoly z₁ z₂ z₃‖ ≤ 2787/625 := by
  have hz₃ : z₃ ≠ 0 := by rintro rfl; simp at h₃
  have hfac : sexticPoly z₁ z₂ z₃ = z₃ ^ 6 * sexticPoly (z₁ / z₃) (z₂ / z₃) 1 := by
    unfold sexticPoly; field_simp
  rw [hfac, norm_mul, norm_pow, h₃, one_pow, one_mul]
  exact norm_sexticPoly_dehom_le _ _ (by rw [norm_div, h₁, h₃, div_one])
    (by rw [norm_div, h₂, h₃, div_one])

/-- `|p| ≤ 2787/625` on the closed tridisc (maximum modulus in each variable). -/
theorem norm_sexticPoly_le (z₁ z₂ z₃ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖sexticPoly z₁ z₂ z₃‖ ≤ 2787/625 := by
  have hd : ∀ (b c : ℂ), Differentiable ℂ (fun ζ => sexticPoly ζ b c) ∧
      Differentiable ℂ (fun ζ => sexticPoly b ζ c) ∧
      Differentiable ℂ (fun ζ => sexticPoly b c ζ) := by
    intro b c; unfold sexticPoly; refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have s₁ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ ≤ 1 → ‖sexticPoly b c d‖ ≤ 2787/625 :=
    fun b c d hb hc hd' => norm_le_of_norm_le_on_circle (hd b c).2.2
      (fun ζ hζ => norm_sexticPoly_le_of_torus b c ζ hb hc hζ) hd'
  have s₂ : ∀ b c d : ℂ, ‖b‖ = 1 → ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → ‖sexticPoly b c d‖ ≤ 2787/625 :=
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

theorem norm_valC_ge : (2633/2000 * 2787/625 : ℝ) ≤ ‖valC‖ := by
  have h : (2633/2000 * 2787/625 : ℝ) ^ 2 ≤ ‖valC‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num [valC]
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp h

/-- The von Neumann ratio `‖valC‖ / (2787/625)` is attained by the sextic `sexticMv` and an explicit
commuting triple of contractions on `ℂ¹⁷`. -/
theorem sextic_ratio_mem_vonNeumannRatios : ‖valC‖ / (2787/625) ∈ vonNeumannRatios 3 := by
  refine ⟨Fin 17, inferInstance, inferInstance, opT, C (((625/2787 : ℝ)) : ℂ) * sexticMv, vecE0,
    opT_pairwiseCommute, isContraction_opT, fun z hz => ?_, vecNorm_vecE0.le, ?_⟩
  · rw [eval_mul, eval_C, eval_sexticMv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    have := norm_sexticPoly_le _ _ _ (hz 0) (hz 1) (hz 2)
    linarith
  · rw [polyEval_C_mul opT_pairwiseCommute, smul_mulVec, polyEval_sexticMv_vecE0, smul_smul,
      vecNorm_smul_vecTop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

theorem sextic_ratio_ge : (2633/2000 : ℝ) ≤ ‖valC‖ / (2787/625) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith [norm_valC_ge]

/-- **`C(3) ≥ 2633/2000 = 1.3165`.**  The tridisc von Neumann constant is at least `1.3165`, via the
homogeneous sextic `sexticMv` and the commuting contractions `opT` on `ℂ¹⁷`. -/
theorem vonNeumannConstant_three_ge_sextic_bound :
    ENNReal.ofReal (2633/2000) ≤ vonNeumannConstant 3 :=
  (ENNReal.ofReal_le_ofReal sextic_ratio_ge).trans
    (le_vonNeumannConstant sextic_ratio_mem_vonNeumannRatios)

/-- The sextic bound improves the quintic bound `6433/5000` of `TridiskQuinticRecord`. -/
theorem quintic_bound_lt_sextic_bound : (6433 / 5000 : ℝ) < 2633/2000 := by norm_num

/-- Tensor tower: `C(3m) ≥ (2633/2000)^m`. -/
theorem sextic_bound_pow_le_vonNeumannConstant (m : ℕ) :
    ENNReal.ofReal ((2633/2000 : ℝ) ^ m) ≤ vonNeumannConstant (3 * m) :=
  (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) sextic_ratio_ge m)).trans
    (le_vonNeumannConstant
      (HolbrookDeformedQuadratic.pow_mem_vonNeumannRatios_three sextic_ratio_mem_vonNeumannRatios m))

end

end TridiskSexticRecord
end OperatorTheoryNotes
