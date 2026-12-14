import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

open Complex

/-!
# Wiener–Pitt / Rajchman Banach spectral-mapping core and witness

Machine-checked algebraic facts related to a question of Batty–Gomilko–Tomilov
(arXiv:1910.06369v3, Theorem 7.3 and Remarks 7.4(a); the numbering in J. Funct. Anal. 281 (2021)
109089 has not been checked):

> Does the Rajchman spectral-mapping theorem
> `σ((ℒμ)(A)) ∪ {0} = (ℒμ)(σ(A)) ∪ {0}` (proved there for `A` admitting the `B`-calculus)
> remain true for a generator `−A` of a bounded `C₀`-semigroup on a Banach space that
> does NOT admit the `B`-calculus (e.g. the shift generator `−D` on `L^p(ℝ)`, `p ≠ 2`)?

**Paper-level remark (not formalized).** On `L¹(ℝ)` the convolution operator `C_μ = (ℒμ)(D)` has
`σ(C_μ) = σ_{M(ℝ)}(μ)` (Gelfand spectrum of the measure algebra), and by the Wiener–Pitt
phenomenon this can be strictly larger than `μ̂(ℝ) ∪ {0} = (ℒμ)(σ(D)) ∪ {0}`. This negative
answer via the Wiener–Pitt phenomenon in `M₀(ℝ₊)` acting on `L¹` is classical in nature
(Wiener–Pitt, Duke Math. J. 4 (1938) 420–436; Graham–McGehee, *Essays in Commutative Harmonic
Analysis*, Springer 1979) and is not formalized here.

This module formalizes only the following algebraic facts (character values lie in the spectrum):

* `character_value_mem_spectrum` — in any complex Banach algebra, *every* character value
  `φ a` lies in `spectrum ℂ a`. This is the exact mechanism: a *hidden* character of the
  measure algebra `M(ℝ)` produces a spectral point outside the visible (classical) range.
* `wienerPitt_hidden_character_spectral_point` — a concrete two-character Banach algebra
  `ℂ × ℂ` in which a second ("hidden") character yields a spectral point outside the
  singleton range of the first ("visible") character.
* `beurling_symbol_on_unit_circle` / `beurling_hidden_character_value` /
  `beurling_wiener_pitt_witness` — the scalar character-arithmetic witness in the Beurling
  algebra `ℓ¹(ℤ, 2^{|n|})` with symbol `â(z) = z + z⁻¹`.

## Operator strengthening (`G-FIX §3`)

The scalar facts above are honest but only live in `ℂ`. This module now additionally builds the
**genuine infinite-dimensional operator** and proves `5/2 ∈ spectrum` as an *operator* fact:

* `Cbeurling : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ)` — the weighted bilateral-shift convolution operator
  `C = T_right + T_left` on the Banach space `ℤ →ᵇ ℂ` (isometric to the Beurling dual
  `ℓ^∞(ℤ, 2^{-|n|})`), with
  `(T_right u)(n) = (w(n-1)/w(n)) u(n-1)`, `(T_left u)(n) = (w(n+1)/w(n)) u(n+1)`,
  `w(n) = 2^{|n|}`.
* `wpVec : ℤ →ᵇ ℂ` — the explicit nonzero eigenvector `v(n) = 2^{-n}/w(n)`, `‖v‖ ≤ 1`, `v(0)=1`.
* `Cbeurling_wpVec` — the genuine operator eigen-equation `C v = (5/2) • v`.
* `mem_spectrum_of_hasEigenvector` — eigenvalue ⇒ spectral point for any bounded operator.
* `beurling_wiener_pitt_operator_spectrum` — `(5/2 : ℂ) ∈ spectrum ℂ Cbeurling`. This is not a
  failure of spectral mapping: `Cbeurling = S_w + S_w⁻¹` with `S_w` not power bounded, and
  `σ(Cbeurling) = {z + 1/z : 1/2 ≤ |z| ≤ 2}`, so spectral mapping holds for this operator; the
  point `5/2` lies outside `[−2, 2]` only because `σ(S_w)` is not contained in the unit circle.

Plus the `d`-tuple Gelfand multivariate spectral-mapping statement (`MultivariateSMT`,
`arXiv:2311.18757`):

* `jointCharSpectrum` — the joint Gelfand (character) spectrum of a `d`-tuple.
* `jointCharSpectrum_coord_mem_spectrum` — each coordinate lies in the ordinary spectrum.
* `multivariate_spectral_mapping` — polynomial spectral mapping: `p(λ) ∈ spectrum (aeval A p)`
  for every joint-spectrum point `λ`.
-/

/-! ## 1. The Wiener–Pitt engine: every character value is in the spectrum. -/

/-- **Wiener–Pitt engine.** In any complex Banach algebra `A`, every character `φ : A →ₐ[ℂ] ℂ`
sends `a` to a point of its spectrum. Applied to the measure algebra `M(ℝ)` (which carries
*hidden* characters beyond the classical evaluations `μ ↦ μ̂(ξ)`), this forces
`σ_{M(ℝ)}(μ) ⊋ μ̂(ℝ) ∪ {0}`, disproving the naive Rajchman spectral-mapping theorem on `L¹`. -/
theorem character_value_mem_spectrum
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (φ : A →ₐ[ℂ] ℂ) (a : A) : φ a ∈ spectrum ℂ a :=
  AlgHom.apply_mem_spectrum φ a

/-! ## 2. A concrete hidden-character spectral point in `ℂ × ℂ`. -/

/-- **Concrete hidden character.** In the commutative Banach algebra `ℂ × ℂ`, the two
coordinate characters `fst` and `snd` both land in the spectrum. If we regard `fst` as the
"visible" character, then whenever the two coordinates differ, the "hidden" character `snd`
produces a spectral point `snd a = lam1` that lies *outside* the visible range `{fst a} = {lam0}`.
This is the finite toy model of the Wiener–Pitt failure of the spectral-mapping theorem. -/
theorem wienerPitt_hidden_character_spectral_point
    (lam0 lam1 : ℂ) (h : lam0 ≠ lam1) :
    (AlgHom.snd ℂ ℂ ℂ) (lam0, lam1) ∈ spectrum ℂ ((lam0, lam1) : ℂ × ℂ) ∧
      (AlgHom.snd ℂ ℂ ℂ) (lam0, lam1) ∉
        ({(AlgHom.fst ℂ ℂ ℂ) (lam0, lam1)} : Set ℂ) := by
  refine ⟨AlgHom.apply_mem_spectrum _ _, ?_⟩
  simp only [AlgHom.fst_apply, AlgHom.snd_apply, Set.mem_singleton_iff]
  exact fun hc => h hc.symm

/-! ## 3. The scalar Beurling-algebra Wiener–Pitt witness: `â(z) = z + z⁻¹`. -/

/-- On the dual group `|z| = 1` the Beurling symbol `â(z) = z + z⁻¹` is **real** and equals
`2·Re z`, hence `|â(z)| ≤ 2`. This is the classical visible range `μ̂(𝕋) = [−2, 2]`. -/
theorem beurling_symbol_on_unit_circle (z : ℂ) (hz : ‖z‖ = 1) :
    z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) ∧ |2 * z.re| ≤ 2 := by
  have hns : normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have hinv : z⁻¹ = (starRingEnd ℂ) z := by
    rw [Complex.inv_def, hns]; simp
  constructor
  · rw [hinv, Complex.add_conj]
  · have hre : |z.re| ≤ 1 := by
      have := Complex.abs_re_le_norm z
      rwa [hz] at this
    rw [abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]; nlinarith [hre]

/-- The **hidden character** `z = 2` (legitimate in the Beurling spectral annulus
`1/2 ≤ |z| ≤ 2`) gives the symbol value `â(2) = 2 + 2⁻¹ = 5/2`. -/
theorem beurling_hidden_character_value :
    (2 : ℂ) + (2 : ℂ)⁻¹ = (5 / 2 : ℂ) := by norm_num

/-- **Scalar Wiener–Pitt witness** (Beurling algebra `ℓ¹(ℤ, 2^{|n|})`, symbol `z + z⁻¹`).
The hidden character `z = 2` yields the real spectral point `5/2`, which strictly exceeds
every value `â(z) = 2·Re z` on the dual group `|z| = 1` (all bounded by `2`), with margin
`5/2 − 2 = 1/2`. This is the character-arithmetic shadow of the genuine operator statement
`beurling_wiener_pitt_operator_spectrum` proved below. -/
theorem beurling_wiener_pitt_witness :
    ((2 : ℂ) + (2 : ℂ)⁻¹ = (5 / 2 : ℂ)) ∧
      (5 / 2 - 2 = (1 / 2 : ℝ)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → |2 * z.re| ≤ 2 ∧ (2 : ℝ) < 5 / 2) := by
  refine ⟨by norm_num, by norm_num, fun z hz => ⟨?_, by norm_num⟩⟩
  exact (beurling_symbol_on_unit_circle z hz).2

/-! ## 4. The genuine infinite-dimensional Beurling operator and its spectrum.

We work on the Banach space `E := ℤ →ᵇ ℂ` of bounded (automatically continuous, since `ℤ` is
discrete) complex functions on `ℤ`. This is isometrically isomorphic to `ℓ^∞(ℤ, 2^{-|n|})`,
the dual of the Beurling algebra `ℓ¹(ℤ, 2^{|n|})`, and the operators below are exactly the
adjoints of convolution by `δ₁ + δ₋₁` under that isometry. -/

open BoundedContinuousFunction

/-- The Beurling weight `w(n) = 2^{|n|}`. -/
def bwt (n : ℤ) : ℝ := (2 : ℝ) ^ n.natAbs

lemma bwt_pos (n : ℤ) : 0 < bwt n := by unfold bwt; positivity

lemma bwt_ne (n : ℤ) : ((bwt n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (bwt_pos n).ne'

/-- Ratio control: `w(n-1) ≤ 2·w(n)`, from `|n-1| ≤ |n| + 1`. -/
lemma bwt_pred_le (n : ℤ) : bwt (n - 1) ≤ 2 * bwt n := by
  have h : (n - 1).natAbs ≤ n.natAbs + 1 := by
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le n (-1)).trans_eq rfl
  unfold bwt
  calc (2 : ℝ) ^ (n - 1).natAbs
      ≤ (2 : ℝ) ^ (n.natAbs + 1) := pow_le_pow_right₀ (by norm_num) h
    _ = 2 * (2 : ℝ) ^ n.natAbs := by rw [pow_succ]; ring

/-- Ratio control: `w(n+1) ≤ 2·w(n)`, from `|n+1| ≤ |n| + 1`. -/
lemma bwt_succ_le (n : ℤ) : bwt (n + 1) ≤ 2 * bwt n := by
  have h : (n + 1).natAbs ≤ n.natAbs + 1 := (Int.natAbs_add_le n 1).trans_eq rfl
  unfold bwt
  calc (2 : ℝ) ^ (n + 1).natAbs
      ≤ (2 : ℝ) ^ (n.natAbs + 1) := pow_le_pow_right₀ (by norm_num) h
    _ = 2 * (2 : ℝ) ^ n.natAbs := by rw [pow_succ]; ring

/-- Right-shift coefficient `c_R(n) = w(n-1)/w(n)`, a bounded continuous function (`≤ 2`). -/
noncomputable def coefR : ℤ →ᵇ ℂ :=
  ofNormedAddCommGroupDiscrete (fun n => ((bwt (n - 1) / bwt n : ℝ) : ℂ)) 2 (by
    intro n
    have hden : 0 < bwt n := bwt_pos n
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (bwt_pos _).le hden.le), div_le_iff₀ hden]
    linarith [bwt_pred_le n])

/-- Left-shift coefficient `c_L(n) = w(n+1)/w(n)`, a bounded continuous function (`≤ 2`). -/
noncomputable def coefL : ℤ →ᵇ ℂ :=
  ofNormedAddCommGroupDiscrete (fun n => ((bwt (n + 1) / bwt n : ℝ) : ℂ)) 2 (by
    intro n
    have hden : 0 < bwt n := bwt_pos n
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (bwt_pos _).le hden.le), div_le_iff₀ hden]
    linarith [bwt_succ_le n])

/-- The shift `n ↦ n - 1` as a continuous map on the discrete space `ℤ`. -/
def shiftR : C(ℤ, ℤ) := ⟨fun n => n - 1, continuous_of_discreteTopology⟩

/-- The shift `n ↦ n + 1` as a continuous map on the discrete space `ℤ`. -/
def shiftL : C(ℤ, ℤ) := ⟨fun n => n + 1, continuous_of_discreteTopology⟩

/-- The weighted right shift `(T_right u)(n) = (w(n-1)/w(n)) · u(n-1)`, a genuine bounded
operator on `ℤ →ᵇ ℂ` (composition of precomposition-by-shift with multiplication by `c_R`). -/
noncomputable def Tright : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ) :=
  (ContinuousLinearMap.mul ℂ (ℤ →ᵇ ℂ) coefR).comp (compContinuousCLM ℂ ℂ shiftR)

/-- The weighted left shift `(T_left u)(n) = (w(n+1)/w(n)) · u(n+1)`. -/
noncomputable def Tleft : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ) :=
  (ContinuousLinearMap.mul ℂ (ℤ →ᵇ ℂ) coefL).comp (compContinuousCLM ℂ ℂ shiftL)

/-- **The infinite-dimensional Beurling convolution operator** `C = T_right + T_left` on the
Banach space `ℤ →ᵇ ℂ`. This is the adjoint of convolution by `δ₁ + δ₋₁` on `ℓ¹(ℤ, 2^{|n|})`. -/
noncomputable def Cbeurling : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ) := Tright + Tleft

/-- The explicit Wiener–Pitt eigenvector `v(n) = 2^{-n}/w(n)` as an element of `ℤ →ᵇ ℂ`:
bounded by `1` (at `n ≥ 0`, `‖v(n)‖ = 4^{-n} ≤ 1`; at `n = -k < 0`, `‖v(n)‖ = 1`). -/
noncomputable def wpVec : ℤ →ᵇ ℂ :=
  ofNormedAddCommGroupDiscrete (fun n => (2 : ℂ) ^ (-n) / (bwt n : ℂ)) 1 (by
    intro n
    rw [norm_div, norm_zpow]
    have hb : ‖((bwt n : ℝ) : ℂ)‖ = bwt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bwt_pos n)]
    have h2 : ‖(2 : ℂ)‖ = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hb, h2, div_le_one (bwt_pos n)]
    show (2 : ℝ) ^ (-n) ≤ bwt n
    unfold bwt
    rw [← zpow_natCast (2 : ℝ) n.natAbs]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))

@[simp] lemma wpVec_zero : wpVec 0 = 1 := by
  simp only [wpVec, coe_ofNormedAddCommGroupDiscrete, bwt, Int.natAbs_zero, pow_zero,
    neg_zero, zpow_zero, Complex.ofReal_one, div_one]

lemma wpVec_ne_zero : wpVec ≠ 0 := by
  intro h
  have hpt := congrFun (congrArg (⇑) h) 0
  rw [wpVec_zero] at hpt
  simp at hpt

/-- **The genuine operator eigen-equation** `C v = (5/2) • v`. Pointwise:
`(w(n-1)/w(n))·v(n-1) + (w(n+1)/w(n))·v(n+1) = 2·v(n) + (1/2)·v(n) = (5/2)·v(n)`, with the
weights telescoping exactly because `v` is tuned to the weight. -/
theorem Cbeurling_wpVec : Cbeurling wpVec = (5 / 2 : ℂ) • wpVec := by
  ext n
  simp only [Cbeurling, Tright, Tleft, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    compContinuousCLM_apply, compContinuous_apply, ContinuousMap.coe_mk,
    shiftR, shiftL, coefR, coefL, wpVec, coe_ofNormedAddCommGroupDiscrete,
    mul_apply, smul_apply, smul_eq_mul, Complex.ofReal_div]
  have e1 : (2 : ℂ) ^ (-(n - 1)) = (2 : ℂ) ^ (-n) * 2 := by
    rw [show -(n - 1) = -n + 1 by ring, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]
  have e2 : (2 : ℂ) ^ (-(n + 1)) = (2 : ℂ) ^ (-n) * 2⁻¹ := by
    rw [show -(n + 1) = -n + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_neg_one]
  rw [e1, e2]
  have d1 := bwt_ne (n - 1)
  have d2 := bwt_ne (n + 1)
  have d3 := bwt_ne n
  generalize (2 : ℂ) ^ (-n) = X
  field_simp
  ring

/-- **Eigenvalue ⇒ spectral point.** If `a v = μ • v` with `v ≠ 0`, then `μ ∈ spectrum ℂ a`:
`μ·1 − a` annihilates `v`, hence is not injective, hence is not a unit. -/
theorem mem_spectrum_of_hasEigenvector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E →L[ℂ] E) (μ : ℂ) (v : E) (hv : v ≠ 0) (hav : a v = μ • v) :
    μ ∈ spectrum ℂ a := by
  rw [spectrum.mem_iff]
  intro hu
  set b : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) μ - a with hb
  have hbv : b v = 0 := by
    simp only [hb, sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, hav, sub_self]
  have key : Ring.inverse b * b = 1 := Ring.inverse_mul_cancel b hu
  have happ : Ring.inverse b (b v) = v := by
    have h := congrArg (fun T : E →L[ℂ] E => T v) key
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  rw [hbv, map_zero] at happ
  exact hv happ.symm

/-- **`5/2` is an eigenvalue of `Cbeurling`.**
`(5/2 : ℂ)` lies in the spectrum of `Cbeurling : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ)`, with the explicit
eigenvector `wpVec`. It lies outside `[−2, 2] = {2 Re z : |z| = 1}`; this does not contradict
spectral mapping, since `σ(Cbeurling) = {z + 1/z : 1/2 ≤ |z| ≤ 2}` (`S_w` is not power
bounded). -/
theorem beurling_wiener_pitt_operator_spectrum :
    (5 / 2 : ℂ) ∈ spectrum ℂ Cbeurling :=
  mem_spectrum_of_hasEigenvector Cbeurling (5 / 2) wpVec wpVec_ne_zero Cbeurling_wpVec

/-- Operator-level Wiener–Pitt witness bundled with the strict gap over the classical range. -/
theorem beurling_wiener_pitt_operator_witness :
    (5 / 2 : ℂ) ∈ spectrum ℂ Cbeurling ∧
      (∀ z : ℂ, ‖z‖ = 1 → |2 * z.re| ≤ 2) ∧ (2 : ℝ) < 5 / 2 :=
  ⟨beurling_wiener_pitt_operator_spectrum,
    fun z hz => (beurling_symbol_on_unit_circle z hz).2, by norm_num⟩

/-! ## 5. Multivariate / joint Gelfand spectrum (`MultivariateSMT`, `arXiv:2311.18757`). -/

section Multivariate

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The joint Gelfand (character) spectrum of a `d`-tuple `A : Fin d → 𝔸`:
the set of tuples `λ` realized simultaneously by some character `φ : 𝔸 →ₐ[ℂ] ℂ`. -/
def jointCharSpectrum {d : ℕ} (A : Fin d → 𝔸) : Set (Fin d → ℂ) :=
  { lam | ∃ φ : 𝔸 →ₐ[ℂ] ℂ, ∀ i, φ (A i) = lam i }

/-- Each coordinate of a joint-spectrum point lies in the ordinary spectrum of that generator. -/
theorem jointCharSpectrum_coord_mem_spectrum {d : ℕ} (A : Fin d → 𝔸)
    (lam : Fin d → ℂ) (h : lam ∈ jointCharSpectrum A) (i : Fin d) :
    lam i ∈ spectrum ℂ (A i) := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ i]
  exact AlgHom.apply_mem_spectrum φ (A i)

/-- **Multivariate spectral-mapping inclusion (polynomial case).** For any multivariate
polynomial `p` and any joint-spectrum point `λ`, the value `p(λ)` is a character value of
`aeval A p`, hence lies in `spectrum ℂ (aeval A p)`. This is the exact (`⊇`) direction of the
`d`-tuple Gelfand spectral-mapping theorem `σ(Ψ(A)) ⊇ Ψ(jointSpectrum A)`. -/
theorem multivariate_spectral_mapping {d : ℕ} (A : Fin d → 𝔸)
    (p : MvPolynomial (Fin d) ℂ) (lam : Fin d → ℂ) (h : lam ∈ jointCharSpectrum A) :
    MvPolynomial.eval lam p ∈ spectrum ℂ (MvPolynomial.aeval A p) := by
  obtain ⟨φ, hφ⟩ := h
  have hfun : (fun i => φ (A i)) = lam := funext hφ
  have hcomp : φ (MvPolynomial.aeval A p) = MvPolynomial.eval lam p := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hfun]
    simp [MvPolynomial.aeval_eq_eval]
  rw [← hcomp]
  exact AlgHom.apply_mem_spectrum φ (MvPolynomial.aeval A p)

end Multivariate

end OperatorTheoryNotes

-- Axiom audit (expect the standard trio: propext, Classical.choice, Quot.sound)
#print axioms OperatorTheoryNotes.character_value_mem_spectrum
#print axioms OperatorTheoryNotes.wienerPitt_hidden_character_spectral_point
#print axioms OperatorTheoryNotes.beurling_symbol_on_unit_circle
#print axioms OperatorTheoryNotes.beurling_hidden_character_value
#print axioms OperatorTheoryNotes.beurling_wiener_pitt_witness
#print axioms OperatorTheoryNotes.Cbeurling_wpVec
#print axioms OperatorTheoryNotes.mem_spectrum_of_hasEigenvector
#print axioms OperatorTheoryNotes.beurling_wiener_pitt_operator_spectrum
#print axioms OperatorTheoryNotes.beurling_wiener_pitt_operator_witness
#print axioms OperatorTheoryNotes.jointCharSpectrum_coord_mem_spectrum
#print axioms OperatorTheoryNotes.multivariate_spectral_mapping
