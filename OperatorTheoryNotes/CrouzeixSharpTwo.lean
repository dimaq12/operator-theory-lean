import Mathlib
import OperatorTheoryNotes.CrouzeixPerturbedDilation
import OperatorTheoryNotes.CrouzeixPalenciaGeneral
import OperatorTheoryNotes.CrouzeixPalenciaCorollaries
import OperatorTheoryNotes.WeightedShiftSharpGrowth

/-!
# The numerical range is a `2`-spectral set: bounded operators on any complex Hilbert space

For every bounded operator `A` on a complex Hilbert space `H ≠ 0` and every polynomial `f`,
`‖f(A)‖ ≤ 2 sup_{W(A)} |f|` (`crouzeix_two_bound_hilbert`).

## Attribution

Crouzeix's conjecture (constant `2`) was proved by E. Lorist and F. L. Schwenninger
(*A solution to Crouzeix's conjecture*, arXiv:2608.03841v2) and, independently, by S. Jin
(*The numerical range is a 2-spectral set*, 2026). The proof formalized here is the one of
Lorist–Schwenninger (their Lemma 1 combined with the double-layer potential).

Earlier formalizations: the matrix case in `tadamcz/crouzeix` (T. Adamczewski); the constant `2`
for operators on an arbitrary complete complex Hilbert space in `jinshanmu/CrouzeixConjecture`
(S. Jin; `CrouzeixConjecture.hilbertSpacePolynomialCrouzeix`, also
`closedOperatorNumericalRange_isTwoSpectralSet`; commit f9d5c8d, 16 Aug 2026, without `sorry`);
and the complete (matrix-valued) version on any Hilbert space by OpenAI
(`CrouzeixHilbert.hilbert`, 6 Oct 2026; github.com/openai/math). This file is therefore not the
first formalization for operators. Its contribution is an independent, ultrapower-free proof via
a positive form on polygon edges (`crouzeix_two_bound_hilbert`, for any complete complex Hilbert
space).

## Route

* `norm_le_of_family`, `norm_le_two_of_family`: Lemma 1 of Lorist–Schwenninger (with the factor
  `ρ` of their Remark 2(ii)) for a family of operators `Ψ_n` in place of a dilation
  `V† (Q†)ⁿ V`. The two properties of the dilation used in the proof are replaced by one number
  `U`: a first-order bound and a uniform bound on the vectors `Ψ_{n+1} T x - κ Ψ_n x`. The
  ultrapower is replaced, as in `CrouzeixPerturbedDilation`, by the defect `T† T x - ‖T‖² x` on
  almost norming vectors.
* `norm_le_two_of_kernel`: for a positive operator-valued kernel `P_k(u)` of total mass `2` and
  `Ψ_m = ½ Σ_k ∫ h_k^m P_k` with `|h| ≤ 1`, the number `U` is supplied by the Cauchy–Schwarz
  inequality for the positive form `(w, z) ↦ Σ_k ∫ ⟪z, P_k w⟫` (`norm_sum_integral_inner_le`).
  This replaces the Stinespring dilation `K = L²(∂Ω; H)`, `V = (P/2)^{1/2}` of the original proof.
* `norm_aeval_le_two_polygon_of_le_one`, `norm_aeval_le_two_polygon`: on a convex polygon
  strictly containing `W(A)`, with the double-layer kernel of `CrouzeixPalenciaPolygon`,
  `E_m = 2Ψ_m - (T†)^m` is the conjugate Cauchy transform
  `(2πi)⁻¹ ∮ conj(f(σ))^m (σ - A)⁻¹ dσ`; it commutes with `T = f(A)` and is bounded by the trivial
  contour estimate `L²/(2πδ)`. The contractivity of the Cauchy transform is not needed, and the
  bound on `E_m` does not enter the constant.
* `exists_polygon_of_operator`: circumscribed polygons for an arbitrary bounded operator
  (compactness and convexity of the closure of `W(A)`).
* `crouzeix_two_bound_hilbert`, `crouzeix_two_bound_hilbert_closure`: the main theorem.
* `crouzeixTwoBound_matrix`: matrices, with `2` in place of the constant `1 + √2` of
  `HilbertRangeInsideLpRange.CrouzeixPalenciaBound`.
* `ℓ_p` consequences: `lp_bound_two_of_hilbert_subset`, `hasWBoundFor_two_of_hilbert_subset`,
  `truncShift_hasWBoundFor_two`, `upperOnes_hasWBoundFor_two`,
  `truncShift_growth_two_sided_two` (constant `2 n^{|1/p - 1/2|}`), and for weighted shifts with
  nonnegative weights `weightedShift_hasWBoundFor_two` (constant `2e n^{|1/p - 1/2|}`).

## Not formalized

Rational functions `p(A) q(A)⁻¹` with poles off the closure of `W(A)` (this needs the polygonal
Cauchy formula for rational functions), and the completely bounded version, which does not
follow from this argument (see Lorist–Schwenninger, Section 3(iv)).
-/

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Filter Topology

namespace OperatorTheoryNotes.CrouzeixSharpTwo

open OperatorTheoryNotes.CrouzeixPerturbedDilation

section Family

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The perturbations `E_n = ρ Ψ_n - (T†)ⁿ` of a family of operators `Ψ_n`. In the
dilation setting of Lorist–Schwenninger, `Ψ_n = V† (Q†)ⁿ V`. -/
noncomputable def familyPerturbation (ρ : ℝ) (T : H →L[ℂ] H) (Ψ : ℕ → H →L[ℂ] H) (n : ℕ) :
    H →L[ℂ] H :=
  (ρ : ℂ) • Ψ n - (T†) ^ n

theorem familyPerturbation_apply (ρ : ℝ) (T : H →L[ℂ] H) (Ψ : ℕ → H →L[ℂ] H) (n : ℕ) (x : H) :
    familyPerturbation ρ T Ψ n x = (ρ : ℂ) • Ψ n x - ((T†) ^ n) x := by
  simp [familyPerturbation]

theorem norm_adjoint_pow_le_family {ρ M : ℝ} (hρ : 0 ≤ ρ) {T : H →L[ℂ] H}
    {Ψ : ℕ → H →L[ℂ] H} (hΨ : ∀ n, 1 ≤ n → ∀ y, ‖Ψ n y‖ ≤ ‖y‖)
    (hE : ∀ n, 1 ≤ n → ‖familyPerturbation ρ T Ψ n‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) (y : H) :
    ‖((T†) ^ n) y‖ ≤ (ρ + M) * ‖y‖ := by
  have hrepr : ((T†) ^ n) y = (ρ : ℂ) • Ψ n y - familyPerturbation ρ T Ψ n y := by
    rw [familyPerturbation_apply]; abel
  rw [hrepr]
  have h1 : ‖(ρ : ℂ) • Ψ n y‖ ≤ ρ * ‖y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    gcongr
    exact hΨ n hn y
  have h2 : ‖familyPerturbation ρ T Ψ n y‖ ≤ M * ‖y‖ :=
    (le_opNorm _ _).trans (by gcongr; exact hE n hn)
  calc _ ≤ ‖(ρ : ℂ) • Ψ n y‖ + ‖familyPerturbation ρ T Ψ n y‖ := norm_sub_le _ _
    _ ≤ ρ * ‖y‖ + M * ‖y‖ := add_le_add h1 h2
    _ = (ρ + M) * ‖y‖ := by ring

/-- The estimate for a single unit vector, for a family `Ψ_n` in place of a dilation.
The two properties of `V† (Q†)ⁿ V` used by Lorist–Schwenninger are replaced by hypotheses on
one number `U ≥ 0`: the first-order bound `hU1` and the uniform bound `hU2` on the vectors
`Ψ_{n+1} T x - κ Ψ_n x` (for a dilation, `U = ‖Q† V T x - κ V x‖`). -/
theorem key_inequality_family {ρ M : ℝ} (hρ : 0 < ρ) {T : H →L[ℂ] H} {Ψ : ℕ → H →L[ℂ] H}
    (hΨ : ∀ n, 1 ≤ n → ∀ y, ‖Ψ n y‖ ≤ ‖y‖)
    (hE : ∀ n, 1 ≤ n → ‖familyPerturbation ρ T Ψ n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → familyPerturbation ρ T Ψ n * T = T * familyPerturbation ρ T Ψ n)
    {κ : ℝ} (hκ : 1 < κ) (hρκ : ρ / 2 ≤ (κ - 1) ^ 2) {x : H} (hx : ‖x‖ = 1) {U : ℝ}
    (hU1 : U ^ 2 ≤ ‖T x‖ ^ 2 + κ ^ 2 - 2 * κ * (⟪Ψ 1 (T x), x⟫).re)
    (hU2 : ∀ n, 1 ≤ n → ∀ a : H, ‖⟪Ψ (n + 1) (T x) - (κ : ℂ) • Ψ n x, a⟫‖ ≤ U * ‖a‖) :
    0 ≤ (κ - 1) * (ρ * κ ^ 2 + ρ * ‖T x‖ ^ 2 - 2 * κ * ‖T x‖ ^ 2)
      + 2 * κ * (ρ + M) ^ 2 * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ := by
  set E := familyPerturbation ρ T Ψ with hEdef
  set MT := ρ + M with hMT
  set r := (T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x with hr
  set m : ℕ → ℝ := fun n => (⟪E n x, ((T†) ^ n) x⟫).re with hm
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 0 < κ - 1 := by linarith
  have hpow := fun {n : ℕ} (hn : 1 ≤ n) (y : H) =>
    norm_adjoint_pow_le_family (le_of_lt hρ) hΨ hE hn y
  have hmB : ∀ n, 1 ≤ n → |m n| ≤ M * MT := by
    intro n hn
    have e1 : ‖E n x‖ ≤ M := (le_opNorm _ _).trans (by rw [hx, mul_one]; exact hE n hn)
    have e2 : ‖((T†) ^ n) x‖ ≤ MT := by simpa [hx] using hpow hn x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hE n hn)
    calc |m n| ≤ ‖⟪E n x, ((T†) ^ n) x⟫‖ := Complex.abs_re_le_norm _
      _ ≤ ‖E n x‖ * ‖((T†) ^ n) x‖ := norm_inner_le_norm _ _
      _ ≤ M * MT := mul_le_mul e1 e2 (norm_nonneg _) hM0
  have hshift : ∀ n, m (n + 1) = (⟪E (n + 1) (T x), ((T†) ^ n) x⟫).re := by
    intro n
    simp only [hm]
    rw [pow_succ', mul_apply_eq_comp, adjoint_inner_right]
    have := congrArg (fun A : H →L[ℂ] H => A x) (hc (n + 1) (by omega))
    simp only [mul_apply_eq_comp] at this
    rw [this]
  have hvec : ∀ n, (κ : ℂ) • E n x - E (n + 1) (T x) =
      ((κ ^ 2 - κ : ℝ) : ℂ) • ((T†) ^ n) x
        - (ρ : ℂ) • (Ψ (n + 1) (T x) - (κ : ℂ) • Ψ n x) + ((T†) ^ n) r := by
    intro n
    have hT1 : ((T†) ^ (n + 1)) (T x) = ((T†) ^ n) (r + ((κ ^ 2 : ℝ) : ℂ) • x) := by
      rw [pow_succ, mul_apply_eq_comp, hr, sub_add_cancel]
    simp only [hEdef, familyPerturbation_apply, hT1, map_add, map_smul]
    push_cast
    module
  set R := ‖r‖ with hRdef
  set c := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) + MT ^ 2 * R with hcdef
  have hstep : ∀ n, 1 ≤ n → -c ≤ κ * m n - m (n + 1) := by
    intro n hn
    set a := ((T†) ^ n) x with ha
    set b := Ψ (n + 1) (T x) - (κ : ℂ) • Ψ n x with hb
    have hid : κ * m n - m (n + 1) =
        (κ ^ 2 - κ) * ‖a‖ ^ 2 - ρ * (⟪b, a⟫).re + (⟪((T†) ^ n) r, a⟫).re := by
      rw [hshift n]
      simp only [hm]
      have h1 : κ * (⟪E n x, a⟫).re - (⟪E (n + 1) (T x), a⟫).re =
          (⟪(κ : ℂ) • E n x - E (n + 1) (T x), a⟫).re := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.re_ofReal_mul]
      rw [h1, hvec n, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have : RCLike.re ⟪a, a⟫ = ‖a‖ ^ 2 := inner_self_eq_norm_sq _
      simp only [RCLike.re_to_complex] at this
      rw [this]
    have ha_le : ‖a‖ ≤ MT := by simpa [hx] using hpow hn x
    have hba : (⟪b, a⟫).re ≤ U * ‖a‖ := (Complex.re_le_norm _).trans (hU2 n hn a)
    have hra : -(MT ^ 2 * R) ≤ (⟪((T†) ^ n) r, a⟫).re := by
      have h1 : |(⟪((T†) ^ n) r, a⟫).re| ≤ ‖((T†) ^ n) r‖ * ‖a‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖((T†) ^ n) r‖ * ‖a‖ ≤ (MT * R) * MT := by
        gcongr
        · exact (norm_nonneg _).trans (hpow hn r)
        · exact hpow hn r
      have h3 := neg_abs_le (⟪((T†) ^ n) r, a⟫).re
      nlinarith
    have hα : 0 < κ * (κ - 1) := mul_pos hκ0 hκ1
    have hsq : ρ * U * ‖a‖ - (κ ^ 2 - κ) * ‖a‖ ^ 2 ≤ ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * (κ * (κ - 1)) * ‖a‖ - ρ * U)]
    have hρba : ρ * (⟪b, a⟫).re ≤ ρ * U * ‖a‖ := by nlinarith
    rw [hid, hcdef]
    linarith
  have htel := telescoping_lower_bound m hκ hmB hstep
  have hm1 : m 1 = (⟪E 1 (T x), x⟫).re := by
    have := hshift 0
    simpa using this
  -- first-order estimate
  set s := ‖T x‖ ^ 2 with hs
  have hm1' : m 1 = ρ * (⟪Ψ 1 (T x), x⟫).re - s := by
    rw [hm1, hEdef, familyPerturbation_apply, pow_one, inner_sub_left, inner_smul_left,
      adjoint_inner_left T, Complex.sub_re, Complex.conj_ofReal, Complex.re_ofReal_mul]
    have : RCLike.re ⟪T x, T x⟫ = ‖T x‖ ^ 2 := inner_self_eq_norm_sq _
    simp only [RCLike.re_to_complex] at this
    rw [this]
  have hfo : ρ * U ^ 2 ≤ ρ * s + ρ * κ ^ 2 - 2 * κ * (m 1 + s) := by
    rw [hm1']
    have := mul_le_mul_of_nonneg_left hU1 hρ.le
    nlinarith
  have hR0 : 0 ≤ R := norm_nonneg _
  set cU := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) with hcUdef
  have h2 : -c ≤ (κ - 1) * m 1 := by
    have := htel
    rw [div_le_iff₀ hκ1] at this
    linarith
  have ha : (κ - 1) * (ρ * U ^ 2) ≤ (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m 1 + s)) :=
    mul_le_mul_of_nonneg_left hfo hκ1.le
  have hb : 2 * κ * (-c) ≤ 2 * κ * ((κ - 1) * m 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hexp : (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m 1 + s)) =
      (κ - 1) * (ρ * κ ^ 2 + ρ * s - 2 * κ * s) - 2 * κ * ((κ - 1) * m 1) := by ring
  have hcexp : 2 * κ * (-c) = -(2 * κ * cU) - 2 * κ * MT ^ 2 * R := by
    rw [hcdef]; ring
  have h4 : 2 * κ * cU ≤ (κ - 1) * (ρ * U ^ 2) := by
    have e : 2 * κ * cU = ρ ^ 2 * U ^ 2 / (2 * (κ - 1)) := by
      rw [hcUdef]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have hle := mul_le_mul_of_nonneg_right (show ρ ≤ 2 * (κ - 1) ^ 2 by linarith)
      (show 0 ≤ ρ * U ^ 2 by positivity)
    have e1 : ρ ^ 2 * U ^ 2 = ρ * (ρ * U ^ 2) := by ring
    have e2 : (κ - 1) * (ρ * U ^ 2) * (2 * (κ - 1)) = 2 * (κ - 1) ^ 2 * (ρ * U ^ 2) := by ring
    linarith
  linarith

/-- **Lemma 1 of Lorist–Schwenninger for a family** (general factor `ρ > 0`, cf. their
Remark 2(ii)): if `‖Ψ_n‖ ≤ 1`, the perturbations `E_n = ρ Ψ_n - (T†)ⁿ` are uniformly bounded and
commute with `T`, and for every unit vector `x` and every `κ ≥ 0` there is `U ≥ 0` with the
first-order bound and the uniform bound on `Ψ_{n+1} T x - κ Ψ_n x`, then
`‖T‖ ≤ max ρ (1 + √(ρ / 2))`. No ultrapower is used. -/
theorem norm_le_of_family {ρ : ℝ} (hρ : 0 < ρ) {T : H →L[ℂ] H} {Ψ : ℕ → H →L[ℂ] H}
    (hΨ : ∀ n, 1 ≤ n → ∀ y, ‖Ψ n y‖ ≤ ‖y‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖familyPerturbation ρ T Ψ n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → familyPerturbation ρ T Ψ n * T = T * familyPerturbation ρ T Ψ n)
    (hU : ∀ κ : ℝ, 0 ≤ κ → ∀ x : H, ‖x‖ = 1 → ∃ U : ℝ, 0 ≤ U ∧
      U ^ 2 ≤ ‖T x‖ ^ 2 + κ ^ 2 - 2 * κ * (⟪Ψ 1 (T x), x⟫).re ∧
      ∀ n, 1 ≤ n → ∀ a : H, ‖⟪Ψ (n + 1) (T x) - (κ : ℂ) • Ψ n x, a⟫‖ ≤ U * ‖a‖) :
    ‖T‖ ≤ max ρ (1 + Real.sqrt (ρ / 2)) := by
  obtain ⟨M, hE⟩ := hbdd
  by_contra hcon
  push Not at hcon
  set κ := ‖T‖ with hκdef
  have hκρ : ρ < κ := lt_of_le_of_lt (le_max_left _ _) hcon
  have hκs : 1 + Real.sqrt (ρ / 2) < κ := lt_of_le_of_lt (le_max_right _ _) hcon
  have hsq0 : 0 ≤ Real.sqrt (ρ / 2) := Real.sqrt_nonneg _
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hρκ : ρ / 2 ≤ (κ - 1) ^ 2 := by
    have h1 : Real.sqrt (ρ / 2) ^ 2 = ρ / 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (ρ / 2) ≤ κ - 1 := by linarith
    nlinarith
  set C := 2 * κ * (ρ + M) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set g : ℝ → ℝ := fun ε => (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ))
    + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) with hg
  have hg0 : g 0 < 0 := by
    simp only [hg, sub_zero, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    have : (κ - 1) * (ρ * κ ^ 2 + κ ^ 2 * (ρ - 2 * κ)) = 2 * (κ - 1) * κ ^ 2 * (ρ - κ) := by ring
    rw [this]
    have : 0 < 2 * (κ - 1) * κ ^ 2 := by positivity
    nlinarith
  have hgc : ContinuousAt g 0 := by
    simp only [hg]
    fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε < 0 ∧ ε < κ) ∧ ε ∈ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < 0 := hgc.eventually (gt_mem_nhds hg0)
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < κ := gt_mem_nhds hκ0
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨ε, ⟨hgε, hεκ⟩, hε0'⟩ := hev.exists
  have hε0 : 0 < ε := hε0'
  obtain ⟨x, hx, hTx⟩ := exists_unit_lt_norm_apply T (r := κ - ε) (by linarith) (by linarith)
  obtain ⟨U, hU0, hU1, hU2⟩ := hU κ hκ0.le x hx
  have hkey := key_inequality_family hρ hΨ hE hc hκ1 hρκ hx hU1 hU2
  set s := ‖T x‖ ^ 2 with hs
  have hTxle : ‖T x‖ ≤ κ := by
    have := T.le_opNorm x
    rw [hx, mul_one] at this
    exact this
  have hs_lo : (κ - ε) ^ 2 ≤ s := pow_le_pow_left₀ (by linarith) hTx.le 2
  have hs_hi : s ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTxle 2
  have hr := norm_defect_sq_le (le_refl κ) hx (T := T)
  have hD0 : 0 ≤ κ ^ 2 - (κ - ε) ^ 2 := by nlinarith
  have hR : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤ κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2) := by
    have hsq : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤
        (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0]
      calc _ ≤ κ ^ 2 * (κ ^ 2 - s) := hr
        _ ≤ κ ^ 2 * (κ ^ 2 - (κ - ε) ^ 2) := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have h1 : (κ - 1) * (ρ * κ ^ 2 + ρ * s - 2 * κ * s) ≤
      (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h2 : C * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤
      C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) := mul_le_mul_of_nonneg_left hR hC0
  have : g ε = (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ))
      + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) := rfl
  linarith

/-- The case `ρ = 2`: `‖T‖ ≤ 2`. -/
theorem norm_le_two_of_family {T : H →L[ℂ] H} {Ψ : ℕ → H →L[ℂ] H}
    (hΨ : ∀ n, 1 ≤ n → ∀ y, ‖Ψ n y‖ ≤ ‖y‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖familyPerturbation 2 T Ψ n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → familyPerturbation 2 T Ψ n * T = T * familyPerturbation 2 T Ψ n)
    (hU : ∀ κ : ℝ, 0 ≤ κ → ∀ x : H, ‖x‖ = 1 → ∃ U : ℝ, 0 ≤ U ∧
      U ^ 2 ≤ ‖T x‖ ^ 2 + κ ^ 2 - 2 * κ * (⟪Ψ 1 (T x), x⟫).re ∧
      ∀ n, 1 ≤ n → ∀ a : H, ‖⟪Ψ (n + 1) (T x) - (κ : ℂ) • Ψ n x, a⟫‖ ≤ U * ‖a‖) :
    ‖T‖ ≤ 2 := by
  have h := norm_le_of_family (by norm_num) hΨ hbdd hc hU
  have : Real.sqrt (2 / 2) = 1 := by norm_num
  rw [this] at h
  norm_num at h
  exact h

end Family

/-! ### Positive operator-valued kernels -/

section Kernel

open Finset Set RCLike OperatorTheoryNotes.CrouzeixPalenciaPolygon

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Ψ_m = ½ Σ_k ∫₀¹ h_k(u)^m P_k(u) du`. For the double-layer kernel on a polygon and
`h = conj f` on the boundary this is `Φ(f^m)⋆` in the notation of Lorist–Schwenninger. -/
noncomputable def kernelPsi (P : ℕ → ℝ → H →L[ℂ] H) (N : ℕ) (h : ℕ → ℝ → ℂ) (m : ℕ) :
    H →L[ℂ] H :=
  (1 / 2 : ℂ) • ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, h k u ^ m • P k u

/-- Hypotheses on a positive kernel `P` of total mass `2` and a boundary function `|h| ≤ 1`. -/
structure KernelData (P : ℕ → ℝ → H →L[ℂ] H) (N : ℕ) (h : ℕ → ℝ → ℂ) : Prop where
  cont : ∀ k < N, ContinuousOn (P k) (Icc 0 1)
  pos : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, (P k u).IsPositive
  mass : ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, P k u = (2 : ℂ) • (1 : H →L[ℂ] H)
  hcont : ∀ k < N, ContinuousOn (h k) (Icc 0 1)
  hle : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, ‖h k u‖ ≤ 1

variable {P : ℕ → ℝ → H →L[ℂ] H} {N : ℕ} {h : ℕ → ℝ → ℂ}

theorem inner_sum_integral_apply (hPc : ∀ k < N, ContinuousOn (P k) (Icc 0 1))
    {g : ℕ → ℝ → ℂ} (hg : ∀ k < N, ContinuousOn (g k) (Icc 0 1)) (y z : H) :
    ⟪y, (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, g k u • P k u) z⟫_ℂ
      = ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, g k u * ⟪y, P k u z⟫_ℂ := by
  simp only [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_intervalIntegral_apply (G := fun u => g k u • P k u)
    ((hg k (mem_range.mp hk)).smul (hPc k (mem_range.mp hk)))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [smul_apply, inner_smul_right]

theorem sum_integral_re (hPc : ∀ k < N, ContinuousOn (P k) (Icc 0 1))
    {g : ℕ → ℝ → ℂ} (hg : ∀ k < N, ContinuousOn (g k) (Icc 0 1)) (y z : H) :
    ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re (g k u * ⟪y, P k u z⟫_ℂ)
      = re ⟪y, (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, g k u • P k u) z⟫_ℂ := by
  rw [inner_sum_integral_apply hPc hg, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hc : ContinuousOn (fun u => g k u * ⟪y, P k u z⟫_ℂ) (Icc 0 1) :=
    (hg k (mem_range.mp hk)).mul
      (continuousOn_const.inner ((hPc k (mem_range.mp hk)).clm_apply continuousOn_const))
  exact (RCLike.reCLM.intervalIntegral_comp_comm (intervalIntegrable_of_continuousOn hc))

theorem sum_integral_re_one (hD : KernelData P N h) (y z : H) :
    ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪y, P k u z⟫_ℂ = 2 * re ⟪y, z⟫_ℂ := by
  have := sum_integral_re (g := fun _ _ => (1 : ℂ)) hD.cont (fun _ _ => continuousOn_const) y z
  simp only [one_mul, one_smul, hD.mass] at this
  rw [this, smul_apply, one_apply_eq_self, inner_smul_right]
  simp

omit [CompleteSpace H] in
theorem re_inner_kernel_nonneg (hD : KernelData P N h) {k : ℕ} (hk : k < N) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (x : H) : 0 ≤ re ⟪x, P k u x⟫_ℂ := by
  have := (hD.pos k hk u hu).re_inner_nonneg_left x
  rwa [← inner_conj_symm, RCLike.conj_re] at this

theorem norm_kernelPsi_apply_le (hD : KernelData P N h) (m : ℕ) (y : H) :
    ‖kernelPsi P N h m y‖ ≤ ‖y‖ := by
  have hb := norm_sum_integral_smul_le (n := N) P (fun k u => h k u ^ m) zero_le_one hD.cont
    (fun k hk => (hD.hcont k hk).pow m) hD.pos
    (fun k hk u hu => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hD.hle k hk u hu))
  rw [hD.mass, one_mul] at hb
  have h2 : ‖(2 : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 2 := by
    rw [norm_smul]
    have : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
    have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2']; linarith
  have hop : ‖kernelPsi P N h m‖ ≤ 1 := by
    rw [kernelPsi, norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    linarith [hb.trans h2]
  calc _ ≤ ‖kernelPsi P N h m‖ * ‖y‖ := le_opNorm _ _
    _ ≤ 1 * ‖y‖ := by gcongr
    _ = ‖y‖ := one_mul _

/-- Cauchy–Schwarz for the positive form `(w, z) ↦ Σ_k ∫ ⟪z, P w⟫`, in the arithmetic–geometric
form with a free parameter `l > 0`, with a bounded scalar weight `c`. -/
theorem norm_sum_integral_inner_le (hD : KernelData P N h) {c : ℕ → ℝ → ℂ}
    (hcc : ∀ k < N, ContinuousOn (c k) (Icc 0 1))
    (hc1 : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, ‖c k u‖ ≤ 1)
    {w : ℕ → ℝ → H} (hw : ∀ k < N, ContinuousOn (w k) (Icc 0 1)) (a : H) {l : ℝ} (hl : 0 < l) :
    ‖∑ k ∈ range N, ∫ u in (0 : ℝ)..1, c k u * ⟪a, P k u (w k u)⟫_ℂ‖
      ≤ (l * (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪w k u, P k u (w k u)⟫_ℂ)
        + l⁻¹ * (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪a, P k u a⟫_ℂ)) / 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := mem_range.mp hk
  have hPc := hD.cont k hk'
  have hc1' : ContinuousOn (fun u => c k u * ⟪a, P k u (w k u)⟫_ℂ) (Icc 0 1) :=
    (hcc k hk').mul (continuousOn_const.inner (hPc.clm_apply (hw k hk')))
  have hca : ContinuousOn (fun u => re ⟪w k u, P k u (w k u)⟫_ℂ) (Icc 0 1) :=
    RCLike.continuous_re.comp_continuousOn ((hw k hk').inner (hPc.clm_apply (hw k hk')))
  have hcb : ContinuousOn (fun u => re ⟪a, P k u a⟫_ℂ) (Icc 0 1) :=
    RCLike.continuous_re.comp_continuousOn
      (continuousOn_const.inner (hPc.clm_apply continuousOn_const))
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (f := fun u => l * re ⟪w k u, P k u (w k u)⟫_ℂ)
      (g := fun u => l⁻¹ * re ⟪a, P k u a⟫_ℂ)
      (intervalIntegrable_of_continuousOn (continuousOn_const.mul hca))
      (intervalIntegrable_of_continuousOn (continuousOn_const.mul hcb)),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_of_continuousOn hc1'.norm)
    (intervalIntegrable_of_continuousOn
      (((continuousOn_const.mul hca).add (continuousOn_const.mul hcb)).div_const _))
    fun u hu => ?_
  rw [norm_mul]
  have ha := re_inner_kernel_nonneg hD hk' hu (w k u)
  have hb := re_inner_kernel_nonneg hD hk' hu a
  have hcs : ‖⟪a, P k u (w k u)⟫_ℂ‖ ^ 2
      ≤ re ⟪w k u, P k u (w k u)⟫_ℂ * re ⟪a, P k u a⟫_ℂ := by
    have h := OperatorTheoryNotes.CrouzeixPalenciaTheorem.norm_inner_sq_le_of_isPositive
      (hD.pos k hk' u hu) (w k u) a
    rw [← inner_conj_symm, RCLike.norm_conj]
    have e1 : re ⟪(P k u) (w k u), w k u⟫_ℂ = re ⟪w k u, P k u (w k u)⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]
    have e2 : re ⟪(P k u) a, a⟫_ℂ = re ⟪a, P k u a⟫_ℂ := by
      rw [← inner_conj_symm, RCLike.conj_re]
    rwa [e1, e2] at h
  have hamgm := le_amgm ha hb hl (norm_nonneg _) hcs
  calc ‖c k u‖ * ‖⟪a, P k u (w k u)⟫_ℂ‖ ≤ 1 * ‖⟪a, P k u (w k u)⟫_ℂ‖ := by
        gcongr; exact hc1 k hk' u hu
    _ ≤ _ := by rw [one_mul]; exact hamgm

/-- Optimising the parameter `l` in an arithmetic–geometric estimate. -/
theorem le_sqrt_mul_sqrt_of_forall {z X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ l : ℝ, 0 < l → z ≤ (l * X + l⁻¹ * Y) / 2) : z ≤ Real.sqrt X * Real.sqrt Y := by
  set a := Real.sqrt X
  set b := Real.sqrt Y
  have ha : a ^ 2 = X := Real.sq_sqrt hX
  have hb : b ^ 2 = Y := Real.sq_sqrt hY
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le ha0 with ha' | ha'
  · -- `X = 0`
    have hX0 : X = 0 := by rw [← ha, ← ha']; ring
    rw [← ha', zero_mul]
    by_contra hz
    push Not at hz
    have := h ((Y + 1) / z) (by positivity)
    rw [hX0, mul_zero, zero_add, inv_div] at this
    have e : z / (Y + 1) * Y / 2 < z := by
      rw [div_lt_iff₀ two_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases eq_or_lt_of_le hb0 with hb' | hb'
  · have hY0 : Y = 0 := by rw [← hb, ← hb']; ring
    rw [← hb', mul_zero]
    by_contra hz
    push Not at hz
    have := h (z / (X + 1)) (by positivity)
    rw [hY0, mul_zero, add_zero] at this
    have e : z / (X + 1) * X / 2 < z := by
      rw [div_lt_iff₀ two_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have := h (b / a) (by positivity)
  have e : (b / a * X + (b / a)⁻¹ * Y) / 2 = a * b := by
    rw [← ha, ← hb, inv_div]; field_simp; ring
  linarith

/-- **Lemma 1 of Lorist–Schwenninger with a positive kernel in place of a dilation.**
Let `P_k(u) ⪰ 0` be continuous with `Σ_k ∫ P_k = 2`, `|h| ≤ 1`, and
`Ψ_m = ½ Σ_k ∫ h_k^m P_k`. If `E_m = 2 Ψ_m - (T†)^m` (`m ≥ 1`) are uniformly bounded and commute
with `T`, then `‖T‖ ≤ 2`. The positive form `Σ_k ∫ ⟪z, P_k w⟫` replaces the Stinespring
dilation `K = L²(∂Ω; H)` of the original proof. -/
theorem norm_le_two_of_kernel (hD : KernelData P N h) {T : H →L[ℂ] H}
    (hbdd : ∃ M, ∀ m, 1 ≤ m → ‖familyPerturbation 2 T (kernelPsi P N h) m‖ ≤ M)
    (hc : ∀ m, 1 ≤ m → familyPerturbation 2 T (kernelPsi P N h) m * T
      = T * familyPerturbation 2 T (kernelPsi P N h) m) :
    ‖T‖ ≤ 2 := by
  refine norm_le_two_of_family (fun m _ y => norm_kernelPsi_apply_le hD m y) hbdd hc ?_
  intro κ hκ x hx
  have hPc := hD.cont
  set w : ℕ → ℝ → H := fun k u => h k u • T x - (κ : ℂ) • x with hw
  have hwc : ∀ k < N, ContinuousOn (w k) (Icc 0 1) := fun k hk =>
    ((hD.hcont k hk).smul continuousOn_const).sub continuousOn_const
  set J := ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪w k u, P k u (w k u)⟫_ℂ with hJ
  have hJ0 : 0 ≤ J := by
    refine Finset.sum_nonneg fun k hk => intervalIntegral.integral_nonneg zero_le_one
      fun u hu => re_inner_kernel_nonneg hD (mem_range.mp hk) hu _
  -- inner products with `Ψ_m`
  have hPsi : ∀ m (y z : H), ⟪y, kernelPsi P N h m z⟫_ℂ
      = (1 / 2 : ℂ) * ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, h k u ^ m * ⟪y, P k u z⟫_ℂ := by
    intro m y z
    rw [kernelPsi, smul_apply, inner_smul_right,
      inner_sum_integral_apply (g := fun k u => h k u ^ m) hPc
        (fun k hk => (hD.hcont k hk).pow m)]
  refine ⟨Real.sqrt (J / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · -- first-order bound
    rw [Real.sq_sqrt (by positivity)]
    set Tx := T x
    have hpt : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, re ⟪w k u, P k u (w k u)⟫_ℂ
        ≤ re ⟪Tx, P k u Tx⟫_ℂ - 2 * κ * re (h k u * ⟪x, P k u Tx⟫_ℂ)
          + κ ^ 2 * re ⟪x, P k u x⟫_ℂ := by
      intro k hk u hu
      have hsa : ⟪Tx, P k u x⟫_ℂ = conj ⟪x, P k u Tx⟫_ℂ := by
        rw [inner_conj_symm]
        exact ((isSelfAdjoint_iff_isSymmetric.mp (hD.pos k hk u hu).isSelfAdjoint) Tx x).symm
      have e : ⟪w k u, P k u (w k u)⟫_ℂ = (conj (h k u) * h k u) * ⟪Tx, P k u Tx⟫_ℂ
          - (κ : ℂ) * conj (h k u * ⟪x, P k u Tx⟫_ℂ) - (κ : ℂ) * (h k u * ⟪x, P k u Tx⟫_ℂ)
          + ((κ ^ 2 : ℝ) : ℂ) * ⟪x, P k u x⟫_ℂ := by
        simp only [hw, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, hsa, map_mul]
        push_cast; ring
      have hh : conj (h k u) * h k u = ((‖h k u‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e, hh]
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_re,
        RCLike.re_to_complex]
      have h1 : ‖h k u‖ ^ 2 ≤ 1 := by
        have := hD.hle k hk u hu
        nlinarith [norm_nonneg (h k u)]
      have h2 := re_inner_kernel_nonneg hD hk hu Tx
      rw [RCLike.re_to_complex] at h2
      nlinarith
    have hint : J ≤ ∑ k ∈ range N, ∫ u in (0 : ℝ)..1,
        (re ⟪Tx, P k u Tx⟫_ℂ - 2 * κ * re (h k u * ⟪x, P k u Tx⟫_ℂ)
          + κ ^ 2 * re ⟪x, P k u x⟫_ℂ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      have c1 : ContinuousOn (fun u => re ⟪Tx, P k u Tx⟫_ℂ) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      have c2 : ContinuousOn (fun u => re (h k u * ⟪x, P k u Tx⟫_ℂ)) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn ((hD.hcont k hk').mul
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const)))
      have c3 : ContinuousOn (fun u => re ⟪x, P k u x⟫_ℂ) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      have c0 : ContinuousOn (fun u => re ⟪w k u, P k u (w k u)⟫_ℂ) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn ((hwc k hk').inner
          ((hPc k hk').clm_apply (hwc k hk')))
      exact intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_of_continuousOn c0)
        (intervalIntegrable_of_continuousOn
          ((c1.sub (continuousOn_const.mul c2)).add (continuousOn_const.mul c3)))
        (hpt k hk')
    have hsplit : ∑ k ∈ range N, ∫ u in (0 : ℝ)..1,
        (re ⟪Tx, P k u Tx⟫_ℂ - 2 * κ * re (h k u * ⟪x, P k u Tx⟫_ℂ)
          + κ ^ 2 * re ⟪x, P k u x⟫_ℂ)
        = (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪Tx, P k u Tx⟫_ℂ)
          - 2 * κ * (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re (h k u * ⟪x, P k u Tx⟫_ℂ))
          + κ ^ 2 * (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re ⟪x, P k u x⟫_ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have c1 : ContinuousOn (fun u => re ⟪Tx, P k u Tx⟫_ℂ) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      have c2 : ContinuousOn (fun u => re (h k u * ⟪x, P k u Tx⟫_ℂ)) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn ((hD.hcont k hk').mul
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const)))
      have c3 : ContinuousOn (fun u => re ⟪x, P k u x⟫_ℂ) (Icc 0 1) :=
        RCLike.continuous_re.comp_continuousOn
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      rw [intervalIntegral.integral_add
          (f := fun u => re ⟪Tx, P k u Tx⟫_ℂ - 2 * κ * re (h k u * ⟪x, P k u Tx⟫_ℂ))
          (g := fun u => κ ^ 2 * re ⟪x, P k u x⟫_ℂ)
          (intervalIntegrable_of_continuousOn (c1.sub (continuousOn_const.mul c2)))
          (intervalIntegrable_of_continuousOn (continuousOn_const.mul c3)),
        intervalIntegral.integral_sub (f := fun u => re ⟪Tx, P k u Tx⟫_ℂ)
          (g := fun u => 2 * κ * re (h k u * ⟪x, P k u Tx⟫_ℂ))
          (intervalIntegrable_of_continuousOn c1)
          (intervalIntegrable_of_continuousOn (continuousOn_const.mul c2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e1 := sum_integral_re_one hD Tx Tx
    have e3 := sum_integral_re_one hD x x
    have e2 : ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, re (h k u * ⟪x, P k u Tx⟫_ℂ)
        = 2 * (⟪kernelPsi P N h 1 Tx, x⟫_ℂ).re := by
      rw [sum_integral_re hPc hD.hcont x Tx, ← inner_conj_symm (kernelPsi P N h 1 Tx) x,
        Complex.conj_re, kernelPsi, smul_apply, inner_smul_right]
      simp only [pow_one, RCLike.re_to_complex, Complex.mul_re]
      norm_num
      simp only [inner_sum, Complex.re_sum]
      ring
    have q1 : re ⟪Tx, Tx⟫_ℂ = ‖Tx‖ ^ 2 := inner_self_eq_norm_sq Tx
    have q3 : re ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq x, hx]; norm_num
    rw [e1, q1] at hsplit
    rw [e3, q3, e2] at hsplit
    linarith
  · intro m _ a
    rw [← norm_inner_symm]
    have hW : ∑ k ∈ range N, ∫ u in (0 : ℝ)..1, h k u ^ m * ⟪a, P k u (w k u)⟫_ℂ
        = (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, h k u ^ (m + 1) * ⟪a, P k u (T x)⟫_ℂ)
          - (κ : ℂ) * (∑ k ∈ range N, ∫ u in (0 : ℝ)..1, h k u ^ m * ⟪a, P k u x⟫_ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have c1 : ContinuousOn (fun u => h k u ^ (m + 1) * ⟪a, P k u (T x)⟫_ℂ) (Icc 0 1) :=
        ((hD.hcont k hk').pow _).mul
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      have c2 : ContinuousOn (fun u => h k u ^ m * ⟪a, P k u x⟫_ℂ) (Icc 0 1) :=
        ((hD.hcont k hk').pow _).mul
          (continuousOn_const.inner ((hPc k hk').clm_apply continuousOn_const))
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (f := fun u => h k u ^ (m + 1) * ⟪a, P k u (T x)⟫_ℂ)
        (g := fun u => (κ : ℂ) * (h k u ^ m * ⟪a, P k u x⟫_ℂ))
        (intervalIntegrable_of_continuousOn c1)
        (intervalIntegrable_of_continuousOn (continuousOn_const.mul c2))]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hw, map_sub, map_smul, inner_sub_right, inner_smul_right]
      ring
    have hb : ⟪a, kernelPsi P N h (m + 1) (T x) - (κ : ℂ) • kernelPsi P N h m x⟫_ℂ
        = (1 / 2 : ℂ) * ∑ k ∈ range N, ∫ u in (0 : ℝ)..1,
            h k u ^ m * ⟪a, P k u (w k u)⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, hPsi, hPsi, hW]
      ring
    have hcm : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, ‖h k u ^ m‖ ≤ 1 := fun k hk u hu => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hD.hle k hk u hu)
    have ha2 := sum_integral_re_one hD a a
    rw [inner_self_eq_norm_sq a] at ha2
    have key : ∀ l : ℝ, 0 < l → ‖⟪a, kernelPsi P N h (m + 1) (T x)
        - (κ : ℂ) • kernelPsi P N h m x⟫_ℂ‖ ≤ (l * (J / 2) + l⁻¹ * ‖a‖ ^ 2) / 2 := by
      intro l hl
      have h1 := norm_sum_integral_inner_le hD (c := fun k u => h k u ^ m)
        (fun k hk => (hD.hcont k hk).pow m) hcm hwc a hl
      rw [ha2] at h1
      rw [hb, norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      have e : (l * (J / 2) + l⁻¹ * ‖a‖ ^ 2) / 2
          = 1 / 2 * ((l * J + l⁻¹ * (2 * ‖a‖ ^ 2)) / 2) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have := le_sqrt_mul_sqrt_of_forall (by positivity) (by positivity) key
    rwa [Real.sqrt_sq (norm_nonneg a)] at this

end Kernel

/-! ### Convex polygons strictly containing the numerical range -/

section Polygon

open Finset Set Polynomial RCLike OperatorTheoryNotes.CrouzeixPalenciaPolygon
  OperatorTheoryNotes.CrouzeixPalenciaGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v : ℕ → ℂ} {n : ℕ}

theorem contour_mul_right (X : H →L[ℂ] H) {Φ : ℂ → H →L[ℂ] H} (hΦ : EdgeCont v n Φ) :
    contour v n (fun σ => Φ σ * X) = contour v n Φ * X := by
  simp only [contour, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp_rw [← smul_mul_assoc]
  exact ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip X).intervalIntegral_comp_comm
    (hΦ.intervalIntegrable (mem_range.mp hk))

omit [CompleteSpace H] in
theorem commute_aeval_of_commute {X A : H →L[ℂ] H} (h : Commute X A) (f : ℂ[X]) :
    Commute X (aeval A f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | monomial m a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a X).symm.mul_right (h.pow_right m)

omit [CompleteSpace H] in
theorem commute_res {A : H →L[ℂ] H} {σ : ℂ} (hU : IsUnit (σ • (1 : H →L[ℂ] H) - A)) :
    Commute (res A σ) A := by
  obtain ⟨u, hu⟩ := hU
  rw [res, ← hu, Ring.inverse_unit]
  have : Commute (u : H →L[ℂ] H) A := by
    rw [hu]
    exact ((Commute.one_left A).smul_left σ).sub_left (Commute.refl A)
  exact this.units_inv_left

/-- **The constant `2` on a convex polygon, normalised form.** If `W(A)` lies strictly inside a
convex polygon `Ω` and `|f| ≤ 1` on `∂Ω`, then `‖f(A)‖ ≤ 2`. -/
theorem norm_aeval_le_two_polygon_of_le_one {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ}
    (hP : ConvexPolygonData v n p δ) (hA : Sep A v n δ) (f : ℂ[X])
    (hf : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ 1) :
    ‖aeval A f‖ ≤ 2 := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hd := hP.distinct
  have hδ := hP.pos
  have hp := hP.center
  set h : ℕ → ℝ → ℂ := fun k u => conj (f.eval (edgePt v k u)) with hh
  have hkc : ∀ k < n, ContinuousOn (kern A v k) (Icc 0 1) := by
    intro k hk
    have hR := continuousOn_res_edge hδ hd hA hk
    have h1 : ContinuousOn (fun u => kap v k • res A (edgePt v k u)) (Icc 0 1) :=
      hR.const_smul (kap v k)
    exact h1.add h1.star
  have hmass : ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, kern A v k u
      = (2 : ℂ) • (1 : H →L[ℂ] H) := by
    have h1 := sum_integral_kern hδ hpol hd hA hp (H := H) (A := A) 1
    simp only [eval_one, one_smul, map_one, contour_res_eq hδ hpol hd hA hp,
      inv_smul_smul₀ two_pi_I_ne_zero, star_one] at h1
    rw [h1, two_smul]
  have hD : KernelData (kern A v) n h :=
    { cont := hkc
      pos := fun k hk u hu => isPositive_kern hδ hd hA hk hu
      mass := hmass
      hcont := fun k _ =>
        (Complex.continuous_conj.comp (f.continuous.comp (continuous_edgePt v k))).continuousOn
      hle := fun k hk u hu => by
        simp only [hh, Complex.norm_conj]; exact hf k hk u hu }
  set T := aeval A f with hT
  set Y : ℕ → H →L[ℂ] H := fun m => (2 * Real.pi * Complex.I)⁻¹ •
    contour v n (fun σ => conj ((f ^ m).eval σ) • res A σ) with hY
  have hΦc : ∀ m, EdgeCont v n (fun σ => conj ((f ^ m).eval σ) • res A σ) :=
    fun m k hk u hu => (Complex.continuous_conj.comp (f ^ m).continuous).continuousAt.smul
      (edgeCont_res hδ hd hA k hk u hu)
  -- the perturbations are the conjugate Cauchy transforms `Y m`
  have hid : ∀ m, familyPerturbation 2 T (kernelPsi (kern A v) n h) m = Y m := by
    intro m
    have hs := sum_integral_kern hδ hpol hd hA hp (f ^ m)
    have hstar : star (∑ k ∈ range n, ∫ u in (0 : ℝ)..1,
        (f ^ m).eval (edgePt v k u) • kern A v k u)
        = ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, h k u ^ m • kern A v k u := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [star_intervalIntegral (G := fun u => (f ^ m).eval (edgePt v k u) • kern A v k u)
        (((f ^ m).continuous.comp
        (continuous_edgePt v k)).continuousOn.smul (hkc k hk'))]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [star_smul]
      congr 1
      · simp only [hh, eval_pow, map_pow, Complex.star_def]
      · rw [kern, star_add, star_star, add_comm]
    have := congrArg star hs
    rw [hstar, star_add, star_star] at this
    simp only [familyPerturbation, kernelPsi]
    rw [this, map_pow, star_pow, star_eq_adjoint, smul_smul]
    have e : ((2 : ℝ) : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [e, one_smul, add_sub_cancel_left]
  set L := ∑ k ∈ range n, ‖v (k + 1) - v k‖ with hL
  have hnrm : ∀ k < n, ‖nrm v k‖ ≤ L := fun k hk => by
    rw [nrm, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact Finset.single_le_sum (f := fun j => ‖v (j + 1) - v j‖) (fun j _ => norm_nonneg _)
      (mem_range.mpr hk)
  have hbdd : ∀ m, ‖Y m‖ ≤ (2 * Real.pi)⁻¹ * (L * (1 * (L / δ))) := by
    intro m
    simp only [hY]
    rw [norm_smul]
    have hc : ‖(2 * Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [hc]
    gcongr
    refine norm_contour_le fun k hk u hu => ?_
    rw [norm_smul, Complex.norm_conj, eval_pow, norm_pow]
    exact mul_le_mul (pow_le_one₀ (norm_nonneg _) (hf k hk u hu))
      ((sep_isUnit hδ hd hA hk hu).2.trans (div_le_div_of_nonneg_right (hnrm k hk) hδ.le))
      (norm_nonneg _) zero_le_one
  have hcomm : ∀ m, Y m * T = T * Y m := by
    intro m
    simp only [hY]
    rw [smul_mul_assoc, mul_smul_comm, ← contour_mul_right T (hΦc m),
      ← contour_mul_left T (hΦc m)]
    congr 1
    refine contour_congr fun k hk u hu => ?_
    have hc := commute_aeval_of_commute (commute_res (sep_isUnit hδ hd hA hk hu).1) f
    rw [smul_mul_assoc, mul_smul_comm, hc.eq]
  refine norm_le_two_of_kernel hD ⟨_, fun m _ => (hid m).symm ▸ hbdd m⟩
    (fun m _ => by rw [hid m]; exact hcomm m)

/-- **The constant `2` on a convex polygon** (any complex Hilbert space). If `W(A)` lies
strictly inside a convex polygon `Ω`, then `‖f(A)‖ ≤ 2 max_{∂Ω} |f|` for every polynomial `f`.
The bound on the perturbations `E_m = (C conj(f^m))(A)` is the trivial contour estimate
`L² / (2π δ)`; it does not enter the constant. -/
theorem norm_aeval_le_two_polygon {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ}
    (hP : ConvexPolygonData v n p δ) (hA : Sep A v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖aeval A f‖ ≤ 2 * M := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hn := two_lt_of_angular hpol
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M' := M + ε / 2
  have hM' : 0 < M' := by positivity
  have hg : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖(Polynomial.C ((M' : ℂ)⁻¹) * f).eval (edgePt v k u)‖ ≤ 1 := by
    intro k hk u hu
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le,
      inv_mul_le_iff₀ hM', mul_one]
    exact (hM k hk u hu).trans (by simp only [M']; linarith)
  have h := norm_aeval_le_two_polygon_of_le_one hP hA _ hg
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le, inv_mul_le_iff₀ hM'] at h
  calc ‖aeval A f‖ ≤ M' * 2 := h
    _ = 2 * M + ε := by simp only [M']; ring

end Polygon

/-! ### Circumscribed polygons for an arbitrary bounded operator -/

section Circumscribed

open Finset Set Polynomial RCLike OperatorTheoryNotes.CrouzeixPalenciaPolygon
  OperatorTheoryNotes.CrouzeixPalenciaGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem closure_nr_subset_closedBall (A : H →L[ℂ] H) :
    closure (nr A) ⊆ Metric.closedBall 0 ‖A‖ :=
  closure_minimal (fun _ hw => mem_closedBall_zero_iff.mpr (norm_le_of_mem_nr hw))
    Metric.isClosed_closedBall

/-- The closure of the numerical range of a bounded operator is compact (no finite
dimensionality is needed). -/
theorem isCompact_closure_nr (A : H →L[ℂ] H) : IsCompact (closure (nr A)) :=
  (isCompact_closedBall 0 ‖A‖).of_isClosed_subset isClosed_closure
    (closure_nr_subset_closedBall A)

theorem re_inner_le_supp_closure (A : H →L[ℂ] H) (p : ℂ) (φ : ℝ) (y : H) :
    (conj (ee φ) * (⟪y, A y⟫_ℂ - p * ((‖y‖ ^ 2 : ℝ) : ℂ))).re
      ≤ supp (closure (nr A)) p φ * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have hyu : ⟪y, A y⟫_ℂ - p * ((‖y‖ ^ 2 : ℝ) : ℂ)
      = ((‖y‖ ^ 2 : ℝ) : ℂ) * (⟪u, A u⟫_ℂ - p) := by
    rw [inner_smul_self_map, Complex.conj_ofReal]
    have : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp
  rw [hyu, mul_left_comm, Complex.re_ofReal_mul, mul_comm (supp _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (le_supp (isCompact_closure_nr A)
      (subset_closure ⟨u, by rwa [mem_sphere_zero_iff_norm], rfl⟩) φ) (by positivity)

/-- **Circumscribed polygons for an arbitrary bounded operator.** Let `H ≠ 0` and
`A : H →L[ℂ] H`. For every polynomial `f` with `|f| ≤ M` on `W(A)` and every `ε > 0` there is a
convex counter-clockwise polygon containing `W(A)` strictly (`Sep`) on whose boundary
`|f| ≤ M + ε`. This generalises `CrouzeixPalenciaGeneral.exists_polygon_of_matrix`: only the
compactness and convexity of the closure of `W(A)` are used. -/
theorem exists_polygon_of_operator [Nontrivial H] (A : H →L[ℂ] H) (f : ℂ[X]) (M : ℝ)
    (hM : ∀ z ∈ nr A, ‖f.eval z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ → ℂ) (n : ℕ) (p : ℂ) (δ : ℝ), ConvexPolygonData v n p δ ∧ Sep A v n δ ∧
      ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M + ε := by
  set S := closure (nr A) with hSdef
  have hSc : IsCompact S := isCompact_closure_nr A
  have hSball := closure_nr_subset_closedBall A
  obtain ⟨e, he⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  have hp : ⟪e, A e⟫_ℂ ∈ S := subset_closure ⟨e, by rwa [mem_sphere_zero_iff_norm], rfl⟩
  set p := ⟪e, A e⟫_ℂ
  have hne : S.Nonempty := ⟨p, hp⟩
  have hSconv : Convex ℝ S := (convex_nr A).closure
  set U : Set ℂ := {z | ‖f.eval z‖ < M + ε}
  have hUo : IsOpen U := isOpen_lt f.continuous.norm continuous_const
  have hSM : S ⊆ {z | ‖f.eval z‖ ≤ M} :=
    closure_minimal (fun z hz => hM z hz) (isClosed_le f.continuous.norm continuous_const)
  have hSU : S ⊆ U := fun z hz => by
    show ‖f.eval z‖ < M + ε
    have : ‖f.eval z‖ ≤ M := hSM hz
    linarith
  obtain ⟨r, hr, hrU⟩ := hSc.exists_thickening_subset_open hUo hSU
  set RW := 2 * ‖A‖ + 1
  have hRW0 : 0 < RW := by positivity
  have hRW : ∀ w ∈ S, ‖w - p‖ ≤ RW := fun w hw => by
    have h1 := mem_closedBall_zero_iff.mp (hSball hw)
    have h2 := mem_closedBall_zero_iff.mp (hSball hp)
    calc ‖w - p‖ ≤ ‖w‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ RW := by simp only [RW]; linarith
  set η := r / 4
  have hη : 0 < η := by positivity
  set Amax := RW + η
  set RC := 2 * Amax
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.pi + 8 * Real.pi * (RW + RC) / r)
  have hq0 : 0 ≤ 8 * Real.pi * (RW + RC) / r := by positivity
  have hNpos : (0 : ℝ) < N := by linarith [Real.pi_pos]
  set Δ := 2 * Real.pi / N
  have hΔ : 0 < Δ := by positivity
  have hNΔ : (N : ℝ) * Δ = 2 * Real.pi := by simp only [Δ]; field_simp
  have hΔ1 : Δ ≤ 1 / 2 := by
    simp only [Δ]; rw [div_le_iff₀ hNpos]; linarith
  have hΔr : Δ * (RW + RC) ≤ r / 4 := by
    have h1 : 8 * Real.pi * (RW + RC) / r < N := by linarith [Real.pi_pos]
    rw [div_lt_iff₀ hr] at h1
    simp only [Δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]; linarith
  have hΔπ : Δ < Real.pi := by linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ hΔπ
  have hs : Real.sin Δ ≠ 0 := hsin.ne'
  have hcos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  have hcos1 : Real.cos Δ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hΔπ.le hΔ
    simpa using this
  set a : ℝ → ℝ := fun φ => supp S p φ + η
  have hsupp0 : ∀ φ, 0 ≤ supp S p φ := fun φ => by
    have := le_supp hSc hp φ (p := p); simpa using this
  have hsuppR : ∀ φ, supp S p φ ≤ RW := fun φ => supp_le hne fun w hw =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, norm_ee, one_mul]; exact hRW w hw)
  have ha_per : ∀ φ, a (φ + 2 * Real.pi) = a φ := fun φ => by simp only [a, supp_add_two_pi]
  have hapos : ∀ φ, 0 < a φ := fun φ => by have := hsupp0 φ; simp only [a]; linarith
  set ℓ0 := 2 * η * (1 - Real.cos Δ) / Real.sin Δ
  have hℓ0 : 0 < ℓ0 := div_pos (by nlinarith) hsin
  have hℓ : ∀ φ, ℓ0 ≤ ellV a Δ φ := by
    intro φ
    simp only [ellV, a, ℓ0]
    apply div_le_div_of_nonneg_right _ hsin.le
    have := supp_convex hSc hne hcos φ (p := p)
    nlinarith
  have hℓpos : ∀ φ, 0 < ellV a Δ φ := fun φ => hℓ0.trans_le (hℓ φ)
  set v := cv p a Δ
  set δ := ℓ0 * η
  have hDle : ∀ k < N, ∀ j, Dv p (k * Δ) (v j) ≤ a (k * Δ) := fun k hk j =>
    Dv_cv_le_all hs hΔ hNΔ ha_per (fun φ => (hℓpos φ).le) hk j
  have hc : ∀ k < N, ∀ z, (conj (nrm v k) * (v k - z)).re = ellV a Δ (k * Δ) *
      (a (k * Δ) - Dv p (k * Δ) z) := by
    intro k hk z
    have h := conj_nrm_mul_re (p := p) (a := a) hs k 0 1 z
    simp only [edgePt_zero, Complex.ofReal_one, mul_one, one_mul] at h
    exact h
  -- points of the edges
  have hedge : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j < N,
      Dv p (j * Δ) (edgePt v k u) ≤ a (j * Δ) := by
    intro k hk u hu j hj
    have e : edgePt v k u - p = ((1 - u : ℝ) : ℂ) * (v k - p) + (u : ℂ) * (v (k + 1) - p) := by
      simp only [edgePt]; push_cast; ring
    have h0 := hDle j hj k
    have h1 := hDle j hj (k + 1)
    simp only [Dv] at h0 h1 ⊢
    rw [e, mul_add, mul_left_comm, mul_left_comm (conj (ee _)) (u : ℂ), Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith [hu.1, hu.2]
  refine ⟨v, N, p, δ, ?_, ?_, ?_⟩
  · refine
      { angular := ⟨_, _, angular_cv hΔ hsin hΔπ hapos hℓpos ha_per hNΔ⟩
        distinct := fun k _ h => ?_
        periodic := fun k => cv_add N ha_per hNΔ k
        turn := fun k _ => turn_cv hsin hℓpos k
        conv := fun k hk j _ => ?_
        bdd := ⟨2 * Amax, fun z hz => norm_sub_le_of_Dv_le hΔ hΔ1 hNΔ z fun k hk => ?_⟩
        pos := by positivity
        center := fun k hk u hu => ?_ }
    · have := cv_succ_sub (p := p) (a := a) hs k
      rw [show cv p a Δ (k + 1) = v (k + 1) from rfl, h, sub_self] at this
      have hee : ee (k * Δ) ≠ 0 := fun h0 => by simpa [h0] using norm_ee (k * Δ)
      exact mul_ne_zero hee (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (hℓpos _).ne')) this.symm
    · rw [hc k hk]
      exact mul_nonneg (hℓpos _).le (by linarith [hDle k hk j])
    · have := hz k hk
      rw [hc k hk] at this
      have h2 := (mul_pos_iff_of_pos_left (hℓpos _)).mp this
      have h3 := hsuppR (k * Δ)
      simp only [a] at h2
      simp only [Amax]; linarith
    · have h := conj_nrm_mul_re (p := p) (a := a) hs k u 1 p
      simp only [Complex.ofReal_one, mul_one, sub_self, mul_zero, Complex.zero_re, sub_zero,
        one_mul] at h
      rw [RCLike.re_to_complex, h]
      exact mul_le_mul (hℓ _) (by simp only [a]; linarith [hsupp0 (k * Δ)]) hη.le
        (hℓpos _).le
  · intro k hk u hu y
    have h := conj_nrm_mul_re (p := p) (a := a) hs k u (‖y‖ ^ 2) ⟪y, A y⟫_ℂ
    rw [RCLike.re_to_complex, h]
    have h2 := re_inner_le_supp_closure A p (k * Δ) y
    have h3 : ℓ0 * η * ‖y‖ ^ 2 ≤ ellV a Δ (k * Δ) * (η * ‖y‖ ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hℓ _) (by positivity)
    have h4 : η * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * a (k * Δ) - (conj (ee (k * Δ)) *
        (⟪y, A y⟫_ℂ - p * ((‖y‖ ^ 2 : ℝ) : ℂ))).re := by
      simp only [a]; nlinarith
    calc δ * ‖y‖ ^ 2 = ℓ0 * η * ‖y‖ ^ 2 := rfl
      _ ≤ _ := h3.trans (mul_le_mul_of_nonneg_left h4 (hℓpos _).le)
  · intro k hk u hu
    have hD := hedge k hk u hu
    have hζC : ‖edgePt v k u - p‖ ≤ RC := norm_sub_le_of_Dv_le hΔ hΔ1 hNΔ _ fun j hj => by
      have := hD j hj; have := hsuppR (j * Δ); simp only [a, Amax] at *; linarith
    obtain ⟨w, hw, hdist⟩ := exists_near hSc hne hSconv hΔ hNΔ hη.le hRW hζC (fun j hj => hD j hj)
    have hmem : edgePt v k u ∈ Metric.thickening r S :=
      Metric.mem_thickening_iff.mpr ⟨w, hw, by rw [dist_eq_norm]; simp only [η] at hdist; linarith⟩
    exact (hrU hmem).le

end Circumscribed

/-! ### The main theorem -/

section Main

open Set Polynomial OperatorTheoryNotes.CrouzeixPalenciaPolygon
  OperatorTheoryNotes.CrouzeixPalenciaGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical range `W(A) = {⟪y, A y⟫ : ‖y‖ = 1}` (with the inner product antilinear in the
first argument, `⟪y, A y⟫ = ⟨A y, y⟩` in the convention linear in the first argument). -/
def numericalRange (A : H →L[ℂ] H) : Set ℂ := {z | ∃ y : H, ‖y‖ = 1 ∧ ⟪y, A y⟫_ℂ = z}

theorem numericalRange_eq_nr (A : H →L[ℂ] H) : numericalRange A = nr A := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_sphere_zero_iff_norm.mpr hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_sphere_zero_iff_norm.mp hy, rfl⟩

/-- **Crouzeix's inequality with the constant `2` for bounded operators on an arbitrary complex
Hilbert space** (Lorist–Schwenninger, arXiv:2608.03841v2; Jin, 2026): if `|f| ≤ M` on the numerical
range `W(A)`, then `‖f(A)‖ ≤ 2M`, for every polynomial `f`. -/
theorem crouzeix_two_bound_hilbert [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H)
    (f : Polynomial ℂ) (M : ℝ) (hM : ∀ z ∈ numericalRange A, ‖f.eval z‖ ≤ M) :
    ‖Polynomial.aeval A f‖ ≤ 2 * M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨v, n, p, δ, hP, hA, hf⟩ := exists_polygon_of_operator A f M
    (fun z hz => hM z (by rwa [numericalRange_eq_nr])) (half_pos hε)
  have := norm_aeval_le_two_polygon hP hA f hf
  linarith

/-- The same statement with the bound taken on the closure of `W(A)`. -/
theorem crouzeix_two_bound_hilbert_closure [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H)
    (f : Polynomial ℂ) (M : ℝ) (hM : ∀ z ∈ closure (numericalRange A), ‖f.eval z‖ ≤ M) :
    ‖Polynomial.aeval A f‖ ≤ 2 * M :=
  crouzeix_two_bound_hilbert A f M fun z hz => hM z (subset_closure hz)

end Main

/-! ### Matrices and `ℓ_p` consequences -/

section Matrices

open Polynomial OperatorTheoryNotes.LpSpatialNumericalRange
  OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity OperatorTheoryNotes.HilbertRangeInsideLpRange
  OperatorTheoryNotes.CrouzeixPalenciaPolygon OperatorTheoryNotes.CrouzeixPalenciaGeneral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Crouzeix's inequality with the constant `2` for one matrix on `ℓ_2^ι`
(cf. `HilbertRangeInsideLpRange.CrouzeixPalenciaBound`, the same statement with `1 + √2`). -/
def CrouzeixTwoBound (T : Matrix ι ι ℂ) : Prop :=
  ∀ (f : Polynomial ℂ) (M : ℝ), (∀ z ∈ spatialRangeN 2 T, ‖f.eval z‖ ≤ M) →
    ∀ x : ι → ℂ, lpN 2 ((Polynomial.aeval T f).mulVec x) ≤ 2 * M * lpN 2 x

/-- **Crouzeix's conjecture for matrices**: `‖f(T)‖_{2→2} ≤ 2 sup_{W(T)} |f|`. -/
theorem crouzeixTwoBound_matrix (T : Matrix ι ι ℂ) : CrouzeixTwoBound T := by
  intro f M hM x
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity.lpN]
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T
  have hop : ‖aeval A f‖ ≤ 2 * M := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨v, n, p, δ, hP, hA, hf⟩ := exists_polygon_of_matrix T f M hM (half_pos hε)
    have := norm_aeval_le_two_polygon hP hA f hf
    linarith
  have hT : aeval A f = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (aeval T f) :=
    (aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv T f)
  rw [OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm,
    OperatorTheoryNotes.CrouzeixPalenciaTheorem.lpN_two_eq_norm,
    ← Matrix.toEuclideanCLM_toLp, ← hT]
  calc _ ≤ ‖aeval A f‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr

/-- **`ℓ_p` bound with the constant `2`.** If `W_2(T) ⊆ W_p(T)`, then
`‖f(T)‖_{p→p} ≤ 2 n^{|1/p - 1/2|} sup_{W_p(T)} |f|`, `n = card ι`. -/
theorem lp_bound_two_of_hilbert_subset {p : ℝ} (hp : 1 ≤ p) (T : Matrix ι ι ℂ)
    (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T)
    (f : Polynomial ℂ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M)
    (x : ι → ℂ) :
    lpN p ((Polynomial.aeval T f).mulVec x)
      ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * (2 * M) * lpN p x :=
  lp_l2_operator_norm_comparison hp _ (by positivity)
    (crouzeixTwoBound_matrix T f M fun z hz => hM z (hincl hz)) x

/-- The same bound in the `p`-th power form of `HasWBoundFor`. -/
theorem hasWBoundFor_two_of_hilbert_subset {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ)
    (hincl : spatialRangeN 2 T ⊆ spatialRangeN p T) :
    HasWBoundFor p T (2 * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lp_bound_two_of_hilbert_subset hp.le T hincl f hM0 hM x
  have hK : 0 ≤ (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| * (2 * M) := by positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le
  have hS : ∀ y : ι → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow
  convert hpow using 2
  ring_nf

/-- The truncated shift `S_n`: `‖f(S_n)‖_{p→p} ≤ 2 n^{|1/p - 1/2|} sup_{W_p(S_n)} |f|`. -/
theorem truncShift_hasWBoundFor_two {p : ℝ} (hp : 1 < p) (n : ℕ) :
    HasWBoundFor p (truncShift n) (2 * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have := hasWBoundFor_two_of_hilbert_subset hp (truncShift n) (hilbert_subset_truncShift hp n)
  simpa using this

/-- The upper triangular all-ones matrix `U_n`:
`‖f(U_n)‖_{p→p} ≤ 2 n^{|1/p - 1/2|} sup_{W_p(U_n)} |f|`. -/
theorem upperOnes_hasWBoundFor_two {p : ℝ} (hp : 1 < p) (n : ℕ) :
    HasWBoundFor p (upperOnes n) (2 * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have := hasWBoundFor_two_of_hilbert_subset hp (upperOnes n)
    (OperatorTheoryNotes.UpperOnesHilbertInclusion.hilbert_subset_upperOnes hp n)
  simpa using this

/-- Two-sided growth for the truncated shift with the constant `2`: the best constant `K` in
`‖f(S_n)‖_{p→p} ≤ K sup_{W_p(S_n)} |f|` satisfies `n^{α_p}/2 ≤ K ≤ 2 n^{α_p}`. -/
theorem truncShift_growth_two_sided_two {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    HasWBoundFor p (truncShift n) (2 * (n : ℝ) ^ |1 / p - 1 / 2|) ∧
      ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (truncShift n) K → (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K :=
  ⟨truncShift_hasWBoundFor_two hp n, fun _ hK h => truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h⟩

end Matrices

/-! ### Weighted shifts: the constant `2e n^{|1/p - 1/2|}` -/

section WeightedShifts

open Real Complex Set Polynomial OperatorTheoryNotes.LpSpatialNumericalRange
  OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity OperatorTheoryNotes.HilbertRangeInsideLpRange
  OperatorTheoryNotes.WeightedShiftUniformBound OperatorTheoryNotes.WeightedShiftSharpGrowth

/-- Crouzeix's inequality with constant `2` for a shift with weights `0 ≤ w_j ≤ R`, with
`|f| ≤ M` on `|z| = R`. -/
theorem l2_bound_two_of_weights_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ j, j + 1 < n → w j ≤ R) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M) (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ 2 * M * lpN 2 y :=
  crouzeixTwoBound_matrix _ f M
    (fun _ hz => norm_eval_le_of_norm_le hR0 hf (norm_le_of_mem_spatialRangeN_two hw hR0 hR hz)) y

/-- `ℓ_2` bound with constant `2e` for weighted shifts with nonnegative weights. -/
theorem weightedShift_l2_bound_two {p : ℝ} (hp : 0 < p) {n : ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℂ[X]) {M : ℝ} (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M)
    (y : Fin n → ℂ) :
    lpN 2 ((aeval (weightedShift n w) f).mulVec y) ≤ Real.exp 1 * (2 * M) * lpN 2 y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN 2 v = 0 := fun v => by simp [lpN]
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, hP⟩ := exists_flat_radius hp hn hw
  have hf : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f.eval z‖ ≤ M := fun z hz => hM z (hsph hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf (R : ℂ) (by simp [abs_of_nonneg hR0]))
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hy0 := lpN_nonneg 2 y
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · -- `R = 0`: all relevant weights vanish
    have hw0 : ∀ j, j + 1 < n → w j ≤ 0 := fun j hj => by
      have := hP j 1 hj
      rw [← h0] at this
      simpa [windowProd] using this
    have h := l2_bound_two_of_weights_le hw le_rfl hw0 f (by rw [h0]; exact hf) y
    calc _ ≤ 2 * M * lpN 2 y := h
      _ = 1 * (2 * M) * lpN 2 y := by ring
      _ ≤ Real.exp 1 * (2 * M) * lpN 2 y := by gcongr
  · set d : Fin n → ℂ := fun i => (simWeight w R i : ℂ) with hd
    set u : Fin n → ℂ := fun i => (d i)⁻¹ * y i with hu
    have hDu : (Matrix.diagonal d).mulVec u = y := by
      funext i
      rw [Matrix.mulVec_diagonal, hu, hd]
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (simWeight_pos w R i).ne'), one_mul]
    have hrep : (aeval (weightedShift n w) f).mulVec y
        = fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i := by
      rw [← hDu, Matrix.mulVec_mulVec, aeval_weightedShift_mul_diagonal, ← Matrix.mulVec_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal]
    have hd_le : ∀ i, ‖d i‖ ≤ Real.exp 1 := fun i => by
      rw [hd]; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
      exact simWeight_le_exp hP h0 i.isLt
    have hdinv_le : ∀ i, ‖(d i)⁻¹‖ ≤ 1 := fun i => by
      rw [hd]; dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (simWeight_pos w R i).le]
      exact inv_le_one_of_one_le₀ (one_le_simWeight w R i)
    have hCP := l2_bound_two_of_weights_le (simShiftWeight_nonneg hw R) hR0
      (fun j _ => simShiftWeight_le h0 j) f hf u
    have hu_le : lpN 2 u ≤ lpN 2 y := by
      have := lpN_mul_le (p := 2) (by norm_num) (fun i => (d i)⁻¹) y zero_le_one hdinv_le
      rw [one_mul] at this; exact this
    rw [hrep]
    calc lpN 2 (fun i => d i * ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) i)
        ≤ Real.exp 1 * lpN 2 ((aeval (weightedShift n (simShiftWeight w R)) f).mulVec u) :=
          lpN_mul_le (by norm_num) d _ (Real.exp_pos 1).le hd_le
      _ ≤ Real.exp 1 * (2 * M * lpN 2 u) :=
          mul_le_mul_of_nonneg_left hCP (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * (2 * M * lpN 2 y) := by gcongr
      _ = Real.exp 1 * (2 * M) * lpN 2 y := by ring

/-- **Uniform `n^{|1/p - 1/2|}` bound for weighted shifts.** For `1 ≤ p`, weights `w ≥ 0` and
every polynomial `f` with `|f| ≤ M` on `W_p(S_w)`,
`‖f(S_w) x‖_p ≤ 2e n^{|1/p - 1/2|} M ‖x‖_p`. -/
theorem weightedShift_lp_sharp_bound_two {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ z ∈ spatialRangeN p (weightedShift n w), ‖f.eval z‖ ≤ M) (x : Fin n → ℂ) :
    lpN p ((aeval (weightedShift n w) f).mulVec x)
      ≤ 2 * Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ v : Fin 0 → ℂ, lpN p v = 0 := fun v => by
      simp [lpN, Real.zero_rpow (inv_pos.2 hp0).ne']
    rw [h0, h0]; simp
  obtain ⟨R, hR0, hsph, -⟩ := exists_flat_radius hp0 hn hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hsph (show (R : ℂ) ∈ Metric.sphere 0 R by
    simp [abs_of_nonneg hR0])))
  have h := lp_l2_operator_norm_comparison hp (aeval (weightedShift n w) f)
    (K := Real.exp 1 * (2 * M)) (by positivity)
    (weightedShift_l2_bound_two hp0 w hw f hM) x
  rw [Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The same bound in the `p`-th power form `HasWBoundFor`. -/
theorem weightedShift_hasWBoundFor_two {p : ℝ} (hp : 1 < p) (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    HasWBoundFor p (weightedShift n w)
      (2 * Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := weightedShift_lp_sharp_bound_two hp.le w hw f hM x
  have hK : 0 ≤ 2 * Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2| * M := by positivity
  have hpow := Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le
  have hS : ∀ y : Fin n → ℂ, lpN p y ^ p = ∑ j, ‖y j‖ ^ p := fun y => by
    rw [lpN, one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  rw [Real.mul_rpow hK (lpN_nonneg _ _), hS, hS] at hpow
  exact hpow

end WeightedShifts
end OperatorTheoryNotes.CrouzeixSharpTwo
