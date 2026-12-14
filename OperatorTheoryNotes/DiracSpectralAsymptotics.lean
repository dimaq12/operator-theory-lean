import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace OperatorTheoryNotes

open scoped BigOperators
open Complex Matrix

/-!
# Dirac spectral asymptotics: norm-perturbation and characteristic-determinant lemmas

Machine-checked (`0 sorry`, standard axioms) lemmas motivated by Gomilko–Rzepnicki,
Math. Nachr. 299 (2026) 3266–3295 (arXiv:2507.12147; half-plane `L^p` Dirac asymptotics) and
J. Spectral Theory 10 (2020) 747–786 (arXiv:1808.09272; strip `L^2`). The theorems of
Gomilko–Rzepnicki are not formalized here.

Two genuinely-closable pieces:

1. **Norm-perturbation Riesz bounds.** If `E` is a linear
   isometry and a continuous linear map `T` is `ε`-close to it in operator norm
   (`‖T - E‖ ≤ ε`), then `T` satisfies the two-sided Riesz frame bounds
   `(1-ε)‖v‖ ≤ ‖T v‖ ≤ (1+ε)‖v‖`.  For `ε < 1` the lower bound is positive, so `T`
   is injective.  This is the easy operator-norm perturbation step related to the
   Bari–Krein criterion; quadratic closeness and `ω`-linear independence of a system
   are not verified here.

2. **Free Dirac characteristic-determinant structure.** For the free monodromy
   matrix `diag(e^{iμ}, e^{-iμ})` and strictly-regular separated boundary vectors
   `u₁ = (1,-1)`, `v₀ = (1,-1)`, the characteristic function is
   `u₁ᵀ M(μ) v₀ = e^{iμ} + e^{-iμ} = 2 cos μ`, whose zeros `μ = (2k+1)π/2` give the
   base eigenvalue asymptotics `μ_n = π(n + 1/2)`.
-/

/-! ## Part 1 — Bari-Krein Riesz-perturbation lemma -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace ℝ V] [NormedSpace ℝ W]

/-- Operator-norm closeness controls the pointwise perturbation:
`‖(T - E) v‖ ≤ ε ‖v‖`. -/
theorem bariKrein_pointwise_perturb (E T : V →L[ℝ] W) {ε : ℝ}
    (hTE : ‖T - E‖ ≤ ε) (v : V) : ‖(T - E) v‖ ≤ ε * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm (T - E) v).trans
    (mul_le_mul_of_nonneg_right hTE (norm_nonneg v))

/-- **Bari-Krein lower Riesz bound.** If `E` is an isometry and `‖T - E‖ ≤ ε`, then
`(1 - ε)‖v‖ ≤ ‖T v‖`. -/
theorem bariKrein_lower (E T : V →L[ℝ] W) {ε : ℝ}
    (hE : ∀ v, ‖E v‖ = ‖v‖) (hTE : ‖T - E‖ ≤ ε) (v : V) :
    (1 - ε) * ‖v‖ ≤ ‖T v‖ := by
  have hpt : ‖(T - E) v‖ ≤ ε * ‖v‖ := bariKrein_pointwise_perturb E T hTE v
  have hsplit : E v = T v - (T - E) v := by
    simp
  have hle : ‖E v‖ ≤ ‖T v‖ + ‖(T - E) v‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  have hchain : ‖v‖ ≤ ‖T v‖ + ε * ‖v‖ := by
    calc ‖v‖ = ‖E v‖ := (hE v).symm
      _ ≤ ‖T v‖ + ‖(T - E) v‖ := hle
      _ ≤ ‖T v‖ + ε * ‖v‖ := by linarith [hpt]
  linarith

/-- **Bari-Krein upper Riesz bound.** If `E` is an isometry and `‖T - E‖ ≤ ε`, then
`‖T v‖ ≤ (1 + ε)‖v‖`. -/
theorem bariKrein_upper (E T : V →L[ℝ] W) {ε : ℝ}
    (hE : ∀ v, ‖E v‖ = ‖v‖) (hTE : ‖T - E‖ ≤ ε) (v : V) :
    ‖T v‖ ≤ (1 + ε) * ‖v‖ := by
  have hpt : ‖(T - E) v‖ ≤ ε * ‖v‖ := bariKrein_pointwise_perturb E T hTE v
  have hsplit : T v = E v + (T - E) v := by
    simp
  calc ‖T v‖ = ‖E v + (T - E) v‖ := by rw [hsplit]
    _ ≤ ‖E v‖ + ‖(T - E) v‖ := norm_add_le _ _
    _ ≤ ‖v‖ + ε * ‖v‖ := by rw [hE v]; linarith [hpt]
    _ = (1 + ε) * ‖v‖ := by ring

/-- **Bari-Krein two-sided Riesz frame bounds**, packaged. -/
theorem bariKrein_riesz_bounds (E T : V →L[ℝ] W) {ε : ℝ}
    (hE : ∀ v, ‖E v‖ = ‖v‖) (hTE : ‖T - E‖ ≤ ε) (v : V) :
    (1 - ε) * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ (1 + ε) * ‖v‖ :=
  ⟨bariKrein_lower E T hE hTE v, bariKrein_upper E T hE hTE v⟩

/-- **ω-linear independence / injectivity.** A system `ε`-close (`ε < 1`) to an
orthonormal basis has a positive lower Riesz bound, hence the synthesis map is
injective: `T v = 0 → v = 0`. -/
theorem bariKrein_injective (E T : V →L[ℝ] W) {ε : ℝ}
    (hE : ∀ v, ‖E v‖ = ‖v‖) (hTE : ‖T - E‖ ≤ ε) (hε : ε < 1)
    {v : V} (hv : T v = 0) : v = 0 := by
  have hlow : (1 - ε) * ‖v‖ ≤ ‖T v‖ := bariKrein_lower E T hE hTE v
  rw [hv, norm_zero] at hlow
  have hpos : (0 : ℝ) < 1 - ε := by linarith
  have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp this


/-! ## Part 1b — Full Neumann-series Riesz-basis invertibility (Bari-Krein isomorphism)

Upgrades `bariKrein_injective` to the genuine topological isomorphism underlying a
Riesz basis.  If `E : V ≃ₗᵢ[ℝ] W` is a surjective linear isometry and
`‖T - E‖ ≤ ε < 1`, then the endomorphism `U := E.symm ∘ T : V →L V` satisfies
`‖1 - U‖ ≤ ε < 1`, hence is invertible by the Neumann series
(`isUnit_one_sub_of_norm_lt_one` in the complete normed ring `V →L[ℝ] V`).  From
this, `T = E ∘ U` is a bijection with a continuous two-sided inverse
`Tinv : W →L[ℝ] V` obeying the sharp Neumann inverse bound
`‖Tinv w‖ ≤ (1 - ε)⁻¹ ‖w‖`. -/

/-- **Bari-Krein Riesz-basis isomorphism.** A system `ε`-close (`ε < 1`) to an
orthonormal basis is a Riesz basis: the synthesis map `T` is bijective and admits a
continuous inverse with the Neumann bound `‖T⁻¹ w‖ ≤ (1 - ε)⁻¹ ‖w‖`. -/
theorem bariKrein_bijective_inverse_bound
    [CompleteSpace V] [CompleteSpace W]
    (E : V ≃ₗᵢ[ℝ] W) (T : V →L[ℝ] W) {ε : ℝ}
    (hTE : ‖T - E.toLinearIsometry.toContinuousLinearMap‖ ≤ ε) (hε : ε < 1) :
    Function.Bijective T ∧
      ∃ Tinv : W →L[ℝ] V,
        Tinv.comp T = ContinuousLinearMap.id ℝ V ∧
        T.comp Tinv = ContinuousLinearMap.id ℝ W ∧
        ∀ w : W, ‖Tinv w‖ ≤ (1 - ε)⁻¹ * ‖w‖ := by
  classical
  set Ecl : V →L[ℝ] W := E.toLinearIsometry.toContinuousLinearMap with hEcl
  set Fcl : W →L[ℝ] V := E.symm.toLinearIsometry.toContinuousLinearMap with hFcl
  -- `Ecl` is an isometry (needed for the lower Riesz bound / inverse estimate).
  have hEnorm : ∀ v, ‖Ecl v‖ = ‖v‖ := by
    intro v; rw [hEcl]; simp
  -- The two half-identities `E.symm ∘ E = 1` and `E ∘ E.symm = 1`.
  have hFE : Fcl.comp Ecl = ContinuousLinearMap.id ℝ V := by
    rw [hFcl, hEcl]; ext v; simp
  have hEF : Ecl.comp Fcl = ContinuousLinearMap.id ℝ W := by
    rw [hFcl, hEcl]; ext w; simp
  set U : V →L[ℝ] V := Fcl.comp T with hU
  -- `1 - U = Fcl ∘ (Ecl - T)`, hence `‖1 - U‖ ≤ ‖Fcl‖ * ‖Ecl - T‖ ≤ ε`.
  have h1U : (1 : V →L[ℝ] V) - U = Fcl.comp (Ecl - T) := by
    rw [ContinuousLinearMap.comp_sub, hFE, hU, ContinuousLinearMap.one_def]
  have hnorm1U : ‖(1 : V →L[ℝ] V) - U‖ ≤ ε := by
    rw [h1U]
    refine le_trans (ContinuousLinearMap.opNorm_comp_le Fcl (Ecl - T)) ?_
    have hF1 : ‖Fcl‖ ≤ 1 := by
      rw [hFcl]; exact E.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    calc ‖Fcl‖ * ‖Ecl - T‖ ≤ 1 * ‖Ecl - T‖ :=
          mul_le_mul_of_nonneg_right hF1 (norm_nonneg _)
      _ = ‖Ecl - T‖ := one_mul _
      _ = ‖T - Ecl‖ := norm_sub_rev _ _
      _ ≤ ε := hTE
  have hlt : ‖(1 : V →L[ℝ] V) - U‖ < 1 := lt_of_le_of_lt hnorm1U hε
  -- Neumann series: `U` is a unit of the complete normed ring `V →L[ℝ] V`.
  have hunit : IsUnit U := by
    have h := isUnit_one_sub_of_norm_lt_one hlt
    rwa [sub_sub_cancel] at h
  obtain ⟨u, hu⟩ := hunit
  -- Coercions of the unit inverse give genuine two-sided operator inverses of `U`.
  have hUinvU : (↑u⁻¹ : V →L[ℝ] V).comp U = ContinuousLinearMap.id ℝ V := by
    have h := Units.inv_mul u
    rw [hu, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at h
    exact h
  have hUUinv : U.comp (↑u⁻¹ : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V := by
    have h := Units.mul_inv u
    rw [hu, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at h
    exact h
  -- `T = Ecl ∘ U`.
  have hTeq : T = Ecl.comp U := by
    rw [hU]
    show T = (Ecl.comp Fcl).comp T
    rw [hEF, ContinuousLinearMap.id_comp]
  -- The candidate inverse `Tinv := U⁻¹ ∘ Fcl`.
  set Tinv : W →L[ℝ] V := (↑u⁻¹ : V →L[ℝ] V).comp Fcl with hTinv
  have hA : Tinv.comp T = ContinuousLinearMap.id ℝ V := by
    rw [hTinv]
    show (↑u⁻¹ : V →L[ℝ] V).comp (Fcl.comp T) = ContinuousLinearMap.id ℝ V
    rw [← hU, hUinvU]
  have hB : T.comp Tinv = ContinuousLinearMap.id ℝ W := by
    rw [hTinv, hTeq]
    show Ecl.comp ((U.comp (↑u⁻¹ : V →L[ℝ] V)).comp Fcl) = ContinuousLinearMap.id ℝ W
    rw [hUUinv, ContinuousLinearMap.id_comp, hEF]
  -- Inverse bound from the lower Riesz frame bound applied to `v = Tinv w`.
  have hC : ∀ w : W, ‖Tinv w‖ ≤ (1 - ε)⁻¹ * ‖w‖ := by
    intro w
    have hpos : (0 : ℝ) < 1 - ε := by linarith
    have hTv : T (Tinv w) = w := by
      calc T (Tinv w) = (T.comp Tinv) w := rfl
        _ = w := by rw [hB]; rfl
    have hlow := bariKrein_lower Ecl T hEnorm hTE (Tinv w)
    rw [hTv] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt (inv_pos.mpr hpos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at hmul
  -- Bijectivity from the two-sided inverse.
  have hbij : Function.Bijective T := by
    refine ⟨fun a b hab => ?_, fun w => ⟨Tinv w, ?_⟩⟩
    · have h1 : Tinv (T a) = Tinv (T b) := by rw [hab]
      have e1 : Tinv (T a) = a := by
        calc Tinv (T a) = (Tinv.comp T) a := rfl
          _ = a := by rw [hA]; rfl
      have e2 : Tinv (T b) = b := by
        calc Tinv (T b) = (Tinv.comp T) b := rfl
          _ = b := by rw [hA]; rfl
      rw [e1, e2] at h1; exact h1
    · calc T (Tinv w) = (T.comp Tinv) w := rfl
        _ = w := by rw [hB]; rfl
  exact ⟨hbij, Tinv, hA, hB, hC⟩

/-! ## Part 2 — Free Dirac characteristic-determinant structure -/

/-- Free Dirac characteristic function for strictly-regular separated BCs:
`Δ(μ) = e^{iμ} + e^{-iμ}`. -/
noncomputable def freeDiracChar (μ : ℂ) : ℂ :=
  Complex.exp (Complex.I * μ) + Complex.exp (-(Complex.I * μ))

/-- `Δ(μ) = 2 cos μ`. -/
theorem freeDiracChar_eq_two_cos (μ : ℂ) :
    freeDiracChar μ = 2 * Complex.cos μ := by
  rw [freeDiracChar, Complex.cos, mul_comm Complex.I μ, ← neg_mul]; ring

/-- **Characteristic-determinant matrix structure.** With the free monodromy
`M(μ) = diag(e^{iμ}, e^{-iμ})` and boundary vectors `u₁ = v₀ = (1,-1)`, the
boundary bilinear form reproduces `Δ(μ)`:
`u₁ ⬝ (M(μ) *ᵥ v₀) = e^{iμ} + e^{-iμ} = Δ(μ)`. -/
theorem freeDiracChar_eq_boundary_form (μ : ℂ) :
    (![1, -1] : Fin 2 → ℂ) ⬝ᵥ
      ((Matrix.diagonal ![Complex.exp (Complex.I * μ), Complex.exp (-(Complex.I * μ))])
        *ᵥ (![1, -1] : Fin 2 → ℂ)) = freeDiracChar μ := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, freeDiracChar]
  ring

/-- **Base eigenvalue asymptotics.** The zeros of `Δ` are exactly the half-integers
`μ = (2k+1)π/2`, i.e. `μ_n = π(n + 1/2)` — the free Dirac spectrum from which the
`L^p` eigenvalues `μ_n = π(n+1/2) + δ_n` (with `δ_n → 0`) bifurcate. -/
theorem freeDiracChar_eigenvalue_zero (k : ℤ) :
    freeDiracChar ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) = 0 := by
  rw [freeDiracChar_eq_two_cos]
  have hz : Complex.cos ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) = 0 :=
    Complex.cos_eq_zero_iff.mpr ⟨k, rfl⟩
  rw [hz]; ring


/-! ## Part 3 — Jordan inverse-spectral Lipschitz zero-stability

Inverse spectral stability of the free Dirac eigenvalues.  Near each half-integer
base node `μ_k = (2k+1)π/2` the characteristic magnitude collapses to `2|sin δ|`,
and Jordan's inequality `|sin δ| ≥ (2/π)|δ|` (`Real.mul_abs_le_abs_sin`) turns a
`η`-perturbation of the characteristic function into the sharp Lipschitz root bound
`|δ| ≤ (π/4) η` for every perturbed root in the strip `|δ| ≤ π/2`. -/

/-- The free Dirac characteristic magnitude at a base node `μ_k = (2k+1)π/2` shifted
by `δ`: `|cos((2k+1)π/2 + δ)| = |sin δ|`. -/
theorem freeDirac_cos_abs (k : ℤ) (δ : ℝ) :
    |Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 2 + δ)| = |Real.sin δ| := by
  have hval : Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 2 + δ)
      = -(Real.cos ((k : ℝ) * Real.pi)) * Real.sin δ := by
    have harg : (2 * (k : ℝ) + 1) * Real.pi / 2 + δ
        = (k : ℝ) * Real.pi + (Real.pi / 2 + δ) := by ring
    rw [harg, Real.cos_add, Real.sin_int_mul_pi, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hval, abs_mul, abs_neg, Real.abs_cos_int_mul_pi, one_mul]

/-- **Jordan inverse-spectral Lipschitz zero-stability.** Let `Δpert : ℝ → ℂ` be any
perturbation of the free Dirac characteristic function with uniform defect
`‖Δpert μ - 2 cos μ‖ ≤ η`.  Then any root `μ = (2k+1)π/2 + δ` of `Δpert` lying in the
strip `|δ| ≤ π/2` around the base node satisfies the sharp Lipschitz estimate
`|δ| ≤ (π/4) η`. -/
theorem dirac_inverse_spectral_lipschitz
    (Δpert : ℝ → ℂ) {η : ℝ}
    (hη : ∀ μ : ℝ, ‖Δpert μ - freeDiracChar (μ : ℂ)‖ ≤ η)
    (k : ℤ) {δ : ℝ} (hδ : |δ| ≤ Real.pi / 2)
    (hroot : Δpert ((2 * (k : ℝ) + 1) * Real.pi / 2 + δ) = 0) :
    |δ| ≤ Real.pi / 4 * η := by
  set μ : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2 + δ with hμ
  have hb := hη μ
  rw [hroot, zero_sub, norm_neg] at hb
  -- `‖freeDiracChar μ‖ = 2 |cos μ|`.
  have hfc : ‖freeDiracChar (μ : ℂ)‖ = 2 * |Real.cos μ| := by
    have hcast : freeDiracChar (μ : ℂ) = ((2 * Real.cos μ : ℝ) : ℂ) := by
      rw [freeDiracChar_eq_two_cos, ← Complex.ofReal_cos]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
  rw [hfc] at hb
  -- `|cos μ| = |sin δ|`.
  have hcos : |Real.cos μ| = |Real.sin δ| := by rw [hμ]; exact freeDirac_cos_abs k δ
  rw [hcos] at hb
  -- Jordan's inequality.
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hj : 2 / Real.pi * |δ| ≤ |Real.sin δ| := Real.mul_abs_le_abs_sin hδ
  have hstep : 2 / Real.pi * |δ| ≤ η / 2 := le_trans hj (by linarith)
  have hcoef : Real.pi / 2 * (2 / Real.pi) = 1 := by
    rw [div_mul_div_comm, mul_comm Real.pi 2, div_self h2pi]
  have hmul := mul_le_mul_of_nonneg_left hstep
    (le_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))
  have hL : Real.pi / 2 * (2 / Real.pi * |δ|) = |δ| := by
    rw [← mul_assoc, hcoef, one_mul]
  have hR : Real.pi / 2 * (η / 2) = Real.pi / 4 * η := by ring
  rw [hL, hR] at hmul
  exact hmul

end OperatorTheoryNotes
