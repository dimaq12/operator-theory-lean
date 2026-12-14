import Mathlib
import OperatorTheoryNotes.LpSpatialNumericalRange
import OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped
import OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

/-!
# Star-shapedness of `W_p(T)` for diagonal operators with one off-diagonal row or column

Let `1 < p < ∞` and let `T` act on `ℓ_p(ι)` (any index type, e.g. `Fin n` or `ℕ`). Fix a hub
index `i₀` and an arbitrary (not necessarily constant) diagonal `d : ι → ℂ`. We consider

* *row hubs* `T = diag(d) + e_{i₀} ⊗ a`: all off-diagonal entries lie in row `i₀`, i.e.
  `(T x)ⱼ = dⱼ xⱼ` for `j ≠ i₀`;
* *column hubs* `T = diag(d) + b ⊗ e_{i₀}*`: all off-diagonal entries lie in column `i₀`, i.e.
  `T y = diag(d) y` whenever `y_{i₀} = 0`.

**Main result.** In both cases the spatial numerical range
`W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}`, `⟨T x, J x⟩ = ∑ⱼ (T x)ⱼ x̄ⱼ |xⱼ|^{p-2}`,
is star-shaped with respect to `d_{i₀}` (the set itself, no closure), and `d_{i₀} ∈ W(T)`.

Mechanism. For `0 ≤ a ≤ 1` put `ρ_a(t) = t^a (1-t)^{1-a}`. By the two-point weighted AM–GM
inequality `ρ_a` is concave on `[0,1]` (`concaveOn_profile`). For `d₀, D, A ∈ ℂ` the *teardrop*
`{t d₀ + (1-t) D + ρ_a(t) A v : t ∈ [0,1], |v| = 1}` equals the union of the closed discs
`|z - (t d₀ + (1-t) D)| ≤ ρ_a(t) |A|` (intermediate value theorem, `teardrop_eq_teardropDisk`),
and is therefore convex (`convex_teardrop`) and contains `d₀` (`t = 1`). Write a unit vector as
`x = x_{i₀} e_{i₀} + y` with `y_{i₀} = 0`. Along the two-parameter family
`α e_{i₀} + β y` (`α ∈ ℂ`, `β ≥ 0`, `|α|^p + β^p ‖y‖^p = 1`) the pairing traces exactly such a
teardrop, with `a = 1/q` for a row hub and `a = 1/p` for a column hub, centre path from
`D = ⟨T y, J y⟩/‖y‖^p` to `d_{i₀}`. So `W(T)` is a union of convex sets containing `d_{i₀}`.

Main statements (all machine-checked):

* `geom_superadd`, `concaveOn_profile`: concavity of `ρ_a` on `[0,1]`, `0 < a < 1`;
* `teardrop_eq_teardropDisk`, `convex_teardropDisk`, `convex_teardrop`, `starConvex_teardrop`;
* `rowSlice_subset`, `rowSlice_mem`, `colSlice_subset`, `colSlice_mem`: the slice reduction;
* finite matrices (`spatialRangeN`, `ℓ_p^n`): `starConvex_spatialRangeN_of_rowHub`,
  `starConvex_spatialRangeN_of_colHub`, `diag_mem_spatialRangeN_hub`;
* `ℓ_p(ι)` (`lpSpatialRange`, bounded operators): `starConvex_lpSpatialRange_of_rowHub`,
  `starConvex_lpSpatialRange_of_colHub`, `center_mem_lpSpatialRange_of_hub`;
* `2 × 2` triangular matrices: `spatialRangeN_upperTriangular_eq_teardrop` and
  `convex_spatialRangeN_upperTriangular` (`W(T)` is convex; convexity for upper triangular `2 × 2`
  matrices is due to Mandal–Bhanja–Bag–Paul, J. Convex Anal. 29 (2022) 371–380, Cor. 2.6.1;
  Müller–Tomilov, arXiv:2606.22693, Proposition 2.8, prove star-shapedness about `tr T/2`).

Scope. The hub condition is essential for the argument: a matrix with both an off-diagonal row
and column entry outside a common hub (for instance the full `2 × 2` matrix of
arXiv:2606.22693, Proposition 2.10, on `ℓ_3^2`) produces two-parameter slices that are not
teardrops. That matrix is nevertheless covered by the general `2 × 2` theorem: `W(T)` is
star-shaped for every `T` on `ℓ_p^2`, `1 < p < ∞`
(`LpSpatialNumericalRange.spatialRange_star_shaped`, proved by a different argument). Star-shapedness
of `W(T)` for general operators on `ℓ_p^n`, `n ≥ 3`, `p ≠ 2`, and on `ℓ_p`, remains open.
-/

open Real Complex Set

namespace OperatorTheoryNotes.UnequalDiagonalStarShaped

open OperatorTheoryNotes.LpSpatialNumericalRange

noncomputable section

/-! ### The profile `ρ_a(t) = t^a (1-t)^{1-a}` -/

/-- The profile `ρ_a(t) = t^a (1-t)^{1-a}`. -/
def profile (a t : ℝ) : ℝ := t ^ a * (1 - t) ^ (1 - a)

lemma profile_nonneg {a t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ profile a t :=
  mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _)

lemma profile_zero {a : ℝ} (ha : 0 < a) : profile a 0 = 0 := by
  unfold profile; rw [Real.zero_rpow ha.ne', zero_mul]

lemma profile_one {a : ℝ} (ha : a < 1) : profile a 1 = 0 := by
  unfold profile; rw [sub_self, Real.zero_rpow (by linarith), mul_zero]

lemma continuous_profile {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Continuous (profile a) := by
  have h1 : (0 : ℝ) ≤ 1 - a := by linarith
  unfold profile
  exact (Real.continuous_rpow_const ha0).mul
    ((Real.continuous_rpow_const h1).comp (continuous_const.sub continuous_id))

/-- **Superadditivity of the weighted geometric mean** (two-point Hölder):
`p₁^a q₁^{1-a} + p₂^a q₂^{1-a} ≤ (p₁+p₂)^a (q₁+q₂)^{1-a}` for nonnegative entries. -/
theorem geom_superadd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {p₁ q₁ p₂ q₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂) :
    p₁ ^ a * q₁ ^ (1 - a) + p₂ ^ a * q₂ ^ (1 - a) ≤ (p₁ + p₂) ^ a * (q₁ + q₂) ^ (1 - a) := by
  have hb0 : 0 < 1 - a := by linarith
  rcases (add_nonneg hp₁ hp₂).eq_or_lt with hX | hX
  · have h1 : p₁ = 0 := by linarith
    have h2 : p₂ = 0 := by linarith
    subst h1 h2
    simp only [Real.zero_rpow ha0.ne', zero_mul, add_zero, le_refl]
  rcases (add_nonneg hq₁ hq₂).eq_or_lt with hY | hY
  · have h1 : q₁ = 0 := by linarith
    have h2 : q₂ = 0 := by linarith
    subst h1 h2
    simp only [Real.zero_rpow hb0.ne', mul_zero, add_zero, le_refl]
  have hXa : 0 < (p₁ + p₂) ^ a := Real.rpow_pos_of_pos hX a
  have hYb : 0 < (q₁ + q₂) ^ (1 - a) := Real.rpow_pos_of_pos hY _
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ a * v ^ (1 - a) ≤
      (p₁ + p₂) ^ a * (q₁ + q₂) ^ (1 - a) * (a * (u / (p₁ + p₂)) + (1 - a) * (v / (q₁ + q₂))) := by
    intro u v hu hv
    have hg := Real.geom_mean_le_arith_mean2_weighted ha0.le hb0.le (div_nonneg hu hX.le)
      (div_nonneg hv hY.le) (by ring)
    rw [Real.div_rpow hu hX.le, Real.div_rpow hv hY.le] at hg
    calc u ^ a * v ^ (1 - a) = (p₁ + p₂) ^ a * (q₁ + q₂) ^ (1 - a) *
          (u ^ a / (p₁ + p₂) ^ a * (v ^ (1 - a) / (q₁ + q₂) ^ (1 - a))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have h := add_le_add (key p₁ q₁ hp₁ hq₁) (key p₂ q₂ hp₂ hq₂)
  have hone : a * (p₁ / (p₁ + p₂)) + (1 - a) * (q₁ / (q₁ + q₂)) +
      (a * (p₂ / (p₁ + p₂)) + (1 - a) * (q₂ / (q₁ + q₂))) = 1 := by
    field_simp; ring
  rw [← mul_add, hone, mul_one] at h
  exact h

/-- **Concavity of the profile.** For `0 < a < 1`, `t ↦ t^a (1-t)^{1-a}` is concave on `[0,1]`;
for `a = 1/q` this is `r_p(t) = t^{1/q} (1-t)^{1/p}`. -/
theorem concaveOn_profile {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (profile a) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ μ ν hμ hν hμν
  simp only [smul_eq_mul, profile]
  have hsplit : ∀ c t : ℝ, 0 ≤ c → 0 ≤ t → t ≤ 1 →
      c * (t ^ a * (1 - t) ^ (1 - a)) = (c * t) ^ a * (c * (1 - t)) ^ (1 - a) := by
    intro c t hc ht0 ht1
    rw [Real.mul_rpow hc ht0, Real.mul_rpow hc (by linarith)]
    have hc' : c = c ^ a * c ^ (1 - a) := by
      rw [← Real.rpow_add' hc (by ring_nf; norm_num), show a + (1 - a) = 1 by ring,
        Real.rpow_one]
    nth_rewrite 1 [hc']
    ring
  rw [hsplit μ x hμ hx0 hx1, hsplit ν y hν hy0 hy1]
  have h := geom_superadd ha0 ha1 (mul_nonneg hμ hx0) (mul_nonneg hμ (by linarith : (0:ℝ) ≤ 1 - x))
    (mul_nonneg hν hy0) (mul_nonneg hν (by linarith : (0:ℝ) ≤ 1 - y))
  have he : μ * (1 - x) + ν * (1 - y) = 1 - (μ * x + ν * y) := by linear_combination hμν
  rwa [he] at h

/-! ### Teardrops -/

/-- The teardrop `{t d₀ + (1-t) D + ρ_a(t) A v : t ∈ [0,1], |v| = 1}`. -/
def teardrop (a : ℝ) (d₀ D A : ℂ) : Set ℂ :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ v : ℂ, ‖v‖ = 1 ∧
    z = (t : ℂ) * d₀ + (1 - (t : ℂ)) * D + (profile a t : ℂ) * A * v}

/-- The union of discs `|z - (t d₀ + (1-t) D)| ≤ ρ_a(t) R`, `t ∈ [0,1]`. -/
def teardropDisk (a : ℝ) (d₀ D : ℂ) (R : ℝ) : Set ℂ :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ‖z - ((t : ℂ) * d₀ + (1 - (t : ℂ)) * D)‖ ≤ profile a t * R}

/-- The union of discs is convex (concavity of `ρ_a`). -/
theorem convex_teardropDisk {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d₀ D : ℂ) {R : ℝ}
    (hR : 0 ≤ R) : Convex ℝ (teardropDisk a d₀ D R) := by
  rintro z₁ ⟨t₁, ht₁, h₁⟩ z₂ ⟨t₂, ht₂, h₂⟩ μ ν hμ hν hμν
  refine ⟨μ * t₁ + ν * t₂, (convex_Icc 0 1) ht₁ ht₂ hμ hν hμν, ?_⟩
  have hc := (concaveOn_profile ha0 ha1).2 ht₁ ht₂ hμ hν hμν
  simp only [smul_eq_mul] at hc
  have hμν' : (μ : ℂ) + ν = 1 := by exact_mod_cast hμν
  have heq : μ • z₁ + ν • z₂ - (((μ * t₁ + ν * t₂ : ℝ) : ℂ) * d₀
      + (1 - ((μ * t₁ + ν * t₂ : ℝ) : ℂ)) * D)
      = (μ : ℂ) * (z₁ - ((t₁ : ℂ) * d₀ + (1 - (t₁ : ℂ)) * D))
        + (ν : ℂ) * (z₂ - ((t₂ : ℂ) * d₀ + (1 - (t₂ : ℂ)) * D)) := by
    rw [Complex.real_smul, Complex.real_smul]; push_cast
    linear_combination D * hμν'
  rw [heq]
  calc _ ≤ ‖(μ : ℂ) * (z₁ - ((t₁ : ℂ) * d₀ + (1 - (t₁ : ℂ)) * D))‖
        + ‖(ν : ℂ) * (z₂ - ((t₂ : ℂ) * d₀ + (1 - (t₂ : ℂ)) * D))‖ := norm_add_le _ _
    _ = μ * ‖z₁ - ((t₁ : ℂ) * d₀ + (1 - (t₁ : ℂ)) * D)‖
        + ν * ‖z₂ - ((t₂ : ℂ) * d₀ + (1 - (t₂ : ℂ)) * D)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ,
        Real.norm_of_nonneg hν]
    _ ≤ μ * (profile a t₁ * R) + ν * (profile a t₂ * R) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hμ) (mul_le_mul_of_nonneg_left h₂ hν)
    _ = (μ * profile a t₁ + ν * profile a t₂) * R := by ring
    _ ≤ profile a (μ * t₁ + ν * t₂) * R := mul_le_mul_of_nonneg_right hc hR

/-- **Circles fill the discs** (intermediate value theorem): the teardrop equals the union of
discs with radius `ρ_a(t) |A|`. -/
theorem teardrop_eq_teardropDisk {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d₀ D A : ℂ) :
    teardrop a d₀ D A = teardropDisk a d₀ D ‖A‖ := by
  ext z
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    refine ⟨t, ht, le_of_eq ?_⟩
    rw [add_sub_cancel_left, norm_mul, norm_mul, hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (profile_nonneg ht.1 ht.2)]
  · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
    have hgc : Continuous (fun s : ℝ =>
        ‖z - ((s : ℂ) * d₀ + (1 - (s : ℂ)) * D)‖ - profile a s * ‖A‖) := by
      have hc1 : Continuous (fun s : ℝ => z - ((s : ℂ) * d₀ + (1 - (s : ℂ)) * D)) :=
        continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).add
          ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const))
      exact hc1.norm.sub ((continuous_profile ha0.le ha1.le).mul continuous_const)
    have hg0 : (0 : ℝ) ≤ ‖z - (((0 : ℝ) : ℂ) * d₀ + (1 - ((0 : ℝ) : ℂ)) * D)‖
        - profile a 0 * ‖A‖ := by
      rw [profile_zero ha0, zero_mul, sub_zero]; exact norm_nonneg _
    have hgt : ‖z - ((t : ℂ) * d₀ + (1 - (t : ℂ)) * D)‖ - profile a t * ‖A‖ ≤ 0 := by linarith
    obtain ⟨s, ⟨hs0, hst⟩, hs⟩ := intermediate_value_Icc' ht0 hgc.continuousOn ⟨hgt, hg0⟩
    simp only at hs
    refine ⟨s, ⟨hs0, hst.trans ht1⟩, ?_⟩
    have hn : ‖z - ((s : ℂ) * d₀ + (1 - (s : ℂ)) * D)‖ = ‖(profile a s : ℂ) * A‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (profile_nonneg hs0 (hst.trans ht1))]
      linarith
    by_cases h0 : (profile a s : ℂ) * A = 0
    · refine ⟨1, by simp, ?_⟩
      rw [h0, norm_zero, norm_eq_zero, sub_eq_zero] at hn
      rw [mul_one, h0, add_zero]; exact hn
    · refine ⟨(z - ((s : ℂ) * d₀ + (1 - (s : ℂ)) * D)) / ((profile a s : ℂ) * A), ?_, ?_⟩
      · rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr h0)]
      · rw [mul_div_cancel₀ _ h0]; ring

/-- The teardrop is convex. -/
theorem convex_teardrop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d₀ D A : ℂ) :
    Convex ℝ (teardrop a d₀ D A) := by
  rw [teardrop_eq_teardropDisk ha0 ha1]
  exact convex_teardropDisk ha0 ha1 d₀ D (norm_nonneg A)

/-- The tip `d₀` (`t = 1`) lies in the teardrop. -/
theorem center_mem_teardrop {a : ℝ} (ha1 : a < 1) (d₀ D A : ℂ) : d₀ ∈ teardrop a d₀ D A :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, 1, by simp, by simp [profile_one ha1]⟩

/-- The teardrop is star-shaped with respect to its tip `d₀`. -/
theorem starConvex_teardrop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (d₀ D A : ℂ) :
    StarConvex ℝ d₀ (teardrop a d₀ D A) :=
  (convex_teardrop ha0 ha1 d₀ D A).starConvex (center_mem_teardrop ha1 d₀ D A)

/-- A set covered by star-shaped subsets with a common centre is star-shaped. -/
theorem starConvex_of_forall_mem_subset {W : Set ℂ} {c : ℂ}
    (h : ∀ w ∈ W, ∃ S : Set ℂ, StarConvex ℝ c S ∧ w ∈ S ∧ S ⊆ W) : StarConvex ℝ c W := by
  intro w hw a b ha hb hab
  obtain ⟨S, hS, hwS, hSW⟩ := h w hw
  exact hSW (hS hwS ha hb hab)


/-! ### The slice reduction -/

/-- **Row slice, realisation.** If every value `d₀|α|^p + β S J(α) + β^p E` with
`|α|^p + β^p m = 1`, `β ≥ 0`, lies in `W`, then so does the whole teardrop with exponent
`a = 1/q = 1 - 1/p`. -/
theorem rowSlice_subset {p : ℝ} (hp : 1 < p) {d₀ S E : ℂ} {m : ℝ} (hm : 0 < m) {W : Set ℂ}
    (hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * m = 1 →
      d₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * S * dualC p α + ((β ^ p : ℝ) : ℂ) * E ∈ W) :
    teardrop (1 - 1 / p) d₀ (E / m) (S * (((m ^ (1 / p))⁻¹ : ℝ) : ℂ)) ⊆ W := by
  rintro z ⟨t, ⟨ht0, ht1⟩, v, hv, rfl⟩
  have hp0 : 0 < p := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hτ : 0 ≤ t ^ (1 / p) := Real.rpow_nonneg ht0 _
  have hα : ‖((t ^ (1 / p) : ℝ) : ℂ) * starRingEnd ℂ v‖ = t ^ (1 / p) := by
    rw [norm_mul, Complex.norm_conj, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ]
  have hβ0 : 0 ≤ ((1 - t) / m) ^ (1 / p) := Real.rpow_nonneg (div_nonneg h1t hm.le) _
  have hβp : (((1 - t) / m) ^ (1 / p)) ^ p = (1 - t) / m :=
    rpow_rpow_inv' hp0 (div_nonneg h1t hm.le)
  have hαp : ‖((t ^ (1 / p) : ℝ) : ℂ) * starRingEnd ℂ v‖ ^ p = t := by
    rw [hα, rpow_rpow_inv' hp0 ht0]
  have hmem := hW (((t ^ (1 / p) : ℝ) : ℂ) * starRingEnd ℂ v) (((1 - t) / m) ^ (1 / p)) hβ0
    (by rw [hαp, hβp]; field_simp; ring)
  have hdual : dualC p (((t ^ (1 / p) : ℝ) : ℂ) * starRingEnd ℂ v)
      = ((t ^ (1 - 1 / p) : ℝ) : ℂ) * v := by
    unfold dualC
    rw [hα, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← rpow_inv_pow_sub_one hp0 ht0,
      ← rpow_mul_self_sub_two hp hτ, Complex.ofReal_mul]
    ring
  rw [hαp, hβp, hdual] at hmem
  convert hmem using 1
  have hβ : ((1 - t) / m) ^ (1 / p) = (1 - t) ^ (1 / p) * (m ^ (1 / p))⁻¹ := by
    rw [Real.div_rpow h1t hm.le, div_eq_mul_inv]
  rw [hβ]
  unfold profile
  rw [show (1 : ℝ) - (1 - 1 / p) = 1 / p by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Row slice, the given point.** The pairing of `x = x₀ e_{i₀} + y` lies in the teardrop. -/
theorem rowSlice_mem {p : ℝ} (hp : 1 < p) (d₀ S E : ℂ) {m : ℝ} (hm : 0 < m) {x₀ : ℂ}
    (hx : ‖x₀‖ ^ p + m = 1) :
    d₀ * ((‖x₀‖ ^ p : ℝ) : ℂ) + S * dualC p x₀ + E ∈
      teardrop (1 - 1 / p) d₀ (E / m) (S * (((m ^ (1 / p))⁻¹ : ℝ) : ℂ)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨‖x₀‖ ^ p, ⟨Real.rpow_nonneg (norm_nonneg _) _, by linarith⟩, starRingEnd ℂ (phase x₀),
    by rw [Complex.norm_conj, norm_phase], ?_⟩
  have h1 : 1 - ‖x₀‖ ^ p = m := by linarith
  have hprof : profile (1 - 1 / p) (‖x₀‖ ^ p) = ‖x₀‖ ^ (p - 1) * m ^ (1 / p) := by
    unfold profile
    rw [rpow_pow_conj hp0 (norm_nonneg _), h1, show (1 : ℝ) - (1 - 1 / p) = 1 / p by ring]
  have hdual : dualC p x₀ = starRingEnd ℂ (phase x₀) * ((‖x₀‖ ^ (p - 1) : ℝ) : ℂ) := by
    have hc : starRingEnd ℂ x₀ = starRingEnd ℂ (phase x₀) * ((‖x₀‖ : ℝ) : ℂ) := by
      conv_lhs => rw [← norm_mul_phase x₀]
      rw [map_mul, Complex.conj_ofReal, mul_comm]
    unfold dualC
    rw [hc, ← rpow_mul_self_sub_two hp (norm_nonneg x₀), Complex.ofReal_mul]
    ring
  have hm1 : (1 : ℂ) - ((‖x₀‖ ^ p : ℝ) : ℂ) = (m : ℂ) := by rw [← h1]; push_cast; ring
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : ((m ^ (1 / p) : ℝ) : ℂ) * (((m ^ (1 / p))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne', Complex.ofReal_one]
  rw [hprof, hdual, hm1, Complex.ofReal_mul, mul_div_cancel₀ _ hm']
  linear_combination (-(S * starRingEnd ℂ (phase x₀) * ((‖x₀‖ ^ (p - 1) : ℝ) : ℂ))) * hmp

/-- **Column slice, realisation** (exponent `a = 1/p`). -/
theorem colSlice_subset {p : ℝ} (hp : 1 < p) {d₀ B E : ℂ} {m : ℝ} (hm : 0 < m) {W : Set ℂ}
    (hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * m = 1 →
      d₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B + ((β ^ p : ℝ) : ℂ) * E ∈ W) :
    teardrop (1 / p) d₀ (E / m) (B * (((m ^ (1 - 1 / p))⁻¹ : ℝ) : ℂ)) ⊆ W := by
  rintro z ⟨t, ⟨ht0, ht1⟩, v, hv, rfl⟩
  have hp0 : 0 < p := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hτ : 0 ≤ t ^ (1 / p) := Real.rpow_nonneg ht0 _
  have hα : ‖((t ^ (1 / p) : ℝ) : ℂ) * v‖ = t ^ (1 / p) := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hτ]
  have hβ0 : 0 ≤ ((1 - t) / m) ^ (1 / p) := Real.rpow_nonneg (div_nonneg h1t hm.le) _
  have hβp : (((1 - t) / m) ^ (1 / p)) ^ p = (1 - t) / m :=
    rpow_rpow_inv' hp0 (div_nonneg h1t hm.le)
  have hαp : ‖((t ^ (1 / p) : ℝ) : ℂ) * v‖ ^ p = t := by rw [hα, rpow_rpow_inv' hp0 ht0]
  have hmem := hW (((t ^ (1 / p) : ℝ) : ℂ) * v) (((1 - t) / m) ^ (1 / p)) hβ0
    (by rw [hαp, hβp]; field_simp; ring)
  have hβq : (((1 - t) / m) ^ (1 / p)) ^ (p - 1)
      = (1 - t) ^ (1 - 1 / p) * (m ^ (1 - 1 / p))⁻¹ := by
    rw [rpow_inv_pow_sub_one hp0 (div_nonneg h1t hm.le), Real.div_rpow h1t hm.le, div_eq_mul_inv]
  rw [hαp, hβp, hβq] at hmem
  convert hmem using 1
  unfold profile
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Column slice, the given point.** -/
theorem colSlice_mem {p : ℝ} (hp : 1 < p) (d₀ B E : ℂ) {m : ℝ} (hm : 0 < m) {x₀ : ℂ}
    (hx : ‖x₀‖ ^ p + m = 1) :
    d₀ * ((‖x₀‖ ^ p : ℝ) : ℂ) + x₀ * B + E ∈
      teardrop (1 / p) d₀ (E / m) (B * (((m ^ (1 - 1 / p))⁻¹ : ℝ) : ℂ)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨‖x₀‖ ^ p, ⟨Real.rpow_nonneg (norm_nonneg _) _, by linarith⟩, phase x₀,
    norm_phase x₀, ?_⟩
  have h1 : 1 - ‖x₀‖ ^ p = m := by linarith
  have hprof : profile (1 / p) (‖x₀‖ ^ p) = ‖x₀‖ * m ^ (1 - 1 / p) := by
    unfold profile
    rw [rpow_pow_inv hp0 (norm_nonneg _), h1]
  have hm1 : (1 : ℂ) - ((‖x₀‖ ^ p : ℝ) : ℂ) = (m : ℂ) := by rw [← h1]; push_cast; ring
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : ((m ^ (1 - 1 / p) : ℝ) : ℂ) * (((m ^ (1 - 1 / p))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne', Complex.ofReal_one]
  have hph := norm_mul_phase x₀
  rw [hprof, hm1, Complex.ofReal_mul, mul_div_cancel₀ _ hm']
  linear_combination (-(x₀ * B)) * hmp + (-(B * (((m ^ (1 - 1 / p)) : ℝ) : ℂ)
    * (((m ^ (1 - 1 / p))⁻¹ : ℝ) : ℂ))) * hph

/-- **Row slice, star-shaped piece.** -/
theorem rowHub_slice {p : ℝ} (hp : 1 < p) {W : Set ℂ} {d₀ S E x₀ : ℂ} {m : ℝ} (hm0 : 0 ≤ m)
    (hx : ‖x₀‖ ^ p + m = 1) (hdeg : m = 0 → S = 0 ∧ E = 0)
    (hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * m = 1 →
      d₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * S * dualC p α + ((β ^ p : ℝ) : ℂ) * E ∈ W) :
    ∃ U : Set ℂ, StarConvex ℝ d₀ U ∧ d₀ * ((‖x₀‖ ^ p : ℝ) : ℂ) + S * dualC p x₀ + E ∈ U ∧
      U ⊆ W := by
  have hp0 : 0 < p := by linarith
  rcases hm0.eq_or_lt with h0 | h0
  · obtain ⟨hS, hE⟩ := hdeg h0.symm
    have hx1 : ‖x₀‖ ^ p = 1 := by linarith
    refine ⟨{d₀}, starConvex_singleton d₀, by simp [hS, hE, hx1], ?_⟩
    rintro _ rfl
    have := hW 1 0 le_rfl (by rw [← h0]; simp)
    simpa [hS, hE, Real.zero_rpow hp0.ne'] using this
  · have ha0 : 0 < 1 - 1 / p := by
      have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
      linarith
    have ha1 : 1 - 1 / p < 1 := by have : 0 < 1 / p := by positivity
                                   linarith
    exact ⟨_, starConvex_teardrop ha0 ha1 _ _ _, rowSlice_mem hp d₀ S E h0 hx,
      rowSlice_subset hp h0 hW⟩

/-- **Column slice, star-shaped piece.** -/
theorem colHub_slice {p : ℝ} (hp : 1 < p) {W : Set ℂ} {d₀ B E x₀ : ℂ} {m : ℝ} (hm0 : 0 ≤ m)
    (hx : ‖x₀‖ ^ p + m = 1) (hdeg : m = 0 → B = 0 ∧ E = 0)
    (hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * m = 1 →
      d₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B + ((β ^ p : ℝ) : ℂ) * E ∈ W) :
    ∃ U : Set ℂ, StarConvex ℝ d₀ U ∧ d₀ * ((‖x₀‖ ^ p : ℝ) : ℂ) + x₀ * B + E ∈ U ∧ U ⊆ W := by
  have hp0 : 0 < p := by linarith
  rcases hm0.eq_or_lt with h0 | h0
  · obtain ⟨hB, hE⟩ := hdeg h0.symm
    have hx1 : ‖x₀‖ ^ p = 1 := by linarith
    refine ⟨{d₀}, starConvex_singleton d₀, by simp [hB, hE, hx1], ?_⟩
    rintro _ rfl
    have := hW 1 0 le_rfl (by rw [← h0]; simp)
    simpa [hB, hE, Real.zero_rpow hp0.ne'] using this
  · have ha0 : 0 < 1 / p := by positivity
    have ha1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    exact ⟨_, starConvex_teardrop ha0 ha1 _ _ _, colSlice_mem hp d₀ B E h0 hx,
      colSlice_subset hp h0 hW⟩

/-! ### Coordinatewise identities -/

section Coord

variable {ι : Type}

lemma term_scale {p : ℝ} (hp : 0 < p) {β : ℝ} (hβ : 0 ≤ β) (u w : ℂ) :
    ((β : ℂ) * u) * starRingEnd ℂ ((β : ℂ) * w) * ((‖(β : ℂ) * w‖ ^ (p - 2) : ℝ) : ℂ)
      = ((β ^ p : ℝ) : ℂ) * (u * starRingEnd ℂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ)) := by
  rcases hβ.eq_or_lt with h | h
  · subst h; simp [Real.zero_rpow hp.ne']
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, Real.mul_rpow hβ (norm_nonneg _),
      map_mul, Complex.conj_ofReal, ← rpow_sub_two_mul_sq (p := p) h]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring

lemma term_scale_add {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 ≤ β) (α b u w : ℂ) :
    (α * b + (β : ℂ) * u) * starRingEnd ℂ ((β : ℂ) * w) * ((‖(β : ℂ) * w‖ ^ (p - 2) : ℝ) : ℂ)
      = α * ((β ^ (p - 1) : ℝ) : ℂ) * (b * starRingEnd ℂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ))
        + ((β ^ p : ℝ) : ℂ) * (u * starRingEnd ℂ w * ((‖w‖ ^ (p - 2) : ℝ) : ℂ)) := by
  have hp0 : 0 < p := by linarith
  rcases hβ.eq_or_lt with h | h
  · subst h; simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, Real.mul_rpow hβ (norm_nonneg _),
      map_mul, Complex.conj_ofReal, ← rpow_sub_two_mul_sq (p := p) h,
      ← rpow_mul_self_sub_two hp hβ]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring

/-- Coordinates of the row-hub pairing along the slice. -/
lemma rowTerm {p : ℝ} (hp : 0 < p) [DecidableEq ι] {i₀ : ι} {α d₀ S : ℂ} {β : ℝ} (hβ : 0 ≤ β)
    {v Tv y Ty : ι → ℂ} (hv : ∀ j, v j = if j = i₀ then α else (β : ℂ) * y j) (hy0 : y i₀ = 0)
    (hTi : Tv i₀ = α * d₀ + (β : ℂ) * S) (hTj : ∀ j, j ≠ i₀ → Tv j = (β : ℂ) * Ty j) (j : ι) :
    Tv j * starRingEnd ℂ (v j) * ((‖v j‖ ^ (p - 2) : ℝ) : ℂ) =
      (if j = i₀ then d₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * S * dualC p α else 0)
        + ((β ^ p : ℝ) : ℂ) * (Ty j * starRingEnd ℂ (y j) * ((‖y j‖ ^ (p - 2) : ℝ) : ℂ)) := by
  by_cases hj : j = i₀
  · subst hj
    rw [hv, hTi, hy0]
    simp only [↓reduceIte]
    have h := mul_dualC hp α
    unfold dualC at h ⊢
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    linear_combination d₀ * h
  · rw [hv, hTj j hj]
    simp only [hj, ↓reduceIte, zero_add]
    exact term_scale hp hβ _ _

/-- Coordinates of the column-hub pairing along the slice. -/
lemma colTerm {p : ℝ} (hp : 1 < p) [DecidableEq ι] {i₀ : ι} {α d₀ : ℂ} {β : ℝ} (hβ : 0 ≤ β)
    {v Tv y Ty b : ι → ℂ} (hv : ∀ j, v j = if j = i₀ then α else (β : ℂ) * y j) (hy0 : y i₀ = 0)
    (hTi : Tv i₀ = α * d₀) (hTj : ∀ j, j ≠ i₀ → Tv j = α * b j + (β : ℂ) * Ty j) (j : ι) :
    Tv j * starRingEnd ℂ (v j) * ((‖v j‖ ^ (p - 2) : ℝ) : ℂ) =
      (if j = i₀ then d₀ * ((‖α‖ ^ p : ℝ) : ℂ) else 0)
        + α * ((β ^ (p - 1) : ℝ) : ℂ) * (b j * starRingEnd ℂ (y j) * ((‖y j‖ ^ (p - 2) : ℝ) : ℂ))
        + ((β ^ p : ℝ) : ℂ) * (Ty j * starRingEnd ℂ (y j) * ((‖y j‖ ^ (p - 2) : ℝ) : ℂ)) := by
  have hp0 : 0 < p := by linarith
  by_cases hj : j = i₀
  · subst hj
    rw [hv, hTi, hy0]
    simp only [↓reduceIte]
    have h := mul_dualC hp0 α
    unfold dualC at h
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    linear_combination d₀ * h
  · rw [hv, hTj j hj]
    simp only [hj, ↓reduceIte, zero_add]
    exact term_scale_add hp hβ _ _ _ _

/-- Coordinates of the `p`-th power of the norm along the slice. -/
lemma massTerm {p : ℝ} (hp : 0 < p) [DecidableEq ι] {i₀ : ι} {α : ℂ} {β : ℝ} (hβ : 0 ≤ β)
    {v y : ι → ℂ} (hv : ∀ j, v j = if j = i₀ then α else (β : ℂ) * y j) (hy0 : y i₀ = 0)
    (j : ι) : ‖v j‖ ^ p = (if j = i₀ then ‖α‖ ^ p else 0) + β ^ p * ‖y j‖ ^ p := by
  by_cases hj : j = i₀
  · subst hj; rw [hv, hy0, norm_zero, Real.zero_rpow hp.ne']; simp
  · rw [hv]
    simp only [hj, ↓reduceIte, zero_add]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ, Real.mul_rpow hβ (norm_nonneg _)]

end Coord


/-! ### Finite index types: `ℓ_p^n` -/

section Finite

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mulVec_slice (T : Matrix ι ι ℂ) (i₀ : ι) (α β : ℂ) {y : ι → ℂ} (hy0 : y i₀ = 0) (j : ι) :
    (T *ᵥ (fun k => if k = i₀ then α else β * y k)) j = T j i₀ * α + β * (T *ᵥ y) j := by
  simp only [Matrix.mulVec, dotProduct]
  have h : ∀ k, T j k * (if k = i₀ then α else β * y k)
      = (if k = i₀ then T j i₀ * α else 0) + β * (T j k * y k) := by
    intro k
    by_cases hk : k = i₀
    · subst hk; simp [hy0]
    · simp only [hk, ↓reduceIte, zero_add]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]

omit [DecidableEq ι] in
lemma mulVec_rowHub {T : Matrix ι ι ℂ} {i₀ : ι} (hT : ∀ j k, j ≠ k → j ≠ i₀ → T j k = 0)
    (x : ι → ℂ) {j : ι} (hj : j ≠ i₀) : (T *ᵥ x) j = T j j * x j := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_single j (fun k _ hk => by rw [hT j k (Ne.symm hk) hj, zero_mul])
    (by simp)

lemma mulVec_colHub {T : Matrix ι ι ℂ} {i₀ : ι} (hT : ∀ j k, j ≠ k → k ≠ i₀ → T j k = 0)
    {y : ι → ℂ} (hy0 : y i₀ = 0) (j : ι) : (T *ᵥ y) j = T j j * y j := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
  by_cases hki : k = i₀
  · rw [hki, hy0, mul_zero]
  · rw [hT j k (Ne.symm hk) hki, zero_mul]

lemma mass_slice {p : ℝ} (hp : 0 < p) {i₀ : ι} {y : ι → ℂ} (hy0 : y i₀ = 0) (α : ℂ) {β : ℝ}
    (hβ : 0 ≤ β) :
    ∑ j, ‖(fun k => if k = i₀ then α else (β : ℂ) * y k) j‖ ^ p
      = ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p := by
  rw [Finset.sum_congr rfl (fun j _ => massTerm hp hβ (fun _ => rfl) hy0 j)]
  simp [Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq ι] in
lemma eq_zero_of_mass_eq_zero {p : ℝ} (hp : 0 < p) {y : ι → ℂ} (h : ∑ j, ‖y j‖ ^ p = 0) :
    y = 0 := by
  funext j
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg (y k)) p)).1
    h j (Finset.mem_univ _)
  exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp h')

/-- **Row hubs on `ℓ_p^n`.** Let `1 < p < ∞` and let `T` be a matrix whose off-diagonal entries all
lie in row `i₀` (`T j k = 0` for `j ≠ k`, `j ≠ i₀`); the diagonal is arbitrary. Then `W(T)` is
star-shaped with respect to `T i₀ i₀` (no closure). -/
theorem starConvex_spatialRangeN_of_rowHub {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → j ≠ i₀ → T j k = 0) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) := by
  have hp0 : 0 < p := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, rfl⟩
  set y : ι → ℂ := fun j => if j = i₀ then 0 else x j with hydef
  have hy0 : y i₀ = 0 := by simp [hydef]
  let vec : ℂ → ℝ → ι → ℂ := fun α β j => if j = i₀ then α else (β : ℂ) * y j
  have hxeq : vec (x i₀) 1 = x := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [vec]
    · simp [vec, hydef, hj]
  have hpair : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → pairingN p T (vec α β) =
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * (T *ᵥ y) i₀ * dualC p α
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y := by
    intro α β hβ
    have hTi : (T *ᵥ vec α β) i₀ = α * T i₀ i₀ + (β : ℂ) * (T *ᵥ y) i₀ := by
      rw [mulVec_slice T i₀ α β hy0]; ring
    have hTj : ∀ j, j ≠ i₀ → (T *ᵥ vec α β) j = (β : ℂ) * (T *ᵥ y) j := by
      intro j hj
      rw [mulVec_rowHub hT _ hj, mulVec_rowHub hT _ hj]
      simp only [vec, hj, ↓reduceIte]; ring
    unfold pairingN
    rw [Finset.sum_congr rfl (fun j _ => rowTerm hp0 hβ (fun _ => rfl) hy0 hTi hTj j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hmass : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      ∑ j, ‖vec α β j‖ ^ p = ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p :=
    fun α β hβ => mass_slice hp0 hy0 α hβ
  have hxm : ‖x i₀‖ ^ p + ∑ j, ‖y j‖ ^ p = 1 := by
    have h := hmass (x i₀) 1 zero_le_one
    rw [hxeq, hx, Real.one_rpow, one_mul] at h
    exact h.symm
  have hw : pairingN p T x = T i₀ i₀ * ((‖x i₀‖ ^ p : ℝ) : ℂ) + (T *ᵥ y) i₀ * dualC p (x i₀)
      + pairingN p T y := by
    have h := hpair (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [h]; simp
  have hdeg : ∑ j, ‖y j‖ ^ p = 0 → (T *ᵥ y) i₀ = 0 ∧ pairingN p T y = 0 := by
    intro h0
    have hy' := eq_zero_of_mass_eq_zero hp0 h0
    rw [hy']
    exact ⟨by simp, by simp [pairingN]⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p = 1 →
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * (T *ᵥ y) i₀ * dualC p α
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y ∈ spatialRangeN p T :=
    fun α β hβ h1 => ⟨vec α β, by rw [hmass α β hβ, h1], (hpair α β hβ).symm⟩
  rw [hw]
  exact rowHub_slice hp (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (y j)) p)
    hxm hdeg hW

/-- **Column hubs on `ℓ_p^n`.** Let `1 < p < ∞` and let `T` be a matrix whose off-diagonal
entries all lie in column `i₀` (`T j k = 0` for `j ≠ k`, `k ≠ i₀`); the diagonal is arbitrary.
Then `W(T)` is star-shaped with respect to `T i₀ i₀` (no closure). -/
theorem starConvex_spatialRangeN_of_colHub {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → k ≠ i₀ → T j k = 0) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) := by
  have hp0 : 0 < p := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, rfl⟩
  set y : ι → ℂ := fun j => if j = i₀ then 0 else x j with hydef
  have hy0 : y i₀ = 0 := by simp [hydef]
  let vec : ℂ → ℝ → ι → ℂ := fun α β j => if j = i₀ then α else (β : ℂ) * y j
  have hxeq : vec (x i₀) 1 = x := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [vec]
    · simp [vec, hydef, hj]
  set B : ℂ := ∑ j, T j i₀ * starRingEnd ℂ (y j) * ((‖y j‖ ^ (p - 2) : ℝ) : ℂ) with hB
  have hpair : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → pairingN p T (vec α β) =
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y := by
    intro α β hβ
    have hTi : (T *ᵥ vec α β) i₀ = α * T i₀ i₀ := by
      rw [mulVec_slice T i₀ α β hy0, mulVec_colHub hT hy0, hy0]; ring
    have hTj : ∀ j, j ≠ i₀ → (T *ᵥ vec α β) j = α * T j i₀ + (β : ℂ) * (T *ᵥ y) j := by
      intro j _
      rw [mulVec_slice T i₀ α β hy0]; ring
    unfold pairingN
    rw [Finset.sum_congr rfl (fun j _ => colTerm hp hβ (b := fun j => T j i₀) (fun _ => rfl) hy0
      hTi hTj j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum, hB]
  have hmass : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      ∑ j, ‖vec α β j‖ ^ p = ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p :=
    fun α β hβ => mass_slice hp0 hy0 α hβ
  have hxm : ‖x i₀‖ ^ p + ∑ j, ‖y j‖ ^ p = 1 := by
    have h := hmass (x i₀) 1 zero_le_one
    rw [hxeq, hx, Real.one_rpow, one_mul] at h
    exact h.symm
  have hw : pairingN p T x = T i₀ i₀ * ((‖x i₀‖ ^ p : ℝ) : ℂ) + x i₀ * B + pairingN p T y := by
    have h := hpair (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [h]; simp
  have hdeg : ∑ j, ‖y j‖ ^ p = 0 → B = 0 ∧ pairingN p T y = 0 := by
    intro h0
    have hy' := eq_zero_of_mass_eq_zero hp0 h0
    rw [hB, hy']
    exact ⟨by simp, by simp [pairingN]⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p = 1 →
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y ∈ spatialRangeN p T :=
    fun α β hβ h1 => ⟨vec α β, by rw [hmass α β hβ, h1], (hpair α β hβ).symm⟩
  rw [hw]
  exact colHub_slice hp (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (y j)) p)
    hxm hdeg hW

/-- The hub diagonal entry belongs to `W(T)` (it is the value at `e_{i₀}`). -/
theorem diag_mem_spatialRangeN_hub {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (i₀ : ι) :
    T i₀ i₀ ∈ spatialRangeN p T :=
  LpCrouzeixAndHermitianRigidity.diag_mem_spatialRangeN (by linarith) T i₀

end Finite


/-! ### Arbitrary index types: `ℓ_p(ι)`, e.g. `ℓ_p(ℕ)` -/

section LpSpace

open scoped ENNReal
open OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped

variable {ι : Type} [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
lemma lp_single_apply_eq (i₀ j : ι) :
    (lp.single p i₀ (1 : ℂ) : lp (fun _ : ι => ℂ) p) j = if j = i₀ then 1 else 0 := by
  by_cases h : j = i₀
  · subst h; simp
  · rw [lp.single_apply_ne p i₀ _ h]; simp [h]

/-- The value at `e_{i₀}`: `T e_{i₀}` evaluated at `i₀` lies in `W(T)` on `ℓ_p(ι)`. -/
theorem single_mem_lpSpatialRange (hp : 0 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (i₀ : ι) :
    T (lp.single p i₀ 1) i₀ ∈ lpSpatialRange T := by
  have hpos : 0 < p := by
    rcases eq_or_ne p 0 with h | h
    · simp [h] at hp
    · exact pos_iff_ne_zero.2 h
  refine ⟨lp.single p i₀ 1, by rw [lp.norm_single hpos]; simp, ?_⟩
  have : lpPairingTerm T (lp.single p i₀ 1) =
      fun j => if j = i₀ then T (lp.single p i₀ 1) i₀ else 0 := by
    funext j
    unfold lpPairingTerm
    rw [lp_single_apply_eq]
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  rw [this]
  exact hasSum_ite_eq i₀ _

omit [Fact (1 ≤ p)] in
/-- Data of the slice through a unit vector `x = x_{i₀} e_{i₀} + y` on `ℓ_p(ι)`. -/
lemma lp_slice_data (hp : 0 < p.toReal) (x : lp (fun _ : ι => ℂ) p) (i₀ : ι) :
    ∃ y : lp (fun _ : ι => ℂ) p, y i₀ = 0 ∧
      (x i₀ • lp.single p i₀ 1 + ((1 : ℝ) : ℂ) • y : lp (fun _ : ι => ℂ) p) = x ∧
      (∀ (α : ℂ) (β : ℝ) (j : ι), (α • lp.single p i₀ 1 + (β : ℂ) • y : lp (fun _ : ι => ℂ) p) j
        = if j = i₀ then α else (β : ℂ) * y j) ∧
      (∀ (α : ℂ) (β : ℝ), 0 ≤ β →
        ‖(α • lp.single p i₀ 1 + (β : ℂ) • y : lp (fun _ : ι => ℂ) p)‖ ^ p.toReal
          = ‖α‖ ^ p.toReal + β ^ p.toReal * ‖y‖ ^ p.toReal) := by
  set e : lp (fun _ : ι => ℂ) p := lp.single p i₀ 1 with he
  have he' : ∀ j, e j = if j = i₀ then 1 else 0 := lp_single_apply_eq i₀
  set y : lp (fun _ : ι => ℂ) p := x - x i₀ • e with hydef
  have hy : ∀ j, y j = if j = i₀ then 0 else x j := by
    intro j
    rw [hydef, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he']
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  have hy0 : y i₀ = 0 := by rw [hy]; simp
  have hv : ∀ (α : ℂ) (β : ℝ) (j : ι), (α • e + (β : ℂ) • y : lp (fun _ : ι => ℂ) p) j
      = if j = i₀ then α else (β : ℂ) * y j := by
    intro α β j
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, he']
    by_cases hj : j = i₀
    · subst hj; simp [hy0]
    · simp [hj]
  refine ⟨y, hy0, ?_, hv, ?_⟩
  · ext j
    rw [hv, hy]
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  · intro α β hβ
    have h1 := lp.hasSum_norm hp (α • e + (β : ℂ) • y : lp (fun _ : ι => ℂ) p)
    have hf : (fun j => ‖(α • e + (β : ℂ) • y : lp (fun _ : ι => ℂ) p) j‖ ^ p.toReal)
        = fun j => (if j = i₀ then ‖α‖ ^ p.toReal else 0) + β ^ p.toReal * ‖y j‖ ^ p.toReal :=
      funext fun j => massTerm hp hβ (hv α β) hy0 j
    rw [hf] at h1
    exact h1.unique ((hasSum_ite_eq i₀ _).add ((lp.hasSum_norm hp y).mul_left _))

/-- **Row hubs on `ℓ_p(ι)`** (`1 < p < ∞`, any index type, e.g. `ℓ_p(ℕ)`). Let `T` be a bounded
operator with `(T x)ⱼ = dⱼ xⱼ` for all `j ≠ i₀` (all off-diagonal entries lie in row `i₀`; the
diagonal `d` is arbitrary) and `(T e_{i₀})_{i₀} = d_{i₀}`. Then `W(T)` is star-shaped with respect
to `d_{i₀}` (no closure). -/
theorem starConvex_lpSpatialRange_of_rowHub (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d : ι → ℂ}
    (hrow : ∀ x j, j ≠ i₀ → T x j = d j * x j) (hd : T (lp.single p i₀ 1) i₀ = d i₀) :
    StarConvex ℝ (d i₀) (lpSpatialRange T) := by
  have hp0 : 0 < p.toReal := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, hxw⟩
  obtain ⟨y, hy0, hxeq, hv, hnorm⟩ := lp_slice_data hp0 x i₀
  obtain ⟨E, hE⟩ : ∃ E, HasSum (lpPairingTerm T y) E := ⟨_, (summable_lpPairingTerm hp T y).hasSum⟩
  have hsum : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → HasSum (lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y))
      (d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
        + ((β ^ p.toReal : ℝ) : ℂ) * E) := by
    intro α β hβ
    have hTi : T (α • lp.single p i₀ 1 + (β : ℂ) • y) i₀ = α * d i₀ + (β : ℂ) * T y i₀ := by
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hd]
    have hTj : ∀ j, j ≠ i₀ → T (α • lp.single p i₀ 1 + (β : ℂ) • y) j = (β : ℂ) * T y j := by
      intro j hj
      rw [hrow _ j hj, hrow _ j hj, hv]
      simp only [hj, ↓reduceIte]; ring
    have hf : lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y) = fun j =>
        (if j = i₀ then d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
          else 0) + ((β ^ p.toReal : ℝ) : ℂ) * lpPairingTerm T y j :=
      funext fun j => rowTerm hp0 hβ (hv α β) hy0 hTi hTj j
    rw [hf]
    exact (hasSum_ite_eq i₀ _).add (hE.mul_left _)
  have hxm : ‖x i₀‖ ^ p.toReal + ‖y‖ ^ p.toReal = 1 := by
    have h := hnorm (x i₀) 1 zero_le_one
    rw [hxeq, hx] at h
    simp only [Real.one_rpow, one_mul] at h
    linarith
  have hw : w = d i₀ * ((‖x i₀‖ ^ p.toReal : ℝ) : ℂ) + T y i₀ * dualC p.toReal (x i₀) + E := by
    have h := hsum (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [hxw.unique h]; simp
  have hdeg : ‖y‖ ^ p.toReal = 0 → T y i₀ = 0 ∧ E = 0 := by
    intro h0
    have hy' : y = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp h0)
    subst hy'
    refine ⟨by simp, ?_⟩
    have : lpPairingTerm T 0 = 0 := by funext j; simp [lpPairingTerm]
    rw [this] at hE
    exact hE.unique hasSum_zero
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p.toReal + β ^ p.toReal * ‖y‖ ^ p.toReal = 1 →
      d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
        + ((β ^ p.toReal : ℝ) : ℂ) * E ∈ lpSpatialRange T :=
    fun α β hβ h1 => ⟨_, norm_eq_one_of_rpow hp0 (norm_nonneg _) (by rw [hnorm α β hβ, h1]),
      hsum α β hβ⟩
  rw [hw]
  exact rowHub_slice hp (Real.rpow_nonneg (norm_nonneg _) _) hxm hdeg hW

/-- **Column hubs on `ℓ_p(ι)`** (`1 < p < ∞`, any index type, e.g. `ℓ_p(ℕ)`). Let `T` be a bounded
operator with `T y = diag(d) y` for every `y` with `y_{i₀} = 0` (all off-diagonal entries lie in
column `i₀`; the diagonal `d` is arbitrary) and `(T e_{i₀})_{i₀} = d_{i₀}`. Then `W(T)` is
star-shaped with respect to `d_{i₀}` (no closure). -/
theorem starConvex_lpSpatialRange_of_colHub (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d : ι → ℂ}
    (hcol : ∀ y : lp (fun _ : ι => ℂ) p, y i₀ = 0 → ∀ j, T y j = d j * y j)
    (hd : T (lp.single p i₀ 1) i₀ = d i₀) :
    StarConvex ℝ (d i₀) (lpSpatialRange T) := by
  have hp0 : 0 < p.toReal := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, hxw⟩
  obtain ⟨y, hy0, hxeq, hv, hnorm⟩ := lp_slice_data hp0 x i₀
  obtain ⟨E, hE⟩ : ∃ E, HasSum (lpPairingTerm T y) E := ⟨_, (summable_lpPairingTerm hp T y).hasSum⟩
  set P : ι → ℂ := fun j => T (lp.single p i₀ 1) j * starRingEnd ℂ (y j)
    * ((‖y j‖ ^ (p.toReal - 2) : ℝ) : ℂ) with hP
  have hpt : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y) =
      fun j => (if j = i₀ then d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) else 0)
        + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * P j
        + ((β ^ p.toReal : ℝ) : ℂ) * lpPairingTerm T y j := by
    intro α β hβ
    have hTi : T (α • lp.single p i₀ 1 + (β : ℂ) • y) i₀ = α * d i₀ := by
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hd, hcol y hy0 i₀, hy0, mul_zero, add_zero]
    have hTj : ∀ j, j ≠ i₀ → T (α • lp.single p i₀ 1 + (β : ℂ) • y) j
        = α * T (lp.single p i₀ 1) j + (β : ℂ) * T y j := by
      intro j _
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    exact funext fun j => colTerm hp hβ (b := fun j => T (lp.single p i₀ 1) j) (hv α β) hy0 hTi
      hTj j
  have hPs : Summable P := by
    have h1 := summable_lpPairingTerm hp T ((1 : ℂ) • lp.single p i₀ 1 + ((1 : ℝ) : ℂ) • y)
    rw [hpt 1 1 zero_le_one] at h1
    have h2 := (h1.sub ((hasSum_ite_eq i₀ (d i₀ * ((‖(1 : ℂ)‖ ^ p.toReal : ℝ) : ℂ))).summable)).sub
      (hE.summable.mul_left ((((1 : ℝ) ^ p.toReal : ℝ) : ℂ)))
    convert h2 using 1
    funext j
    simp only [norm_one, Real.one_rpow, Complex.ofReal_one, one_mul, mul_one]
    ring
  obtain ⟨B, hB⟩ : ∃ B, HasSum P B := ⟨_, hPs.hasSum⟩
  have hsum : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → HasSum (lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y))
      (d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * B
        + ((β ^ p.toReal : ℝ) : ℂ) * E) := by
    intro α β hβ
    rw [hpt α β hβ]
    exact ((hasSum_ite_eq i₀ _).add (hB.mul_left _)).add (hE.mul_left _)
  have hxm : ‖x i₀‖ ^ p.toReal + ‖y‖ ^ p.toReal = 1 := by
    have h := hnorm (x i₀) 1 zero_le_one
    rw [hxeq, hx] at h
    simp only [Real.one_rpow, one_mul] at h
    linarith
  have hw : w = d i₀ * ((‖x i₀‖ ^ p.toReal : ℝ) : ℂ) + x i₀ * B + E := by
    have h := hsum (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [hxw.unique h]; simp
  have hdeg : ‖y‖ ^ p.toReal = 0 → B = 0 ∧ E = 0 := by
    intro h0
    have hy' : y = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp h0)
    subst hy'
    have hP0 : P = 0 := by funext j; simp [hP]
    have hT0 : lpPairingTerm T 0 = 0 := by funext j; simp [lpPairingTerm]
    rw [hP0] at hB
    rw [hT0] at hE
    exact ⟨hB.unique hasSum_zero, hE.unique hasSum_zero⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p.toReal + β ^ p.toReal * ‖y‖ ^ p.toReal = 1 →
      d i₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * B
        + ((β ^ p.toReal : ℝ) : ℂ) * E ∈ lpSpatialRange T :=
    fun α β hβ h1 => ⟨_, norm_eq_one_of_rpow hp0 (norm_nonneg _) (by rw [hnorm α β hβ, h1]),
      hsum α β hβ⟩
  rw [hw]
  exact colHub_slice hp (Real.rpow_nonneg (norm_nonneg _) _) hxm hdeg hW

/-- The star centre `d_{i₀}` lies in `W(T)` (no closure), for any bounded `T` on `ℓ_p(ι)` with
`(T e_{i₀})_{i₀} = d_{i₀}`. -/
theorem center_mem_lpSpatialRange_of_hub (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d : ι → ℂ}
    (hd : T (lp.single p i₀ 1) i₀ = d i₀) : d i₀ ∈ lpSpatialRange T :=
  hd ▸ single_mem_lpSpatialRange (by linarith) T i₀

end LpSpace


/-! ### `2 × 2` triangular matrices: convexity -/

section TwoByTwo

open Matrix

lemma pairingN_upperTriangular {p : ℝ} (hp : 0 < p) (a b d : ℂ) (x : Fin 2 → ℂ) :
    pairingN p !![a, b; 0, d] x
      = a * ((‖x 0‖ ^ p : ℝ) : ℂ) + b * x 1 * dualC p (x 0) + d * ((‖x 1‖ ^ p : ℝ) : ℂ) := by
  have h0 := mul_dualC hp (x 0)
  have h1 := mul_dualC hp (x 1)
  unfold dualC at h0 h1 ⊢
  simp only [pairingN, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_mul, zero_add]
  linear_combination a * h0 + d * h1

/-- **`2 × 2` triangular matrices.** For `1 < p < ∞`, the spatial numerical range of
`[[a, b], [0, d]]` on `ℓ_p^2` is exactly the teardrop
`{t a + (1-t) d + t^{1/q} (1-t)^{1/p} b v : t ∈ [0,1], |v| = 1}`. -/
theorem spatialRangeN_upperTriangular_eq_teardrop {p : ℝ} (hp : 1 < p) (a b d : ℂ) :
    spatialRangeN p !![a, b; 0, d] = teardrop (1 - 1 / p) a d b := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have ha1 : 1 - 1 / p < 1 := by
    have : 0 < 1 / p := by positivity
    linarith
  apply Set.Subset.antisymm
  · rintro w ⟨x, hx, rfl⟩
    rw [pairingN_upperTriangular hp0]
    simp only [Fin.sum_univ_two] at hx
    rcases (Real.rpow_nonneg (norm_nonneg (x 1)) p).eq_or_lt with h0 | h0
    · have hx1 : x 1 = 0 :=
        norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp h0.symm)
      have hx0 : ‖x 0‖ ^ p = 1 := by rw [← h0] at hx; linarith
      rw [hx1, hx0]
      simpa [dualC, Real.zero_rpow hp0.ne'] using center_mem_teardrop ha1 a d b
    · have hmem := rowSlice_mem hp a (b * x 1) (d * ((‖x 1‖ ^ p : ℝ) : ℂ)) h0 hx
      have hx1 : x 1 ≠ 0 := by
        intro h; rw [h, norm_zero, Real.zero_rpow hp0.ne'] at h0; exact lt_irrefl _ h0
      have hn1 : 0 < ‖x 1‖ := norm_pos_iff.mpr hx1
      have hm' : ((‖x 1‖ ^ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have heq : teardrop (1 - 1 / p) a (d * ((‖x 1‖ ^ p : ℝ) : ℂ) / ((‖x 1‖ ^ p : ℝ) : ℂ))
          (b * x 1 * ((((‖x 1‖ ^ p) ^ (1 / p))⁻¹ : ℝ) : ℂ)) = teardrop (1 - 1 / p) a d b := by
        rw [teardrop_eq_teardropDisk ha0 ha1, teardrop_eq_teardropDisk ha0 ha1,
          mul_div_cancel_right₀ _ hm', norm_mul, norm_mul, Complex.norm_real,
          rpow_pow_inv hp0 (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          mul_assoc, mul_inv_cancel₀ hn1.ne', mul_one]
      rw [← heq]
      exact hmem
  · intro z hz
    have hsub : teardrop (1 - 1 / p) a (d / ((1 : ℝ) : ℂ))
        (b * ((((1 : ℝ) ^ (1 / p))⁻¹ : ℝ) : ℂ)) ⊆ spatialRangeN p !![a, b; 0, d] := by
      refine rowSlice_subset hp one_pos ?_
      intro α β hβ h1
      refine ⟨![α, (β : ℂ)], ?_, ?_⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.norm_real, Real.norm_of_nonneg hβ]
        linarith
      · rw [pairingN_upperTriangular hp0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
          Real.norm_of_nonneg hβ]
        ring
    apply hsub
    simpa using hz

/-- **Convexity for `2 × 2` triangular matrices.** For `1 < p < ∞` and all `a, b, d ∈ ℂ`, the
spatial numerical range of `[[a, b], [0, d]]` on `ℓ_p^2` is convex (no closure). -/
theorem convex_spatialRangeN_upperTriangular {p : ℝ} (hp : 1 < p) (a b d : ℂ) :
    Convex ℝ (spatialRangeN p !![a, b; 0, d]) := by
  have hp0 : 0 < p := by linarith
  rw [spatialRangeN_upperTriangular_eq_teardrop hp]
  refine convex_teardrop ?_ ?_ a d b
  · have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  · have : 0 < 1 / p := by positivity
    linarith

end TwoByTwo

end

end OperatorTheoryNotes.UnequalDiagonalStarShaped
