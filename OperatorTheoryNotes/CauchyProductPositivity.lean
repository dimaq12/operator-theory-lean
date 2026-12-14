import Mathlib

/-!
# Positivity of representing measures for products of generalized Cauchy transforms

For `α > 0` let `M⁺_α(ℝ)` be the cone of positive Borel measures `μ` on `ℝ` with
`∫ (1 + |τ|)^{-α} dμ(τ) < ∞`, and `C_α[μ](z) = ∫ (z + τ)^{-α} dμ(τ)` for `Im z > 0`.
Gomilko and Tomilov (J. Anal. Math. 155 (2025) 103–163; arXiv:2210.03474, final remarks) ask whether for all
`μⱼ ∈ M⁺_{αⱼ}(ℝ)` there is `μ ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[μ]`.  The paper settles the cases `α₁ = α₂ = 1`
(answer: not always) and `α₁ + α₂ = 1` (answer: not always; a criterion is given).

This file collects the elementary, machine-checkable ingredients of the following picture.

* `feynman_beta_identity`: the real Feynman–Beta identity
  `∫₀¹ u^{a-1}(1-u)^{b-1}(u x + (1-u) y)^{-(a+b)} du = B(a,b) x^{-a} y^{-b}`, `x, y > 0`.
  With `x = 1 + s`, `y = 1 + t` this is the computation behind the same-half-line case,
  which is already contained in the paper (Corollary on supports in a half-line).
* `feynman_identity_complex`: the complex Feynman identity
  `∫₀¹ u^{a-1}(1-u)^{b-1}(1 + i x_u)^{-(a+b)} du = B(a,b)(1+is)^{-a}(1+it)^{-b}`,
  `x_u = u s + (1-u) t`, for all real `s, t`, proved by analytic continuation of the real
  identity in the parameter `c` of `(1 + c x)` over `{Im c > 0} ∪ B(0, 1/(1+|s|+|t|))`.
* Sector estimate (`cos_mul_integral_norm_le_norm_integral`,
  `cos_mul_norm_le_re_cpow_neg_of_re_pos`): for `α = α₁ + α₂ ≤ 1` all values `(1 + i x)^{-α}`
  lie in the sector `|arg| ≤ απ/2`.  Combined with the complex Feynman identity this gives
  (`feynman_kernel_bound`), for all real `s, t`,
  `cos(απ/2) ∫₀¹ u^{α₁-1}(1-u)^{α₂-1}(1+|us+(1-u)t|)^{-α} du ≤ B (√2)^α (1+|s|)^{-α₁}(1+|t|)^{-α₂}`,
  and (`feynman_mass_bound`) the positive Feynman measure of `μ₁ ⊗ μ₂` has finite `M_α`-mass
  for arbitrary `μⱼ ∈ M⁺_{αⱼ}` when `α < 1`.  With the paper's representation theorem for
  the Feynman measure (Theorem `elprodC`, whose hypothesis is exactly this finiteness) the
  answer to the question is positive on the open triangle `α₁ + α₂ < 1`.
* Homogeneous test pairs (`cone_coefficients_identity`, `cone_coefficient_neg`,
  `exists_obstruction_exponents`, `not_affine_dominates_rpow`): for `0 < a < α₁`,
  `0 < b < α₂`, `κ = a + b ∉ ℤ`, the product for `μ₁ = |s|^{a-1} 1_{s<0} ds`,
  `μ₂ = t^{b-1} 1_{t>0} dt` is represented by the real measure
  `A |τ|^{κ-1} 1_{τ<0} + B τ^{κ-1} 1_{τ>0}`, `A = T sin(πa)/sin(πκ)`, `B = T sin(πb)/sin(πκ)`.
  If `1 < κ < 2` one of `A, B` is negative, and no affine function can restore positivity.
  This would yield non-existence of a positive representing measure for every pair with
  `1 < α₁ + α₂ ≤ 3` *provided* real representing measures are unique modulo polynomial
  densities of degree `< α₁ + α₂ - 1`.  That uniqueness statement is neither proved here nor
  established in this library, so for `α₁ + α₂ ≥ 1` the exclusion of pairs off the even
  lattice remains open; what is proved is the sign computation above.
* `kernel_nonneg_of_even`: sign of the kernel of the paper's opposite-half-line formula for
  even integer exponents; it gives positive representing measures for `(α₁, α₂) ∈ (2ℕ)²`.

Not formalized: the measure-theoretic definition of `C_α` and the Fubini step identifying
`C_α[μ_F]` with the product.  Open (neither formalized nor proved): uniqueness of real
representing measures modulo polynomial densities, and hence the exclusion of every pair off
the even lattice with `α₁ + α₂ ≥ 1`.  For `α₁ + α₂ > 3` even the conditional homogeneous
obstruction leaves the triangles `{α₁ ≤ 2k+2, α₂ ≤ 2l+2, α₁ + α₂ > 2k+2l+3}`.
-/

open Real MeasureTheory Set Filter Topology

namespace OperatorTheoryNotes.CauchyProductPositivity

/-! ## The real Feynman–Beta identity -/

/-- The real Beta integral `∫₀¹ v^{a-1}(1-v)^{b-1} dv`. -/
noncomputable def betaReal (a b : ℝ) : ℝ :=
  ∫ v in Ioo (0 : ℝ) 1, v ^ (a - 1) * (1 - v) ^ (b - 1)

/-- The Möbius reparametrization `u ↦ u x / (u x + (1 - u) y)` of `(0,1)`. -/
noncomputable def feynmanMap (x y : ℝ) (u : ℝ) : ℝ := u * x / (u * x + (1 - u) * y)

lemma denom_pos {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < u * x + (1 - u) * y := by
  have h1 : 0 < u * x := mul_pos hu.1 hx
  have h2 : 0 < (1 - u) * y := mul_pos (by linarith [hu.2]) hy
  linarith

lemma feynmanMap_mem {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) 1) :
    feynmanMap x y u ∈ Ioo (0 : ℝ) 1 := by
  have hD := denom_pos hx hy hu
  have h2 : 0 < (1 - u) * y := mul_pos (by linarith [hu.2]) hy
  refine ⟨div_pos (mul_pos hu.1 hx) hD, ?_⟩
  rw [feynmanMap, div_lt_one hD]
  linarith

lemma feynmanMap_injOn {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    InjOn (feynmanMap x y) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hDu := denom_pos hx hy hu
  have hDv := denom_pos hx hy hv
  simp only [feynmanMap] at huv
  rw [div_eq_div_iff hDu.ne' hDv.ne'] at huv
  have : (u - v) * (x * y) = 0 := by linear_combination huv
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h (mul_pos hx hy).ne'

lemma feynmanMap_image {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    feynmanMap x y '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact feynmanMap_mem hx hy hu
  · intro v hv
    have hw : (v * y / (v * y + (1 - v) * x)) ∈ Ioo (0 : ℝ) 1 := by
      have := feynmanMap_mem hy hx hv
      simpa [feynmanMap] using this
    refine ⟨v * y / (v * y + (1 - v) * x), hw, ?_⟩
    have hE := denom_pos hy hx hv
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    simp only [feynmanMap]
    rw [div_eq_iff (by
      have : 0 < v * y / (v * y + (1 - v) * x) * x
          + (1 - v * y / (v * y + (1 - v) * x)) * y := by
        have h1 : 0 < v * y / (v * y + (1 - v) * x) := hw.1
        have h2 : 0 < 1 - v * y / (v * y + (1 - v) * x) := by linarith [hw.2]
        positivity
      exact this.ne')]
    field_simp
    ring

lemma hasDerivAt_feynmanMap {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (feynmanMap x y) (x * y / (u * x + (1 - u) * y) ^ 2) u := by
  have hD := denom_pos hx hy hu
  have h1 : HasDerivAt (fun u : ℝ => u * x) x u := by
    simpa using (hasDerivAt_id u).mul_const x
  have h2 : HasDerivAt (fun u : ℝ => u * x + (1 - u) * y) (x - y) u := by
    have := ((hasDerivAt_id u).mul_const x).add (((hasDerivAt_id u).const_sub 1).mul_const y)
    exact this.congr_deriv (by simp; ring)
  have h3 := h1.div h2 hD.ne'
  show HasDerivAt (fun u : ℝ => u * x / (u * x + (1 - u) * y)) _ u
  exact h3.congr_deriv (by field_simp; ring)

/-- **Feynman–Beta identity.**  For `a, b > 0` and `x, y > 0`,
`∫₀¹ u^{a-1}(1-u)^{b-1}(u x + (1-u) y)^{-(a+b)} du = x^{-a} y^{-b} B(a,b)`. -/
theorem feynman_beta_identity {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) * (u * x + (1 - u) * y) ^ (-(a + b))
      = x ^ (-a) * y ^ (-b) * betaReal a b := by
  have hcv := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioo)
    (fun u hu => (hasDerivAt_feynmanMap hx hy hu).hasDerivWithinAt) (feynmanMap_injOn hx hy)
    (fun v : ℝ => v ^ (a - 1) * (1 - v) ^ (b - 1))
  rw [feynmanMap_image hx hy] at hcv
  unfold betaReal
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  have hD := denom_pos hx hy hu
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  set D := u * x + (1 - u) * y with hDdef
  have hφ : feynmanMap x y u = u * x / D := rfl
  have h1φ : 1 - feynmanMap x y u = (1 - u) * y / D := by
    rw [hφ]; field_simp; ring
  simp only [smul_eq_mul]
  rw [h1φ, hφ, abs_of_pos (div_pos (mul_pos hx hy) (pow_pos hD 2))]
  rw [div_rpow (mul_pos hu0 hx).le hD.le, div_rpow (mul_pos hu1 hy).le hD.le,
    mul_rpow hu0.le hx.le, mul_rpow hu1.le hy.le]
  have ex : x ^ (-a) * (x ^ (a - 1) * x) = 1 := by
    rw [← rpow_add_one hx.ne', ← rpow_add hx]
    convert rpow_zero x using 2; ring
  have ey : y ^ (-b) * (y ^ (b - 1) * y) = 1 := by
    rw [← rpow_add_one hy.ne', ← rpow_add hy]
    convert rpow_zero y using 2; ring
  have eD : D ^ (-(a + b)) * (D ^ (a - 1) * D ^ (b - 1) * D ^ 2) = 1 := by
    rw [← rpow_natCast, ← rpow_add hD, ← rpow_add hD, ← rpow_add hD]
    convert rpow_zero D using 2; push_cast; ring
  have hDinv : D ^ (-(a + b)) = (D ^ (a - 1) * D ^ (b - 1) * D ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left eD
  have hxa : 0 < x ^ (a - 1) := rpow_pos_of_pos hx _
  have hyb : 0 < y ^ (b - 1) := rpow_pos_of_pos hy _
  have hDa : 0 < D ^ (a - 1) := rpow_pos_of_pos hD _
  have hDb : 0 < D ^ (b - 1) := rpow_pos_of_pos hD _
  calc u ^ (a - 1) * (1 - u) ^ (b - 1) * D ^ (-(a + b))
      = u ^ (a - 1) * (1 - u) ^ (b - 1) * (x ^ (-a) * (x ^ (a - 1) * x))
          * (y ^ (-b) * (y ^ (b - 1) * y)) * (D ^ (a - 1) * D ^ (b - 1) * D ^ 2)⁻¹ := by
        rw [ex, ey, hDinv]; ring
    _ = x ^ (-a) * y ^ (-b) * (x * y / D ^ 2 * (u ^ (a - 1) * x ^ (a - 1) / D ^ (a - 1)
          * ((1 - u) ^ (b - 1) * y ^ (b - 1) / D ^ (b - 1)))) := by
        field_simp

/-- The same-half-line form used in the paper: for `s, t > -1`,
`∫₀¹ u^{a-1}(1-u)^{b-1}(1 + u s + (1-u) t)^{-(a+b)} du = B(a,b)(1+s)^{-a}(1+t)^{-b}`. -/
theorem feynman_beta_identity_shift {a b s t : ℝ} (hs : -1 < s) (ht : -1 < t) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 + u * s + (1 - u) * t) ^ (-(a + b))
      = (1 + s) ^ (-a) * (1 + t) ^ (-b) * betaReal a b := by
  rw [← feynman_beta_identity (by linarith : (0 : ℝ) < 1 + s) (by linarith : (0 : ℝ) < 1 + t)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
  congr 2; ring

/-! ## Sector estimates -/

/-- If all values of `f` lie in a sector, `δ ‖f x‖ ≤ Re (c f x)` with `‖c‖ = 1`,
then `δ ∫ ‖f‖ ≤ ‖∫ f‖`. -/
theorem cos_mul_integral_norm_le_norm_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) {c : ℂ} (hc : ‖c‖ = 1) {δ : ℝ}
    (hsec : ∀ᵐ x ∂μ, δ * ‖f x‖ ≤ (c * f x).re) :
    δ * ∫ x, ‖f x‖ ∂μ ≤ ‖∫ x, f x ∂μ‖ := by
  have hcf : Integrable (fun x => c * f x) μ := hf.const_mul c
  calc δ * ∫ x, ‖f x‖ ∂μ = ∫ x, δ * ‖f x‖ ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (c * f x).re ∂μ :=
        integral_mono_ae (hf.norm.const_mul δ) hcf.re hsec
    _ = (∫ x, c * f x ∂μ).re := integral_re hcf
    _ = (c * ∫ x, f x ∂μ).re := by rw [integral_const_mul]
    _ ≤ ‖c * ∫ x, f x ∂μ‖ := Complex.re_le_norm _
    _ = ‖∫ x, f x ∂μ‖ := by rw [norm_mul, hc, one_mul]

/-- For `Im w > 0` and `0 ≤ α ≤ 1`, the value `w^{-α}` lies in the sector
`|arg (e^{iπα/2} w^{-α})| ≤ πα/2`. -/
theorem cos_mul_norm_le_re_cpow_neg {w : ℂ} (hw : 0 < w.im) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    Real.cos (π * α / 2) * ‖w ^ (-(α : ℂ))‖
      ≤ (Complex.exp (((π * α / 2 : ℝ) : ℂ) * Complex.I) * w ^ (-(α : ℂ))).re := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have harg0 : 0 < Complex.arg w := by
    rcases (Complex.arg_nonneg_iff.2 hw.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.arg_eq_zero_iff.1 h.symm
      linarith [this.2]
  have hargpi : Complex.arg w < π := Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')
  rw [Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add]
  set θ : ℝ := π * α / 2 - α * Complex.arg w with hθ
  have hre : ((π * α / 2 : ℝ) : ℂ) * Complex.I + Complex.log w * -(α : ℂ)
      = ((-α * Real.log ‖w‖ : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hθ] <;> ring
  rw [hre]
  have hL : ‖Complex.exp (Complex.log w * -(α : ℂ))‖ = Real.exp (-α * Real.log ‖w‖) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.log_re]; ring
  have hR : (Complex.exp (((-α * Real.log ‖w‖ : ℝ) : ℂ) + (θ : ℂ) * Complex.I)).re
      = Real.exp (-α * Real.log ‖w‖) * Real.cos θ := by
    rw [Complex.exp_re]; simp
  rw [hL, hR]
  have key : Real.cos (π * α / 2) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
    · nlinarith [Real.pi_pos]
    · rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
  rw [mul_comm (Real.cos (π * α / 2))]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le


/-! ## The complex Feynman identity -/

/-- Beta weight `u^{a-1}(1-u)^{b-1}`. -/
noncomputable def betaWeight (a b u : ℝ) : ℝ := u ^ (a - 1) * (1 - u) ^ (b - 1)

/-- The segment point `u s + (1-u) t`. -/
noncomputable def segPt (s t u : ℝ) : ℝ := u * s + (1 - u) * t

lemma betaWeight_nonneg {a b u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ betaWeight a b u :=
  mul_nonneg (rpow_nonneg hu.1.le _) (rpow_nonneg (by linarith [hu.2]) _)

lemma abs_segPt_le {s t u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : |segPt s t u| ≤ |s| + |t| := by
  unfold segPt
  have h1 : |u * s| ≤ |s| := by
    rw [abs_mul, abs_of_pos hu.1]; nlinarith [abs_nonneg s, hu.2]
  have h2 : |(1 - u) * t| ≤ |t| := by
    rw [abs_mul, abs_of_pos (by linarith [hu.2] : (0:ℝ) < 1 - u)]
    nlinarith [abs_nonneg t, hu.1]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma integrableOn_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaWeight a b) (Ioo (0 : ℝ) 1) := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa using ha)
    (by simpa using hb)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hc
  have hc' := (hc.mono_set Ioo_subset_Ioc_self).norm
  refine Integrable.congr hc' ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  have hu0 : (0 : ℝ) ≤ u := hu.1.le
  have hu1 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
  have e1 : (u : ℂ) ^ ((a : ℂ) - 1) = ((u ^ (a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hu0]; push_cast; rfl
  have e2 : (1 - (u : ℂ)) ^ ((b : ℂ) - 1) = (((1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hu1]; push_cast; rfl
  simp only [betaWeight]
  rw [e1, e2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (rpow_nonneg hu0 _) (rpow_nonneg hu1 _))]

/-- The domain `{Im c > 0} ∪ B(0, 1/(1+|s|+|t|))` used for analytic continuation. -/
noncomputable def contDomain (s t : ℝ) : Set ℂ :=
  {c : ℂ | 0 < c.im} ∪ Metric.ball (0 : ℂ) (1 / (1 + |s| + |t|))

lemma isOpen_contDomain (s t : ℝ) : IsOpen (contDomain s t) :=
  (isOpen_lt continuous_const Complex.continuous_im).union Metric.isOpen_ball

lemma isPreconnected_contDomain (s t : ℝ) : IsPreconnected (contDomain s t) := by
  have hr : 0 < 1 / (1 + |s| + |t|) := by positivity
  have hA : IsPreconnected {c : ℂ | 0 < c.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have hB : IsPreconnected (Metric.ball (0 : ℂ) (1 / (1 + |s| + |t|))) :=
    (convex_ball _ _).isPreconnected
  refine IsPreconnected.union (Complex.I * ((1 / (1 + |s| + |t|) / 2 : ℝ) : ℂ)) ?_ ?_ hA hB
  · show 0 < (Complex.I * ((1 / (1 + |s| + |t|) / 2 : ℝ) : ℂ)).im
    have : (Complex.I * ((1 / (1 + |s| + |t|) / 2 : ℝ) : ℂ)).im = 1 / (1 + |s| + |t|) / 2 := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [this]; linarith
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith

lemma mem_slitPlane_of_mem_contDomain {c : ℂ} {s' t' : ℝ} (hc : c ∈ contDomain s' t')
    {x : ℝ} (hx : |x| ≤ |s'| + |t'|) : 1 + c * x ∈ Complex.slitPlane := by
  rcases hc with hc | hc
  · by_cases hx0 : x = 0
    · simp [hx0]
    · rw [Complex.mem_slitPlane_iff]; right
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, zero_add]
      exact mul_ne_zero (ne_of_gt hc) hx0
  · apply Complex.mem_slitPlane_of_norm_lt_one
    rw [Metric.mem_ball, dist_zero_right] at hc
    have hM : 0 ≤ |s'| + |t'| := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c‖ * |x| ≤ ‖c‖ * (|s'| + |t'|) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ ≤ 1 / (1 + |s'| + |t'|) * (|s'| + |t'|) := mul_le_mul_of_nonneg_right hc.le hM
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith

lemma norm_cpow_real_exp {w : ℂ} (hw : w ≠ 0) (β : ℝ) : ‖w ^ (β : ℂ)‖ = ‖w‖ ^ β := by
  rw [Complex.norm_cpow_of_ne_zero hw]; simp

/-- Continuation integral `Φ(c) = ∫₀¹ w(u) (1 + c x_u)^{-(a+b)} du`. -/
noncomputable def contIntegral (a b s t : ℝ) (c : ℂ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1, (betaWeight a b u : ℂ) * (1 + c * (segPt s t u : ℂ)) ^ (-((a + b : ℝ) : ℂ))

/-- Continuation target `Ψ(c) = B(a,b)(1 + c s)^{-a}(1 + c t)^{-b}`. -/
noncomputable def contTarget (a b s t : ℝ) (c : ℂ) : ℂ :=
  (betaReal a b : ℂ) * (1 + c * s) ^ (-(a : ℂ)) * (1 + c * t) ^ (-(b : ℂ))

lemma measurable_contIntegrand (a b s t : ℝ) (c : ℂ) :
    Measurable (fun u : ℝ => (betaWeight a b u : ℂ) *
      (1 + c * (segPt s t u : ℂ)) ^ (-((a + b : ℝ) : ℂ))) := by
  unfold betaWeight segPt
  fun_prop

lemma hasDerivAt_contIntegral {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) {c₀ : ℂ}
    (hc₀ : c₀ ∈ contDomain s t) : DifferentiableAt ℂ (contIntegral a b s t) c₀ := by
  set M := |s| + |t| with hMdef
  set α : ℝ := a + b with hαdef
  have hα : 0 < α := by linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_contDomain s t) c₀ hc₀
  have hcb : Metric.closedBall c₀ (ε / 2) ⊆ contDomain s t :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- uniform lower bound
  set K : Set (ℂ × ℝ) := Metric.closedBall c₀ (ε / 2) ×ˢ Icc (-M) M with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(c₀, 0), Metric.mem_closedBall_self (by linarith),
    ⟨by linarith [abs_nonneg s, abs_nonneg t], by linarith [abs_nonneg s, abs_nonneg t]⟩⟩
  have hgc : ContinuousOn (fun p : ℂ × ℝ => ‖1 + p.1 * (p.2 : ℂ)‖) K := by fun_prop
  obtain ⟨p₀, hp₀K, hp₀⟩ := hKc.exists_isMinOn hKne hgc
  set δ := ‖1 + p₀.1 * (p₀.2 : ℂ)‖ with hδdef
  have hδ : 0 < δ := by
    apply norm_pos_iff.2
    apply Complex.slitPlane_ne_zero
    apply mem_slitPlane_of_mem_contDomain (hcb hp₀K.1)
    exact abs_le.2 ⟨hp₀K.2.1, hp₀K.2.2⟩
  have hlow : ∀ c ∈ Metric.closedBall c₀ (ε / 2), ∀ u ∈ Ioo (0 : ℝ) 1,
      δ ≤ ‖1 + c * (segPt s t u : ℂ)‖ := by
    intro c hc u hu
    have hx := abs_segPt_le (s := s) (t := t) hu
    exact isMinOn_iff.1 hp₀ (c, segPt s t u) ⟨hc, (abs_le.1 hx).1, (abs_le.1 hx).2⟩
  have hslit : ∀ c ∈ Metric.closedBall c₀ (ε / 2), ∀ u ∈ Ioo (0 : ℝ) 1,
      1 + c * (segPt s t u : ℂ) ∈ Complex.slitPlane := fun c hc u hu =>
    mem_slitPlane_of_mem_contDomain (hcb hc) (abs_segPt_le hu)
  set F : ℂ → ℝ → ℂ := fun c u => (betaWeight a b u : ℂ) *
      (1 + c * (segPt s t u : ℂ)) ^ (-((α : ℝ) : ℂ)) with hF
  set F' : ℂ → ℝ → ℂ := fun c u => (betaWeight a b u : ℂ) *
      ((-((α : ℝ) : ℂ)) * (1 + c * (segPt s t u : ℂ)) ^ (-((α : ℝ) : ℂ) - 1) *
        (segPt s t u : ℂ)) with hF'
  have hWint := integrableOn_betaWeight ha hb
  have hmeasF : ∀ c, AEStronglyMeasurable (F c) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun c => (measurable_contIntegrand a b s t c).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' c₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    simp only [hF', betaWeight, segPt]
    fun_prop
  have hFint : Integrable (F c₀) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' (hWint.mul_const (δ ^ (-α))) (hmeasF c₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [hF]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaWeight_nonneg hu),
      show (-((α : ℝ) : ℂ)) = ((-α : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real_exp (Complex.slitPlane_ne_zero (hslit c₀ (Metric.mem_closedBall_self
        (by linarith)) u hu))]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hδ
      (hlow c₀ (Metric.mem_closedBall_self (by linarith)) u hu) (by linarith))
      (betaWeight_nonneg hu)
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ c ∈ Metric.ball c₀ (ε / 2),
      ‖F' c u‖ ≤ betaWeight a b u * (α * δ ^ (-α - 1) * M) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro c hc
    have hc' := Metric.ball_subset_closedBall hc
    simp only [hF']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaWeight_nonneg hu), norm_mul,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.norm_real,
      show (-((α : ℝ) : ℂ) - 1) = ((-α - 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real_exp (Complex.slitPlane_ne_zero (hslit c hc' u hu))]
    apply mul_le_mul_of_nonneg_left _ (betaWeight_nonneg hu)
    have h1 : ‖1 + c * (segPt s t u : ℂ)‖ ^ (-α - 1) ≤ δ ^ (-α - 1) :=
      rpow_le_rpow_of_nonpos hδ (hlow c hc' u hu) (by linarith)
    have h2 : ‖segPt s t u‖ ≤ M := by rw [Real.norm_eq_abs]; exact abs_segPt_le hu
    have h3 : 0 ≤ ‖1 + c * (segPt s t u : ℂ)‖ ^ (-α - 1) := rpow_nonneg (norm_nonneg _) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hα.le) h2 (norm_nonneg _)
      (mul_nonneg hα.le (rpow_nonneg hδ.le _))
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ c ∈ Metric.ball c₀ (ε / 2),
      HasDerivAt (F · u) (F' c u) c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro c hc
    have hc' := Metric.ball_subset_closedBall hc
    have h1 : HasDerivAt (fun c : ℂ => 1 + c * (segPt s t u : ℂ)) (segPt s t u : ℂ) c := by
      simpa using ((hasDerivAt_id c).mul_const (segPt s t u : ℂ)).const_add 1
    have h2 := (h1.cpow_const (c := -((α : ℝ) : ℂ)) (hslit c hc' u hu)).const_mul
      (betaWeight a b u : ℂ)
    simpa [hF, hF', mul_assoc] using h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds c₀ (by linarith : (0:ℝ) < ε / 2))
    (Eventually.of_forall hmeasF) hFint hmeasF' hbound
    (hWint.mul_const _) hdiff
  exact key.2.differentiableAt

lemma differentiableAt_contTarget {a b s t : ℝ} {c₀ : ℂ} (hc₀ : c₀ ∈ contDomain s t) :
    DifferentiableAt ℂ (contTarget a b s t) c₀ := by
  have hs : 1 + c₀ * (s : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_mem_contDomain hc₀ (by
      have := abs_nonneg t; linarith)
  have ht : 1 + c₀ * (t : ℂ) ∈ Complex.slitPlane :=
    mem_slitPlane_of_mem_contDomain hc₀ (by
      have := abs_nonneg s; linarith)
  have d1 : DifferentiableAt ℂ (fun c : ℂ => (1 + c * (s : ℂ)) ^ (-(a : ℂ))) c₀ :=
    ((((hasDerivAt_id c₀).mul_const (s : ℂ)).const_add 1).cpow_const hs).differentiableAt
  have d2 : DifferentiableAt ℂ (fun c : ℂ => (1 + c * (t : ℂ)) ^ (-(b : ℂ))) c₀ :=
    ((((hasDerivAt_id c₀).mul_const (t : ℂ)).const_add 1).cpow_const ht).differentiableAt
  exact ((differentiableAt_const _).mul d1).mul d2

lemma contIntegral_eq_contTarget_real {a b s t r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / (1 + |s| + |t|)) :
    contIntegral a b s t (r : ℂ) = contTarget a b s t (r : ℂ) := by
  have hM : r * (|s| + |t|) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hr; nlinarith [abs_nonneg s, abs_nonneg t]
  have hpos : ∀ x : ℝ, |x| ≤ |s| + |t| → 0 < 1 + r * x := by
    intro x hx
    have : |r * x| ≤ r * (|s| + |t|) := by
      rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hx hr0
    linarith [neg_abs_le (r * x)]
  have hxs : 0 < 1 + r * s := hpos s (by linarith [abs_nonneg t])
  have hxt : 0 < 1 + r * t := hpos t (by linarith [abs_nonneg s])
  unfold contIntegral contTarget
  have hI : ∫ u in Ioo (0 : ℝ) 1, (betaWeight a b u : ℂ) *
        (1 + (r : ℂ) * (segPt s t u : ℂ)) ^ (-((a + b : ℝ) : ℂ))
      = ∫ u in Ioo (0 : ℝ) 1, (((betaWeight a b u *
          (u * (1 + r * s) + (1 - u) * (1 + r * t)) ^ (-(a + b))) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    have hp := hpos _ (abs_segPt_le (s := s) (t := t) hu)
    have e : u * (1 + r * s) + (1 - u) * (1 + r * t) = 1 + r * segPt s t u := by
      unfold segPt; ring
    rw [e, Complex.ofReal_mul, Complex.ofReal_cpow hp.le]
    push_cast; rfl
  rw [hI, integral_complex_ofReal]
  have hR := feynman_beta_identity (a := a) (b := b) hxs hxt
  simp only [betaWeight] at hR ⊢
  rw [hR]
  rw [show (1 + (r : ℂ) * (s : ℂ)) = ((1 + r * s : ℝ) : ℂ) by push_cast; rfl,
    show (1 + (r : ℂ) * (t : ℂ)) = ((1 + r * t : ℝ) : ℂ) by push_cast; rfl,
    show (-(a : ℂ)) = ((-a : ℝ) : ℂ) by push_cast; rfl,
    show (-(b : ℂ)) = ((-b : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hxs.le, ← Complex.ofReal_cpow hxt.le]
  push_cast; ring

/-- **Complex Feynman identity** at `c = i`: for `a, b > 0` and real `s, t`,
`∫₀¹ u^{a-1}(1-u)^{b-1}(1 + i x_u)^{-(a+b)} du = B(a,b)(1 + i s)^{-a}(1 + i t)^{-b}`,
`x_u = u s + (1-u) t` (analytic continuation of `feynman_beta_identity`). -/
theorem feynman_identity_complex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s t : ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, (betaWeight a b u : ℂ) *
        (1 + Complex.I * (segPt s t u : ℂ)) ^ (-((a + b : ℝ) : ℂ))
      = (betaReal a b : ℂ) * (1 + Complex.I * s) ^ (-(a : ℂ)) *
          (1 + Complex.I * t) ^ (-(b : ℂ)) := by
  have hU := isOpen_contDomain s t
  have hΦ : AnalyticOnNhd ℂ (contIntegral a b s t) (contDomain s t) :=
    DifferentiableOn.analyticOnNhd (fun c hc => (hasDerivAt_contIntegral ha hb hc)
      |>.differentiableWithinAt) hU
  have hΨ : AnalyticOnNhd ℂ (contTarget a b s t) (contDomain s t) :=
    DifferentiableOn.analyticOnNhd (fun c hc => (differentiableAt_contTarget hc)
      |>.differentiableWithinAt) hU
  set r₀ : ℝ := 1 / (1 + |s| + |t|) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hz₀ : ((r₀ / 2 : ℝ) : ℂ) ∈ contDomain s t := by
    right
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ((r₀ / 2 : ℝ) : ℂ), contIntegral a b s t z = contTarget a b s t z := by
    set f : ℕ → ℂ := fun n => ((r₀ / 2 + r₀ / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ) with hf
    have hlim : Tendsto (fun n : ℕ => r₀ / 2 + r₀ / (4 * ((n : ℝ) + 1))) atTop (𝓝 (r₀ / 2)) := by
      have h0 : Tendsto (fun n : ℕ => r₀ / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := tendsto_const_div_atTop_nhds_zero_nat (r₀ / 4)
        have h2 : Tendsto (fun n : ℕ => (r₀ / 4) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          have h3 := (tendsto_const_div_atTop_nhds_zero_nat (r₀ / 4)).comp (tendsto_add_atTop_nat 1)
          refine h3.congr (fun n => ?_)
          simp
        refine h2.congr (fun n => ?_)
        field_simp
      simpa using (tendsto_const_nhds (x := r₀ / 2)).add h0
    have htend : Tendsto f atTop (𝓝[≠] ((r₀ / 2 : ℝ) : ℂ)) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨(Complex.continuous_ofReal.tendsto _).comp hlim, Eventually.of_forall
        (fun n => ?_)⟩
      simp only [hf, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
      have : 0 < r₀ / (4 * ((n : ℝ) + 1)) := by positivity
      linarith
    refine htend.frequently (Frequently.of_forall (fun n => ?_))
    apply contIntegral_eq_contTarget_real (by positivity)
    have : r₀ / (4 * ((n : ℝ) + 1)) ≤ r₀ / 4 := by
      apply div_le_div_of_nonneg_left hr₀pos.le (by norm_num)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  have hEq := hΦ.eqOn_of_preconnected_of_frequently_eq hΨ (isPreconnected_contDomain s t) hz₀ hfreq
  have hI : Complex.I ∈ contDomain s t := by left; simp
  exact hEq hI

/-! ## The kernel bound on the triangle `α₁ + α₂ < 1` -/

/-- For `Re w > 0` and `0 ≤ α ≤ 1`, `cos(πα/2) |w^{-α}| ≤ Re w^{-α}`. -/
theorem cos_mul_norm_le_re_cpow_neg_of_re_pos {w : ℂ} (hw : 0 < w.re) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : Real.cos (π * α / 2) * ‖w ^ (-(α : ℂ))‖ ≤ (w ^ (-(α : ℂ))).re := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have harg : |Complex.arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  rw [Complex.cpow_def_of_ne_zero hw0]
  have hre : Complex.log w * -(α : ℂ)
      = ((-α * Real.log ‖w‖ : ℝ) : ℂ) + ((-α * Complex.arg w : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im] <;> ring
  rw [hre, Complex.norm_exp, Complex.exp_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add,
    add_zero]
  have key : Real.cos (π * α / 2) ≤ Real.cos (-α * Complex.arg w) := by
    rw [← Real.cos_abs (-α * Complex.arg w)]
    have habs : |-α * Complex.arg w| ≤ π * α / 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hα0]; nlinarith [abs_nonneg (Complex.arg w)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) habs
  rw [mul_comm (Real.cos (π * α / 2))]
  exact mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

lemma norm_one_add_I_mul_sq (x : ℝ) : ‖1 + Complex.I * (x : ℂ)‖ ^ 2 = x ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma norm_one_add_I_mul_pos (x : ℝ) : 0 < ‖1 + Complex.I * (x : ℂ)‖ := by
  have h : 0 < ‖1 + Complex.I * (x : ℂ)‖ ^ 2 := by rw [norm_one_add_I_mul_sq]; positivity
  exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h; simp at h)

lemma norm_cpow_neg_one_add_I_mul (x α : ℝ) :
    ‖(1 + Complex.I * (x : ℂ)) ^ (-(α : ℂ))‖ = ‖1 + Complex.I * (x : ℂ)‖ ^ (-α) := by
  rw [show (-(α : ℂ)) = ((-α : ℝ) : ℂ) by push_cast; rfl]
  exact norm_cpow_real_exp (norm_pos_iff.1 (norm_one_add_I_mul_pos x)) _

/-- `(1 + |x|)^{-α} ≤ |1 + i x|^{-α}` for `α ≥ 0`. -/
theorem one_add_abs_rpow_neg_le (x : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + |x|) ^ (-α) ≤ ‖(1 + Complex.I * (x : ℂ)) ^ (-(α : ℂ))‖ := by
  rw [norm_cpow_neg_one_add_I_mul]
  apply rpow_le_rpow_of_nonpos (norm_one_add_I_mul_pos x) _ (by linarith)
  have h1 := norm_one_add_I_mul_sq x
  have h2 : 0 ≤ ‖1 + Complex.I * (x : ℂ)‖ := norm_nonneg _
  have h3 : 0 ≤ |x| := abs_nonneg x
  nlinarith [sq_abs x]

/-- `|1 + i s|^{-a} ≤ (√2)^a (1 + |s|)^{-a}` for `a ≥ 0`. -/
theorem norm_cpow_neg_le (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ‖(1 + Complex.I * (s : ℂ)) ^ (-(a : ℂ))‖ ≤ Real.sqrt 2 ^ a * (1 + |s|) ^ (-a) := by
  rw [norm_cpow_neg_one_add_I_mul]
  have hn := norm_one_add_I_mul_pos s
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hle : (1 + |s|) / Real.sqrt 2 ≤ ‖1 + Complex.I * (s : ℂ)‖ := by
    rw [div_le_iff₀ hs2]
    have h1 := norm_one_add_I_mul_sq s
    have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : (1 + |s|) ^ 2 ≤ (‖1 + Complex.I * (s : ℂ)‖ * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, h1, h22]; nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
  calc ‖1 + Complex.I * (s : ℂ)‖ ^ (-a) ≤ ((1 + |s|) / Real.sqrt 2) ^ (-a) :=
        rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = Real.sqrt 2 ^ a * (1 + |s|) ^ (-a) := by
        rw [div_rpow (by positivity) hs2.le, rpow_neg hs2.le]; field_simp

/-- **Kernel bound for `α₁ + α₂ ≤ 1`** (informative for `α₁ + α₂ < 1`).  For all real `s, t`,
`cos(πα/2) ∫₀¹ u^{α₁-1}(1-u)^{α₂-1}(1+|u s+(1-u)t|)^{-α} du ≤ B(α₁,α₂)(√2)^α (1+|s|)^{-α₁}(1+|t|)^{-α₂}`,
`α = α₁ + α₂`.  Hence for `α < 1` the positive Feynman measure of `μ₁ ⊗ μ₂` belongs to
`M⁺_α` with `‖μ_F‖ ≤ sec(πα/2)(√2)^α ‖μ₁‖ ‖μ₂‖`. -/
theorem feynman_kernel_bound {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h2 : 0 < α₂) (hlt : α₁ + α₂ ≤ 1)
    (s t : ℝ) :
    Real.cos (π * (α₁ + α₂) / 2) * ∫ u in Ioo (0 : ℝ) 1,
        betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-(α₁ + α₂))
      ≤ betaReal α₁ α₂ * Real.sqrt 2 ^ (α₁ + α₂) * ((1 + |s|) ^ (-α₁) * (1 + |t|) ^ (-α₂)) := by
  set α := α₁ + α₂ with hα
  have hα0 : 0 ≤ α := by linarith
  set F : ℝ → ℂ := fun u => (betaWeight α₁ α₂ u : ℂ) *
        (1 + Complex.I * (segPt s t u : ℂ)) ^ (-((α : ℝ) : ℂ)) with hFdef
  have hcos : 0 ≤ Real.cos (π * α / 2) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
  have hWint := integrableOn_betaWeight h1 h2
  have hcpow_le : ∀ u, ‖(1 + Complex.I * (segPt s t u : ℂ)) ^ (-((α : ℝ) : ℂ))‖ ≤ 1 := by
    intro u
    rw [norm_cpow_neg_one_add_I_mul]
    apply rpow_le_one_of_one_le_of_nonpos _ (by linarith)
    have h := norm_one_add_I_mul_sq (segPt s t u)
    nlinarith [norm_nonneg (1 + Complex.I * (segPt s t u : ℂ)), sq_nonneg (segPt s t u)]
  have hint : Integrable F (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' hWint
      (measurable_contIntegrand α₁ α₂ s t Complex.I).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaWeight_nonneg hu)]
    exact mul_le_of_le_one_right (betaWeight_nonneg hu) (hcpow_le u)
  have hsec : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Real.cos (π * α / 2) * ‖F u‖ ≤ (1 * F u).re := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hwu := betaWeight_nonneg (a := α₁) (b := α₂) hu
    have key := cos_mul_norm_le_re_cpow_neg_of_re_pos
      (w := 1 + Complex.I * (segPt s t u : ℂ)) (by simp) hα0 (by linarith)
    simp only [hFdef, one_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwu, Complex.re_ofReal_mul,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left key hwu
  have hmain := cos_mul_integral_norm_le_norm_integral hint (by simp) hsec
  have hFval : ‖∫ u in Ioo (0 : ℝ) 1, F u‖ ≤
      betaReal α₁ α₂ * (Real.sqrt 2 ^ α₁ * (1 + |s|) ^ (-α₁)) *
        (Real.sqrt 2 ^ α₂ * (1 + |t|) ^ (-α₂)) := by
    have hB : 0 ≤ betaReal α₁ α₂ := setIntegral_nonneg measurableSet_Ioo
      (fun u hu => betaWeight_nonneg (a := α₁) (b := α₂) hu)
    rw [show (∫ u in Ioo (0 : ℝ) 1, F u) = _ from feynman_identity_complex h1 h2 s t,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
    gcongr
    · exact norm_cpow_neg_le s h1.le
    · exact norm_cpow_neg_le t h2.le
  have hcomp : ∫ u in Ioo (0 : ℝ) 1, betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-α)
      ≤ ∫ u in Ioo (0 : ℝ) 1, ‖F u‖ := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (betaWeight_nonneg hu) (rpow_nonneg (by positivity) _)
    · exact hint.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp only [hFdef]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaWeight_nonneg hu)]
      exact mul_le_mul_of_nonneg_left (one_add_abs_rpow_neg_le _ hα0) (betaWeight_nonneg hu)
  have hsq : Real.sqrt 2 ^ α = Real.sqrt 2 ^ α₁ * Real.sqrt 2 ^ α₂ := by
    rw [hα, rpow_add (by positivity)]
  calc Real.cos (π * α / 2) * ∫ u in Ioo (0 : ℝ) 1,
        betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-α)
      ≤ Real.cos (π * α / 2) * ∫ u in Ioo (0 : ℝ) 1, ‖F u‖ :=
        mul_le_mul_of_nonneg_left hcomp hcos
    _ ≤ ‖∫ u in Ioo (0 : ℝ) 1, F u‖ := hmain
    _ ≤ _ := hFval
    _ = betaReal α₁ α₂ * Real.sqrt 2 ^ α * ((1 + |s|) ^ (-α₁) * (1 + |t|) ^ (-α₂)) := by
        rw [hsq]; ring


/-- **Mass of the Feynman measure for `α₁ + α₂ < 1`.**  For arbitrary positive measures
`μ₁, μ₂` on `ℝ`, the `M_α`-mass of the Feynman measure, written through Tonelli as
`∫∫ ∫₀¹ u^{α₁-1}(1-u)^{α₂-1}(1+|us+(1-u)t|)^{-α} du dμ₂(t) dμ₁(s)` (this equals
`B(α₁,α₂) ∫ (1+|τ|)^{-α} dμ_F(τ)`), is bounded by
`B (√2)^α sec(πα/2) ∫(1+|s|)^{-α₁} dμ₁ ∫(1+|t|)^{-α₂} dμ₂`.  Thus `μ_F ∈ M⁺_α` whenever
`μⱼ ∈ M⁺_{αⱼ}`: on the open triangle the Gomilko–Tomilov question has a positive answer. -/
theorem feynman_mass_bound {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h2 : 0 < α₂) (hlt : α₁ + α₂ < 1)
    (μ₁ μ₂ : Measure ℝ) :
    ∫⁻ s, ∫⁻ t, ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1,
        betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-(α₁ + α₂))) ∂μ₂ ∂μ₁
      ≤ ENNReal.ofReal (betaReal α₁ α₂ * Real.sqrt 2 ^ (α₁ + α₂) / Real.cos (π * (α₁ + α₂) / 2))
        * (∫⁻ s, ENNReal.ofReal ((1 + |s|) ^ (-α₁)) ∂μ₁)
        * (∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ (-α₂)) ∂μ₂) := by
  set C := betaReal α₁ α₂ * Real.sqrt 2 ^ (α₁ + α₂) / Real.cos (π * (α₁ + α₂) / 2) with hC
  have hcos : 0 < Real.cos (π * (α₁ + α₂) / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [Real.pi_pos]
  have hB : 0 ≤ betaReal α₁ α₂ := setIntegral_nonneg measurableSet_Ioo
    (fun u hu => betaWeight_nonneg (a := α₁) (b := α₂) hu)
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ s t : ℝ, ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1,
        betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-(α₁ + α₂)))
      ≤ ENNReal.ofReal C * ENNReal.ofReal ((1 + |s|) ^ (-α₁)) *
          ENNReal.ofReal ((1 + |t|) ^ (-α₂)) := by
    intro s t
    have hk := feynman_kernel_bound h1 h2 hlt.le s t
    rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hC, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcos]
    nlinarith [hk]
  calc ∫⁻ s, ∫⁻ t, ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1,
        betaWeight α₁ α₂ u * (1 + |segPt s t u|) ^ (-(α₁ + α₂))) ∂μ₂ ∂μ₁
      ≤ ∫⁻ s, ∫⁻ t, ENNReal.ofReal C * ENNReal.ofReal ((1 + |s|) ^ (-α₁)) *
          ENNReal.ofReal ((1 + |t|) ^ (-α₂)) ∂μ₂ ∂μ₁ :=
        lintegral_mono (fun s => lintegral_mono (fun t => hpt s t))
    _ = ∫⁻ s, ENNReal.ofReal C * ENNReal.ofReal ((1 + |s|) ^ (-α₁)) *
          ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ (-α₂)) ∂μ₂ ∂μ₁ := by
        congr 1; ext s
        exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)
    _ = _ := by
        have hm : Measurable (fun s : ℝ => ENNReal.ofReal ((1 + |s|) ^ (-α₁))) := by fun_prop
        rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm]

/-! ## Homogeneous test pairs: the phase cone -/

/-- Cone coefficients: with `κ = a + b`, `A = T sin(πa)/sin(πκ)`, `B = T sin(πb)/sin(πκ)`,
one has `A e^{-iπκ} + B = T e^{-iπa}` (written with `e^{-iθ} = cos θ - i sin θ`). -/
theorem cone_coefficients_identity (T a b : ℝ) (h : Real.sin (π * (a + b)) ≠ 0) :
    ((T * Real.sin (π * a) / Real.sin (π * (a + b)) : ℝ) : ℂ) *
        ((Real.cos (π * (a + b)) : ℂ) - (Real.sin (π * (a + b)) : ℂ) * Complex.I)
      + ((T * Real.sin (π * b) / Real.sin (π * (a + b)) : ℝ) : ℂ)
      = (T : ℂ) * ((Real.cos (π * a) : ℂ) - (Real.sin (π * a) : ℂ) * Complex.I) := by
  have hb : Real.sin (π * b) = Real.sin (π * (a + b)) * Real.cos (π * a)
      - Real.cos (π * (a + b)) * Real.sin (π * a) := by
    rw [← Real.sin_sub]; ring_nf
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im,
      Complex.add_im]
  · field_simp
    rw [hb]; ring
  · field_simp; ring

/-- For `a, b > 0` with `1 < a + b < 2`, at least one cone coefficient is negative. -/
theorem cone_coefficient_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 1 < a + b)
    (h2 : a + b < 2) :
    Real.sin (π * a) / Real.sin (π * (a + b)) < 0 ∨
      Real.sin (π * b) / Real.sin (π * (a + b)) < 0 := by
  have hk : Real.sin (π * (a + b)) < 0 := by
    have : 0 < Real.sin (π * (a + b) - π) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]
    rw [Real.sin_sub_pi] at this; linarith
  by_cases ha1 : a < 1
  · left
    exact div_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) hk
  · right
    exact div_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) hk

/-- For every pair with `α₁ + α₂ > 1` there are admissible exponents `0 < a < α₁`,
`0 < b < α₂` with `1 < a + b < min 2 (α₁ + α₂)`. -/
theorem exists_obstruction_exponents {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h2 : 0 < α₂)
    (hα : 1 < α₁ + α₂) :
    ∃ a b : ℝ, 0 < a ∧ a < α₁ ∧ 0 < b ∧ b < α₂ ∧ 1 < a + b ∧ a + b < 2 ∧
      a + b < α₁ + α₂ := by
  set m := min 2 (α₁ + α₂) with hm
  have hm1 : 1 < m := lt_min (by norm_num) hα
  have hm2 : m ≤ 2 := min_le_left _ _
  have hm3 : m ≤ α₁ + α₂ := min_le_right _ _
  set κ := (1 + m) / 2 with hκ
  have hS : 0 < α₁ + α₂ := by linarith
  refine ⟨κ * α₁ / (α₁ + α₂), κ * α₂ / (α₁ + α₂), by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hS]; nlinarith
  · rw [div_lt_iff₀ hS]; nlinarith
  · have : κ * α₁ / (α₁ + α₂) + κ * α₂ / (α₁ + α₂) = κ := by field_simp
    rw [this]; linarith
  · have : κ * α₁ / (α₁ + α₂) + κ * α₂ / (α₁ + α₂) = κ := by field_simp
    rw [this]; linarith
  · have : κ * α₁ / (α₁ + α₂) + κ * α₂ / (α₁ + α₂) = κ := by field_simp
    rw [this]; linarith

/-- **No affine rescue.**  For `0 < γ < 1` and `B > 0` no affine function `c₀ + c₁ τ`
dominates `B τ^γ` on `[1,∞)` while staying above `-A|τ|^γ` on `(-∞,-1]`. -/
theorem not_affine_dominates_rpow {γ B A c₀ c₁ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : 0 < B) :
    ¬ (∀ R : ℝ, 1 ≤ R → B * R ^ γ ≤ c₀ + c₁ * R ∧ c₁ * R ≤ c₀ + A * R ^ γ) := by
  intro h
  by_cases hc : 0 < c₁
  · set K := |c₀| + |A| with hK
    set X := K / c₁ + 1 with hX
    have hX1 : 1 ≤ X := by
      have : 0 ≤ K / c₁ := div_nonneg (by positivity) hc.le
      linarith
    have h1γ : (1 - γ) ≠ 0 := by linarith
    set R := X ^ (1 - γ)⁻¹ with hR
    have hR1 : 1 ≤ R := one_le_rpow hX1 (inv_nonneg.2 (by linarith))
    have hR0 : 0 < R := by linarith
    have hRX : R ^ (1 - γ) = X := rpow_inv_rpow (by linarith) h1γ
    have hRγ1 : 1 ≤ R ^ γ := one_le_rpow hR1 hγ0.le
    have hsplit : R = R ^ γ * R ^ (1 - γ) := by
      rw [← rpow_add hR0]; norm_num
    obtain ⟨-, h2⟩ := h R hR1
    have hbound : c₀ + A * R ^ γ ≤ K * R ^ γ := by
      have : c₀ ≤ |c₀| * R ^ γ := le_trans (le_abs_self _) (le_mul_of_one_le_right
        (abs_nonneg _) hRγ1)
      have : A * R ^ γ ≤ |A| * R ^ γ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith
    have : c₁ * R = (K + c₁) * R ^ γ := by
      conv_lhs => rw [hsplit]
      rw [hRX, hX]; field_simp
    have hpos : 0 < R ^ γ := by positivity
    nlinarith
  · replace hc := not_lt.1 hc
    set X := |c₀| / B + 1 with hX
    have hX1 : 1 ≤ X := by
      have : 0 ≤ |c₀| / B := div_nonneg (abs_nonneg _) hB.le
      linarith
    set R := X ^ γ⁻¹ with hR
    have hR1 : 1 ≤ R := one_le_rpow hX1 (inv_nonneg.2 hγ0.le)
    have hRX : R ^ γ = X := rpow_inv_rpow (by linarith) hγ0.ne'
    obtain ⟨h1, -⟩ := h R hR1
    rw [hRX, hX] at h1
    have : B * (|c₀| / B + 1) = |c₀| + B := by field_simp
    have : c₁ * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    have := le_abs_self c₀
    nlinarith

/-! ## Sign of the opposite-half-line kernel for integer exponents -/

/-- For `s < t < τ` and odd `p` (i.e. `α₁ = p + 1` even) the kernel
`-(τ-s)^q (t-τ)^p` of the opposite-half-line representation is nonnegative. -/
theorem kernel_nonneg_right {p q : ℕ} (hp : Odd p) {s t τ : ℝ} (hst : s < t) (htτ : t < τ) :
    0 ≤ -((τ - s) ^ q * (t - τ) ^ p) := by
  have h1 : 0 ≤ (τ - s) ^ q := pow_nonneg (by linarith) q
  have h2 : (t - τ) ^ p ≤ 0 := hp.pow_nonpos (by linarith)
  nlinarith

/-- For `τ < s < t` and odd `q` (i.e. `α₂ = q + 1` even) the kernel
`-(τ-s)^q (t-τ)^p` is nonnegative. -/
theorem kernel_nonneg_left {p q : ℕ} (hq : Odd q) {s t τ : ℝ} (hτs : τ < s) (hst : s < t) :
    0 ≤ -((τ - s) ^ q * (t - τ) ^ p) := by
  have h1 : (τ - s) ^ q ≤ 0 := hq.pow_nonpos (by linarith)
  have h2 : 0 ≤ (t - τ) ^ p := pow_nonneg (by linarith) p
  nlinarith

/-- Both kernels are nonnegative for even integer exponents `α₁ = p + 1`, `α₂ = q + 1`
(`p, q` odd), so the opposite-half-line representing density is nonnegative. -/
theorem kernel_nonneg_of_even {p q : ℕ} (hp : Odd p) (hq : Odd q) {s t τ : ℝ} (hst : s < t)
    (hτ : τ < s ∨ t < τ) : 0 ≤ -((τ - s) ^ q * (t - τ) ^ p) := by
  rcases hτ with h | h
  · exact kernel_nonneg_left hq h hst
  · exact kernel_nonneg_right hp hst h

/-- For odd integer exponents (`p, q` even) the kernel is nonpositive on both sides. -/
theorem kernel_nonpos_of_odd {p q : ℕ} (hp : Even p) (hq : Even q) {s t τ : ℝ} :
    -((τ - s) ^ q * (t - τ) ^ p) ≤ 0 := by
  have h1 : 0 ≤ (τ - s) ^ q := hq.pow_nonneg _
  have h2 : 0 ≤ (t - τ) ^ p := hp.pow_nonneg _
  nlinarith [mul_nonneg h1 h2]

end OperatorTheoryNotes.CauchyProductPositivity
