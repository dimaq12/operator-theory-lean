import Mathlib
import OperatorTheoryNotes.CrouzeixPalenciaTheorem

/-!
# Crouzeix–Palencia on convex polygons: operator Cauchy formula and the estimate `‖f(A) + g(A)⋆‖ ≤ 2‖f‖`

Let `Ω` be a counter-clockwise polygon with vertices `v_0, …, v_n = v_0`, given in angular form
around a point `p` (`v_k = p + r_k e^{iφ_k}`, `0 < φ_{k+1} - φ_k < π`, `φ_n = φ_0 + 2π`;
`AngularPolygon`), and let `A` be a bounded operator on a complex Hilbert space whose numerical
range lies strictly inside `Ω`: for every boundary point `σ` of edge `k` and every `y`,
`Re(ν̄_k (σ‖y‖² - ⟨Ay, y⟩)) ≥ δ‖y‖²` with the outward normal `ν_k = -i(v_{k+1} - v_k)` (`Sep`);
`p` is also strictly inside (`SepPt`). Contour integrals are finite sums of interval integrals
(`contour`). No general Cauchy theory is used.

## Machine-checked

* `integral_edge_inv`: `∫_{edge} dσ/(σ - p) = log((v_{k+1}-p)/(v_k-p))` (imaginary part = the
  angle subtended, i.e. `∫_{e_k} μ(σ, p) ds = angle/π`); `sum_log_ratio_eq`: total `2πi`.
* `isUnit_and_norm_res_le`: strict separation gives `‖(σ - A)⁻¹‖ ≤ |ν_k|/δ` on `∂Ω`.
* `contour_res_eq_of_sep`: deformation `A ↝ p` along `B_t = p + t(A - p)` with the quadratic
  estimate `‖F(t) - F(s)‖ ≤ K (t-s)²` (`eq_of_norm_sub_le_sq`), so
  **`contour_res_eq`: `(1/2πi)∮_{∂Ω} (σ - A)⁻¹ dσ = I`** and
  **`contour_eval_smul_res`: `(1/2πi)∮ f(σ)(σ - A)⁻¹ dσ = f(A)`** for every polynomial `f`.
* `isPositive_kern`: the double-layer kernel `μ_k = κ_k R + (κ_k R)⋆ ⪰ 0`, `κ_k = (v_{k+1}-v_k)/2πi`.
* `norm_sum_integral_smul_le`: positive operator-valued kernels, `‖Σ∫ g μ‖ ≤ sup|g| ‖Σ∫ μ‖`.
* `sum_integral_kern`: `f(A) + ((Cf̄)(A))⋆ = Σ_k ∫ f μ_k`, with
  `(Cf̄)(A) = (1/2πi)∮ conj f(σ) (σ - A)⁻¹ dσ`, and (for `f = 1`) `Σ_k ∫ μ_k = 2I`
  (total mass `2`).
* **`norm_aeval_add_star_le`: `‖f(A) + ((Cf̄)(A))⋆‖ ≤ 2 max_{∂Ω}|f|`** (inequality (2) of
  Ransford–Schwenninger, arXiv:1708.08633, for polygons).
* `norm_aeval_le_polygon`: `‖f(A)‖ ≤ (2 + L²/(2πδ)) max_{∂Ω}|f|` (`L` = perimeter): every such
  polygon is a `K`-spectral set with an explicit, non-universal `K`.
* `norm_eval_add_conj_conjCauchy_le` (scalar case `A = z`, `H = ℂ`): for `z` strictly inside,
  `|f(z) + conj((Cf̄)(z))| ≤ 2 max_{∂Ω}|f|`; equivalently the scalar double-layer kernel
  `μ(σ, z) ≥ 0` has total mass `2` at every interior point.

## The constants `1 + √2` and `2`

The passage to `1 + √2` for every matrix is formalized in `CrouzeixPalenciaGeneral`
(`crouzeixPalenciaBound`); the constant `2` for operators on any complex Hilbert space in
`CrouzeixSharpTwo` (`crouzeix_two_bound_hilbert`), which uses the double-layer kernel of this file.
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap RCLike Polynomial Filter Topology Finset Set

namespace OperatorTheoryNotes.CrouzeixPalenciaPolygon

noncomputable section

/-! ### Polygonal contours -/

/-- The point `v_k + u (v_{k+1} - v_k)` of the `k`-th edge. -/
def edgePt (v : ℕ → ℂ) (k : ℕ) (u : ℝ) : ℂ := v k + (u : ℂ) * (v (k + 1) - v k)

lemma edgePt_zero (v : ℕ → ℂ) (k : ℕ) : edgePt v k 0 = v k := by simp [edgePt]

lemma edgePt_one (v : ℕ → ℂ) (k : ℕ) : edgePt v k 1 = v (k + 1) := by simp [edgePt]

lemma hasDerivAt_edgePt (v : ℕ → ℂ) (k : ℕ) (u : ℝ) :
    HasDerivAt (edgePt v k) (v (k + 1) - v k) u := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * (v (k + 1) - v k)) (v (k + 1) - v k) u := by
    simpa using ((hasDerivAt_id u).ofReal_comp).mul_const (v (k + 1) - v k)
  exact h.const_add (v k)

lemma continuous_edgePt (v : ℕ → ℂ) (k : ℕ) : Continuous (edgePt v k) := by
  unfold edgePt; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- `∮_{∂Ω} Φ(σ) dσ` over the closed polygon `v_0 → v_1 → ⋯ → v_n`. -/
def contour (v : ℕ → ℂ) (n : ℕ) (Φ : ℂ → E) : E :=
  ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) • Φ (edgePt v k u)

/-- Continuity of `Φ` at every boundary point. -/
def EdgeCont (v : ℕ → ℂ) (n : ℕ) (Φ : ℂ → E) : Prop :=
  ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt Φ (edgePt v k u)

variable {v : ℕ → ℂ} {n : ℕ}

lemma EdgeCont.intervalIntegrable {Φ : ℂ → E} (h : EdgeCont v n Φ) {k : ℕ} (hk : k < n) :
    IntervalIntegrable (fun u : ℝ => (v (k + 1) - v k) • Φ (edgePt v k u)) MeasureTheory.volume
      0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu
  exact (((h k hk u hu).comp (continuous_edgePt v k).continuousAt).continuousWithinAt).const_smul _

lemma EdgeCont.add {Φ Ψ : ℂ → E} (h1 : EdgeCont v n Φ) (h2 : EdgeCont v n Ψ) :
    EdgeCont v n (fun σ => Φ σ + Ψ σ) := fun k hk u hu => (h1 k hk u hu).add (h2 k hk u hu)

lemma EdgeCont.sub {Φ Ψ : ℂ → E} (h1 : EdgeCont v n Φ) (h2 : EdgeCont v n Ψ) :
    EdgeCont v n (fun σ => Φ σ - Ψ σ) := fun k hk u hu => (h1 k hk u hu).sub (h2 k hk u hu)

lemma contour_add {Φ Ψ : ℂ → E} (h1 : EdgeCont v n Φ) (h2 : EdgeCont v n Ψ) :
    contour v n (fun σ => Φ σ + Ψ σ) = contour v n Φ + contour v n Ψ := by
  simp only [contour, smul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact intervalIntegral.integral_add (h1.intervalIntegrable (mem_range.mp hk))
    (h2.intervalIntegrable (mem_range.mp hk))

lemma contour_sub {Φ Ψ : ℂ → E} (h1 : EdgeCont v n Φ) (h2 : EdgeCont v n Ψ) :
    contour v n (fun σ => Φ σ - Ψ σ) = contour v n Φ - contour v n Ψ := by
  simp only [contour, smul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact intervalIntegral.integral_sub (h1.intervalIntegrable (mem_range.mp hk))
    (h2.intervalIntegrable (mem_range.mp hk))

lemma contour_smul (a : ℂ) (Φ : ℂ → E) :
    contour v n (fun σ => a • Φ σ) = a • contour v n Φ := by
  simp only [contour, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [smul_comm (v (k + 1) - v k) a]
  exact intervalIntegral.integral_smul _ _

/-- A closed contour integral of a function with a primitive vanishes. -/
theorem contour_eq_zero_of_primitive (hcl : v n = v 0) {Φ Ψ : ℂ → E} (hΦ : EdgeCont v n Φ)
    (hΨ : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Ψ (Φ (edgePt v k u)) (edgePt v k u)) :
    contour v n Φ = 0 := by
  have hedge : ∀ k < n, ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) • Φ (edgePt v k u)
      = Ψ (v (k + 1)) - Ψ (v k) := by
    intro k hk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Ψ ∘ edgePt v k)]
    · simp [edgePt_zero, edgePt_one]
    · intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact (hΨ k hk u hu).scomp u (hasDerivAt_edgePt v k u)
    · exact hΦ.intervalIntegrable hk
  rw [contour, Finset.sum_congr rfl fun k hk => hedge k (mem_range.mp hk),
    Finset.sum_range_sub (fun k => Ψ (v k)), hcl, sub_self]

/-- Norm bound for contour integrals. -/
theorem norm_contour_le {Φ : ℂ → E} {C : ℝ}
    (hC : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖Φ (edgePt v k u)‖ ≤ C) :
    ‖contour v n Φ‖ ≤ (∑ k ∈ range n, ‖v (k + 1) - v k‖) * C := by
  rw [contour, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := ‖v (k + 1) - v k‖ * C)
    (f := fun u : ℝ => (v (k + 1) - v k) • Φ (edgePt v k u)) (fun u hu => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC k (mem_range.mp hk) u ⟨hu.1.le, hu.2⟩)
        (norm_nonneg _))
  simpa using this

/-! ### The resolvent along the boundary -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The resolvent `(σ - B)⁻¹` (`Ring.inverse`, so defined everywhere). -/
def res (B : H →L[ℂ] H) (σ : ℂ) : H →L[ℂ] H := Ring.inverse (σ • (1 : H →L[ℂ] H) - B)

theorem hasDerivAt_res {B : H →L[ℂ] H} {σ : ℂ} (h : IsUnit (σ • (1 : H →L[ℂ] H) - B)) :
    HasDerivAt (res B) (-(res B σ * res B σ)) σ := by
  obtain ⟨w, hw⟩ := h
  have hf : HasDerivAt (fun z : ℂ => z • (1 : H →L[ℂ] H) - B) 1 σ := by
    simpa using ((hasDerivAt_id σ).smul_const (1 : H →L[ℂ] H)).sub_const B
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℂ) w)
  rw [hw] at h2
  have h3 := h2.comp_hasDerivAt σ hf
  have hr : res B σ = ↑w⁻¹ := by rw [res, ← hw, Ring.inverse_unit]
  convert h3 using 1
  · rfl
  · rw [hr]; simp

/-- Separation from a supporting line: if `Re(ν̄ (σ‖y‖² - ⟨B y, y⟩)) ≥ δ ‖y‖²`, then `σ - B` is
invertible with `‖(σ - B)⁻¹‖ ≤ |ν| / δ`. -/
theorem isUnit_and_norm_res_le {B : H →L[ℂ] H} {σ ν : ℂ} {δ : ℝ} (hδ : 0 < δ) (hν : ν ≠ 0)
    (h : ∀ y, δ * ‖y‖ ^ 2 ≤ re (conj ν * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, B y⟫_ℂ))) :
    IsUnit (σ • (1 : H →L[ℂ] H) - B) ∧ ‖res B σ‖ ≤ ‖ν‖ / δ := by
  have hν0 : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hin : ∀ y, ⟪y, (σ • (1 : H →L[ℂ] H) - B) y⟫_ℂ = σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, B y⟫_ℂ := by
    intro y; simp [inner_self_eq_norm_sq_to_K]
  have key : ∀ y, δ * ‖y‖ ^ 2 ≤ ‖ν‖ * ‖⟪y, (σ • (1 : H →L[ℂ] H) - B) y⟫_ℂ‖ := by
    intro y
    refine (h y).trans ?_
    rw [hin]
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
  have hU : IsUnit (σ • (1 : H →L[ℂ] H) - B) := by
    refine isUnit_of_forall_le_norm_inner_map _ (c := (⟨δ / ‖ν‖, by positivity⟩ : NNReal))
      (by show (0 : ℝ) < δ / ‖ν‖; positivity) fun y => ?_
    show ‖y‖ ^ 2 * (δ / ‖ν‖) ≤ _
    rw [← inner_conj_symm, RCLike.norm_conj, mul_div_assoc', div_le_iff₀ hν0]
    nlinarith [key y]
  refine ⟨hU, opNorm_le_bound _ (by positivity) fun x => ?_⟩
  set y := res B σ x
  have hx : (σ • (1 : H →L[ℂ] H) - B) y = x := by
    have := Ring.mul_inverse_cancel _ hU
    simpa [y, res] using congrArg (fun T : H →L[ℂ] H => T x) this
  have h1 := key y
  rw [hx] at h1
  have h2 : ‖⟪y, x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · nlinarith


lemma contour_congr {Φ Ψ : ℂ → E}
    (h : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, Φ (edgePt v k u) = Ψ (edgePt v k u)) :
    contour v n Φ = contour v n Ψ := by
  refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [h k (mem_range.mp hk) u hu]

/-! ### The scalar winding number of an angularly parametrised polygon -/

lemma div_mem_slitPlane {P Q : ℂ} (hP : 0 < P.re) (hQ : 0 < Q.re) :
    P / Q ∈ Complex.slitPlane := by
  have hn : 0 < Complex.normSq Q := Complex.normSq_pos.mpr (fun h => by simp [h] at hQ)
  rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  by_cases him : P.im * Q.re - P.re * Q.im = 0
  · left
    rw [← add_div]
    apply div_pos _ hn
    have e : (P.re * Q.re + P.im * Q.im) * Q.re = P.re * (Q.re ^ 2 + Q.im ^ 2) := by
      linear_combination Q.im * him
    have h2 : 0 < P.re * (Q.re ^ 2 + Q.im ^ 2) := by positivity
    rw [← e] at h2
    exact pos_of_mul_pos_left h2 hQ.le
  · right
    rw [← sub_div]
    exact div_ne_zero him hn.ne'

/-- **Edge integral of the Cauchy kernel**: if the edge lies in the open half-plane
`Re(ν̄ (σ - p)) > 0`, then `∫_{edge} dσ / (σ - p) = log((v_{k+1} - p)/(v_k - p))`; its imaginary
part is the angle subtended at `p` (so `∫ μ(σ, p) ds = angle / π`). -/
theorem integral_edge_inv (v : ℕ → ℂ) (k : ℕ) (p ν : ℂ)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, 0 < re (conj ν * (edgePt v k u - p))) :
    ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (edgePt v k u - p)⁻¹
      = Complex.log ((v (k + 1) - p) / (v k - p)) := by
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, edgePt v k u - p ≠ 0 := fun u hu h => by
    have := hsep u hu; rw [h, mul_zero] at this; simp at this
  have h0 : v k - p ≠ 0 := by
    have := hne 0 ⟨le_rfl, zero_le_one⟩; rwa [edgePt_zero] at this
  set w : ℝ → ℂ := fun u => (edgePt v k u - p) / (v k - p)
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, w u ∈ Complex.slitPlane := by
    intro u hu
    have e : w u = (conj ν * (edgePt v k u - p)) / (conj ν * (v k - p)) := by
      have hν : conj ν ≠ 0 := fun h => by have := hsep u hu; rw [h, zero_mul] at this; simp at this
      simp only [w]; rw [mul_div_mul_left _ _ hν]
    rw [e]
    have := hsep 0 ⟨le_rfl, zero_le_one⟩
    rw [edgePt_zero] at this
    exact div_mem_slitPlane (hsep u hu) this
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Complex.log (w t))
      ((v (k + 1) - v k) * (edgePt v k u - p)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : HasDerivAt w ((v (k + 1) - v k) / (v k - p)) u :=
      ((hasDerivAt_edgePt v k u).sub_const p).div_const _
    convert h1.clog_real (hw u hu) using 1
    simp only [w]
    field_simp [hne u hu, h0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [w, edgePt_zero, edgePt_one, div_self h0]
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun u hu => hne u hu)
    exact ((continuous_edgePt v k).sub continuous_const).continuousOn

/-- **Winding number one.** For a polygon `v_k = p + r_k e^{iφ_k}` with increasing angles
(`0 < φ_{k+1} - φ_k < π`, `φ_n = φ_0 + 2π`, `r_n = r_0`), `Σ_k log((v_{k+1}-p)/(v_k-p)) = 2πi`. -/
theorem sum_log_ratio_eq (p : ℂ) (r φ : ℕ → ℝ) (hv : ∀ k ≤ n, v k = p + r k * Complex.exp (φ k * Complex.I))
    (hr : ∀ k ≤ n, 0 < r k) (hφ : ∀ k < n, 0 < φ (k + 1) - φ k ∧ φ (k + 1) - φ k < Real.pi)
    (hrn : r n = r 0) (hφn : φ n = φ 0 + 2 * Real.pi) :
    ∑ k ∈ range n, Complex.log ((v (k + 1) - p) / (v k - p)) = 2 * Real.pi * Complex.I := by
  have hterm : ∀ k < n, Complex.log ((v (k + 1) - p) / (v k - p))
      = ((Real.log (r (k + 1)) - Real.log (r k) : ℝ) : ℂ) + ((φ (k + 1) - φ k : ℝ) : ℂ) * Complex.I := by
    intro k hk
    have hr1 := hr (k + 1) hk
    have hr0 := hr k hk.le
    have e : (v (k + 1) - p) / (v k - p)
        = ((r (k + 1) / r k : ℝ) : ℂ) * Complex.exp (((φ (k + 1) - φ k : ℝ) : ℂ) * Complex.I) := by
      rw [hv (k + 1) hk, hv k hk.le]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      have : (r k : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      field_simp
      ring
    rw [e, Complex.log_ofReal_mul (by positivity) (Complex.exp_ne_zero _), Complex.log_exp]
    · rw [Real.log_div hr1.ne' hr0.ne']
    · simp; linarith [(hφ k hk).1, Real.pi_pos]
    · simp; linarith [(hφ k hk).2]
  rw [Finset.sum_congr rfl fun k hk => hterm k (mem_range.mp hk), Finset.sum_add_distrib]
  have h1 := Finset.sum_range_sub (fun k => Real.log (r k)) n
  have h2 := Finset.sum_range_sub φ n
  push_cast
  rw [← Finset.sum_mul]
  have h1' : ∑ k ∈ range n, ((Real.log (r (k + 1)) : ℂ) - (Real.log (r k) : ℂ)) = 0 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h1
    push_cast at this
    rw [this, hrn, sub_self]
  have h2' : ∑ k ∈ range n, ((φ (k + 1) : ℂ) - (φ k : ℂ)) = 2 * Real.pi := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at this
    rw [this, hφn]; push_cast; ring
  rw [h1', h2', zero_add]


/-! ### Strict containment of the numerical range and the operator Cauchy formula -/

/-- Unnormalised outward normal `-i (v_{k+1} - v_k)` of the `k`-th edge (counter-clockwise). -/
def nrm (v : ℕ → ℂ) (k : ℕ) : ℂ := -Complex.I * (v (k + 1) - v k)

/-- `W(B)` lies strictly inside the polygon: for every boundary point `σ` of edge `k` and every
`y`, `Re(ν̄_k (σ‖y‖² - ⟨B y, y⟩)) ≥ δ ‖y‖²` (`⟨B y, y⟩ = ⟪y, B y⟫`). -/
def Sep (B : H →L[ℂ] H) (v : ℕ → ℂ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : H,
    δ * ‖y‖ ^ 2 ≤ re (conj (nrm v k) * (edgePt v k u * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, B y⟫_ℂ))

/-- The point `p` lies strictly inside the polygon, with margin `δ`. -/
def SepPt (p : ℂ) (v : ℕ → ℂ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, δ ≤ re (conj (nrm v k) * (edgePt v k u - p))

lemma nrm_ne_zero (hd : ∀ k < n, v (k + 1) ≠ v k) {k : ℕ} (hk : k < n) : nrm v k ≠ 0 := by
  simp [nrm, sub_eq_zero, hd k hk]

/-- Convex interpolation `B_t = p + t (A - p)` keeps the separation. -/
theorem sep_interp {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ} (hA : Sep A v n δ) (hp : SepPt p v n δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Sep (p • (1 : H →L[ℂ] H) + (t : ℂ) • (A - p • 1)) v n δ := by
  intro k hk u hu y
  set ν := conj (nrm v k)
  set σ := edgePt v k u
  have hX := hp k hk u hu
  have hY := hA k hk u hu y
  have e : ν * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, (p • (1 : H →L[ℂ] H) + (t : ℂ) • (A - p • 1)) y⟫_ℂ)
      = (((1 - t) * ‖y‖ ^ 2 : ℝ) : ℂ) * (ν * (σ - p))
        + (t : ℂ) * (ν * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, A y⟫_ℂ)) := by
    simp only [add_apply, smul_apply, sub_apply, one_apply, inner_add_right,
      inner_smul_right, inner_sub_right]
    erw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  rw [e]
  rw [RCLike.re_to_complex] at hX hY ⊢
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX (mul_nonneg h1 h2), mul_le_mul_of_nonneg_left hY ht.1]

theorem sep_isUnit {B : H →L[ℂ] H} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ k < n, v (k + 1) ≠ v k)
    (hB : Sep B v n δ) {k : ℕ} (hk : k < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsUnit (edgePt v k u • (1 : H →L[ℂ] H) - B) ∧ ‖res B (edgePt v k u)‖ ≤ ‖nrm v k‖ / δ :=
  isUnit_and_norm_res_le hδ (nrm_ne_zero hd hk) (hB k hk u hu)

theorem edgeCont_res {B : H →L[ℂ] H} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ k < n, v (k + 1) ≠ v k)
    (hB : Sep B v n δ) : EdgeCont v n (res B) := fun k hk u hu =>
  (hasDerivAt_res (sep_isUnit hδ hd hB hk hu).1).continuousAt

/-- `Ring.inverse` of an element with a two-sided inverse. -/
lemma ring_inverse_eq {R : Type*} [MonoidWithZero R] {x y : R} (h1 : x * y = 1) (h2 : y * x = 1) :
    Ring.inverse x = y := by
  have : Ring.inverse ((⟨x, y, h1, h2⟩ : Rˣ) : R) = y := by rw [Ring.inverse_unit]; rfl
  exact this

/-- A function on `[0,1]` with `‖g t - g s‖ ≤ K (t - s)²` is constant. -/
theorem eq_of_norm_sub_le_sq {g : ℝ → E} {K : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖g t - g s‖ ≤ K * (t - s) ^ 2) :
    g 1 = g 0 := by
  have hK : ∀ N : ℕ, 0 < N → ‖g 1 - g 0‖ ≤ K / N := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hsum : g 1 - g 0 = ∑ j ∈ range N, (g ((j + 1 : ℕ) / N) - g (j / N)) := by
      rw [Finset.sum_range_sub (fun j : ℕ => g (j / N))]
      simp [div_self hNr.ne']
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    have hmem : ∀ j ∈ range (N + 1), ((j : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
      intro j hj
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hNr]
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    calc ∑ j ∈ range N, ‖g ((j + 1 : ℕ) / N) - g (j / N)‖
        ≤ ∑ j ∈ range N, K * (1 / (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := mem_range.mp hj
          have := hg _ (hmem (j + 1) (mem_range.mpr (by omega))) _
            (hmem j (mem_range.mpr (by omega)))
          convert this using 2
          push_cast; field_simp; ring
      _ = K / N := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]; field_simp
  have hK0 : 0 ≤ K := by
    have := hg 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
    nlinarith [norm_nonneg (g 1 - g 0)]
  have hle : ‖g 1 - g 0‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
    have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hN; linarith [div_nonneg hK0 hε.le]
      · exact h
    refine (hK N hN0).trans ?_
    rw [zero_add, div_le_iff₀ (by exact_mod_cast hN0)]
    rw [div_lt_iff₀ hε] at hN
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)


omit [CompleteSpace H] in
/-- The resolvent identity. -/
lemma inverse_sub_inverse {X Y : H →L[ℂ] H} (hX : IsUnit X) (hY : IsUnit Y) :
    Ring.inverse X - Ring.inverse Y = Ring.inverse X * (Y - X) * Ring.inverse Y := by
  have h1 := Ring.inverse_mul_cancel X hX
  have h2 := Ring.mul_inverse_cancel Y hY
  calc Ring.inverse X - Ring.inverse Y
      = Ring.inverse X * (Y * Ring.inverse Y) - (Ring.inverse X * X) * Ring.inverse Y := by
        rw [h1, h2, mul_one, one_mul]
    _ = _ := by noncomm_ring

/-- **Deformation of the contour integral of the resolvent.** If `W(A)` and the point `p` lie
strictly inside the polygon, then `∮ (σ - A)⁻¹ dσ = ∮ (σ - p)⁻¹ dσ · I`: along
`B_t = p + t (A - p)` the integral satisfies `‖F(t) - F(s)‖ ≤ K (t - s)²`, hence is constant. -/
theorem contour_res_eq_of_sep {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ k < n, v (k + 1) ≠ v k) (hcl : v n = v 0) (hA : Sep A v n δ) (hp : SepPt p v n δ) :
    contour v n (res A) = contour v n (res (p • (1 : H →L[ℂ] H))) := by
  set D := A - p • (1 : H →L[ℂ] H)
  set B : ℝ → H →L[ℂ] H := fun t => p • 1 + (t : ℂ) • D
  have hB1 : B 1 = A := by simp [B, D]
  have hB0 : B 0 = p • 1 := by simp [B]
  set Λ := ∑ k ∈ range n, ‖nrm v k‖
  have hΛ : ∀ k < n, ‖nrm v k‖ ≤ Λ := fun k hk =>
    Finset.single_le_sum (fun j _ => norm_nonneg (nrm v j)) (mem_range.mpr hk)
  have hsep : ∀ t ∈ Icc (0 : ℝ) 1, Sep (B t) v n δ := fun t ht => sep_interp hA hp ht
  have hunit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
      IsUnit (edgePt v k u • (1 : H →L[ℂ] H) - B t) ∧ ‖res (B t) (edgePt v k u)‖ ≤ Λ / δ := by
    intro t ht k hk u hu
    have h := sep_isUnit hδ hd (hsep t ht) hk hu
    exact ⟨h.1, h.2.trans (div_le_div_of_nonneg_right (hΛ k hk) hδ.le)⟩
  have hcomm : ∀ t σ, IsUnit (σ • (1 : H →L[ℂ] H) - B t) → Commute D (res (B t) σ) := by
    intro t σ h
    obtain ⟨w, hw⟩ := h
    have hc : Commute D ↑w := by
      rw [hw]
      exact ((Commute.one_right D).smul_right σ).sub_right
        (((Commute.one_right D).smul_right p).add_right ((Commute.refl D).smul_right _))
    have : res (B t) σ = ↑w⁻¹ := by rw [res, ← hw, Ring.inverse_unit]
    rw [this]; exact hc.units_inv_right
  have hcont : ∀ r ∈ Icc (0 : ℝ) 1, EdgeCont v n (res (B r)) := fun r hr =>
    edgeCont_res hδ hd (hsep r hr)
  set L := ∑ k ∈ range n, ‖v (k + 1) - v k‖
  have key := eq_of_norm_sub_le_sq (g := fun t => contour v n (res (B t)))
    (K := L * ((Λ / δ) ^ 3 * ‖D‖ ^ 2)) ?_
  · simpa [hB1, hB0] using key
  intro t ht s hs
  set c : ℂ := (t : ℂ) - s
  set G1 : ℂ → H →L[ℂ] H := fun σ => res (B t) σ * D * res (B t) σ
  set G2 : ℂ → H →L[ℂ] H := fun σ => res (B t) σ * D * res (B t) σ * D * res (B s) σ
  have hG1c : EdgeCont v n G1 := fun k hk u hu =>
    ((hcont t ht k hk u hu).mul continuousAt_const).mul (hcont t ht k hk u hu)
  have hG2c : EdgeCont v n G2 := fun k hk u hu =>
    ((((hcont t ht k hk u hu).mul continuousAt_const).mul (hcont t ht k hk u hu)).mul
      continuousAt_const).mul (hcont s hs k hk u hu)
  have hpt : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
      res (B t) (edgePt v k u) - res (B s) (edgePt v k u)
        = c • G1 (edgePt v k u) - (c ^ 2) • G2 (edgePt v k u) := by
    intro k hk u hu
    set σ := edgePt v k u
    have hUt := (hunit t ht k hk u hu).1
    have hUs := (hunit s hs k hk u hu).1
    have hid : res (B t) σ - res (B s) σ = c • (res (B t) σ * D * res (B s) σ) := by
      rw [res, res, inverse_sub_inverse hUt hUs]
      have hYX : (σ • (1 : H →L[ℂ] H) - B s) - (σ • 1 - B t) = c • D := by
        simp only [B, c, sub_smul]; abel
      rw [hYX, mul_smul_comm, smul_mul_assoc]
    have hRs : res (B s) σ = res (B t) σ - c • (res (B t) σ * D * res (B s) σ) := by
      rw [← hid]; abel
    have e2 : res (B t) σ * D * res (B s) σ
        = G1 σ - c • (res (B t) σ * D * (res (B t) σ * D * res (B s) σ)) := by
      conv_lhs => rw [hRs]
      rw [mul_sub, mul_smul_comm]
    rw [hid, e2, smul_sub, smul_smul, sq]
    simp only [G2, mul_assoc]
  have hG1 : contour v n G1 = 0 := by
    refine contour_eq_zero_of_primitive hcl hG1c (Ψ := fun σ => -(D * res (B t) σ)) ?_
    intro k hk u hu
    have hU := (hunit t ht k hk u hu).1
    have h := ((hasDerivAt_res hU).const_mul D).neg
    convert h using 1
    simp only [G1]
    rw [mul_neg, neg_neg, ← mul_assoc, (hcomm t _ hU).eq]
  have hdiff : contour v n (res (B t)) - contour v n (res (B s))
      = -((c ^ 2) • contour v n G2) := by
    rw [← contour_sub (hcont t ht) (hcont s hs),
      contour_congr (Ψ := fun σ => c • G1 σ - c ^ 2 • G2 σ) hpt,
      contour_sub (Φ := fun σ => c • G1 σ) (Ψ := fun σ => c ^ 2 • G2 σ)
        (fun k hk u hu => (hG1c k hk u hu).const_smul c)
        (fun k hk u hu => (hG2c k hk u hu).const_smul (c ^ 2)),
      contour_smul, contour_smul, hG1, smul_zero, zero_sub]
  have hbound : ‖contour v n G2‖ ≤ L * ((Λ / δ) ^ 3 * ‖D‖ ^ 2) := by
    refine norm_contour_le fun k hk u hu => ?_
    have h1 := (hunit t ht k hk u hu).2
    have h2 := (hunit s hs k hk u hu).2
    simp only [G2]
    calc _ ≤ ‖res (B t) (edgePt v k u)‖ * ‖D‖ * ‖res (B t) (edgePt v k u)‖ * ‖D‖
          * ‖res (B s) (edgePt v k u)‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ (Λ / δ) * ‖D‖ * (Λ / δ) * ‖D‖ * (Λ / δ) := by gcongr
      _ = (Λ / δ) ^ 3 * ‖D‖ ^ 2 := by ring
  show ‖contour v n (res (B t)) - contour v n (res (B s))‖ ≤ _
  rw [hdiff, norm_neg, norm_smul, norm_pow]
  have hc : ‖c‖ = |t - s| := by
    simp only [c]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hc, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)


/-- Angular parametrisation of a counter-clockwise polygon around `p`. -/
structure AngularPolygon (v : ℕ → ℂ) (n : ℕ) (p : ℂ) (r φ : ℕ → ℝ) : Prop where
  eq : ∀ k ≤ n, v k = p + r k * Complex.exp (φ k * Complex.I)
  pos : ∀ k ≤ n, 0 < r k
  gap : ∀ k < n, 0 < φ (k + 1) - φ k ∧ φ (k + 1) - φ k < Real.pi
  r_last : r n = r 0
  φ_last : φ n = φ 0 + 2 * Real.pi

lemma AngularPolygon.closed {p : ℂ} {r φ : ℕ → ℝ} (h : AngularPolygon v n p r φ) :
    v n = v 0 := by
  rw [h.eq n le_rfl, h.eq 0 (Nat.zero_le _), h.r_last, h.φ_last]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `∮ (σ - p)⁻¹ dσ = 2πi` for an angular polygon around `p` (with `p` strictly inside). -/
theorem contour_inv_sub {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hp : SepPt p v n δ) :
    ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (edgePt v k u - p)⁻¹
      = 2 * Real.pi * Complex.I := by
  rw [Finset.sum_congr rfl fun k hk => integral_edge_inv v k p (nrm v k)
    (fun u hu => lt_of_lt_of_le hδ (hp k (mem_range.mp hk) u hu))]
  exact sum_log_ratio_eq p r φ hpol.eq hpol.pos hpol.gap hpol.r_last hpol.φ_last

/-- **Operator Cauchy formula on a polygon**: if `W(A)` and `p` lie strictly inside an angular
polygon around `p`, then `(1/2πi) ∮_{∂Ω} (σ - A)⁻¹ dσ = I`. -/
theorem contour_res_eq {A : H →L[ℂ] H} {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ)
    (hp : SepPt p v n δ) :
    contour v n (res A) = (2 * Real.pi * Complex.I) • (1 : H →L[ℂ] H) := by
  rw [contour_res_eq_of_sep hδ hd hpol.closed hA hp]
  have hne : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, edgePt v k u - p ≠ 0 := fun k hk u hu h => by
    have := hp k hk u hu; rw [h, mul_zero] at this; simp at this; linarith
  rw [contour_congr (Ψ := fun σ => (σ - p)⁻¹ • (1 : H →L[ℂ] H)) fun k hk u hu => by
    simp only [res]
    apply ring_inverse_eq
    · rw [← sub_smul, smul_mul_smul_comm, mul_inv_cancel₀ (hne k hk u hu), one_mul, one_smul]
    · rw [← sub_smul, smul_mul_smul_comm, inv_mul_cancel₀ (hne k hk u hu), one_mul, one_smul]]
  rw [← contour_inv_sub hδ hpol hp, contour, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [smul_smul]
  exact intervalIntegral.integral_smul_const _ _

omit [CompleteSpace H] in
lemma contour_mul_left (X : H →L[ℂ] H) {Φ : ℂ → H →L[ℂ] H} (hΦ : EdgeCont v n Φ)
    [CompleteSpace H] :
    contour v n (fun σ => X * Φ σ) = X * contour v n Φ := by
  simp only [contour, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp_rw [← mul_smul_comm]
  exact (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) X).intervalIntegral_comp_comm
    (hΦ.intervalIntegrable (mem_range.mp hk))

/-- **Polygonal Cauchy formula for polynomials**: `(1/2πi) ∮ f(σ) (σ - A)⁻¹ dσ = f(A)`. -/
theorem contour_eval_smul_res {A : H →L[ℂ] H} {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) :
    contour v n (fun σ => f.eval σ • res A σ) = (2 * Real.pi * Complex.I) • aeval A f := by
  have hR := edgeCont_res hδ hd hA
  have hunit : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (edgePt v k u • (1 : H →L[ℂ] H) - A) :=
    fun k hk u hu => (sep_isUnit hδ hd hA hk hu).1
  have hcontP : ∀ g : ℂ[X], EdgeCont v n (fun σ => g.eval σ • res A σ) := fun g k hk u hu =>
    (g.continuous.continuousAt).smul (hR k hk u hu)
  have hmono : ∀ m : ℕ, contour v n (fun σ => σ ^ m • res A σ)
      = (2 * Real.pi * Complex.I) • A ^ m := by
    intro m
    induction m with
    | zero => simpa using contour_res_eq hδ hpol hd hA hp
    | succ m ih =>
      have hpt : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
          edgePt v k u ^ (m + 1) • res A (edgePt v k u)
            = edgePt v k u ^ m • (1 : H →L[ℂ] H) + A * (edgePt v k u ^ m • res A (edgePt v k u)) := by
        intro k hk u hu
        set σ := edgePt v k u
        have h1 : (σ • (1 : H →L[ℂ] H) - A) * res A σ = 1 := Ring.mul_inverse_cancel _ (hunit k hk u hu)
        have h2 : σ • res A σ = 1 + A * res A σ := by
          rw [sub_mul, smul_mul_assoc, one_mul] at h1
          rw [← h1]; abel
        rw [pow_succ, mul_smul, h2, smul_add, mul_smul_comm]
      rw [contour_congr (Ψ := fun σ => σ ^ m • (1 : H →L[ℂ] H) + A * (σ ^ m • res A σ)) hpt,
        contour_add (Φ := fun σ => σ ^ m • (1 : H →L[ℂ] H))
          (Ψ := fun σ => A * (σ ^ m • res A σ)) (fun k hk u hu => ((continuous_pow m).continuousAt).smul continuousAt_const)
          (fun k hk u hu => continuousAt_const.mul (hcontP (X ^ m) k hk u hu |>.congr
            (by filter_upwards with z; simp))),
        contour_mul_left A (fun k hk u hu => hcontP (X ^ m) k hk u hu |>.congr
            (by filter_upwards with z; simp)), ih]
      have h0 : contour v n (fun σ => σ ^ m • (1 : H →L[ℂ] H)) = 0 := by
        refine contour_eq_zero_of_primitive hpol.closed
          (fun k hk u hu => ((continuous_pow m).continuousAt).smul continuousAt_const)
          (Ψ := fun σ => (σ ^ (m + 1) / (m + 1)) • (1 : H →L[ℂ] H)) fun k hk u hu => ?_
        have h := ((hasDerivAt_pow (m + 1) (edgePt v k u)).div_const ((m : ℂ) + 1)).smul_const
          (1 : H →L[ℂ] H)
        convert h using 2
        have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        push_cast; field_simp
      rw [h0, zero_add, mul_smul_comm, pow_succ']
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp_rw [eval_add, add_smul]
    rw [contour_add (hcontP f) (hcontP g), hf, hg, map_add, smul_add]
  | monomial m a =>
    rw [show (fun σ => (monomial m a).eval σ • res A σ) = fun σ => a • (σ ^ m • res A σ) from
      funext fun σ => by rw [eval_monomial, mul_smul]]
    rw [contour_smul, hmono, aeval_monomial, ← Algebra.smul_def]
    exact smul_comm a (2 * (Real.pi : ℂ) * Complex.I) (A ^ m)


/-! ### Positive operator-valued kernels on the boundary -/

lemma intervalIntegrable_of_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rwa [Set.uIcc_of_le zero_le_one]

lemma le_amgm {z a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (hz : 0 ≤ z)
    (h : z ^ 2 ≤ a * b) : z ≤ (l * a + l⁻¹ * b) / 2 := by
  have hl' : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  have h1 : 0 ≤ (l * a - l⁻¹ * b) ^ 2 := sq_nonneg _
  have h2 : (l * a + l⁻¹ * b) ^ 2 ≥ 4 * (a * b) := by nlinarith
  have h3 : 0 ≤ l * a + l⁻¹ * b := by positivity
  nlinarith [sq_nonneg (z - (l * a + l⁻¹ * b) / 2)]

theorem inner_intervalIntegral_apply {G : ℝ → H →L[ℂ] H} (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (x y : H) : ⟪y, (∫ u in (0 : ℝ)..1, G u) x⟫_ℂ = ∫ u in (0 : ℝ)..1, ⟪y, G u x⟫_ℂ := by
  have := ((innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)).intervalIntegral_comp_comm
    (intervalIntegrable_of_continuousOn hG)
  simpa using this.symm

/-- **Positive maps, integral form.** If `μ_k(u) ⪰ 0` and `|g_k(u)| ≤ M` on the edges, then
`‖Σ_k ∫ g_k μ_k‖ ≤ M ‖Σ_k ∫ μ_k‖`. -/
theorem norm_sum_integral_smul_le (μ : ℕ → ℝ → H →L[ℂ] H) (g : ℕ → ℝ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hμc : ∀ k < n, ContinuousOn (μ k) (Icc 0 1))
    (hgc : ∀ k < n, ContinuousOn (g k) (Icc 0 1))
    (hpos : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, (μ k u).IsPositive)
    (hg : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖g k u‖ ≤ M) :
    ‖∑ k ∈ range n, ∫ u in (0 : ℝ)..1, g k u • μ k u‖
      ≤ M * ‖∑ k ∈ range n, ∫ u in (0 : ℝ)..1, μ k u‖ := by
  set T := ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, g k u • μ k u
  set P := ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, μ k u
  have hgμc : ∀ k < n, ContinuousOn (fun u => g k u • μ k u) (Icc 0 1) := fun k hk =>
    (hgc k hk).smul (hμc k hk)
  have hcI : ∀ k < n, ∀ x y : H, ContinuousOn (fun u => ⟪y, μ k u x⟫_ℂ) (Icc 0 1) :=
    fun k hk x y => continuousOn_const.inner ((hμc k hk).clm_apply continuousOn_const)
  have hreP : ∀ x : H, ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, re ⟪x, μ k u x⟫_ℂ = re ⟪x, P x⟫_ℂ := by
    intro x
    simp only [P, sum_apply, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_intervalIntegral_apply (hμc k (mem_range.mp hk))]
    exact RCLike.reCLM.intervalIntegral_comp_comm
      (intervalIntegrable_of_continuousOn (hcI k (mem_range.mp hk) x x))
  have hPle : ∀ x : H, re ⟪x, P x⟫_ℂ ≤ ‖P‖ * ‖x‖ ^ 2 := by
    intro x
    calc re ⟪x, P x⟫_ℂ ≤ ‖⟪x, P x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖P x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := by gcongr; exact le_opNorm _ _
      _ = ‖P‖ * ‖x‖ ^ 2 := by ring
  have hre0 : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : H, 0 ≤ re ⟪x, μ k u x⟫_ℂ := by
    intro k hk u hu x
    have := (hpos k hk u hu).re_inner_nonneg_left x
    rwa [← inner_conj_symm, RCLike.conj_re] at this
  have key : ∀ x y : H, ∀ l : ℝ, 0 < l →
      ‖⟪y, T x⟫_ℂ‖ ≤ M / 2 * (l * re ⟪x, P x⟫_ℂ + l⁻¹ * re ⟪y, P y⟫_ℂ) := by
    intro x y l hl
    have e : ⟪y, T x⟫_ℂ = ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, ⟪y, (g k u • μ k u) x⟫_ℂ := by
      simp only [T, sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun k hk =>
        inner_intervalIntegral_apply (hgμc k (mem_range.mp hk)) x y
    rw [e, ← hreP, ← hreP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := mem_range.mp hk
    have hc1 : ContinuousOn (fun u => ⟪y, (g k u • μ k u) x⟫_ℂ) (Icc 0 1) :=
      continuousOn_const.inner (((hgμc k hk')).clm_apply continuousOn_const)
    have hca : ContinuousOn (fun u => re ⟪x, μ k u x⟫_ℂ) (Icc 0 1) :=
      RCLike.continuous_re.comp_continuousOn (hcI k hk' x x)
    have hcb : ContinuousOn (fun u => re ⟪y, μ k u y⟫_ℂ) (Icc 0 1) :=
      RCLike.continuous_re.comp_continuousOn (hcI k hk' y y)
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (f := fun u => l * re ⟪x, μ k u x⟫_ℂ)
        (g := fun u => l⁻¹ * re ⟪y, μ k u y⟫_ℂ) (intervalIntegrable_of_continuousOn
        (continuousOn_const.mul hca)) (intervalIntegrable_of_continuousOn
        (continuousOn_const.mul hcb)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_of_continuousOn hc1.norm)
      (intervalIntegrable_of_continuousOn
        (continuousOn_const.mul ((continuousOn_const.mul hca).add
          (continuousOn_const.mul hcb)))) fun u hu => ?_
    rw [smul_apply, inner_smul_right, norm_mul]
    have ha := hre0 k hk' u hu x
    have hb := hre0 k hk' u hu y
    have hcs : ‖⟪y, μ k u x⟫_ℂ‖ ^ 2 ≤ re ⟪x, μ k u x⟫_ℂ * re ⟪y, μ k u y⟫_ℂ := by
      have h := OperatorTheoryNotes.CrouzeixPalenciaTheorem.norm_inner_sq_le_of_isPositive
        (hpos k hk' u hu) x y
      rw [← inner_conj_symm, RCLike.norm_conj]
      have e1 : re ⟪(μ k u) x, x⟫_ℂ = re ⟪x, μ k u x⟫_ℂ := by
        rw [← inner_conj_symm, RCLike.conj_re]
      have e2 : re ⟪(μ k u) y, y⟫_ℂ = re ⟪y, μ k u y⟫_ℂ := by
        rw [← inner_conj_symm, RCLike.conj_re]
      rwa [e1, e2] at h
    have hamgm := le_amgm ha hb hl (norm_nonneg _) hcs
    calc ‖g k u‖ * ‖⟪y, μ k u x⟫_ℂ‖ ≤ M * ((l * re ⟪x, μ k u x⟫_ℂ + l⁻¹ * re ⟪y, μ k u y⟫_ℂ) / 2) :=
          mul_le_mul (hg k hk' u hu) hamgm (norm_nonneg _) hM
      _ = _ := by ring
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | h0
  · rw [← h0]; positivity
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx0
  · have : x = 0 := norm_eq_zero.mp hx0.symm
    simp [this] at h0
  have h := key x (T x) (‖T x‖ / ‖x‖) (by positivity)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  have h1 := hPle x
  have h2 := hPle (T x)
  have hP0 : 0 ≤ ‖P‖ := norm_nonneg _
  have hbound : ‖T x‖ ^ 2 ≤ M / 2 * (‖T x‖ / ‖x‖ * (‖P‖ * ‖x‖ ^ 2)
      + (‖T x‖ / ‖x‖)⁻¹ * (‖P‖ * ‖T x‖ ^ 2)) := by
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : M / 2 * (‖T x‖ / ‖x‖ * (‖P‖ * ‖x‖ ^ 2) + (‖T x‖ / ‖x‖)⁻¹ * (‖P‖ * ‖T x‖ ^ 2))
      = (M * ‖P‖ * ‖x‖) * ‖T x‖ := by
    field_simp; ring
  rw [e, sq] at hbound
  exact le_of_mul_le_mul_right hbound h0


/-! ### The Crouzeix–Palencia identity on a polygon -/

theorem star_intervalIntegral {G : ℝ → H →L[ℂ] H} (hG : ContinuousOn G (Icc (0 : ℝ) 1)) :
    star (∫ u in (0 : ℝ)..1, G u) = ∫ u in (0 : ℝ)..1, star (G u) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hint := (intervalIntegrable_of_continuousOn hG).1
  set L : (H →L[ℂ] H) →SL[starRingEnd ℂ] (H →L[ℂ] H) :=
    ((ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).toContinuousLinearEquiv :
      (H →L[ℂ] H) →SL[starRingEnd ℂ] (H →L[ℂ] H))
  have := L.integral_comp_commSL (fun r x => by simp [Complex.real_smul]) hint
  simpa [L, ← star_eq_adjoint] using this.symm

/-- The coefficient `(2πi)⁻¹ (v_{k+1} - v_k)`, so that `(2πi)⁻¹ dσ = κ_k du` on edge `k`. -/
def kap (v : ℕ → ℂ) (k : ℕ) : ℂ := (2 * Real.pi * Complex.I)⁻¹ * (v (k + 1) - v k)

/-- The Crouzeix–Palencia double-layer kernel on edge `k`:
`μ_k(u) = κ_k (σ - A)⁻¹ + (κ_k (σ - A)⁻¹)⋆`, `σ = σ_k(u)`. -/
def kern (A : H →L[ℂ] H) (v : ℕ → ℂ) (k : ℕ) (u : ℝ) : H →L[ℂ] H :=
  kap v k • res A (edgePt v k u) + star (kap v k • res A (edgePt v k u))

lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- **Positivity of the polygonal double-layer kernel** (strict containment of `W(A)`). -/
theorem isPositive_kern {A : H →L[ℂ] H} {δ : ℝ} (hδ : 0 < δ) (hd : ∀ k < n, v (k + 1) ≠ v k)
    (hA : Sep A v n δ) {k : ℕ} (hk : k < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (kern A v k u).IsPositive := by
  set σ := edgePt v k u
  set d := v (k + 1) - v k
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (hd k hk)
  have hκ : kap v k ≠ 0 := mul_ne_zero (inv_ne_zero two_pi_I_ne_zero) hd0
  have hU := (sep_isUnit hδ hd hA hk hu).1
  refine OperatorTheoryNotes.CrouzeixPalenciaTheorem.isPositive_add_star_of_mul_eq_one
    (B := (kap v k)⁻¹ • (σ • (1 : H →L[ℂ] H) - A)) ?_ fun y => ?_
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hκ, one_smul]
    exact Ring.mul_inverse_cancel _ hU
  · have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd0
    have e : (kap v k)⁻¹ = ((2 * Real.pi / Complex.normSq d : ℝ) : ℂ) * conj (nrm v k) := by
      rw [kap, mul_inv, inv_inv, Complex.inv_def]
      simp only [nrm, d, map_mul, map_neg, Complex.conj_I]
      push_cast
      ring
    have hin : ⟪((kap v k)⁻¹ • (σ • (1 : H →L[ℂ] H) - A)) y, y⟫_ℂ
        = conj ((kap v k)⁻¹ * (σ * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, A y⟫_ℂ)) := by
      rw [smul_apply, inner_smul_left, ← inner_conj_symm y, map_mul]
      congr 1
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, inner_sub_left, inner_smul_left, map_sub, map_mul,
        Complex.conj_conj, Complex.conj_ofReal]
      erw [inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast; ring
    rw [hin, RCLike.conj_re, e, mul_assoc, RCLike.re_to_complex, Complex.re_ofReal_mul]
    have := hA k hk u hu y
    rw [RCLike.re_to_complex] at this
    have h0 : 0 ≤ 2 * Real.pi / Complex.normSq d := by positivity
    exact mul_nonneg h0 (le_trans (by positivity) this)

lemma continuousOn_res_edge {A : H →L[ℂ] H} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ) {k : ℕ} (hk : k < n) :
    ContinuousOn (fun u => res A (edgePt v k u)) (Icc 0 1) := fun u hu =>
  ((edgeCont_res hδ hd hA k hk u hu).comp (continuous_edgePt v k).continuousAt).continuousWithinAt

/-- **The Crouzeix–Palencia identity on a polygon**:
`f(A) + ((Cf̄)(A))⋆ = Σ_k ∫ f(σ_k(u)) μ_k(u) du`, where
`(Cf̄)(A) = (1/2πi) ∮ conj(f(σ)) (σ - A)⁻¹ dσ`. -/
theorem sum_integral_kern {A : H →L[ℂ] H} {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) :
    ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) • kern A v k u
      = aeval A f + star ((2 * Real.pi * Complex.I)⁻¹ •
          contour v n (fun σ => conj (f.eval σ) • res A σ)) := by
  have hc := contour_eval_smul_res hδ hpol hd hA hp f
  have hfA : aeval A f = (2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => f.eval σ • res A σ) := by
    rw [hc, inv_smul_smul₀ two_pi_I_ne_zero]
  rw [hfA, contour, contour, Finset.smul_sum, Finset.smul_sum, star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hR := continuousOn_res_edge hδ hd hA (mem_range.mp hk)
  have hF : Continuous (fun u => f.eval (edgePt v k u)) := f.continuous.comp (continuous_edgePt v k)
  have hFc : Continuous (fun u => conj (f.eval (edgePt v k u))) := Complex.continuous_conj.comp hF
  set c := (2 * Real.pi * Complex.I)⁻¹
  set d := v (k + 1) - v k
  have h1 : ContinuousOn (fun u => c • (d • (f.eval (edgePt v k u) • res A (edgePt v k u))))
      (Icc 0 1) := ((hF.continuousOn.smul hR).const_smul d).const_smul c
  have h2 : ContinuousOn
      (fun u => c • (d • (conj (f.eval (edgePt v k u)) • res A (edgePt v k u)))) (Icc 0 1) :=
    ((hFc.continuousOn.smul hR).const_smul d).const_smul c
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul, star_intervalIntegral h2,
    ← intervalIntegral.integral_add
      (f := fun u => c • (d • (f.eval (edgePt v k u) • res A (edgePt v k u))))
      (g := fun u => star (c • (d • (conj (f.eval (edgePt v k u)) • res A (edgePt v k u)))))
      (intervalIntegrable_of_continuousOn h1)
      (intervalIntegrable_of_continuousOn (continuous_star.comp_continuousOn h2))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Function.comp_apply, kern, kap, smul_add, star_smul, smul_smul, Complex.star_def,
    map_mul, map_inv₀, Complex.conj_conj, c, d]
  congr 1 <;> congr 1 <;> ring


lemma AngularPolygon.pos_n {p : ℂ} {r φ : ℕ → ℝ} (h : AngularPolygon v n p r φ) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; have := h.φ_last; linarith [Real.pi_pos]
  · exact h0

/-- **The Crouzeix–Palencia estimate on a convex polygon.** Let `Ω` be a counter-clockwise
polygon, angular around `p`, containing `W(A)` and `p` strictly (margin `δ`). For every polynomial
`f` with `|f| ≤ M` on `∂Ω`,
`‖f(A) + ((Cf̄)(A))⋆‖ ≤ 2M`, `(Cf̄)(A) = (1/2πi) ∮_{∂Ω} conj(f(σ)) (σ - A)⁻¹ dσ`.
This is inequality (2) of Ransford–Schwenninger. -/
theorem norm_aeval_add_star_le {A : H →L[ℂ] H} {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖aeval A f + star ((2 * Real.pi * Complex.I)⁻¹ •
        contour v n (fun σ => conj (f.eval σ) • res A σ))‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hpol.pos_n 0 ⟨le_rfl, zero_le_one⟩)
  have hkc : ∀ k < n, ContinuousOn (kern A v k) (Icc 0 1) := by
    intro k hk
    have hR := continuousOn_res_edge hδ hd hA hk
    have h1 : ContinuousOn (fun u => kap v k • res A (edgePt v k u)) (Icc 0 1) :=
      hR.const_smul (kap v k)
    exact h1.add h1.star
  have hb := norm_sum_integral_smul_le (n := n) (kern A v) (fun k u => f.eval (edgePt v k u)) hM0
    hkc (fun k _ => (f.continuous.comp (continuous_edgePt v k)).continuousOn)
    (fun k hk u hu => isPositive_kern hδ hd hA hk hu) hM
  rw [sum_integral_kern hδ hpol hd hA hp f] at hb
  have h1 := sum_integral_kern hδ hpol hd hA hp (H := H) (A := A) 1
  simp only [eval_one, one_smul, map_one, contour_res_eq hδ hpol hd hA hp,
    inv_smul_smul₀ two_pi_I_ne_zero, star_one] at h1
  rw [h1] at hb
  have h11 : ‖(1 : H →L[ℂ] H) + 1‖ ≤ 2 := by
    have : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
    calc _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  calc _ ≤ M * ‖(1 : H →L[ℂ] H) + 1‖ := hb
    _ ≤ M * 2 := by gcongr
    _ = 2 * M := by ring

/-- **Polygons strictly containing `W(A)` are `K`-spectral**, with the explicit constant
`K = 2 + L² / (2πδ)`, `L` the perimeter: `‖f(A)‖ ≤ (2 + L²/(2πδ)) max_{∂Ω} |f|`. -/
theorem norm_aeval_le_polygon {A : H →L[ℂ] H} {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖aeval A f‖ ≤ (2 + (∑ k ∈ range n, ‖v (k + 1) - v k‖) ^ 2 / (2 * Real.pi * δ)) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hpol.pos_n 0 ⟨le_rfl, zero_le_one⟩)
  set L := ∑ k ∈ range n, ‖v (k + 1) - v k‖
  set Y := (2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (f.eval σ) • res A σ)
  have h2 := norm_aeval_add_star_le hδ hpol hd hA hp f hM
  have hnrm : ∀ k < n, ‖nrm v k‖ ≤ L := fun k hk => by
    rw [nrm, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact Finset.single_le_sum (f := fun j => ‖v (j + 1) - v j‖) (fun j _ => norm_nonneg _)
      (mem_range.mpr hk)
  have hY : ‖Y‖ ≤ (2 * Real.pi)⁻¹ * (L * (M * (L / δ))) := by
    rw [norm_smul]
    have hc : ‖(2 * Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [hc]
    gcongr
    refine norm_contour_le fun k hk u hu => ?_
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul (hM k hk u hu) ((sep_isUnit hδ hd hA hk hu).2.trans
      (div_le_div_of_nonneg_right (hnrm k hk) hδ.le)) (norm_nonneg _) hM0
  have hsY : ‖star Y‖ = ‖Y‖ := norm_star _
  calc ‖aeval A f‖ = ‖(aeval A f + star Y) - star Y‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖aeval A f + star Y‖ + ‖star Y‖ := norm_sub_le _ _
    _ ≤ 2 * M + (2 * Real.pi)⁻¹ * (L * (M * (L / δ))) := by rw [hsY]; exact add_le_add h2 hY
    _ = (2 + L ^ 2 / (2 * Real.pi * δ)) * M := by
        field_simp


/-! ### Scalar specialisation: the conjugate Cauchy transform at interior points -/

/-- The conjugate Cauchy transform `(Cf̄)(z) = (1/2πi) ∮_{∂Ω} conj(f(σ)) / (σ - z) dσ`. -/
def conjCauchy (v : ℕ → ℂ) (n : ℕ) (f : ℂ[X]) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * contour v n (fun σ => conj (f.eval σ) * (σ - z)⁻¹)

lemma sep_scalar {z : ℂ} {δ : ℝ} (hz : SepPt z v n δ) :
    Sep (z • (1 : ℂ →L[ℂ] ℂ)) v n δ := by
  intro k hk u hu y
  have e : conj (nrm v k) * (edgePt v k u * ((‖y‖ ^ 2 : ℝ) : ℂ) - ⟪y, (z • (1 : ℂ →L[ℂ] ℂ)) y⟫_ℂ)
      = ((‖y‖ ^ 2 : ℝ) : ℂ) * (conj (nrm v k) * (edgePt v k u - z)) := by
    simp only [smul_apply, one_apply, inner_smul_right]
    erw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  rw [e, RCLike.re_to_complex, Complex.re_ofReal_mul]
  have := hz k hk u hu
  rw [RCLike.re_to_complex] at this
  nlinarith [sq_nonneg ‖y‖]

lemma res_scalar {z σ : ℂ} (h : σ ≠ z) :
    res (z • (1 : ℂ →L[ℂ] ℂ)) σ = (σ - z)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
  have hne : σ - z ≠ 0 := sub_ne_zero.mpr h
  apply ring_inverse_eq
  · rw [← sub_smul, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul]
  · rw [← sub_smul, smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]

/-- **Scalar Crouzeix–Palencia identity bound at interior points**: if `z` lies strictly inside
the polygon, then `|f(z) + conj((Cf̄)(z))| ≤ 2 max_{∂Ω} |f|`. (Hence `|(Cf̄)(z)| ≤ 3 max |f|`;
the sharp contraction `|(Cf̄)(z)| ≤ max |f|` is not formalized.) -/
theorem norm_eval_add_conj_conjCauchy_le {p z : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hz : SepPt z v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖f.eval z + conj (conjCauchy v n f z)‖ ≤ 2 * M := by
  have h := norm_aeval_add_star_le hδ hpol hd (sep_scalar hz) hp f hM
  have hne : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, edgePt v k u ≠ z := fun k hk u hu h => by
    have := hz k hk u hu; rw [h, sub_self, mul_zero] at this; simp at this; linarith
  have hc : contour v n (fun σ => conj (f.eval σ) • res (z • (1 : ℂ →L[ℂ] ℂ)) σ)
      = contour v n (fun σ => conj (f.eval σ) * (σ - z)⁻¹) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [contour_congr (Ψ := fun σ => (conj (f.eval σ) * (σ - z)⁻¹) • (1 : ℂ →L[ℂ] ℂ))
      fun k hk u hu => by rw [res_scalar (hne k hk u hu), smul_smul]]
    simp only [contour]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_smul ..).symm
    simp_rw [smul_smul]
    exact intervalIntegral.integral_smul_const _ _
  have hA : aeval (z • (1 : ℂ →L[ℂ] ℂ)) f = f.eval z • (1 : ℂ →L[ℂ] ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval,
      Algebra.algebraMap_eq_smul_one]
  rw [hc, hA, smul_smul, star_smul, star_one, ← add_smul] at h
  have h1 : ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 := norm_id
  rw [norm_smul, h1, mul_one] at h
  simpa [conjCauchy, Complex.star_def, map_ofNat] using h

end

end OperatorTheoryNotes.CrouzeixPalenciaPolygon
