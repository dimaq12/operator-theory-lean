import Mathlib
import OperatorTheoryNotes.CrouzeixPalenciaPolygon

/-!
# The Crouzeix–Palencia theorem for matrices

For every complex square matrix `T` and every polynomial `f`,
`‖f(T)‖_{2→2} ≤ (1 + √2) sup_{W(T)} |f|` (Crouzeix–Palencia, 2017), in the form
`HilbertRangeInsideLpRange.CrouzeixPalenciaBound T` (`crouzeixPalenciaBound`).

The proof follows Crouzeix–Palencia and Ransford–Schwenninger (arXiv:1708.08633) on convex
polygons, building on `CrouzeixPalenciaPolygon` (operator Cauchy formula and
`‖f(A) + ((Cf̄)(A))⋆‖ ≤ 2 max_{∂Ω}|f|`).

## Main results

* `convex_nr`: the numerical range `{⟪y, A y⟫ : ‖y‖ = 1}` is convex (Toeplitz–Hausdorff).
* `exists_polygon_of_matrix`: circumscribed convex polygons (normals at angles `2πj/N`, support
  values `+ η`) contain `W(T)` strictly and have `|f| ≤ sup_{W(T)} |f| + ε` on the boundary.
* `eval_add_conj_conjCauchy`, `sum_integral_mk`: at interior points
  `f(z) + conj((Cf̄)(z)) = Σ_k ∫ f μ_k` with a nonnegative kernel of total mass `2`;
  `integral_mk_eq_arg`: the mass of an edge is the angle it subtends over `π`.
* `norm_conjCauchy_le`: **`|(Cf̄)(z)| ≤ max_{∂Ω} |f|` inside a convex polygon**, by a
  maximum principle with boundary `limsup` (`norm_le_of_frontier_eventually`); the boundary
  estimate `eventually_norm_conjCauchy_le` uses dominated convergence on the edges through the
  limit point and the masses at edge points (`tendsto_mass_segment`) and at vertices
  (`eventually_mass_vertex`).
* `exists_poly_approx`: `(Cf̄)(A)` is a norm limit of `q(A)`, `q` polynomials with
  `|q| ≤ max_{∂Ω}|f| + ε` on `∂Ω` (shrinking `ζ ↦ p + t(ζ - p)` and per-edge geometric
  expansions `norm_contour_sub_sum_le`).
* `norm_aeval_le_of_approx`: the Ransford–Schwenninger `1 + √2` argument with approximate
  symmetrizers.
* `norm_aeval_le_one_add_sqrt_two_polygon`: `‖f(A)‖ ≤ (1 + √2) max_{∂Ω} |f|` whenever `W(A)`
  lies strictly inside a convex polygon `Ω` (any complex Hilbert space).
* `crouzeixPalenciaBound`: the matrix theorem.
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Polynomial Filter Topology Finset Set
namespace OperatorTheoryNotes.CrouzeixPalenciaGeneral
open OperatorTheoryNotes.CrouzeixPalenciaPolygon
noncomputable section
/-- Hypotheses on a convex counter-clockwise polygon used by the general theorem. -/
structure ConvexPolygonData (v : ℕ → ℂ) (n : ℕ) (p : ℂ) (δ : ℝ) : Prop where
  angular : ∃ r φ : ℕ → ℝ, AngularPolygon v n p r φ
  distinct : ∀ k < n, v (k + 1) ≠ v k
  periodic : ∀ k, v (k + n) = v k
  turn : ∀ k < n, 0 < (conj (v (k + 1) - v k) * (v (k + 2) - v (k + 1))).im
  conv : ∀ k < n, ∀ j < n, 0 ≤ (conj (nrm v k) * (v k - v j)).re
  bdd : ∃ R, ∀ z : ℂ, (∀ k < n, 0 < (conj (nrm v k) * (v k - z)).re) → ‖z - p‖ ≤ R
  pos : 0 < δ
  center : SepPt p v n δ

/-! ### Unit vectors `e^{iφ}` -/

/-- `ee φ = e^{iφ}`. -/
def ee (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

lemma norm_ee (φ : ℝ) : ‖ee φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

lemma ee_add (φ ψ : ℝ) : ee (φ + ψ) = ee φ * ee ψ := by
  simp only [ee, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma ee_re (φ : ℝ) : (ee φ).re = Real.cos φ := Complex.exp_ofReal_mul_I_re φ

lemma ee_im (φ : ℝ) : (ee φ).im = Real.sin φ := Complex.exp_ofReal_mul_I_im φ

lemma conj_ee (φ : ℝ) : conj (ee φ) = ee (-φ) := by
  apply Complex.ext <;> simp [ee_re, ee_im, Real.cos_neg, Real.sin_neg]

lemma conj_ee_mul_ee (φ ψ : ℝ) : conj (ee φ) * ee ψ = ee (ψ - φ) := by
  rw [conj_ee, ← ee_add]; congr 1; ring

lemma conj_ee_mul_self (φ : ℝ) : conj (ee φ) * ee φ = 1 := by
  rw [conj_ee_mul_ee, sub_self]; simp [ee]

lemma ee_add_two_pi (φ : ℝ) : ee (φ + 2 * Real.pi) = ee φ := by
  apply Complex.ext <;> simp [ee_re, ee_im]

lemma norm_ee_sub_ee_le (x y : ℝ) : ‖ee x - ee y‖ ≤ |x - y| := by
  have e : ee x - ee y = ee y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_comm Complex.I, ← ee, ← ee_add]; congr 2; ring
  rw [e, norm_mul, norm_ee, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-! ### Circumscribed polygons with equally spaced normals -/

section Circumscribed

variable (p : ℂ) (a : ℝ → ℝ) (Δ : ℝ)

/-- Tangential coordinate of the vertex between the lines with normals `φ - Δ` and `φ`. -/
def sV (φ : ℝ) : ℝ := (a φ * Real.cos Δ - a (φ - Δ)) / Real.sin Δ

/-- The vertex in the frame of the normal `e^{iφ}`. -/
def wV (φ : ℝ) : ℂ := (a φ : ℂ) + (sV a Δ φ : ℂ) * Complex.I

/-- Edge length of the edge with normal `e^{iφ}`. -/
def ellV (φ : ℝ) : ℝ := (a (φ + Δ) + a (φ - Δ) - 2 * a φ * Real.cos Δ) / Real.sin Δ

/-- Vertices of the polygon `⋂_j {Re(e^{-ijΔ}(z - p)) ≤ a(jΔ)}`. -/
def cv (j : ℕ) : ℂ := p + ee (j * Δ) * wV a Δ (j * Δ)

/-- The linear functional `z ↦ Re(e^{-iφ}(z - p))`. -/
def Dv (φ : ℝ) (z : ℂ) : ℝ := (conj (ee φ) * (z - p)).re

variable {p a Δ}

lemma wV_re (φ : ℝ) : (wV a Δ φ).re = a φ := by simp [wV]

lemma wV_im (φ : ℝ) : (wV a Δ φ).im = sV a Δ φ := by simp [wV]

lemma ee_mul_wV_sub (hs : Real.sin Δ ≠ 0) (φ : ℝ) :
    ee Δ * wV a Δ (φ + Δ) - wV a Δ φ = Complex.I * (ellV a Δ φ : ℂ) := by
  have h1 : φ + Δ - Δ = φ := by ring
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, ee_re, ee_im, wV_re, wV_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sV, h1]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.mul_im, ee_re, ee_im, wV_re, wV_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sV, ellV, h1]
    field_simp
    linear_combination a (φ + Δ) * Real.sin_sq_add_cos_sq Δ

lemma cv_succ_sub (hs : Real.sin Δ ≠ 0) (j : ℕ) :
    cv p a Δ (j + 1) - cv p a Δ j = ee (j * Δ) * (Complex.I * (ellV a Δ (j * Δ) : ℂ)) := by
  have hj : ((j + 1 : ℕ) : ℝ) * Δ = j * Δ + Δ := by push_cast; ring
  rw [cv, cv, hj, ee_add, ← ee_mul_wV_sub hs]; ring

lemma wV_add_two_pi (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ) (φ : ℝ) :
    wV a Δ (φ + 2 * Real.pi) = wV a Δ φ := by
  have : φ + 2 * Real.pi - Δ = (φ - Δ) + 2 * Real.pi := by ring
  simp only [wV, sV, ha, this]

variable (N : ℕ)

lemma cv_add (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ) (hN : (N : ℝ) * Δ = 2 * Real.pi) (j : ℕ) :
    cv p a Δ (j + N) = cv p a Δ j := by
  have : ((j + N : ℕ) : ℝ) * Δ = j * Δ + 2 * Real.pi := by push_cast; rw [add_mul, hN]
  rw [cv, cv, this, ee_add_two_pi, wV_add_two_pi ha]

lemma cv_add_mul (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ) (hN : (N : ℝ) * Δ = 2 * Real.pi)
    (r q : ℕ) : cv p a Δ (r + N * q) = cv p a Δ r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, cv_add N ha hN, ih]

variable {N}

lemma nrm_cv (hs : Real.sin Δ ≠ 0) (j : ℕ) :
    nrm (cv p a Δ) j = ee (j * Δ) * (ellV a Δ (j * Δ) : ℂ) := by
  rw [nrm, cv_succ_sub hs]
  linear_combination (-(ee (j * Δ)) * (ellV a Δ (j * Δ) : ℂ)) * Complex.I_sq

/-- The basic identity for the edge functionals. -/
lemma conj_nrm_mul_re (hs : Real.sin Δ ≠ 0) (k : ℕ) (u t : ℝ) (w : ℂ) :
    (conj (nrm (cv p a Δ) k) * (edgePt (cv p a Δ) k u * (t : ℂ) - w)).re
      = ellV a Δ (k * Δ) * (t * a (k * Δ) - (conj (ee (k * Δ)) * (w - p * t)).re) := by
  have h1 := conj_ee_mul_self (k * Δ)
  rw [nrm_cv hs, edgePt, cv_succ_sub hs, map_mul, Complex.conj_ofReal]
  set l := ellV a Δ (k * Δ)
  set W := wV a Δ (k * Δ)
  have e : conj (ee (k * Δ)) * (l : ℂ) * ((cv p a Δ k + (u : ℂ) * (ee (k * Δ) *
      (Complex.I * l))) * t - w)
      = (l : ℂ) * (W * t + ((u * l * t : ℝ) : ℂ) * Complex.I
        - conj (ee (k * Δ)) * (w - p * t)) := by
    rw [cv]; push_cast
    linear_combination ((l : ℂ) * (W * t + (u : ℂ) * Complex.I * l * t)) * h1
  rw [e, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, W, wV_re]
  ring

lemma Dv_cv (k : ℕ) : Dv p (k * Δ) (cv p a Δ k) = a (k * Δ) := by
  simp only [Dv, cv, add_sub_cancel_left, ← mul_assoc, conj_ee_mul_self, one_mul, wV_re]

lemma Dv_succ (hs : Real.sin Δ ≠ 0) (k i : ℕ) :
    Dv p (k * Δ) (cv p a Δ (i + 1)) = Dv p (k * Δ) (cv p a Δ i)
      - ellV a Δ (i * Δ) * Real.sin (i * Δ - k * Δ) := by
  have e : cv p a Δ (i + 1) - p
      = (cv p a Δ i - p) + ee (i * Δ) * (Complex.I * (ellV a Δ (i * Δ) : ℂ)) := by
    rw [← cv_succ_sub hs]; ring
  have e2 : conj (ee (k * Δ)) * (ee (i * Δ) * (Complex.I * (ellV a Δ (i * Δ) : ℂ)))
      = ee (i * Δ - k * Δ) * Complex.I * (ellV a Δ (i * Δ) : ℂ) := by
    rw [← conj_ee_mul_ee]; ring
  rw [Dv, Dv, e, mul_add, Complex.add_re, e2]
  simp only [Complex.mul_re, Complex.mul_im, ee_re, ee_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma Dv_cv_le (hs : Real.sin Δ ≠ 0) (hΔ : 0 < Δ) (hN : (N : ℝ) * Δ = 2 * Real.pi)
    (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ) (hℓ : ∀ φ, 0 ≤ ellV a Δ φ) (k : ℕ) :
    ∀ m ≤ N, Dv p (k * Δ) (cv p a Δ (k + m)) ≤ a (k * Δ) := by
  have up : ∀ m : ℕ, (m : ℝ) * Δ ≤ Real.pi → Dv p (k * Δ) (cv p a Δ (k + m)) ≤ a (k * Δ) := by
    intro m
    induction m with
    | zero => intro _; simp [Dv_cv]
    | succ m ih =>
      intro h
      have hm : (m : ℝ) * Δ ≤ Real.pi := by push_cast at h; nlinarith
      rw [← add_assoc, Dv_succ hs]
      have e : ((k + m : ℕ) : ℝ) * Δ - k * Δ = m * Δ := by push_cast; ring
      rw [e]
      have hsin : 0 ≤ Real.sin (m * Δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hm
      nlinarith [mul_nonneg (hℓ (((k + m : ℕ) : ℝ) * Δ)) hsin, ih hm]
  have down : ∀ m : ℕ, m ≤ N → Real.pi ≤ ((N - m : ℕ) : ℝ) * Δ →
      Dv p (k * Δ) (cv p a Δ (k + (N - m))) ≤ a (k * Δ) := by
    intro m
    induction m with
    | zero => intro _ _; rw [Nat.sub_zero, cv_add N ha hN, Dv_cv]
    | succ m ih =>
      intro hm h
      set i := k + (N - (m + 1))
      have hi : k + (N - m) = i + 1 := by omega
      have h1 := Dv_succ (p := p) (a := a) hs k i
      rw [← hi] at h1
      have hcast : ((N - m : ℕ) : ℝ) = ((N - (m + 1) : ℕ) : ℝ) + 1 := by
        rw [show N - m = N - (m + 1) + 1 by omega]; push_cast; ring
      have ih' := ih (by omega) (by rw [hcast]; nlinarith)
      have e : (i : ℝ) * Δ - k * Δ = ((N - (m + 1) : ℕ) : ℝ) * Δ := by
        simp only [i]; push_cast; ring
      rw [e] at h1
      have hle : ((N - (m + 1) : ℕ) : ℝ) * Δ ≤ 2 * Real.pi := by
        rw [← hN]; gcongr; exact_mod_cast Nat.sub_le _ _
      have hsin : Real.sin (((N - (m + 1) : ℕ) : ℝ) * Δ) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((N - (m + 1) : ℕ) : ℝ) * Δ - Real.pi)
          (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      nlinarith [mul_nonneg (hℓ ((i : ℝ) * Δ)) (neg_nonneg.mpr hsin)]
  intro m hm
  by_cases h : (m : ℝ) * Δ ≤ Real.pi
  · exact up m h
  · have := down (N - m) (Nat.sub_le _ _) (by
      rw [show N - (N - m) = m by omega]; linarith)
    rwa [show N - (N - m) = m by omega] at this

lemma Dv_cv_le_all (hs : Real.sin Δ ≠ 0) (hΔ : 0 < Δ) (hN : (N : ℝ) * Δ = 2 * Real.pi)
    (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ) (hℓ : ∀ φ, 0 ≤ ellV a Δ φ) {k : ℕ} (hk : k < N)
    (j : ℕ) : Dv p (k * Δ) (cv p a Δ j) ≤ a (k * Δ) := by
  have hN0 : 0 < N := by omega
  have hj : cv p a Δ j = cv p a Δ (j % N) := by
    conv_lhs => rw [← Nat.mod_add_div j N]
    exact cv_add_mul N ha hN _ _
  rw [hj]
  have hr := Nat.mod_lt j hN0
  by_cases hkr : k ≤ j % N
  · have := Dv_cv_le hs hΔ hN ha hℓ (p := p) k (j % N - k) (by omega)
    rwa [show k + (j % N - k) = j % N by omega] at this
  · have := Dv_cv_le hs hΔ hN ha hℓ (p := p) k (j % N + N - k) (by omega)
    rwa [show k + (j % N + N - k) = j % N + N by omega, cv_add N ha hN] at this


lemma turn_cv (hs : 0 < Real.sin Δ) (hℓ : ∀ φ, 0 < ellV a Δ φ) (k : ℕ) :
    0 < (conj (cv p a Δ (k + 1) - cv p a Δ k) * (cv p a Δ (k + 2) - cv p a Δ (k + 1))).im := by
  rw [show k + 2 = (k + 1) + 1 by ring, cv_succ_sub hs.ne', cv_succ_sub hs.ne']
  have e : ((k + 1 : ℕ) : ℝ) * Δ = k * Δ + Δ := by push_cast; ring
  rw [e, ee_add]
  have h1 := conj_ee_mul_self (k * Δ)
  have e2 : conj (ee (k * Δ) * (Complex.I * (ellV a Δ (k * Δ) : ℂ))) *
      (ee (k * Δ) * ee Δ * (Complex.I * (ellV a Δ (k * Δ + Δ) : ℂ)))
      = ((ellV a Δ (k * Δ) * ellV a Δ (k * Δ + Δ) : ℝ) : ℂ) * ee Δ := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast
    linear_combination (-(ellV a Δ (k * Δ) : ℂ) * ellV a Δ (k * Δ + Δ) * ee Δ * Complex.I ^ 2) * h1
      + (-(ellV a Δ (k * Δ) : ℂ) * ellV a Δ (k * Δ + Δ) * ee Δ) * Complex.I_sq
  rw [e2, Complex.im_ofReal_mul, ee_im]
  exact mul_pos (mul_pos (hℓ _) (hℓ _)) hs

lemma angular_cv (hΔ : 0 < Δ) (hs : 0 < Real.sin Δ) (hΔπ : Δ < Real.pi) (hpos : ∀ φ, 0 < a φ)
    (hℓ : ∀ φ, 0 < ellV a Δ φ) (ha : ∀ φ, a (φ + 2 * Real.pi) = a φ)
    (hN : (N : ℝ) * Δ = 2 * Real.pi) :
    AngularPolygon (cv p a Δ) N p (fun j => ‖wV a Δ (j * Δ)‖)
      (fun j => j * Δ + Complex.arg (wV a Δ (j * Δ))) where
  eq k _ := by
    conv_lhs => rw [cv, ← Complex.norm_mul_exp_arg_mul_I (wV a Δ (k * Δ))]
    simp only [ee]; push_cast; rw [add_mul, Complex.exp_add]; ring
  pos k _ := by
    apply norm_pos_iff.mpr
    intro h
    have := congrArg Complex.re h
    rw [wV_re] at this
    linarith [hpos (k * Δ), show (0 : ℂ).re = 0 from rfl]
  gap k _ := by
    set w0 := wV a Δ (k * Δ)
    set w1 := wV a Δ (((k + 1 : ℕ) : ℝ) * Δ)
    have hw0 : 0 < w0.re := by rw [wV_re]; exact hpos _
    have hw1 : 0 < w1.re := by rw [wV_re]; exact hpos _
    have ha0 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw0)
    have ha1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1)
    have e : ((k + 1 : ℕ) : ℝ) * Δ = k * Δ + Δ := by push_cast; ring
    set g := ((k + 1 : ℕ) : ℝ) * Δ + Complex.arg w1 - (k * Δ + Complex.arg w0)
    have hg : g = Δ + Complex.arg w1 - Complex.arg w0 := by simp only [g, e]; ring
    -- the key identity `r₁ r₀ sin g = ℓ a > 0`
    have key : ee Δ * w1 * conj w0 = (w0 + Complex.I * (ellV a Δ (k * Δ) : ℂ)) * conj w0 := by
      rw [← ee_mul_wV_sub hs.ne' (k * Δ)]; simp only [w1, e]; ring
    have hpol : ∀ w : ℂ, w = (‖w‖ : ℂ) * ee (Complex.arg w) := fun w =>
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have lhs : ee Δ * w1 * conj w0 = ((‖w1‖ * ‖w0‖ : ℝ) : ℂ) * ee g := by
      conv_lhs => rw [hpol w1, hpol w0]
      rw [hg, map_mul, Complex.conj_ofReal, conj_ee, show Δ + Complex.arg w1 - Complex.arg w0
        = Δ + Complex.arg w1 + -Complex.arg w0 by ring, ee_add, ee_add]
      push_cast; ring
    have him := congrArg Complex.im key
    rw [lhs, Complex.im_ofReal_mul, ee_im] at him
    have hr : (w0 + Complex.I * (ellV a Δ (k * Δ) : ℂ)) * conj w0
        = ((Complex.normSq w0 : ℝ) : ℂ) + Complex.I * ((ellV a Δ (k * Δ) : ℂ) * conj w0) := by
      rw [add_mul, Complex.mul_conj]; ring
    rw [hr] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.conj_re, Complex.conj_im, Complex.mul_re] at him
    have hsg : 0 < Real.sin g := by
      have hpos' : 0 < ‖w1‖ * ‖w0‖ := mul_pos (norm_pos_iff.mpr fun h => by simp [h] at hw1)
        (norm_pos_iff.mpr fun h => by simp [h] at hw0)
      have : 0 < ‖w1‖ * ‖w0‖ * Real.sin g := by
        rw [him]; have := hℓ (k * Δ); nlinarith
      exact pos_of_mul_pos_right this hpos'.le
    have hlo : -Real.pi < g := by rw [hg]; rw [abs_lt] at ha0 ha1; linarith
    have hhi : g < 2 * Real.pi := by rw [hg]; rw [abs_lt] at ha0 ha1; linarith
    constructor
    · by_contra h
      push Not at h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h hlo.le
      linarith
    · by_contra h
      push Not at h
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := g - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
  r_last := by
    simp only [hN]
    rw [show (2 : ℝ) * Real.pi = 0 + 2 * Real.pi by ring, wV_add_two_pi ha]; simp
  φ_last := by
    simp only [hN]
    rw [show (2 : ℝ) * Real.pi = 0 + 2 * Real.pi by ring, wV_add_two_pi ha]; simp; ring

lemma exists_grid (hΔ : 0 < Δ) (hN : (N : ℝ) * Δ = 2 * Real.pi) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ k < N, ‖ee (k * Δ) - u‖ ≤ Δ := by
  set θ := Complex.arg u
  set θ' := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := Complex.arg_le_pi u
  have hθ' : 0 ≤ θ' ∧ θ' < 2 * Real.pi := by
    simp only [θ']; split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · constructor <;> linarith
  have hu' : u = ee θ' := by
    have : u = ee θ := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      rw [hu]; simp [ee, θ]
    rw [this]; simp only [θ']; split_ifs
    · rfl
    · rw [ee_add_two_pi]
  set k := ⌊θ' / Δ⌋₊
  have hk1 : (k : ℝ) ≤ θ' / Δ := Nat.floor_le (div_nonneg hθ'.1 hΔ.le)
  have hk2 : θ' / Δ < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hΔ] at hk1
  rw [div_lt_iff₀ hΔ] at hk2
  refine ⟨k, ?_, ?_⟩
  · have : (k : ℝ) < N := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  · rw [hu']
    refine (norm_ee_sub_ee_le _ _).trans ?_
    rw [abs_le]; constructor <;> nlinarith

lemma re_conj_ee_mul_ge (φ : ℝ) (u : ℂ) : 1 - ‖ee φ - u‖ ≤ (conj (ee φ) * u).re := by
  have e : conj (ee φ) * u = 1 - conj (ee φ) * (ee φ - u) := by
    rw [mul_sub, conj_ee_mul_self]; ring
  rw [e, Complex.sub_re, Complex.one_re]
  have := Complex.re_le_norm (conj (ee φ) * (ee φ - u))
  rw [norm_mul, Complex.norm_conj, norm_ee, one_mul] at this
  linarith

lemma norm_sub_le_of_Dv_le (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1 / 2) (hN : (N : ℝ) * Δ = 2 * Real.pi)
    {A0 : ℝ} (z : ℂ) (h : ∀ k < N, Dv p (k * Δ) z ≤ A0) : ‖z - p‖ ≤ 2 * A0 := by
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; norm_num at hN
    · exact h0
  by_cases hz : z = p
  · have := h 0 hN0; simp [Dv, hz] at this; rw [hz, sub_self, norm_zero]; linarith
  set d := ‖z - p‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  set u := (z - p) / (d : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, d]
    exact div_self hd.ne'
  obtain ⟨k, hk, hku⟩ := exists_grid hΔ hN u hu
  have hk := h k hk
  have e : Dv p (k * Δ) z = d * (conj (ee (k * Δ)) * u).re := by
    simp only [Dv, u]
    rw [← Complex.re_ofReal_mul]; congr 1
    field_simp [show (d : ℂ) ≠ 0 from by exact_mod_cast hd.ne']
  have := re_conj_ee_mul_ge (k * Δ) u
  rw [e] at hk
  nlinarith


end Circumscribed

/-! ### The numerical range: Toeplitz–Hausdorff -/

section NumericalRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical range `{⟪y, A y⟫ : ‖y‖ = 1}`. -/
def nr (A : H →L[ℂ] H) : Set ℂ := (fun y => ⟪y, A y⟫_ℂ) '' Metric.sphere 0 1

lemma inner_smul_self_map (B : H →L[ℂ] H) (c : ℂ) (x : H) :
    ⟪c • x, B (c • x)⟫_ℂ = conj c * c * ⟪x, B x⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right]; ring

/-- The core of the Toeplitz–Hausdorff theorem: if the numerical range of `B` contains `0` and
`1`, it contains `[0, 1]`. -/
lemma exists_unit_of_zero_one (B : H →L[ℂ] H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h0 : ⟪x, B x⟫_ℂ = 0) (h1 : ⟪y, B y⟫_ℂ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z : H, ‖z‖ = 1 ∧ ⟪z, B z⟫_ℂ = t := by
  set P := ⟪x, B y⟫_ℂ
  set Q := ⟪y, B x⟫_ℂ
  set R := P - conj Q
  obtain ⟨ω, hω, hωR⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ (conj ω * R).im = 0 := by
    by_cases hR : R = 0
    · exact ⟨1, by simp, by simp [hR]⟩
    · have hRn : (‖R‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hR).ne'
      refine ⟨R / ‖R‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_pos_iff.mpr hR).ne']
      · have : conj (R / ‖R‖) * R = ((‖R‖ ^ 2 / ‖R‖ : ℝ) : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']; push_cast
          ring
        rw [this, Complex.ofReal_im]
  set x' := ω • x
  have hx' : ‖x'‖ = 1 := by rw [norm_smul, hω, hx, one_mul]
  have h0' : ⟪x', B x'⟫_ℂ = 0 := by rw [inner_smul_self_map, h0, mul_zero]
  set z : ℝ → H := fun s => (Real.cos s : ℂ) • x' + (Real.sin s : ℂ) • y
  have hq : ∀ s, ⟪z s, B (z s)⟫_ℂ = ((Real.cos s * Real.sin s : ℝ) : ℂ) *
      (conj ω * P + ω * Q) + ((Real.sin s ^ 2 : ℝ) : ℂ) := by
    intro s
    simp only [z, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, h1, x', P, Q, h0]
    push_cast; ring
  have him : ∀ s, (⟪z s, B (z s)⟫_ℂ).im = 0 := by
    intro s
    rw [hq s]
    have e : (conj ω * P + ω * Q).im = (conj ω * R).im := by
      simp only [R, mul_sub, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    simp only [Complex.add_im, Complex.im_ofReal_mul, e, hωR, Complex.ofReal_im]
    ring
  have hz0 : ∀ s, z s ≠ 0 := by
    intro s hzs
    have hxy : (Real.cos s : ℂ) • x' = -((Real.sin s : ℂ) • y) := eq_neg_of_add_eq_zero_left hzs
    have hq1 := congrArg (fun v => ⟪v, B v⟫_ℂ) hxy
    simp only [inner_smul_self_map, h0', mul_zero, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, h1, mul_one, Complex.conj_ofReal] at hq1
    have hs0 : Real.sin s = 0 := by
      have : ((Real.sin s ^ 2 : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_pow, sq, ← hq1]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (Complex.ofReal_eq_zero.mp this)
    rw [hs0, Complex.ofReal_zero, zero_smul, neg_zero, smul_eq_zero] at hxy
    rcases hxy with hc | hc
    · have := Real.sin_sq_add_cos_sq s
      rw [hs0, show Real.cos s = 0 by exact_mod_cast hc] at this; norm_num at this
    · rw [hc, norm_zero] at hx'; norm_num at hx'
  have hzc : Continuous z := by fun_prop
  set F : ℝ → ℝ := fun s => (⟪z s, B (z s)⟫_ℂ).re / ‖z s‖ ^ 2
  have hFc : ContinuousOn F (Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div ?_ ?_ fun s _ => (pow_pos (norm_pos_iff.mpr (hz0 s)) 2).ne'
    · exact (Complex.continuous_re.comp (hzc.inner (B.continuous.comp hzc))).continuousOn
    · exact (hzc.norm.pow 2).continuousOn
  have hF0 : F 0 = 0 := by simp [F, z, h0', hx']
  have hF1 : F (Real.pi / 2) = 1 := by simp [F, z, h1, hy]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by positivity) hFc
    (show t ∈ Icc (F 0) (F (Real.pi / 2)) by rw [hF0, hF1]; exact ht)
  have hn : 0 < ‖z s‖ := norm_pos_iff.mpr (hz0 s)
  refine ⟨((‖z s‖⁻¹ : ℝ) : ℂ) • z s, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  · rw [inner_smul_self_map, Complex.conj_ofReal, ← hs]
    have hre : ⟪z s, B (z s)⟫_ℂ = ((⟪z s, B (z s)⟫_ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [him s]
    rw [hre]; simp only [F]; push_cast; field_simp

/-- **Toeplitz–Hausdorff theorem**: the numerical range is convex. -/
theorem convex_nr (A : H →L[ℂ] H) : Convex ℝ (nr A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  rw [mem_sphere_zero_iff_norm] at hx hy
  set α := ⟪x, A x⟫_ℂ
  set β := ⟪y, A y⟫_ℂ
  have hs' : (s : ℂ) = 1 - t := by rw [show s = 1 - t by linarith]; push_cast; ring
  by_cases hab : α = β
  · refine ⟨x, by rwa [mem_sphere_zero_iff_norm], ?_⟩
    show α = s • α + t • β
    rw [Complex.real_smul, Complex.real_smul, ← hab, hs']; ring
  · set c := β - α
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    set B : H →L[ℂ] H := c⁻¹ • (A - α • 1)
    have hqB : ∀ z : H, ‖z‖ = 1 → ⟪z, B z⟫_ℂ = c⁻¹ * (⟪z, A z⟫_ℂ - α) := by
      intro z hz
      simp only [B, smul_apply, sub_apply, inner_smul_right, inner_sub_right]
      have h1z : ⟪z, (1 : H →L[ℂ] H) z⟫_ℂ = 1 := by
        change ⟪z, z⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, hz]; simp
      rw [h1z, mul_one]
    obtain ⟨z, hz, hzq⟩ := exists_unit_of_zero_one B hx hy (by rw [hqB x hx]; simp [α])
      (by rw [hqB y hy]; exact inv_mul_cancel₀ hc) ⟨ht, by linarith⟩
    refine ⟨z, by rwa [mem_sphere_zero_iff_norm], ?_⟩
    have hq : ⟪z, A z⟫_ℂ = α + c * t := by
      rw [hzq.symm.trans (hqB z hz)]; field_simp; ring
    show ⟪z, A z⟫_ℂ = s • α + t • β
    rw [hq, Complex.real_smul, Complex.real_smul, hs']; simp only [c]; ring

lemma norm_le_of_mem_nr {A : H →L[ℂ] H} {w : ℂ} (hw : w ∈ nr A) : ‖w‖ ≤ ‖A‖ := by
  obtain ⟨y, hy, rfl⟩ := hw
  rw [mem_sphere_zero_iff_norm] at hy
  calc ‖⟪y, A y⟫_ℂ‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := by gcongr; exact le_opNorm _ _
    _ = ‖A‖ := by rw [hy]; ring

lemma isCompact_nr [ProperSpace H] (A : H →L[ℂ] H) : IsCompact (nr A) :=
  (isCompact_sphere 0 1).image (by fun_prop)

end NumericalRange

/-! ### Support functions -/

section Support

/-- Support function of `S` around `p` in the direction `e^{iφ}`. -/
def supp (S : Set ℂ) (p : ℂ) (φ : ℝ) : ℝ := sSup ((fun w => (conj (ee φ) * (w - p)).re) '' S)

variable {S : Set ℂ} {p : ℂ}

lemma le_supp (hS : IsCompact S) {w : ℂ} (hw : w ∈ S) (φ : ℝ) :
    (conj (ee φ) * (w - p)).re ≤ supp S p φ :=
  le_csSup ((hS.image (by fun_prop)).bddAbove) (mem_image_of_mem _ hw)

lemma supp_le (hne : S.Nonempty) {φ c : ℝ} (h : ∀ w ∈ S, (conj (ee φ) * (w - p)).re ≤ c) :
    supp S p φ ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

lemma supp_add_two_pi (φ : ℝ) : supp S p (φ + 2 * Real.pi) = supp S p φ := by
  simp only [supp, ee_add_two_pi]

lemma conj_ee_add_sub (φ Δ : ℝ) :
    conj (ee (φ + Δ)) + conj (ee (φ - Δ)) = ((2 * Real.cos Δ : ℝ) : ℂ) * conj (ee φ) := by
  rw [sub_eq_add_neg, ee_add, ee_add, map_mul, map_mul, ← mul_add]
  rw [mul_comm]; congr 1
  apply Complex.ext
  · simp [ee_re, Real.cos_neg, Complex.cos_ofReal_re]; ring
  · simp [ee_im, Real.sin_neg]

lemma supp_convex (hS : IsCompact S) (hne : S.Nonempty) {Δ : ℝ} (hc : 0 < Real.cos Δ) (φ : ℝ) :
    2 * Real.cos Δ * supp S p φ ≤ supp S p (φ + Δ) + supp S p (φ - Δ) := by
  rw [← le_div_iff₀' (by positivity)]
  refine supp_le hne fun w hw => ?_
  rw [le_div_iff₀' (by positivity)]
  have e : 2 * Real.cos Δ * (conj (ee φ) * (w - p)).re
      = (conj (ee (φ + Δ)) * (w - p)).re + (conj (ee (φ - Δ)) * (w - p)).re := by
    rw [← Complex.add_re, ← add_mul, conj_ee_add_sub, mul_assoc ((2 * Real.cos Δ : ℝ) : ℂ),
      Complex.re_ofReal_mul]
  rw [e]
  exact add_le_add (le_supp hS hw _) (le_supp hS hw _)

/-- The projection inequality for the nearest point of a convex set. -/
lemma re_conj_mul_le_zero_of_min (hconv : Convex ℝ S) {ζ w0 : ℂ} (hw0 : w0 ∈ S)
    (hmin : ∀ w ∈ S, ‖ζ - w0‖ ≤ ‖ζ - w‖) {w : ℂ} (hw : w ∈ S) :
    (conj (ζ - w0) * (w - w0)).re ≤ 0 := by
  set X := (conj (ζ - w0) * (w - w0)).re
  set Y := ‖w - w0‖ ^ 2
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * X ≤ t * Y := by
    intro t ht0 ht1
    have hmem : w0 + (t : ℂ) * (w - w0) ∈ S := by
      have := hconv hw0 hw (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      simp only [Complex.real_smul]; push_cast; ring
    have h := hmin _ hmem
    have h2 : ‖ζ - w0‖ ^ 2 ≤ ‖ζ - (w0 + (t : ℂ) * (w - w0))‖ ^ 2 := by gcongr
    rw [show ζ - (w0 + (t : ℂ) * (w - w0)) = (ζ - w0) - (t : ℂ) * (w - w0) by ring,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub (ζ - w0) ((t : ℂ) * (w - w0)), Complex.normSq_mul,
      Complex.normSq_ofReal, map_mul, Complex.conj_ofReal] at h2
    have e1 : ((ζ - w0) * ((t : ℂ) * conj (w - w0))).re = t * X := by
      simp only [X]; rw [show (ζ - w0) * ((t : ℂ) * conj (w - w0))
        = (t : ℂ) * conj (conj (ζ - w0) * (w - w0)) by simp [map_mul]; ring,
        Complex.re_ofReal_mul, Complex.conj_re]
    have hY : Complex.normSq (w - w0) = Y := by simp only [Y, Complex.sq_norm]
    rw [e1, hY] at h2
    have h3 : 0 ≤ t * (t * Y - 2 * X) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left ht0).mp h3
    linarith
  by_contra hX
  push Not at hX
  have hY : 0 ≤ Y := by positivity
  set t := min 1 (X / (Y + 1))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have h := key t ht0 (min_le_left _ _)
  have ht2 : t * (Y + 1) ≤ X := by
    have := min_le_right 1 (X / (Y + 1)); rw [le_div_iff₀ (by positivity)] at this; exact this
  nlinarith


/-- Nearest-point estimate: a point lying in all the half-planes
`Re(e^{-ikΔ}(ζ - p)) ≤ h_S(kΔ) + η` is within `η + Δ (R_W + R_C)` of the convex compact `S`. -/
lemma exists_near (hS : IsCompact S) (hne : S.Nonempty) (hconv : Convex ℝ S) {Δ : ℝ} {N : ℕ}
    (hΔ : 0 < Δ) (hN : (N : ℝ) * Δ = 2 * Real.pi) {RW RC η : ℝ} (hη : 0 ≤ η)
    (hRW : ∀ w ∈ S, ‖w - p‖ ≤ RW) {ζ : ℂ} (hζ : ‖ζ - p‖ ≤ RC)
    (h : ∀ k < N, (conj (ee (k * Δ)) * (ζ - p)).re ≤ supp S p (k * Δ) + η) :
    ∃ w ∈ S, ‖ζ - w‖ ≤ η + Δ * (RW + RC) := by
  obtain ⟨w0, hw0, hmin⟩ := hS.exists_isMinOn hne (f := fun w => ‖ζ - w‖) (by fun_prop)
  have hmin' : ∀ w ∈ S, ‖ζ - w0‖ ≤ ‖ζ - w‖ := fun w hw => hmin hw
  refine ⟨w0, hw0, ?_⟩
  have hRW0 : 0 ≤ RW := (norm_nonneg _).trans (hRW w0 hw0)
  have hRC0 : 0 ≤ RC := (norm_nonneg _).trans hζ
  set e := ζ - w0
  set d := ‖e‖
  by_cases hd0 : d = 0
  · rw [hd0]; positivity
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set u := e / (d : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact div_self hd.ne'
  obtain ⟨k, hk, hku⟩ := exists_grid hΔ hN u hu
  set c := conj (ee (k * Δ))
  have hcu : ‖c - conj u‖ ≤ Δ := by
    rw [show c - conj u = conj (ee (k * Δ) - u) by simp [c], Complex.norm_conj]; exact hku
  have hsupp : supp S p (k * Δ) ≤ (conj u * (w0 - p)).re + Δ * RW := by
    refine supp_le hne fun w hw => ?_
    have h1 : (conj u * (w - w0)).re ≤ 0 := by
      have := re_conj_mul_le_zero_of_min hconv hw0 hmin' hw
      have e1 : conj u * (w - w0) = ((d⁻¹ : ℝ) : ℂ) * (conj e * (w - w0)) := by
        simp only [u, map_div₀, Complex.conj_ofReal]; push_cast; field_simp
      rw [e1, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    have h2 : ((c - conj u) * (w - p)).re ≤ Δ * RW := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]; exact mul_le_mul hcu (hRW w hw) (norm_nonneg _) hΔ.le
    have e2 : c * (w - p) = conj u * (w - w0) + conj u * (w0 - p) + (c - conj u) * (w - p) := by
      ring
    rw [e2, Complex.add_re, Complex.add_re]; linarith
  have hlow : (conj u * (ζ - p)).re - Δ * RC ≤ (c * (ζ - p)).re := by
    have h3 := Complex.abs_re_le_norm ((c - conj u) * (ζ - p))
    rw [norm_mul] at h3
    have h4 := mul_le_mul hcu hζ (norm_nonneg _) hΔ.le
    have e3 : c * (ζ - p) = conj u * (ζ - p) + (c - conj u) * (ζ - p) := by ring
    rw [e3, Complex.add_re]
    linarith [neg_abs_le ((c - conj u) * (ζ - p)).re]
  have hde : (conj u * (ζ - p)).re - (conj u * (w0 - p)).re = d := by
    rw [← Complex.sub_re, ← mul_sub, show ζ - p - (w0 - p) = e by ring]
    have : conj u * e = (d : ℂ) := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
      rfl
    rw [this, Complex.ofReal_re]
  have := h k hk
  linarith

end Support

/-! ### Assembly for matrices -/

section Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma re_inner_le_supp [ProperSpace H] (A : H →L[ℂ] H) (p : ℂ) (φ : ℝ) (y : H) :
    (conj (ee φ) * (⟪y, A y⟫_ℂ - p * ((‖y‖ ^ 2 : ℝ) : ℂ))).re ≤ supp (nr A) p φ * ‖y‖ ^ 2 := by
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
    (le_supp (isCompact_nr A) ⟨u, by rwa [mem_sphere_zero_iff_norm], rfl⟩ φ) (by positivity)

end Matrix

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange in
/-- **Circumscribed polygons for the numerical range of a matrix.** For every polynomial `f`
with `|f| ≤ M` on `W(T)` and every `ε > 0` there is a convex counter-clockwise polygon
containing `W(T)` strictly (`Sep`) on whose boundary `|f| ≤ M + ε`. -/
theorem exists_polygon_of_matrix {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : Matrix ι ι ℂ) (f : ℂ[X]) (M : ℝ)
    (hM : ∀ z ∈ spatialRangeN 2 T, ‖f.eval z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ → ℂ) (n : ℕ) (p : ℂ) (δ : ℝ), ConvexPolygonData v n p δ ∧
      Sep (Matrix.toEuclideanCLM (𝕜 := ℂ) T) v n δ ∧
      ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M + ε := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T
  set S := nr A
  have hSW : ∀ z ∈ S, z ∈ spatialRangeN 2 T := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    exact (OperatorTheoryNotes.CrouzeixPalenciaTheorem.mem_spatialRangeN_two_iff T _).mpr
      ⟨y, hy, (inner_conj_symm y (A y)).symm⟩
  have hSc : IsCompact S := isCompact_nr A
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hp : (⟪EuclideanSpace.single i0 1, A (EuclideanSpace.single i0 1)⟫_ℂ) ∈ S :=
    ⟨_, by simp, rfl⟩
  set p := ⟪EuclideanSpace.single i0 (1 : ℂ), A (EuclideanSpace.single i0 1)⟫_ℂ
  have hne : S.Nonempty := ⟨p, hp⟩
  have hSconv : Convex ℝ S := convex_nr A
  set U : Set ℂ := {z | ‖f.eval z‖ < M + ε}
  have hUo : IsOpen U := isOpen_lt f.continuous.norm continuous_const
  have hSU : S ⊆ U := fun z hz => by
    show ‖f.eval z‖ < M + ε; linarith [hM z (hSW z hz)]
  obtain ⟨r, hr, hrU⟩ := hSc.exists_thickening_subset_open hUo hSU
  set RW := 2 * ‖A‖ + 1
  have hRW0 : 0 < RW := by positivity
  have hRW : ∀ w ∈ S, ‖w - p‖ ≤ RW := fun w hw => by
    have h1 := norm_le_of_mem_nr hw
    have h2 := norm_le_of_mem_nr hp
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
    have h2 := re_inner_le_supp A p (k * Δ) y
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


variable {v : ℕ → ℂ} {n : ℕ}

/-! ### The abstract maximum principle with boundary `limsup` -/

/-- **Maximum principle with boundary `limsup`.** If `g` is holomorphic on a bounded connected
open set `U` and `limsup_{w → z, w ∈ U} |g(w)| ≤ M` at every frontier point `z`, then `|g| ≤ M`
on `U`. -/
theorem norm_le_of_frontier_eventually {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {M : ℝ}
    (hbd : ∀ z ∈ frontier U, ∀ ε > 0, ∀ᶠ w in 𝓝[U] z, ‖g w‖ ≤ M + ε) :
    ∀ z ∈ U, ‖g z‖ ≤ M := by
  intro z0 hz0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_contra hcon
  push Not at hcon
  set V : Set ℂ := {w | ∀ᶠ x in 𝓝 w, x ∈ U → ‖g x‖ ≤ M + ε}
  have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds
  set K := closure U ∩ Vᶜ
  have hKc : IsCompact K := hUb.isCompact_closure.inter_right hVo.isClosed_compl
  have hKU : K ⊆ U := by
    intro w ⟨hw1, hw2⟩
    by_contra hwU
    have hwf : w ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hw1, hwU⟩
    exact hw2 (eventually_nhdsWithin_iff.mp (hbd w hwf ε hε))
  have hz0K : z0 ∈ K := by
    refine ⟨subset_closure hz0, fun h => ?_⟩
    have := h.self_of_nhds hz0
    linarith
  obtain ⟨c, hcK, hcmax⟩ := hKc.exists_isMaxOn ⟨z0, hz0K⟩
    ((hg.continuousOn.mono hKU).norm)
  have hcz : ‖g z0‖ ≤ ‖g c‖ := hcmax hz0K
  have hmaxU : IsMaxOn (norm ∘ g) U c := by
    intro x hx
    by_cases hxV : x ∈ V
    · show ‖g x‖ ≤ ‖g c‖
      have := hxV.self_of_nhds hx
      linarith
    · exact hcmax ⟨subset_closure hx, hxV⟩
  have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hUc hUo hg (hKU hcK) hmaxU
  have hne : (frontier U).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨z0, hz0⟩, fun h => ?_⟩
    rw [h] at hUb
    exact NormedSpace.unbounded_univ ℝ ℂ hUb
  obtain ⟨w, hw⟩ := hne
  have hwcl : w ∈ closure U := frontier_subset_closure hw
  have := mem_closure_iff_nhdsWithin_neBot.mp hwcl
  obtain ⟨x, hx1, hx2⟩ := ((hbd w hw ε hε).and self_mem_nhdsWithin).exists
  have := heq hx2
  simp only [Function.comp_apply, Function.const_apply] at this
  linarith

/-! ### Elementary geometry of the edges -/

/-- The scaled signed distance `Re(ν̄_k (v_k - z))` from `z` to the line of edge `k`
(positive on the inner side). -/
def cst (v : ℕ → ℂ) (k : ℕ) (z : ℂ) : ℝ := (conj (nrm v k) * (v k - z)).re

lemma cst_edgePt (v : ℕ → ℂ) (k : ℕ) (u : ℝ) (z : ℂ) :
    (conj (nrm v k) * (edgePt v k u - z)).re = cst v k z := by
  simp only [cst, nrm, edgePt, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma cst_le_norm (v : ℕ → ℂ) (k : ℕ) (u : ℝ) (z : ℂ) :
    |cst v k z| ≤ ‖nrm v k‖ * ‖edgePt v k u - z‖ := by
  rw [← cst_edgePt v k u z]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

lemma sepPt_iff_cst {z : ℂ} {δ : ℝ} : SepPt z v n δ ↔ ∀ k < n, δ ≤ cst v k z := by
  constructor
  · intro h k hk
    have := h k hk 0 ⟨le_rfl, zero_le_one⟩
    rwa [RCLike.re_to_complex, cst_edgePt] at this
  · intro h k hk u _
    rw [RCLike.re_to_complex, cst_edgePt]
    exact h k hk

lemma exists_sepPt_of_cst_pos {z : ℂ} (h : ∀ k < n, 0 < cst v k z) :
    ∃ δ > 0, SepPt z v n δ := by
  simp only [sepPt_iff_cst]
  rcases (range n).eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun k hk => ?_⟩
    have : k ∈ range n := mem_range.mpr hk
    rw [h0] at this; simp at this
  · obtain ⟨k0, hk0, hmin⟩ := (range n).exists_min_image (fun k => cst v k z) hne
    exact ⟨cst v k0 z, h k0 (mem_range.mp hk0), fun k hk => hmin k (mem_range.mpr hk)⟩

lemma edgePt_ne_of_cst_pos {z : ℂ} {k : ℕ} (h : 0 < cst v k z) (u : ℝ) : edgePt v k u ≠ z := by
  intro he
  have := cst_edgePt v k u z
  rw [he, sub_self, mul_zero, Complex.zero_re] at this
  linarith

/-! ### The scalar Cauchy formula and the double-layer kernel at interior points -/

lemma intervalIntegral_conj (F : ℝ → ℂ) :
    ∫ u in (0 : ℝ)..1, conj (F u) = conj (∫ u in (0 : ℝ)..1, F u) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_conj

/-- **Scalar Cauchy formula on a polygon**: `(1/2πi) ∮ f(σ)/(σ - z) dσ = f(z)` for `z` strictly
inside. -/
theorem cauchy_scalar {p z : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hz : SepPt z v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) :
    (2 * Real.pi * Complex.I)⁻¹ * contour v n (fun σ => f.eval σ * (σ - z)⁻¹) = f.eval z := by
  have h := contour_eval_smul_res hδ hpol hd (sep_scalar hz) hp f
  have hne : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, edgePt v k u ≠ z := fun k hk u hu h => by
    have := hz k hk u hu; rw [h, sub_self, mul_zero] at this; simp at this; linarith
  have hc : contour v n (fun σ => f.eval σ • res (z • (1 : ℂ →L[ℂ] ℂ)) σ)
      = contour v n (fun σ => f.eval σ * (σ - z)⁻¹) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [contour_congr (Ψ := fun σ => (f.eval σ * (σ - z)⁻¹) • (1 : ℂ →L[ℂ] ℂ))
      fun k hk u hu => by rw [res_scalar (hne k hk u hu), smul_smul]]
    simp only [contour]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_smul ..).symm
    simp_rw [smul_smul]
    exact intervalIntegral.integral_smul_const _ _
  have hA : aeval (z • (1 : ℂ →L[ℂ] ℂ)) f = f.eval z • (1 : ℂ →L[ℂ] ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval,
      Algebra.algebraMap_eq_smul_one]
  rw [hc, hA, smul_smul] at h
  have h1 : contour v n (fun σ => f.eval σ * (σ - z)⁻¹) = 2 * Real.pi * Complex.I * f.eval z := by
    simpa using congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
  rw [h1, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

/-- The scalar double-layer kernel `μ_k(u; z) = Re(ν̄_k(v_k - z)) / (π |σ_k(u) - z|²)`
(with respect to `du`; nonnegative on the inner side of edge `k`). -/
def mk (v : ℕ → ℂ) (k : ℕ) (z : ℂ) (u : ℝ) : ℝ :=
  cst v k z / (Real.pi * ‖edgePt v k u - z‖ ^ 2)

lemma mk_nonneg {k : ℕ} {z : ℂ} (h : 0 ≤ cst v k z) (u : ℝ) : 0 ≤ mk v k z u := by
  unfold mk; have := Real.pi_pos; positivity

lemma kernel_two_re {k : ℕ} {u : ℝ} {z : ℂ} (hne : edgePt v k u ≠ z) :
    (2 * Real.pi * Complex.I)⁻¹ * ((v (k + 1) - v k) * (edgePt v k u - z)⁻¹)
      + conj ((2 * Real.pi * Complex.I)⁻¹ * ((v (k + 1) - v k) * (edgePt v k u - z)⁻¹))
      = (mk v k z u : ℂ) := by
  have he : edgePt v k u - z ≠ 0 := sub_ne_zero.mpr hne
  have hce : conj (edgePt v k u - z) ≠ 0 := (_root_.map_ne_zero _).mpr he
  have hn : ((‖edgePt v k u - z‖ : ℝ) : ℂ) ^ 2 = (edgePt v k u - z) * conj (edgePt v k u - z) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mk, ← cst_edgePt v k u z]
  push_cast
  rw [Complex.re_eq_add_conj, hn]
  set e := edgePt v k u - z
  simp only [nrm, map_mul, map_inv₀, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, Complex.conj_conj]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- **The scalar Crouzeix–Palencia identity**: for `z` strictly inside,
`f(z) + conj((Cf̄)(z)) = Σ_k ∫_0^1 f(σ_k(u)) μ_k(u; z) du`. -/
theorem eval_add_conj_conjCauchy {p z : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hz : SepPt z v n δ)
    (hp : SepPt p v n δ) (f : ℂ[X]) :
    f.eval z + conj (conjCauchy v n f z)
      = ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ) := by
  have hpos : ∀ k < n, 0 < cst v k z := fun k hk =>
    hδ.trans_le ((sepPt_iff_cst.mp hz) k hk)
  set c := (2 * Real.pi * Complex.I)⁻¹
  have e1 : f.eval z = ∑ k ∈ range n, ∫ u in (0 : ℝ)..1,
      c * ((v (k + 1) - v k) * (f.eval (edgePt v k u) * (edgePt v k u - z)⁻¹)) := by
    rw [← cauchy_scalar hδ hpol hd hz hp f, contour, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  have e2 : conj (conjCauchy v n f z) = ∑ k ∈ range n, ∫ u in (0 : ℝ)..1,
      conj (c * ((v (k + 1) - v k) * (conj (f.eval (edgePt v k u)) * (edgePt v k u - z)⁻¹))) := by
    rw [conjCauchy, contour, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral_conj, intervalIntegral.integral_const_mul]
    rfl
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hcont : Continuous fun u => (edgePt v k u - z)⁻¹ :=
    ((continuous_edgePt v k).sub continuous_const).inv₀ fun u =>
      sub_ne_zero.mpr (edgePt_ne_of_cst_pos (hpos k hk') u)
  have hF : Continuous fun u => f.eval (edgePt v k u) := f.continuous.comp (continuous_edgePt v k)
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    have hw := kernel_two_re (v := v) (k := k) (u := u) (z := z)
      (edgePt_ne_of_cst_pos (hpos k hk') u)
    simp only [map_mul, Complex.conj_conj] at hw ⊢
    rw [← hw]
    ring
  · exact (continuous_const.mul (continuous_const.mul (hF.mul hcont))).intervalIntegrable _ _
  · exact (Complex.continuous_conj.comp (continuous_const.mul (continuous_const.mul
      ((Complex.continuous_conj.comp hF).mul hcont)))).intervalIntegrable _ _

/-- **Total mass two**: `Σ_k ∫_0^1 μ_k(u; z) du = 2` for `z` strictly inside. -/
theorem sum_integral_mk {p z : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hz : SepPt z v n δ)
    (hp : SepPt p v n δ) :
    ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, mk v k z u = 2 := by
  have h := eval_add_conj_conjCauchy hδ hpol hd hz hp 1
  have h1 : conjCauchy v n 1 z = 1 := by
    have := cauchy_scalar hδ hpol hd hz hp 1
    simpa [conjCauchy] using this
  simp only [eval_one, one_mul, h1, map_one] at h
  have h2 : ((∑ k ∈ range n, ∫ u in (0 : ℝ)..1, mk v k z u : ℝ) : ℂ) = 2 := by
    push_cast
    rw [show (2 : ℂ) = 1 + 1 by norm_num, h]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_ofReal.symm
  exact_mod_cast h2

/-! ### Periodic indexing and the geometry of the boundary -/

lemma v_add_mul (hper : ∀ k, v (k + n) = v k) (m q : ℕ) : v (m + n * q) = v m := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]

lemma v_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) : v (k % n) = v k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  exact (v_add_mul hper _ _).symm

lemma v_mod_add (hper : ∀ k, v (k + n) = v k) (k j : ℕ) : v (k % n + j) = v (k + j) := by
  rw [← v_mod hper (k % n + j), Nat.mod_add_mod, v_mod hper]

lemma nrm_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) : nrm v (k % n) = nrm v k := by
  simp only [nrm, v_mod_add hper, v_mod hper]

lemma cst_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) (z : ℂ) : cst v (k % n) z = cst v k z := by
  simp only [cst, nrm_mod hper, v_mod hper]

lemma edgePt_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) (u : ℝ) :
    edgePt v (k % n) u = edgePt v k u := by
  simp only [edgePt, v_mod_add hper, v_mod hper]

lemma mk_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) (z : ℂ) (u : ℝ) :
    mk v (k % n) z u = mk v k z u := by
  simp only [mk, cst_mod hper, edgePt_mod hper]

/-- The turning term `Im(conj(v_{k+1} - v_k) (v_{k+2} - v_{k+1}))` (positive: left turn). -/
def turnIm (v : ℕ → ℂ) (k : ℕ) : ℝ := (conj (v (k + 1) - v k) * (v (k + 2) - v (k + 1))).im

lemma turnIm_mod (hper : ∀ k, v (k + n) = v k) (k : ℕ) : turnIm v (k % n) = turnIm v k := by
  simp only [turnIm, v_mod_add hper, v_mod hper]

lemma two_lt_of_angular {p : ℂ} {r φ : ℕ → ℝ} (h : AngularPolygon v n p r φ) : 2 < n := by
  have hn := h.pos_n
  have h1 : φ n - φ 0 = ∑ k ∈ range n, (φ (k + 1) - φ k) := (Finset.sum_range_sub φ n).symm
  have h2 : ∑ k ∈ range n, (φ (k + 1) - φ k) < ∑ _k ∈ range n, Real.pi :=
    Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hn⟩ fun k hk => (h.gap k (mem_range.mp hk)).2
  rw [Finset.sum_const, card_range, nsmul_eq_mul, ← h1, h.φ_last] at h2
  have : (2 : ℝ) < n := by nlinarith [Real.pi_pos]
  exact_mod_cast this

lemma continuous_cst (v : ℕ → ℂ) (k : ℕ) : Continuous (cst v k) := by
  unfold cst; fun_prop

lemma cst_next (v : ℕ → ℂ) (k : ℕ) (s : ℝ) :
    cst v (k + 1) (edgePt v k s) = (1 - s) * turnIm v k := by
  simp only [cst, turnIm, nrm, edgePt, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma cst_prev (v : ℕ → ℂ) (k : ℕ) (s : ℝ) :
    cst v k (edgePt v (k + 1) s) = s * turnIm v k := by
  simp only [cst, turnIm, nrm, edgePt, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma exists_eq_edgePt_of_cst_eq_zero {k : ℕ} {z : ℂ} (hd : v (k + 1) ≠ v k)
    (h : cst v k z = 0) : ∃ s : ℝ, z = edgePt v k s := by
  set d := v (k + 1) - v k
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hd
  have hN : (0 : ℝ) < Complex.normSq d := Complex.normSq_pos.mpr hd0
  have him : (conj d * (z - v k)).im = 0 := by
    rw [← h]
    simp only [cst, nrm, d, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨(conj d * (z - v k)).re / Complex.normSq d, ?_⟩
  have hX : conj d * (z - v k) = ((conj d * (z - v k)).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hNc : (Complex.normSq d : ℂ) = conj d * d := by rw [mul_comm, Complex.mul_conj]
  have hcd : conj d ≠ 0 := (_root_.map_ne_zero _).mpr hd0
  rw [edgePt]
  push_cast
  rw [← hX, hNc]
  field_simp
  ring

/-- The open polygon `{z : Re(ν̄_k (v_k - z)) > 0 for all k}`. -/
def Inside (v : ℕ → ℂ) (n : ℕ) : Set ℂ := {z | ∀ k < n, 0 < cst v k z}

lemma inside_eq_biInter : Inside v n = ⋂ k ∈ range n, {z | 0 < cst v k z} := by
  ext z; simp [Inside]

lemma isOpen_inside : IsOpen (Inside v n) := by
  rw [inside_eq_biInter]
  exact isOpen_biInter_finset fun k _ => isOpen_lt continuous_const (continuous_cst v k)

lemma closure_inside_subset : closure (Inside v n) ⊆ {z | ∀ k < n, 0 ≤ cst v k z} := by
  refine closure_minimal (fun z hz k hk => (hz k hk).le) ?_
  have : {z | ∀ k < n, 0 ≤ cst v k z} = ⋂ k ∈ range n, {z | 0 ≤ cst v k z} := by
    ext z; simp
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_le continuous_const (continuous_cst v k)

lemma cst_combo (k : ℕ) (x y : ℂ) {a b : ℝ} (hab : a + b = 1) :
    cst v k (a • x + b • y) = a * cst v k x + b * cst v k y := by
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have hv : v k = (a : ℂ) * v k + (b : ℂ) * v k := by rw [← add_mul, hab', one_mul]
  simp only [cst, Complex.real_smul]
  conv_lhs => rw [hv]
  rw [show (a : ℂ) * v k + (b : ℂ) * v k - ((a : ℂ) * x + (b : ℂ) * y)
      = (a : ℂ) * (v k - x) + (b : ℂ) * (v k - y) by ring, mul_add, Complex.add_re,
    mul_left_comm, Complex.re_ofReal_mul, mul_left_comm, Complex.re_ofReal_mul]

lemma convex_inside : Convex ℝ (Inside v n) := by
  intro x hx y hy a b ha hb hab k hk
  rw [cst_combo k x y hab]
  have h1 := hx k hk
  have h2 := hy k hk
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp at hab; subst hab; simpa using h2
  · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]

theorem exists_edge_of_mem_frontier {p : ℂ} {δ : ℝ} (hP : ConvexPolygonData v n p δ) {z : ℂ}
    (hz : z ∈ frontier (Inside v n)) : ∃ k < n, ∃ s ∈ Icc (0 : ℝ) 1, z = edgePt v k s := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hn := two_lt_of_angular hpol
  rw [isOpen_inside.frontier_eq] at hz
  obtain ⟨hcl, hnot⟩ := hz
  have h0 : ∀ k < n, 0 ≤ cst v k z := closure_inside_subset hcl
  have h0all : ∀ k, 0 ≤ cst v k z := fun k => by
    rw [← cst_mod hP.periodic]; exact h0 _ (Nat.mod_lt _ (by omega))
  have hturn : ∀ k, 0 < turnIm v k := fun k => by
    rw [← turnIm_mod hP.periodic]; exact hP.turn _ (Nat.mod_lt _ (by omega))
  obtain ⟨k0, hk0, hk0z⟩ : ∃ k0 < n, cst v k0 z ≤ 0 := by
    by_contra hc
    push Not at hc
    exact hnot fun k hk => hc k hk
  have hk0z' : cst v k0 z = 0 := le_antisymm hk0z (h0 k0 hk0)
  obtain ⟨s, rfl⟩ := exists_eq_edgePt_of_cst_eq_zero (hP.distinct k0 hk0) hk0z'
  refine ⟨k0, hk0, s, ⟨?_, ?_⟩, rfl⟩
  · by_contra hs
    push Not at hs
    set k' := k0 + n - 1
    have hk' : k' + 1 = k0 + n := by omega
    have he : edgePt v k0 s = edgePt v (k' + 1) s := by
      rw [hk']; simp only [edgePt, hP.periodic, show k0 + n + 1 = (k0 + 1) + n by ring]
    have := h0all k'
    rw [he, cst_prev] at this
    nlinarith [hturn k']
  · by_contra hs
    push Not at hs
    have := h0all (k0 + 1)
    rw [cst_next] at this
    nlinarith [hturn k0]

/-! ### Masses of single edges: angles subtended -/

lemma im_mul_inv_edge {k : ℕ} {u : ℝ} {z : ℂ} (hne : edgePt v k u ≠ z) :
    ((v (k + 1) - v k) * (edgePt v k u - z)⁻¹).im = Real.pi * mk v k z u := by
  have he : edgePt v k u - z ≠ 0 := sub_ne_zero.mpr hne
  have hN : 0 < Complex.normSq (edgePt v k u - z) := Complex.normSq_pos.mpr he
  have hn : ‖edgePt v k u - z‖ ^ 2 = Complex.normSq (edgePt v k u - z) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [mk, ← cst_edgePt v k u z, hn]
  set e := edgePt v k u - z
  set d := v (k + 1) - v k
  have hnrm : nrm v k = -Complex.I * d := rfl
  rw [hnrm, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

lemma intervalIntegrable_of_cont {F : ℝ → ℂ} (h : Continuous F) :
    IntervalIntegrable F MeasureTheory.volume 0 1 := h.intervalIntegrable _ _

lemma continuous_inv_edge {k : ℕ} {z : ℂ} (h : 0 < cst v k z) :
    Continuous fun u => (edgePt v k u - z)⁻¹ :=
  ((continuous_edgePt v k).sub continuous_const).inv₀ fun u =>
    sub_ne_zero.mpr (edgePt_ne_of_cst_pos h u)

lemma continuous_mk {k : ℕ} {z : ℂ} (h : 0 < cst v k z) : Continuous (mk v k z) := by
  unfold mk
  refine continuous_const.div (continuous_const.mul
    (((continuous_edgePt v k).sub continuous_const).norm.pow 2)) fun u => ?_
  have := sub_ne_zero.mpr (edgePt_ne_of_cst_pos h u)
  have : 0 < ‖edgePt v k u - z‖ := norm_pos_iff.mpr this
  exact (mul_pos Real.pi_pos (pow_pos this 2)).ne'

/-- The mass of edge `k` seen from `z` is the angle it subtends, divided by `π`. -/
lemma integral_mk_eq_arg {k : ℕ} {z : ℂ} (h : 0 < cst v k z) :
    ∫ u in (0 : ℝ)..1, mk v k z u = Complex.arg ((v (k + 1) - z) / (v k - z)) / Real.pi := by
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, 0 < RCLike.re (conj (nrm v k) * (edgePt v k u - z)) := by
    intro u _; rw [RCLike.re_to_complex, cst_edgePt]; exact h
  have hI := integral_edge_inv v k z (nrm v k) hsep
  have hint : IntervalIntegrable (fun u => (v (k + 1) - v k) * (edgePt v k u - z)⁻¹)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_cont (continuous_const.mul (continuous_inv_edge h))
  have h2 := congrArg Complex.im hI
  rw [Complex.log_im] at h2
  have h3 : (∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (edgePt v k u - z)⁻¹).im
      = ∫ u in (0 : ℝ)..1, ((v (k + 1) - v k) * (edgePt v k u - z)⁻¹).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  rw [h3] at h2
  have h4 : ∫ u in (0 : ℝ)..1, ((v (k + 1) - v k) * (edgePt v k u - z)⁻¹).im
      = Real.pi * ∫ u in (0 : ℝ)..1, mk v k z u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => im_mul_inv_edge (edgePt_ne_of_cst_pos h u)
  rw [h4] at h2
  rw [← h2]
  field_simp

lemma im_ratio_pos {k : ℕ} {z : ℂ} (h : 0 < cst v k z) :
    0 < ((v (k + 1) - z) / (v k - z)).im := by
  have hb : v k - z ≠ 0 := by
    have := edgePt_ne_of_cst_pos h 0; rw [edgePt_zero] at this; exact sub_ne_zero.mpr this
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr hb)
  have e : cst v k z = (v (k + 1) - z).im * (v k - z).re - (v (k + 1) - z).re * (v k - z).im := by
    simp only [cst, nrm, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- Approaching an interior point of an edge from inside, the mass of that edge tends to `1`. -/
theorem tendsto_mass_segment {k : ℕ} (hd : v (k + 1) ≠ v k) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun z => ∫ u in (0 : ℝ)..1, mk v k z u) (𝓝[{z | 0 < cst v k z}] (edgePt v k s))
      (𝓝 1) := by
  have hd0 : v (k + 1) - v k ≠ 0 := sub_ne_zero.mpr hd
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have e1 : v (k + 1) - edgePt v k s = (1 - (s : ℂ)) * (v (k + 1) - v k) := by
    simp only [edgePt]; ring
  have e2 : v k - edgePt v k s = -((s : ℂ) * (v (k + 1) - v k)) := by
    simp only [edgePt]; ring
  have hden : v k - edgePt v k s ≠ 0 := by
    rw [e2]; exact neg_ne_zero.mpr (mul_ne_zero hs hd0)
  have hRs : (v (k + 1) - edgePt v k s) / (v k - edgePt v k s) = ((-(1 - s) / s : ℝ) : ℂ) := by
    rw [e1, e2]
    push_cast
    field_simp
  have hcont : ContinuousAt (fun z : ℂ => (v (k + 1) - z) / (v k - z)) (edgePt v k s) := by
    have := ((continuousAt_const : ContinuousAt (fun _ : ℂ => v (k + 1)) (edgePt v k s)).sub
      continuousAt_id).mul (((continuousAt_const : ContinuousAt (fun _ : ℂ => v k)
      (edgePt v k s)).sub continuousAt_id).inv₀ hden)
    rw [show (fun z : ℂ => (v (k + 1) - z) / (v k - z)) = fun z => (v (k + 1) - z) * (v k - z)⁻¹
      from funext fun z => div_eq_mul_inv _ _]
    exact this
  have htend : Tendsto (fun z : ℂ => (v (k + 1) - z) / (v k - z))
      (𝓝[{z | 0 < cst v k z}] (edgePt v k s))
      (𝓝[{w : ℂ | 0 ≤ w.im}] ((v (k + 1) - edgePt v k s) / (v k - edgePt v k s))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => (im_ratio_pos hz).le⟩
  have hre : ((v (k + 1) - edgePt v k s) / (v k - edgePt v k s)).re < 0 := by
    rw [hRs, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith) hs0
  have him : ((v (k + 1) - edgePt v k s) / (v k - edgePt v k s)).im = 0 := by
    rw [hRs, Complex.ofReal_im]
  have harg := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp htend
  have hlim := harg.div_const Real.pi
  rw [div_self Real.pi_ne_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_mk_eq_arg hz).symm

lemma arg_add_gt_pi {A B : ℂ} (hA : 0 < A.im) (hB : 0 < B.im) (hAB : (A * B).im < 0) :
    Real.pi < Complex.arg A + Complex.arg B := by
  by_contra hc
  push Not at hc
  have hA0 : 0 ≤ Complex.arg A := Complex.arg_nonneg_iff.mpr hA.le
  have hB0 : 0 ≤ Complex.arg B := Complex.arg_nonneg_iff.mpr hB.le
  have e : A * B = ((‖A‖ * ‖B‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg A + Complex.arg B : ℝ) : ℂ)
      * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I A, ← Complex.norm_mul_exp_arg_mul_I B]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hAB
  have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hc
  have : 0 ≤ ‖A‖ * ‖B‖ := by positivity
  nlinarith

/-- Approaching a vertex `Q` (between edges `P → Q` and `Q → R`, with a strict left turn) from
inside, the two adjacent edges carry mass at least `1`. -/
theorem eventually_mass_vertex {ka kb : ℕ} {P Q R : ℂ} (h1 : v ka = P) (h2 : v (ka + 1) = Q)
    (h3 : v kb = Q) (h4 : v (kb + 1) = R) (hPQ : P ≠ Q)
    (hturn : 0 < (conj (Q - P) * (R - Q)).im) :
    ∀ᶠ z in 𝓝[{z | 0 < cst v ka z ∧ 0 < cst v kb z}] Q,
      1 ≤ (∫ u in (0 : ℝ)..1, mk v ka z u) + ∫ u in (0 : ℝ)..1, mk v kb z u := by
  have hPQ' : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have him : ((R - Q) / (P - Q)).im < 0 := by
    rw [Complex.div_im, ← sub_div]
    apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr hPQ')
    have e : (conj (Q - P) * (R - Q)).im
        = -((R - Q).im * (P - Q).re - (R - Q).re * (P - Q).im) := by
      simp only [map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im]
      ring
    linarith
  have hcont : ContinuousAt (fun z : ℂ => (R - z) / (P - z)) Q := by
    have := ((continuousAt_const : ContinuousAt (fun _ : ℂ => R) Q).sub continuousAt_id).mul
      (((continuousAt_const : ContinuousAt (fun _ : ℂ => P) Q).sub continuousAt_id).inv₀ hPQ')
    rw [show (fun z : ℂ => (R - z) / (P - z)) = fun z => (R - z) * (P - z)⁻¹
      from funext fun z => div_eq_mul_inv _ _]
    exact this
  have hev : ∀ᶠ z in 𝓝 Q, ((R - z) / (P - z)).im < 0 := by
    have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have := hcont.tendsto.eventually (hopen.mem_nhds (show (R - Q) / (P - Q) ∈ {w : ℂ | w.im < 0}
      from him))
    exact this
  filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with z hz hz2
  obtain ⟨ha, hb⟩ := hz
  rw [integral_mk_eq_arg ha, integral_mk_eq_arg hb]
  have hA := im_ratio_pos ha
  have hB := im_ratio_pos hb
  rw [h1, h2] at hA ⊢
  rw [h3, h4] at hB ⊢
  have hQz : Q - z ≠ 0 := by
    have := edgePt_ne_of_cst_pos hb 0; rw [edgePt_zero, h3] at this; exact sub_ne_zero.mpr this
  have hprod : (Q - z) / (P - z) * ((R - z) / (Q - z)) = (R - z) / (P - z) := by
    field_simp
  have := arg_add_gt_pi hA hB (by rw [hprod]; exact hz2)
  rw [← add_div, le_div_iff₀ Real.pi_pos, one_mul]
  exact this.le

/-! ### Boundary behaviour of the conjugate Cauchy transform -/

lemma sepPt_mono {z : ℂ} {δ δ' : ℝ} (h : SepPt z v n δ) (h' : δ' ≤ δ) : SepPt z v n δ' :=
  fun k hk u hu => h'.trans (h k hk u hu)

lemma sep_both_of_inside {p z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hp : SepPt p v n δ)
    (hz : z ∈ Inside v n) : ∃ δ' > 0, SepPt z v n δ' ∧ SepPt p v n δ' := by
  obtain ⟨δz, hδz, hsz⟩ := exists_sepPt_of_cst_pos hz
  exact ⟨min δ δz, lt_min hδ hδz, sepPt_mono hsz (min_le_right _ _),
    sepPt_mono hp (min_le_left _ _)⟩

lemma integral_mk_nonneg {k : ℕ} {z : ℂ} (h : 0 ≤ cst v k z) :
    0 ≤ ∫ u in (0 : ℝ)..1, mk v k z u :=
  intervalIntegral.integral_nonneg zero_le_one fun u _ => mk_nonneg h u

lemma norm_integral_mul_mk_le (f : ℂ[X]) {k : ℕ} {z : ℂ} (hz : 0 < cst v k z) {M : ℝ}
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ)‖
      ≤ M * ∫ u in (0 : ℝ)..1, mk v k z u := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun u hu => ?_)
    ((continuous_const.mul (continuous_mk hz)).intervalIntegrable _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mk_nonneg hz.le u)]
  exact mul_le_mul_of_nonneg_right (hM u ⟨hu.1.le, hu.2⟩) (mk_nonneg hz.le u)

lemma exists_lip (f : ℂ[X]) (z0 : ℂ) (k : ℕ) :
    ∃ B ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖f.eval (edgePt v k u) - f.eval z0‖ ≤ B * ‖edgePt v k u - z0‖ := by
  set q := (f - Polynomial.C (f.eval z0)) /ₘ (X - Polynomial.C z0)
  have hq : (X - Polynomial.C z0) * q = f - Polynomial.C (f.eval z0) :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((q.continuous.comp (continuous_edgePt v k)).continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max B 0, le_max_right _ _, fun u hu => ?_⟩
  have e := congrArg (Polynomial.eval (edgePt v k u)) hq
  simp only [eval_mul, eval_sub, eval_X, eval_C] at e
  rw [← e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB u hu).trans (le_max_left _ _)) (norm_nonneg _)

/-- Dominated convergence: if `z*` lies on the line of edge `k`, then
`∫_0^1 |Re(ν̄_k(v_k - z))| / |σ_k(u) - z| du → 0` as `z → z*`. -/
theorem tendsto_integral_cst_div {k : ℕ} (hd : v (k + 1) ≠ v k) {zs : ℂ} (h0 : cst v k zs = 0) :
    Tendsto (fun z => ∫ u in (0 : ℝ)..1, |cst v k z| / ‖edgePt v k u - z‖) (𝓝 zs) (𝓝 0) := by
  have hsub : {u : ℝ | edgePt v k u = zs}.Subsingleton := by
    intro a ha b hb
    simp only [mem_ofPred_eq, edgePt] at ha hb
    have : ((a : ℂ) - b) * (v (k + 1) - v k) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp this with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) hd
  have hae : ∀ᵐ u ∂MeasureTheory.volume, u ∉ {u : ℝ | edgePt v k u = zs} :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (hsub.measure_zero _)
  suffices key : Tendsto (fun z => ∫ u in (0 : ℝ)..1, |cst v k z| / ‖edgePt v k u - z‖) (𝓝 zs)
      (𝓝 (∫ _u in (0 : ℝ)..1, (0 : ℝ))) by simpa using key
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖nrm v k‖) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun z => ?_
    exact (measurable_const.div
      ((continuous_edgePt v k).sub continuous_const).norm.measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun z => Eventually.of_forall fun u _ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_norm]
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (cst_le_norm v k u z)
  · filter_upwards [hae] with u hu _
    have hne : ‖edgePt v k u - zs‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu)
    have h1 : Tendsto (fun z => |cst v k z|) (𝓝 zs) (𝓝 |cst v k zs|) :=
      ((continuous_cst v k).abs).tendsto zs
    have h2 : Tendsto (fun z => ‖edgePt v k u - z‖) (𝓝 zs) (𝓝 ‖edgePt v k u - zs‖) :=
      ((continuous_const.sub continuous_id).norm).tendsto zs
    have := h1.div h2 hne
    rwa [h0, abs_zero, zero_div] at this

lemma norm_integral_sub_mul_mk_le (f : ℂ[X]) {k : ℕ} {z zs : ℂ} (hz : 0 < cst v k z) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u) - f.eval zs‖ ≤ B * ‖edgePt v k u - zs‖) :
    ‖∫ u in (0 : ℝ)..1, (f.eval (edgePt v k u) - f.eval zs) * (mk v k z u : ℂ)‖
      ≤ B / Real.pi * (∫ u in (0 : ℝ)..1, |cst v k z| / ‖edgePt v k u - z‖)
        + B * ‖z - zs‖ * ∫ u in (0 : ℝ)..1, mk v k z u := by
  have hne : ∀ u, ‖edgePt v k u - z‖ ≠ 0 := fun u =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (edgePt_ne_of_cst_pos hz u))
  have hc1 : Continuous fun u => |cst v k z| / ‖edgePt v k u - z‖ :=
    continuous_const.div ((continuous_edgePt v k).sub continuous_const).norm hne
  have hc2 := continuous_mk hz
  have hi1 : IntervalIntegrable (fun u => B / Real.pi * (|cst v k z| / ‖edgePt v k u - z‖))
      MeasureTheory.volume 0 1 := (continuous_const.mul hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => B * ‖z - zs‖ * mk v k z u)
      MeasureTheory.volume 0 1 := (continuous_const.mul hc2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun u hu => ?_)
    (((continuous_const.mul hc1).add (continuous_const.mul hc2)).intervalIntegrable _ _)
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hm0 := mk_nonneg hz.le u
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0]
  have htri : ‖edgePt v k u - zs‖ ≤ ‖edgePt v k u - z‖ + ‖z - zs‖ := by
    rw [show edgePt v k u - zs = (edgePt v k u - z) + (z - zs) by ring]; exact norm_add_le _ _
  have hpos : 0 < ‖edgePt v k u - z‖ := lt_of_le_of_ne (norm_nonneg _) (hne u).symm
  have hkey : ‖edgePt v k u - z‖ * mk v k z u = |cst v k z| / ‖edgePt v k u - z‖ / Real.pi := by
    rw [mk, abs_of_pos hz]
    field_simp
  calc ‖f.eval (edgePt v k u) - f.eval zs‖ * mk v k z u
      ≤ B * (‖edgePt v k u - z‖ + ‖z - zs‖) * mk v k z u := by
        gcongr; exact (hB u hu').trans (mul_le_mul_of_nonneg_left htri hB0)
    _ = B * (‖edgePt v k u - z‖ * mk v k z u) + B * ‖z - zs‖ * mk v k z u := by ring
    _ = _ := by rw [hkey]; ring

/-- **Boundary estimate.** Let `z*` be a point with `|f(z*)| ≤ M` and `L` a set of edges whose
lines pass through `z*` and which carry mass at least `1 - ε` near `z*`. Then
`limsup_{z → z*, z inside} |(Cf̄)(z)| ≤ M`. -/
theorem eventually_norm_conjCauchy_le {p : ℂ} {r φ : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpol : AngularPolygon v n p r φ) (hd : ∀ k < n, v (k + 1) ≠ v k) (hp : SepPt p v n δ)
    (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) {zs : ℂ}
    (hfz : ‖f.eval zs‖ ≤ M) (L : Finset ℕ) (hL : L ⊆ range n) (hL0 : ∀ k ∈ L, cst v k zs = 0)
    (hmass : ∀ ε > 0, ∀ᶠ z in 𝓝[Inside v n] zs,
      1 - ε ≤ ∑ k ∈ L, ∫ u in (0 : ℝ)..1, mk v k z u) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[Inside v n] zs, ‖conjCauchy v n f z‖ ≤ M + ε := by
  intro ε hε
  choose B hB0 hB using fun k => exists_lip (v := v) f zs k
  set E : ℂ → ℂ := fun z => ∑ k ∈ L, ∫ u in (0 : ℝ)..1,
    (f.eval (edgePt v k u) - f.eval zs) * (mk v k z u : ℂ)
  have hbig : Tendsto (fun z => ∑ k ∈ L, (B k / Real.pi *
      (∫ u in (0 : ℝ)..1, |cst v k z| / ‖edgePt v k u - z‖) + B k * ‖z - zs‖ * 2)) (𝓝 zs)
      (𝓝 0) := by
    have := tendsto_finsetSum L (fun k hk =>
      ((tendsto_integral_cst_div (hd k (mem_range.mp (hL hk))) (hL0 k hk)).const_mul
        (B k / Real.pi)).add
      ((((continuous_id.sub (continuous_const (y := zs))).norm.tendsto zs).const_mul
        (B k)).mul_const 2))
    simpa using this
  have hE : ∀ᶠ z in 𝓝[Inside v n] zs, ‖E z‖ ≤ ε / 3 := by
    have hev := hbig.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with z hz hz2
    obtain ⟨δ', hδ', hsz, hsp⟩ := sep_both_of_inside hδ hp hz
    have hmass2 := sum_integral_mk hδ' hpol hd hsz hsp
    have hle2 : ∀ k ∈ range n, ∫ u in (0 : ℝ)..1, mk v k z u ≤ 2 := fun k hk => by
      rw [← hmass2]
      exact Finset.single_le_sum (f := fun k => ∫ u in (0 : ℝ)..1, mk v k z u)
        (fun j hj => integral_mk_nonneg (hz j (mem_range.mp hj)).le) hk
    calc ‖E z‖ ≤ ∑ k ∈ L, ‖∫ u in (0 : ℝ)..1,
          (f.eval (edgePt v k u) - f.eval zs) * (mk v k z u : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ L, (B k / Real.pi *
          (∫ u in (0 : ℝ)..1, |cst v k z| / ‖edgePt v k u - z‖) + B k * ‖z - zs‖ * 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (norm_integral_sub_mul_mk_le f (hz k (mem_range.mp (hL hk))) (hB0 k)
            (hB k)).trans ?_
          gcongr
          · have := hB0 k; positivity
          · exact hle2 k (hL hk)
      _ ≤ ε / 3 := hz2.le
  have hfc : ∀ᶠ z in 𝓝[Inside v n] zs, ‖f.eval zs - f.eval z‖ ≤ ε / 3 := by
    have := (f.continuous.tendsto zs).eventually
      (Metric.closedBall_mem_nhds (f.eval zs) (show (0 : ℝ) < ε / 3 by positivity))
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with z hz
    rw [dist_eq_norm, norm_sub_rev] at hz
    exact hz
  have hε' : (0 : ℝ) < ε / (6 * (M + 1)) := by positivity
  filter_upwards [self_mem_nhdsWithin, hmass _ hε', hE, hfc] with z hz hm hEz hfz'
  obtain ⟨δ', hδ', hsz, hsp⟩ := sep_both_of_inside hδ hp hz
  have hid := eval_add_conj_conjCauchy hδ' hpol hd hsz hsp f
  have hmass2 := sum_integral_mk hδ' hpol hd hsz hsp
  set S := ∑ k ∈ L, ∫ u in (0 : ℝ)..1, mk v k z u
  set m' := ∑ k ∈ range n \ L, ∫ u in (0 : ℝ)..1, mk v k z u
  have hsplitR : m' + S = 2 := by rw [Finset.sum_sdiff hL]; exact hmass2
  have hm'0 : 0 ≤ m' := Finset.sum_nonneg fun k hk =>
    integral_mk_nonneg (hz k (mem_range.mp (Finset.sdiff_subset hk))).le
  set a := ∑ k ∈ range n \ L, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ)
  have hsplitC : ∑ k ∈ range n, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ)
      = a + ∑ k ∈ L, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ) :=
    (Finset.sum_sdiff hL).symm
  have hL' : ∑ k ∈ L, ∫ u in (0 : ℝ)..1, f.eval (edgePt v k u) * (mk v k z u : ℂ)
      = E z + f.eval zs * (S : ℂ) := by
    simp only [E, S, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hc := continuous_mk (hz k (mem_range.mp (hL hk)))
    have hcf : Continuous fun u => f.eval (edgePt v k u) :=
      f.continuous.comp (continuous_edgePt v k)
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun u _ => by ring
    · exact ((hcf.sub continuous_const).mul (Complex.continuous_ofReal.comp hc)).intervalIntegrable _ _
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).intervalIntegrable _ _
  have ha : ‖a‖ ≤ M * m' := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp (Finset.sdiff_subset hk)
    exact norm_integral_mul_mk_le f (hz k hk') (hM k hk')
  have hconj : conj (conjCauchy v n f z)
      = a + E z + f.eval zs * ((1 - m' : ℝ) : ℂ) + (f.eval zs - f.eval z) := by
    have h1 : conj (conjCauchy v n f z) = (a + (E z + f.eval zs * (S : ℂ))) - f.eval z := by
      rw [← hL', ← hsplitC, ← hid]; ring
    rw [h1, show S = 2 - m' by linarith]
    push_cast; ring
  have hnorm : ‖conjCauchy v n f z‖ = ‖conj (conjCauchy v n f z)‖ := (Complex.norm_conj _).symm
  have hm'le : m' ≤ 1 + ε / (6 * (M + 1)) := by linarith
  have h1m : ‖f.eval zs * ((1 - m' : ℝ) : ℂ)‖ ≤ M * |1 - m'| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hfz (abs_nonneg _)
  have hkey : M * m' + M * |1 - m'| ≤ M + ε / 3 := by
    have h6 : M * (ε / (6 * (M + 1))) ≤ ε / 6 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rcases le_or_gt m' 1 with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith)]; nlinarith
  rw [hnorm, hconj]
  calc ‖a + E z + f.eval zs * ((1 - m' : ℝ) : ℂ) + (f.eval zs - f.eval z)‖
      ≤ ‖a‖ + ‖E z‖ + ‖f.eval zs * ((1 - m' : ℝ) : ℂ)‖ + ‖f.eval zs - f.eval z‖ := by
        have h1 := norm_add_le (a + E z + f.eval zs * ((1 - m' : ℝ) : ℂ)) (f.eval zs - f.eval z)
        have h2 := norm_add_le (a + E z) (f.eval zs * ((1 - m' : ℝ) : ℂ))
        have h3 := norm_add_le a (E z)
        linarith
    _ ≤ M * m' + ε / 3 + M * |1 - m'| + ε / 3 := by gcongr
    _ ≤ M + ε := by linarith

/-! ### Holomorphy of `Cf̄` inside and the contraction `‖Cf̄‖ ≤ ‖f‖` -/

lemma cst_self_edge (v : ℕ → ℂ) (k : ℕ) (s : ℝ) : cst v k (edgePt v k s) = 0 := by
  simp only [cst, nrm, edgePt, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Holomorphy of one edge term of the Cauchy transform at points on the inner side. -/
theorem hasDerivAt_edge_integral (g : ℝ → ℂ) (hg : Continuous g) {k : ℕ} {z0 : ℂ}
    (h : 0 < cst v k z0) :
    HasDerivAt (fun z => ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) • (g u * (edgePt v k u - z)⁻¹))
      (∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (g u * ((edgePt v k u - z0) ^ 2)⁻¹)) z0 := by
  have hn : 0 < ‖nrm v k‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (nrm v k)) with h0 | h0
    · have := cst_le_norm v k 0 z0
      rw [← h0, zero_mul, abs_nonpos_iff] at this
      linarith
    · exact h0
  set ρ := cst v k z0 / (2 * ‖nrm v k‖)
  have hρ : 0 < ρ := by positivity
  have hball : ∀ z ∈ Metric.ball z0 ρ, cst v k z0 / 2 < cst v k z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : cst v k z = cst v k z0 + (conj (nrm v k) * (z0 - z)).re := by
      simp only [cst, ← Complex.add_re, ← mul_add]; ring_nf
    have h1 : -(‖nrm v k‖ * ‖z - z0‖) ≤ (conj (nrm v k) * (z0 - z)).re := by
      have := Complex.abs_re_le_norm (conj (nrm v k) * (z0 - z))
      rw [norm_mul, Complex.norm_conj, norm_sub_rev] at this
      linarith [neg_abs_le (conj (nrm v k) * (z0 - z)).re]
    have h2 : ‖nrm v k‖ * ‖z - z0‖ < ‖nrm v k‖ * ρ := mul_lt_mul_of_pos_left hz hn
    have h3 : ‖nrm v k‖ * ρ = cst v k z0 / 2 := by simp only [ρ]; field_simp
    linarith
  have hdist : ∀ z ∈ Metric.ball z0 ρ, ∀ u, ρ ≤ ‖edgePt v k u - z‖ := by
    intro z hz u
    have h1 := hball z hz
    have h2 := cst_le_norm v k u z
    have h3 : ‖nrm v k‖ * ρ = cst v k z0 / 2 := by simp only [ρ]; field_simp
    have h4 : ‖nrm v k‖ * ρ ≤ ‖nrm v k‖ * ‖edgePt v k u - z‖ := by
      rw [h3]; linarith [le_abs_self (cst v k z)]
    exact le_of_mul_le_mul_left h4 hn
  have hpos : ∀ z ∈ Metric.ball z0 ρ, 0 < cst v k z := fun z hz => by
    linarith [hball z hz, h]
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 1))
  set C := ‖v (k + 1) - v k‖ * (max Bg 0 * (ρ ^ 2)⁻¹)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (F := fun z u => (v (k + 1) - v k) • (g u * (edgePt v k u - z)⁻¹))
    (F' := fun z u => (v (k + 1) - v k) * (g u * ((edgePt v k u - z) ^ 2)⁻¹))
    (x₀ := z0) (bound := fun _ => C) (Metric.ball_mem_nhds z0 hρ) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · exact key.2
  · filter_upwards [Metric.ball_mem_nhds z0 hρ] with z hz
    exact (show Continuous fun u => (v (k + 1) - v k) * (g u * (edgePt v k u - z)⁻¹) from
      continuous_const.mul (hg.mul (continuous_inv_edge (hpos z hz)))).aestronglyMeasurable
  · exact (show Continuous fun u => (v (k + 1) - v k) * (g u * (edgePt v k u - z0)⁻¹) from
      continuous_const.mul (hg.mul (continuous_inv_edge h))).intervalIntegrable _ _
  · have hc : Continuous fun u => ((edgePt v k u - z0) ^ 2)⁻¹ :=
      (((continuous_edgePt v k).sub continuous_const).pow 2).inv₀ fun u =>
        pow_ne_zero 2 (sub_ne_zero.mpr (edgePt_ne_of_cst_pos h u))
    exact (continuous_const.mul (hg.mul hc)).aestronglyMeasurable
  · refine Eventually.of_forall fun u hu z hz => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [norm_mul, norm_mul, norm_inv, norm_pow]
    have hd := hdist z hz u
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hBg u hu').trans (le_max_left _ _))
      (inv_anti₀ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le hd 2)) (by positivity)
      (le_max_right _ _)) (norm_nonneg _)
  · refine Eventually.of_forall fun u _ z hz => ?_
    have hne : edgePt v k u - z ≠ 0 := sub_ne_zero.mpr (edgePt_ne_of_cst_pos (hpos z hz) u)
    have h1 : HasDerivAt (fun w => edgePt v k u - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (edgePt v k u)
    have h2 := (h1.inv hne).const_mul (g u) |>.const_mul (v (k + 1) - v k)
    convert h2 using 1
    field_simp

theorem differentiableOn_conjCauchy (f : ℂ[X]) :
    DifferentiableOn ℂ (conjCauchy v n f) (Inside v n) := by
  intro z0 hz0
  have hsum : HasDerivAt (fun z => ∑ k ∈ range n, ∫ u in (0 : ℝ)..1,
      (v (k + 1) - v k) • (conj (f.eval (edgePt v k u)) * (edgePt v k u - z)⁻¹))
      (∑ k ∈ range n, ∫ u in (0 : ℝ)..1,
        (v (k + 1) - v k) * (conj (f.eval (edgePt v k u)) * ((edgePt v k u - z0) ^ 2)⁻¹)) z0 :=
    HasDerivAt.fun_sum fun k hk => hasDerivAt_edge_integral
      (fun u => conj (f.eval (edgePt v k u)))
      (Complex.continuous_conj.comp (f.continuous.comp (continuous_edgePt v k)))
      (hz0 k (mem_range.mp hk))
  exact ((hsum.const_mul (2 * Real.pi * Complex.I)⁻¹).differentiableAt).differentiableWithinAt

/-- Mass bound at a vertex, in the form used by `eventually_norm_conjCauchy_le`. -/
lemma vertex_mass {ka kb : ℕ} (hka : ka < n) (hkb : kb < n) (hne : ka ≠ kb)
    (hd : v (ka + 1) ≠ v ka) (h2 : v (ka + 1) = v kb) (h4 : v (kb + 1) = v (ka + 2))
    (hturn : 0 < turnIm v ka) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[Inside v n] (v kb),
      1 - ε ≤ ∑ k ∈ ({ka, kb} : Finset ℕ), ∫ u in (0 : ℝ)..1, mk v k z u := by
  intro ε hε
  have hPQ : v ka ≠ v kb := by rw [← h2]; exact hd.symm
  have hev := eventually_mass_vertex (v := v) (ka := ka) (kb := kb) rfl h2 rfl h4 hPQ
    (by rw [← h2]; exact hturn)
  have hmono : 𝓝[Inside v n] (v kb) ≤ 𝓝[{z | 0 < cst v ka z ∧ 0 < cst v kb z}] (v kb) :=
    nhdsWithin_mono _ fun z hz => ⟨hz ka hka, hz kb hkb⟩
  filter_upwards [hev.filter_mono hmono] with z hz
  rw [Finset.sum_pair hne]
  linarith

/-- **Contraction of the conjugate Cauchy transform on a convex polygon**: if `|f| ≤ M` on
`∂Ω`, then `|(Cf̄)(z)| ≤ M` for every `z` strictly inside. -/
theorem norm_conjCauchy_le {p : ℂ} {δ : ℝ} (hP : ConvexPolygonData v n p δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) {z : ℂ}
    (hz : z ∈ Inside v n) : ‖conjCauchy v n f z‖ ≤ M := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hn := two_lt_of_angular hpol
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  have hd := hP.distinct
  have hδ := hP.pos
  have hp := hP.center
  obtain ⟨R, hR⟩ := hP.bdd
  have hbdd : Bornology.IsBounded (Inside v n) :=
    (Metric.isBounded_closedBall (x := p) (r := R)).subset fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hR w hw
  refine norm_le_of_frontier_eventually isOpen_inside convex_inside.isPreconnected hbdd
    (differentiableOn_conjCauchy f) ?_ z hz
  intro zs hzs
  obtain ⟨k0, hk0, s, hs, rfl⟩ := exists_edge_of_mem_frontier hP hzs
  have hfz := hM k0 hk0 s hs
  have base : ∀ zs : ℂ, ‖f.eval zs‖ ≤ M → ∀ L : Finset ℕ, L ⊆ range n →
      (∀ k ∈ L, cst v k zs = 0) →
      (∀ ε > 0, ∀ᶠ z in 𝓝[Inside v n] zs, 1 - ε ≤ ∑ k ∈ L, ∫ u in (0 : ℝ)..1, mk v k z u) →
      ∀ ε > 0, ∀ᶠ z in 𝓝[Inside v n] zs, ‖conjCauchy v n f z‖ ≤ M + ε :=
    fun zs hfz L hL hL0 hmass => eventually_norm_conjCauchy_le hδ hpol hd hp f hM0 hM hfz L hL hL0 hmass
  have pair_sub : ∀ a b : ℕ, a < n → b < n → ({a, b} : Finset ℕ) ⊆ range n := fun a b ha hb =>
    Finset.insert_subset_iff.mpr ⟨mem_range.mpr ha, Finset.singleton_subset_iff.mpr (mem_range.mpr hb)⟩
  have pair_cst : ∀ a b : ℕ, ∀ zs : ℂ, cst v a zs = 0 → cst v b zs = 0 →
      ∀ k ∈ ({a, b} : Finset ℕ), cst v k zs = 0 := fun a b zs ha hb k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ha
    · rw [Finset.mem_singleton] at hk; subst hk; exact hb
  have hstart : ∀ k, cst v k (v k) = 0 := fun k => by
    rw [← edgePt_zero v k]; exact cst_self_edge v k 0
  have hend : ∀ k, cst v k (v (k + 1)) = 0 := fun k => by
    rw [← edgePt_one v k]; exact cst_self_edge v k 1
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · -- the vertex `v k0`
    subst h0
    rw [edgePt_zero]
    have hfv : ‖f.eval (v k0)‖ ≤ M := by rw [← edgePt_zero v k0]; exact hfz
    rcases Nat.eq_zero_or_pos k0 with hk | hk
    · subst hk
      have e2 : v (n - 1 + 1) = v 0 := by rw [Nat.sub_add_cancel (by omega), hpol.closed]
      have e4 : v (0 + 1) = v (n - 1 + 2) := by
        rw [show n - 1 + 2 = 1 + n by omega, hP.periodic]
      exact base (v 0) hfv {n - 1, 0} (pair_sub _ _ (by omega) (by omega))
        (pair_cst _ _ _ (by rw [← e2]; exact hend _) (hstart 0))
        (vertex_mass (by omega) (by omega) (by omega) (hd _ (by omega)) e2 e4
          (hP.turn _ (by omega)))
    · have e2 : v (k0 - 1 + 1) = v k0 := by rw [Nat.sub_add_cancel hk]
      have e4 : v (k0 + 1) = v (k0 - 1 + 2) := by rw [show k0 - 1 + 2 = k0 + 1 by omega]
      exact base (v k0) hfv {k0 - 1, k0} (pair_sub _ _ (by omega) hk0)
        (pair_cst _ _ _ (by rw [← e2]; exact hend _) (hstart k0))
        (vertex_mass (by omega) hk0 (by omega) (hd _ (by omega)) e2 e4 (hP.turn _ (by omega)))
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · -- the vertex `v (k0 + 1)`
    subst h1
    rw [edgePt_one]
    have hfv : ‖f.eval (v (k0 + 1))‖ ≤ M := by rw [← edgePt_one v k0]; exact hfz
    by_cases hk : k0 + 1 = n
    · have e2 : v (k0 + 1) = v 0 := by rw [hk, hpol.closed]
      have e4 : v (0 + 1) = v (k0 + 2) := by
        rw [show k0 + 2 = 1 + n by omega, hP.periodic]
      rw [e2] at hfv ⊢
      exact base (v 0) hfv {k0, 0} (pair_sub _ _ hk0 (by omega))
        (pair_cst _ _ _ (by rw [← e2]; exact hend _) (hstart 0))
        (vertex_mass hk0 (by omega) (by omega) (hd _ hk0) e2 e4 (hP.turn _ hk0))
    · exact base (v (k0 + 1)) hfv {k0, k0 + 1} (pair_sub _ _ hk0 (by omega))
        (pair_cst _ _ _ (hend _) (hstart _))
        (vertex_mass hk0 (by omega) (by omega) (hd _ hk0) rfl rfl (hP.turn _ hk0))
  · -- an interior point of edge `k0`
    refine base _ hfz {k0} (by simpa using hk0) (by simpa using cst_self_edge v k0 s) ?_
    intro ε hε
    have ht := tendsto_mass_segment (hd k0 hk0) h0 h1
    have hmono : 𝓝[Inside v n] (edgePt v k0 s) ≤ 𝓝[{z | 0 < cst v k0 z}] (edgePt v k0 s) :=
      nhdsWithin_mono _ fun z hz => hz k0 hk0
    filter_upwards [(ht.eventually (Ioi_mem_nhds (show 1 - ε < 1 by linarith))).filter_mono hmono]
      with z hz
    rw [Finset.sum_singleton]
    exact hz.le

/-! ### The Ransford–Schwenninger closing argument with approximate `α f` -/

section Closing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open OperatorTheoryNotes.CompleteCrouzeixDimensionThree in
/-- **Ransford–Schwenninger with approximate symmetrizers.** Let `S` be a set of polynomials
containing `0` and closed under products, on which `f ↦ f(A)` is bounded. Suppose every `f ∈ S`
has an operator `Y` with `‖f(A) + Y⋆‖ ≤ 2` that is a limit of `(1 + ε) g(A)`, `g ∈ S`. Then
`‖f(A)‖ ≤ 1 + √2` on `S`. -/
theorem norm_aeval_le_of_approx (A : H →L[ℂ] H) (S : Set ℂ[X]) (h0 : (0 : ℂ[X]) ∈ S)
    (hS : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hsym : ∀ f ∈ S, ∃ Y : H →L[ℂ] H, ‖aeval A f + star Y‖ ≤ 2 ∧
      ∀ ε > 0, ∃ g ∈ S, ‖Y - ((1 + ε : ℝ) : ℂ) • aeval A g‖ ≤ ε)
    (hbdd : ∃ K, ∀ f ∈ S, ‖aeval A f‖ ≤ K) {f : ℂ[X]} (hf : f ∈ S) :
    ‖aeval A f‖ ≤ 1 + Real.sqrt 2 := by
  obtain ⟨K, hK⟩ := hbdd
  set s : Set ℝ := (fun g => ‖aeval A g‖) '' S
  have hne : s.Nonempty := ⟨_, 0, h0, rfl⟩
  have hbd : BddAbove s := ⟨K, by rintro _ ⟨g, hg, rfl⟩; exact hK g hg⟩
  set Sup := sSup s
  have hle : ∀ g ∈ S, ‖aeval A g‖ ≤ Sup := fun g hg => le_csSup hbd ⟨g, hg, rfl⟩
  have hS0 : 0 ≤ Sup := le_trans (norm_nonneg _) (hle 0 h0)
  have h4 : ∀ g ∈ S, ‖aeval A g‖ ^ 4 ≤ 2 * Sup ^ 3 + Sup ^ 2 := by
    intro g hg
    obtain ⟨Y, hsymY, happ⟩ := hsym g hg
    set X := aeval A g
    have hX : ‖X‖ ≤ Sup := hle g hg
    have hXYX : ‖X * Y * X‖ ≤ Sup := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η := ε / (Sup + Sup ^ 2 + 1)
      have hη : 0 < η := by positivity
      obtain ⟨g', hg', hY⟩ := happ η hη
      have e : X * (((1 + η : ℝ) : ℂ) • aeval A g') * X
          = ((1 + η : ℝ) : ℂ) • aeval A (g * g' * g) := by
        rw [map_mul, map_mul, mul_smul_comm, smul_mul_assoc]
      have h1 : ‖X * (((1 + η : ℝ) : ℂ) • aeval A g') * X‖ ≤ (1 + η) * Sup := by
        rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hle _ (hS _ (hS _ hg _ hg') _ hg)) (by positivity)
      have h2 : ‖X * Y * X - X * (((1 + η : ℝ) : ℂ) • aeval A g') * X‖ ≤ Sup * η * Sup := by
        rw [← sub_mul, ← mul_sub]
        calc _ ≤ ‖X‖ * ‖Y - ((1 + η : ℝ) : ℂ) • aeval A g'‖ * ‖X‖ := by
              refine (norm_mul_le _ _).trans ?_
              gcongr
              exact norm_mul_le _ _
          _ ≤ Sup * η * Sup := by gcongr
      have h3 : ‖X * Y * X‖ ≤ (1 + η) * Sup + Sup * η * Sup := by
        have := norm_sub_norm_le (X * Y * X) (X * (((1 + η : ℝ) : ℂ) • aeval A g') * X)
        linarith
      have h5 : η * (Sup + Sup ^ 2) ≤ ε := by
        simp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h1 : ‖X * star (X + star Y) * (X * star X)‖ ≤ Sup * 2 * (Sup * Sup) := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        exact mul_le_mul hX hsymY (norm_nonneg _) hS0
      · refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        exact mul_le_mul hX hX (norm_nonneg _) hS0
    have h2 : ‖X * Y * X * star X‖ ≤ Sup * Sup := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hXYX hX (norm_nonneg _) hS0
    rw [← norm_self_mul_star_sq, self_mul_star_sq_eq X Y]
    calc _ ≤ ‖X * star (X + star Y) * (X * star X)‖ + ‖X * Y * X * star X‖ := norm_sub_le _ _
      _ ≤ Sup * 2 * (Sup * Sup) + Sup * Sup := add_le_add h1 h2
      _ = 2 * Sup ^ 3 + Sup ^ 2 := by ring
  set N := 2 * Sup ^ 3 + Sup ^ 2
  have hN : 0 ≤ N := by positivity
  have hroot : ∀ g ∈ S, ‖aeval A g‖ ≤ Real.sqrt (Real.sqrt N) := by
    intro g hg
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    calc (‖aeval A g‖ ^ 2) ^ 2 = ‖aeval A g‖ ^ 4 := by ring
      _ ≤ N := h4 g hg
  have hSle : Sup ≤ Real.sqrt (Real.sqrt N) :=
    csSup_le hne (by rintro _ ⟨g, hg, rfl⟩; exact hroot g hg)
  have hS4 : Sup ^ 4 ≤ N := by
    have hpow : Sup ^ 4 ≤ Real.sqrt (Real.sqrt N) ^ 4 := pow_le_pow_left₀ hS0 hSle 4
    have : Real.sqrt (Real.sqrt N) ^ 4 = N := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hN]
    linarith
  exact (hle f hf).trans (le_one_add_sqrt_two_of_pow_four_le hS4)

end Closing

/-! ### Geometry of the shrunken polygon -/

lemma cst_edgePt_combo (k j : ℕ) (u : ℝ) :
    cst v k (edgePt v j u) = (1 - u) * cst v k (v j) + u * cst v k (v (j + 1)) := by
  simp only [cst, nrm, edgePt, map_mul, map_neg, map_sub, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma cst_edge_nonneg {p : ℂ} {δ : ℝ} (hP : ConvexPolygonData v n p δ) {k j : ℕ} (hk : k < n)
    (hj : j < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ cst v k (edgePt v j u) := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  rw [cst_edgePt_combo]
  have h1 : 0 ≤ cst v k (v j) := hP.conv k hk j hj
  have h2 : 0 ≤ cst v k (v (j + 1)) := by
    by_cases hj1 : j + 1 < n
    · exact hP.conv k hk _ hj1
    · rw [show j + 1 = n by omega, hpol.closed]; exact hP.conv k hk 0 (by omega)
  have := hu.1; have := hu.2
  nlinarith

lemma cst_interp (k : ℕ) (p ζ : ℂ) (t : ℝ) :
    cst v k (p + (t : ℂ) * (ζ - p)) = (1 - t) * cst v k p + t * cst v k ζ := by
  simp only [cst, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma norm_sq_sub_ctr (k : ℕ) (p z : ℂ) (L : ℝ) :
    ‖z - (p - (L : ℂ) * nrm v k)‖ ^ 2
      = ‖z - p‖ ^ 2 + 2 * L * (cst v k p - cst v k z) + L ^ 2 * ‖nrm v k‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, cst, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Per-edge disc estimate.** For `σ` on the line of edge `k`, `w` at depth `≥ η` inside it,
and the centre `c = p - L ν_k` far on the inner side, `|w - c|² ≤ κ |σ - c|²` with
`κ = 1 - Lη/(R + LΛ)² < 1`. -/
lemma ratio_le (k : ℕ) {p σ w : ℂ} {L R Λ η : ℝ} (hσ : cst v k σ = 0) (hw : η ≤ cst v k w)
    (hη : 0 < η) (hL : 0 < L) (hLR : R ^ 2 ≤ L * η) (hσp : ‖σ - p‖ ≤ R) (hwp : ‖w - p‖ ≤ R)
    (hΛ : ‖nrm v k‖ ≤ Λ) :
    ‖w - (p - (L : ℂ) * nrm v k)‖ ^ 2
        ≤ (1 - L * η / (R + L * Λ) ^ 2) * ‖σ - (p - (L : ℂ) * nrm v k)‖ ^ 2 ∧
      L * η ≤ ‖σ - (p - (L : ℂ) * nrm v k)‖ ^ 2 := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hσp
  have e1 := norm_sq_sub_ctr (v := v) k p σ L
  have e2 := norm_sq_sub_ctr (v := v) k p w L
  rw [hσ] at e1
  set Aσ := ‖σ - (p - (L : ℂ) * nrm v k)‖ ^ 2
  set Aw := ‖w - (p - (L : ℂ) * nrm v k)‖ ^ 2
  have hwp2 : ‖w - p‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwp 2
  have hgap : L * η ≤ Aσ - Aw := by nlinarith [sq_nonneg ‖σ - p‖]
  have hAw : 0 ≤ Aw := by positivity
  have hD : Aσ ≤ (R + L * Λ) ^ 2 := by
    have : ‖σ - (p - (L : ℂ) * nrm v k)‖ ≤ R + L * Λ := by
      rw [show σ - (p - (L : ℂ) * nrm v k) = (σ - p) + (L : ℂ) * nrm v k by ring]
      refine (norm_add_le _ _).trans (add_le_add hσp ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
      exact mul_le_mul_of_nonneg_left hΛ hL.le
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hLη : 0 < L * η := mul_pos hL hη
  have hDpos : 0 < (R + L * Λ) ^ 2 := by linarith
  refine ⟨?_, by linarith⟩
  have : L * η / (R + L * Λ) ^ 2 * Aσ ≤ L * η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
    nlinarith
  nlinarith

/-! ### Uniform polynomial approximation of the Cauchy transform -/

lemma geom_inverse {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (B Rσ : 𝔸) {σ c : ℂ} (hσc : σ ≠ c)
    (hR : Rσ * (σ • (1 : 𝔸) - B) = 1) (N : ℕ) :
    Rσ - ∑ m ∈ range N, ((σ - c) ^ (m + 1))⁻¹ • (B - c • (1 : 𝔸)) ^ m
      = Rσ * ((σ - c)⁻¹ • (B - c • (1 : 𝔸))) ^ N := by
  have hne : σ - c ≠ 0 := sub_ne_zero.mpr hσc
  set X := (σ - c)⁻¹ • (B - c • (1 : 𝔸))
  have hσB : σ • (1 : 𝔸) - B = (σ - c) • (1 - X) := by
    have h1 : (σ - c) • X = B - c • (1 : 𝔸) := by
      simp only [X, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [smul_sub, h1, sub_smul]
    abel
  have hsum : ∑ m ∈ range N, ((σ - c) ^ (m + 1))⁻¹ • (B - c • (1 : 𝔸)) ^ m
      = (σ - c)⁻¹ • ∑ m ∈ range N, X ^ m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [_root_.smul_pow, smul_smul]
    congr 1
    rw [pow_succ, mul_inv, inv_pow, mul_comm]
  have hgeo : (σ • (1 : 𝔸) - B) * ((σ - c)⁻¹ • ∑ m ∈ range N, X ^ m) = 1 - X ^ N := by
    rw [hσB, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, mul_neg_geom_sum]
  have : (σ - c)⁻¹ • ∑ m ∈ range N, X ^ m = Rσ * (1 - X ^ N) := by
    rw [← hgeo, ← mul_assoc, hR, one_mul]
  rw [hsum, this, mul_sub, mul_one]
  abel

/-- **Core estimate.** For each edge `k`, expanding `(σ - B)⁻¹` geometrically around a centre
`c_k` and truncating at order `N` changes `∮ F(σ)(σ - B)⁻¹ dσ` by at most
`Σ_k |e_k| · sup|F| · sup‖(σ - B)⁻¹‖ · sup‖((σ - c_k)⁻¹(B - c_k))^N‖`. -/
theorem norm_contour_sub_sum_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (B : 𝔸) (Rs : ℂ → 𝔸) (c : ℕ → ℂ) (F : ℂ → ℂ) (N : ℕ) {MF γ β : ℝ}
    (hF : Continuous F) (hRc : ∀ k < n, ContinuousOn (fun u => Rs (edgePt v k u)) (Icc 0 1))
    (hR : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, Rs (edgePt v k u) * (edgePt v k u • (1 : 𝔸) - B) = 1)
    (hc : ∀ k < n, ∀ u, edgePt v k u ≠ c k)
    (hMF : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖F (edgePt v k u)‖ ≤ MF)
    (hγ : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖Rs (edgePt v k u)‖ ≤ γ)
    (hβ : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖((edgePt v k u - c k)⁻¹ • (B - c k • (1 : 𝔸))) ^ N‖ ≤ β) :
    ‖contour v n (fun σ => F σ • Rs σ) - ∑ k ∈ range n, ∑ m ∈ range N,
        (∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (F (edgePt v k u) *
          ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m‖
      ≤ (∑ k ∈ range n, ‖v (k + 1) - v k‖) * (MF * (γ * β)) := by
  rw [contour, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := mem_range.mp hk
  set d := v (k + 1) - v k
  have hg : ∀ m : ℕ, Continuous fun u => d * (F (edgePt v k u) * ((edgePt v k u - c k) ^ (m + 1))⁻¹) :=
    fun m => continuous_const.mul ((hF.comp (continuous_edgePt v k)).mul
      ((((continuous_edgePt v k).sub continuous_const).pow (m + 1)).inv₀ fun u =>
        pow_ne_zero _ (sub_ne_zero.mpr (hc k hk' u))))
  have hsw : ∑ m ∈ range N, (∫ u in (0 : ℝ)..1, d * (F (edgePt v k u) *
      ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m
      = ∫ u in (0 : ℝ)..1, ∑ m ∈ range N, (d * (F (edgePt v k u) *
          ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m := by
    rw [intervalIntegral.integral_finsetSum (f := fun m u => (d * (F (edgePt v k u) *
      ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m) fun m _ =>
      (show Continuous fun u => (d * (F (edgePt v k u) * ((edgePt v k u - c k) ^ (m + 1))⁻¹)) •
        (B - c k • (1 : 𝔸)) ^ m from (hg m).smul continuous_const).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun m _ => (intervalIntegral.integral_smul_const _ _).symm
  rw [hsw, ← intervalIntegral.integral_sub]
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := ‖d‖ * (MF * (γ * β)))
      (f := fun u => d • (F (edgePt v k u) • Rs (edgePt v k u)) - ∑ m ∈ range N,
        (d * (F (edgePt v k u) * ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m)
      (fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        have hgeo := geom_inverse B (Rs (edgePt v k u)) (hc k hk' u) (hR k hk' u hu') N
        have e : d • (F (edgePt v k u) • Rs (edgePt v k u)) - ∑ m ∈ range N,
            (d * (F (edgePt v k u) * ((edgePt v k u - c k) ^ (m + 1))⁻¹)) •
              (B - c k • (1 : 𝔸)) ^ m
            = (d * F (edgePt v k u)) • (Rs (edgePt v k u) * ((edgePt v k u - c k)⁻¹ •
                (B - c k • (1 : 𝔸))) ^ N) := by
          rw [← hgeo, smul_sub, Finset.smul_sum, smul_smul]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [smul_smul, mul_assoc]
        rw [e]
        refine (norm_smul_le _ _).trans ?_
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hMF k hk' u hu')
          ((norm_mul_le _ _).trans (mul_le_mul (hγ k hk' u hu') (hβ k hk' u hu')
            (norm_nonneg _) ((norm_nonneg _).trans (hγ k hk' u hu')))) (norm_nonneg _)
          ((norm_nonneg _).trans (hMF k hk' u hu'))) (norm_nonneg _))
    simpa using h
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((((hF.comp (continuous_edgePt v k)).continuousOn).smul (hRc k hk')).const_smul d)
  · exact (continuous_finsetSum _ fun m _ => (show Continuous fun u => (d * (F (edgePt v k u) *
      ((edgePt v k u - c k) ^ (m + 1))⁻¹)) • (B - c k • (1 : 𝔸)) ^ m from
      (hg m).smul continuous_const)).intervalIntegrable _ _

/-- The affine polynomial `ζ ↦ p + t (ζ - p) - c`. -/
def linP (p : ℂ) (t : ℝ) (c : ℂ) : ℂ[X] :=
  Polynomial.C p + Polynomial.C (t : ℂ) * (X - Polynomial.C p) - Polynomial.C c

lemma eval_linP (p : ℂ) (t : ℝ) (c ζ : ℂ) :
    (linP p t c).eval ζ = (p + (t : ℂ) * (ζ - p)) - c • (1 : ℂ) := by
  simp [linP]

/-- The centre `c_k = p - L ν_k` used for edge `k`. -/
def ctr (v : ℕ → ℂ) (p : ℂ) (L : ℝ) (k : ℕ) : ℂ := p - (L : ℂ) * nrm v k

/-- `∫_{e_k} conj f(σ) (σ - c)^{-m-1} dσ`. -/
def coefA (v : ℕ → ℂ) (f : ℂ[X]) (c : ℂ) (k m : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (v (k + 1) - v k) * (conj (f.eval (edgePt v k u)) *
    ((edgePt v k u - c) ^ (m + 1))⁻¹)

/-- The polynomial approximant `Σ_k Σ_{m<N} a_{k,m} (p + t(ζ - p) - c_k)^m` of
`ζ ↦ (Cf̄)(p + t(ζ - p))`. -/
def approxPoly (v : ℕ → ℂ) (n : ℕ) (f : ℂ[X]) (p : ℂ) (t L : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ k ∈ range n, ∑ m ∈ range N,
    Polynomial.C ((2 * Real.pi * Complex.I)⁻¹ * coefA v f (ctr v p L k) k m) *
      (linP p t (ctr v p L k)) ^ m

lemma eval_approxPoly (f : ℂ[X]) (p : ℂ) (t L : ℝ) (N : ℕ) (ζ : ℂ) :
    (approxPoly v n f p t L N).eval ζ = (2 * Real.pi * Complex.I)⁻¹ *
      ∑ k ∈ range n, ∑ m ∈ range N, coefA v f (ctr v p L k) k m •
        ((p + (t : ℂ) * (ζ - p)) - ctr v p L k • (1 : ℂ)) ^ m := by
  simp only [approxPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_linP, Finset.mul_sum,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

section Op

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma aeval_linP (A : H →L[ℂ] H) (p : ℂ) (t : ℝ) (c : ℂ) :
    aeval A (linP p t c) = (p • (1 : H →L[ℂ] H) + (t : ℂ) • (A - p • 1)) - c • 1 := by
  simp only [linP, map_add, map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

omit [CompleteSpace H] in
lemma aeval_approxPoly (A : H →L[ℂ] H) (f : ℂ[X]) (p : ℂ) (t L : ℝ) (N : ℕ) :
    aeval A (approxPoly v n f p t L N) = (2 * Real.pi * Complex.I)⁻¹ •
      ∑ k ∈ range n, ∑ m ∈ range N, coefA v f (ctr v p L k) k m •
        ((p • (1 : H →L[ℂ] H) + (t : ℂ) • (A - p • 1)) - ctr v p L k • 1) ^ m := by
  simp only [approxPoly, map_sum, map_mul, aeval_C, map_pow, aeval_linP,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]

/-- Continuity of `B ↦ ∮ F(σ)(σ - B)⁻¹ dσ` under strict separation. -/
lemma norm_contour_res_sub {A B : H →L[ℂ] H} {δ Λ MF : ℝ} (hδ : 0 < δ)
    (hd : ∀ k < n, v (k + 1) ≠ v k) (hA : Sep A v n δ) (hB : Sep B v n δ)
    (hΛ : ∀ k < n, ‖nrm v k‖ ≤ Λ) {F : ℂ → ℂ} (hF : Continuous F)
    (hMF : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖F (edgePt v k u)‖ ≤ MF) :
    ‖contour v n (fun σ => F σ • res B σ) - contour v n (fun σ => F σ • res A σ)‖
      ≤ (∑ k ∈ range n, ‖v (k + 1) - v k‖) * (MF * ((Λ / δ) * ‖B - A‖ * (Λ / δ))) := by
  have hcB : EdgeCont v n (fun σ => F σ • res B σ) := fun k hk u hu =>
    hF.continuousAt.smul (edgeCont_res hδ hd hB k hk u hu)
  have hcA : EdgeCont v n (fun σ => F σ • res A σ) := fun k hk u hu =>
    hF.continuousAt.smul (edgeCont_res hδ hd hA k hk u hu)
  rw [← contour_sub hcB hcA]
  refine norm_contour_le fun k hk u hu => ?_
  have hUB := sep_isUnit hδ hd hB hk hu
  have hUA := sep_isUnit hδ hd hA hk hu
  rw [← smul_sub, norm_smul]
  have e : res B (edgePt v k u) - res A (edgePt v k u)
      = res B (edgePt v k u) * (B - A) * res A (edgePt v k u) := by
    rw [res, res, inverse_sub_inverse hUB.1 hUA.1]
    congr 2
    abel
  rw [e]
  have h0 : 0 ≤ MF := (norm_nonneg _).trans (hMF k hk u hu)
  refine mul_le_mul (hMF k hk u hu) ?_ (norm_nonneg _) h0
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (hUB.2.trans (div_le_div_of_nonneg_right (hΛ k hk) hδ.le)) (norm_nonneg _)))
    (hUA.2.trans (div_le_div_of_nonneg_right (hΛ k hk) hδ.le)) (norm_nonneg _) ?_)
  exact mul_nonneg (div_nonneg ((norm_nonneg _).trans (hΛ k hk)) hδ.le) (norm_nonneg _)

end Op

lemma norm_edgePt_sub_le (p : ℂ) {j : ℕ} (hj : j < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖edgePt v j u - p‖ ≤ ∑ i ∈ range (n + 1), ‖v i - p‖ := by
  have e : edgePt v j u - p = ((1 - u : ℝ) : ℂ) * (v j - p) + (u : ℂ) * (v (j + 1) - p) := by
    simp only [edgePt]; push_cast; ring
  have h1 : ‖v j - p‖ ≤ ∑ i ∈ range (n + 1), ‖v i - p‖ :=
    Finset.single_le_sum (f := fun i => ‖v i - p‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (by omega))
  have h2 : ‖v (j + 1) - p‖ ≤ ∑ i ∈ range (n + 1), ‖v i - p‖ :=
    Finset.single_le_sum (f := fun i => ‖v i - p‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (by omega))
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  rw [e]
  calc _ ≤ ‖((1 - u : ℝ) : ℂ) * (v j - p)‖ + ‖(u : ℂ) * (v (j + 1) - p)‖ := norm_add_le _ _
    _ = (1 - u) * ‖v j - p‖ + u * ‖v (j + 1) - p‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu1,
          Real.norm_of_nonneg hu0]
    _ ≤ (1 - u) * ∑ i ∈ range (n + 1), ‖v i - p‖ + u * ∑ i ∈ range (n + 1), ‖v i - p‖ := by
        gcongr
    _ = _ := by ring

lemma cst_ctr (k : ℕ) (p : ℂ) (L : ℝ) :
    cst v k (ctr v p L k) = cst v k p + L * ‖nrm v k‖ ^ 2 := by
  simp only [ctr, cst, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

lemma norm_two_pi_I_inv : ‖(2 * Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

section Approx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Polynomial approximation of `(Cf̄)(A)`.** On a convex polygon with `W(A)` strictly inside,
for every `ε > 0` there is a polynomial `q` with `|q| ≤ max_{∂Ω}|f| + ε` on `∂Ω` and
`‖q(A) - (Cf̄)(A)‖ ≤ ε`, where `(Cf̄)(A) = (1/2πi) ∮ conj f(σ) (σ - A)⁻¹ dσ`. (The polynomial
is a truncated per-edge geometric expansion of `ζ ↦ (Cf̄)(p + t(ζ - p))`, `t < 1`; its bound on
`∂Ω` uses `norm_conjCauchy_le`.) -/
theorem exists_poly_approx {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ} (hP : ConvexPolygonData v n p δ)
    (hA : Sep A v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], (∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖q.eval (edgePt v k u)‖ ≤ M + ε) ∧
      ‖aeval A q - (2 * Real.pi * Complex.I)⁻¹ •
        contour v n (fun σ => conj (f.eval σ) • res A σ)‖ ≤ ε := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hn := two_lt_of_angular hpol
  have hd := hP.distinct
  have hδ := hP.pos
  have hp := hP.center
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  have hMc : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖conj (f.eval (edgePt v k u))‖ ≤ M := fun k hk u hu => by
    rw [Complex.norm_conj]; exact hM k hk u hu
  have hFc : Continuous fun σ => conj (f.eval σ) := Complex.continuous_conj.comp f.continuous
  set Λ := ∑ k ∈ range n, ‖nrm v k‖
  have hΛ : ∀ k < n, ‖nrm v k‖ ≤ Λ := fun k hk =>
    Finset.single_le_sum (f := fun k => ‖nrm v k‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hk)
  have hΛpos : 0 < Λ := lt_of_lt_of_le (norm_pos_iff.mpr (nrm_ne_zero hd (by omega : 0 < n)))
    (hΛ 0 (by omega))
  set Lp := ∑ k ∈ range n, ‖v (k + 1) - v k‖
  have hLp : 0 ≤ Lp := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set R := ∑ i ∈ range (n + 1), ‖v i - p‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Kp := 2 + Lp ^ 2 / (2 * Real.pi * δ)
  have hKp : 0 ≤ Kp := by positivity
  set D := ‖A - p • (1 : H →L[ℂ] H)‖
  -- the contraction parameter `t = 1 - τ`
  set C0 := (2 * Real.pi)⁻¹ * (Lp * (M * ((Λ / δ) * D * (Λ / δ))))
  have hC0 : 0 ≤ C0 := by positivity
  set τ := min (1 / 2) (ε / (2 * (C0 + 1)))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτε : C0 * τ ≤ ε / 2 := by
    have h1 : τ ≤ ε / (2 * (C0 + 1)) := min_le_right _ _
    calc C0 * τ ≤ (C0 + 1) * (ε / (2 * (C0 + 1))) := by nlinarith
      _ = ε / 2 := by field_simp
  set t : ℝ := 1 - τ
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
  set B := p • (1 : H →L[ℂ] H) + (t : ℂ) • (A - p • 1)
  have hB : Sep B v n δ := sep_interp hA hp ht
  have hBA : ‖B - A‖ = τ * D := by
    have : B - A = (-(τ : ℂ)) • (A - p • (1 : H →L[ℂ] H)) := by
      simp only [B, t]; push_cast
      rw [sub_smul, one_smul, neg_smul]; abel
    rw [this, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have step1 : ‖(2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (f.eval σ) • res B σ)
      - (2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (f.eval σ) • res A σ)‖
      ≤ ε / 2 := by
    rw [← smul_sub, norm_smul, norm_two_pi_I_inv]
    have h := norm_contour_res_sub hδ hd hA hB hΛ hFc hMc
    rw [hBA] at h
    calc _ ≤ (2 * Real.pi)⁻¹ * (Lp * (M * ((Λ / δ) * (τ * D) * (Λ / δ)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C0 * τ := by simp only [C0]; ring
      _ ≤ ε / 2 := hτε
  -- the per-edge discs
  set η := τ * δ
  have hη : 0 < η := mul_pos hτ hδ
  set L := R ^ 2 / η + 1
  have hL : 0 < L := by positivity
  have hLR : R ^ 2 ≤ L * η := by
    simp only [L]; rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]; linarith
  set κ := 1 - L * η / (R + L * Λ) ^ 2
  have hκ : κ < 1 := by
    have : 0 < L * η / (R + L * Λ) ^ 2 := by
      have : 0 < R + L * Λ := by positivity
      positivity
    linarith
  set ρ := Real.sqrt (max κ 0)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]; exact max_lt hκ one_pos
  have hρsq : ρ ^ 2 = max κ 0 := Real.sq_sqrt (le_max_right _ _)
  have hw : ∀ j < n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k < n,
      η ≤ cst v k (p + (t : ℂ) * (edgePt v j u - p)) := by
    intro j hj u hu k hk
    rw [cst_interp]
    have h1 : δ ≤ cst v k p := (sepPt_iff_cst.mp hp) k hk
    have h2 := cst_edge_nonneg hP hk hj hu
    have : 1 - t = τ := by simp only [t]; ring
    rw [this]
    nlinarith [ht.1]
  have hwp : ∀ j < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖(p + (t : ℂ) * (edgePt v j u - p)) - p‖ ≤ R := by
    intro j hj u hu
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_edgePt_sub_le p hj hu)
  have hc : ∀ k < n, ∀ u : ℝ, edgePt v k u ≠ ctr v p L k := by
    intro k hk u he
    have h1 := cst_self_edge v k u
    rw [he, cst_ctr] at h1
    have h2 : δ ≤ cst v k p := (sepPt_iff_cst.mp hp) k hk
    nlinarith [sq_nonneg ‖nrm v k‖]
  have hratio : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j < n, ∀ u' ∈ Icc (0 : ℝ) 1,
      ‖(p + (t : ℂ) * (edgePt v j u' - p)) - ctr v p L k‖ ≤ ρ * ‖edgePt v k u - ctr v p L k‖ := by
    intro k hk u hu j hj u' hu'
    have h := (ratio_le k (cst_self_edge v k u) (hw j hj u' hu' k hk) hη hL hLR
      (norm_edgePt_sub_le p hk hu) (hwp j hj u' hu') (hΛ k hk)).1
    have h2 : ‖(p + (t : ℂ) * (edgePt v j u' - p)) - ctr v p L k‖ ^ 2
        ≤ (ρ * ‖edgePt v k u - ctr v p L k‖) ^ 2 := by
      rw [mul_pow, hρsq]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  -- choice of the truncation order `N`
  set C1 := (2 * Real.pi)⁻¹ * (Lp * (M * ((Λ / δ) * Kp)))
  set C2 := (2 * Real.pi)⁻¹ * (Lp * (M * (Λ / η)))
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hlim : Tendsto (fun N : ℕ => ρ ^ N * (C1 + C2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (C1 + C2)
  obtain ⟨N, hN⟩ := (hlim.eventually (Iic_mem_nhds (half_pos hε))).exists
  have hN' : ρ ^ N * (C1 + C2) ≤ ε / 2 := hN
  have hρN : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  refine ⟨approxPoly v n f p t L N, ?_, ?_⟩
  · -- the bound on the boundary
    intro j hj u hu
    set w := p + (t : ℂ) * (edgePt v j u - p)
    have hwin : w ∈ Inside v n := fun k hk => hη.trans_le (hw j hj u hu k hk)
    have hg := norm_conjCauchy_le hP f hM hwin
    have core := norm_contour_sub_sum_le (𝔸 := ℂ) (v := v) (n := n) w (fun σ => (σ - w)⁻¹)
      (ctr v p L) (fun σ => conj (f.eval σ)) N (MF := M) (γ := Λ / η) (β := ρ ^ N) hFc
      (fun k hk => (continuous_inv_edge (hwin k hk)).continuousOn)
      (fun k hk u' _ => by
        rw [smul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (edgePt_ne_of_cst_pos (hwin k hk) u')))
      hc hMc
      (fun k hk u' _ => by
        rw [norm_inv]
        have h1 := cst_le_norm v k u' w
        have h2 := hw j hj u hu k hk
        have h3 : 0 < ‖edgePt v k u' - w‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (edgePt_ne_of_cst_pos (hwin k hk) u'))
        rw [inv_le_comm₀ h3 (by positivity), inv_div, div_le_iff₀ hΛpos]
        have h4 := hΛ k hk
        have h5 : ‖nrm v k‖ * ‖edgePt v k u' - w‖ ≤ Λ * ‖edgePt v k u' - w‖ :=
          mul_le_mul_of_nonneg_right h4 h3.le
        linarith [le_abs_self (cst v k w)])
      (fun k hk u' hu' => by
        rw [norm_pow, norm_smul, norm_inv, smul_eq_mul, mul_one]
        refine pow_le_pow_left₀ (by positivity) ?_ N
        have h3 : 0 < ‖edgePt v k u' - ctr v p L k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hc k hk u'))
        rw [inv_mul_le_iff₀ h3]
        rw [mul_comm]
        exact hratio k hk u' hu' j hj u hu)
    have hcont : contour v n (fun σ => conj (f.eval σ) • (σ - w)⁻¹)
        = (2 * Real.pi * Complex.I) * conjCauchy v n f w := by
      rw [conjCauchy, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
      rfl
    have hsum : ∑ k ∈ range n, ∑ m ∈ range N, (∫ u in (0 : ℝ)..1, (v (k + 1) - v k) *
        (conj (f.eval (edgePt v k u)) * ((edgePt v k u - ctr v p L k) ^ (m + 1))⁻¹)) •
          (w - ctr v p L k • (1 : ℂ)) ^ m
        = (2 * Real.pi * Complex.I) * (approxPoly v n f p t L N).eval (edgePt v j u) := by
      rw [eval_approxPoly, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
      rfl
    rw [hcont, hsum, ← mul_sub, norm_mul] at core
    have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [h2pi] at core
    have hdiff : ‖conjCauchy v n f w - (approxPoly v n f p t L N).eval (edgePt v j u)‖
        ≤ C2 * ρ ^ N := by
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [← mul_le_mul_iff_of_pos_left hpi]
      refine core.trans (le_of_eq ?_)
      simp only [C2]
      field_simp
      ring
    have := norm_sub_norm_le ((approxPoly v n f p t L N).eval (edgePt v j u)) (conjCauchy v n f w)
    rw [norm_sub_rev] at this
    nlinarith
  · -- the operator estimate
    have hβop : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1,
        ‖((edgePt v k u - ctr v p L k)⁻¹ • (B - ctr v p L k • (1 : H →L[ℂ] H))) ^ N‖
          ≤ Kp * ρ ^ N := by
      intro k hk u hu
      set rp : ℂ[X] := (Polynomial.C (edgePt v k u - ctr v p L k)⁻¹ * linP p t (ctr v p L k)) ^ N
      have hr : aeval A rp
          = ((edgePt v k u - ctr v p L k)⁻¹ • (B - ctr v p L k • (1 : H →L[ℂ] H))) ^ N := by
        simp only [rp, map_pow, map_mul, aeval_C, aeval_linP, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
        rfl
      rw [← hr]
      refine norm_aeval_le_polygon hδ hpol hd hA hp rp (fun j hj u' hu' => ?_)
      have h3 : 0 < ‖edgePt v k u - ctr v p L k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hc k hk u))
      simp only [rp, eval_pow, eval_mul, eval_C, eval_linP, norm_pow, norm_mul, norm_inv,
        smul_eq_mul, mul_one]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      rw [inv_mul_le_iff₀ h3]
      have h := hratio k hk u hu j hj u' hu'
      refine Eq.trans_le ?_ (h.trans_eq (mul_comm _ _))
      congr 2
    have core := norm_contour_sub_sum_le (𝔸 := H →L[ℂ] H) (v := v) (n := n) B (res B)
      (ctr v p L) (fun σ => conj (f.eval σ)) N (MF := M) (γ := Λ / δ) (β := Kp * ρ ^ N) hFc
      (fun k hk => continuousOn_res_edge hδ hd hB hk)
      (fun k hk u hu => Ring.inverse_mul_cancel _ (sep_isUnit hδ hd hB hk hu).1) hc hMc
      (fun k hk u hu => (sep_isUnit hδ hd hB hk hu).2.trans
        (div_le_div_of_nonneg_right (hΛ k hk) hδ.le)) hβop
    have hq : aeval A (approxPoly v n f p t L N) = (2 * Real.pi * Complex.I)⁻¹ •
        ∑ k ∈ range n, ∑ m ∈ range N, (∫ u in (0 : ℝ)..1, (v (k + 1) - v k) *
          (conj (f.eval (edgePt v k u)) * ((edgePt v k u - ctr v p L k) ^ (m + 1))⁻¹)) •
            (B - ctr v p L k • (1 : H →L[ℂ] H)) ^ m := by
      rw [aeval_approxPoly]
      rfl
    have step2 : ‖aeval A (approxPoly v n f p t L N) - (2 * Real.pi * Complex.I)⁻¹ •
        contour v n (fun σ => conj (f.eval σ) • res B σ)‖ ≤ C1 * ρ ^ N := by
      rw [hq, ← smul_sub, norm_smul, norm_two_pi_I_inv, norm_sub_rev]
      calc _ ≤ (2 * Real.pi)⁻¹ * (Lp * (M * (Λ / δ * (Kp * ρ ^ N)))) :=
            mul_le_mul_of_nonneg_left core (by positivity)
        _ = C1 * ρ ^ N := by simp only [C1]; ring
    have := norm_sub_le_norm_sub_add_norm_sub (aeval A (approxPoly v n f p t L N))
      ((2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (f.eval σ) • res B σ))
      ((2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (f.eval σ) • res A σ))
    nlinarith

end Approx

/-! ### The Crouzeix–Palencia theorem on convex polygons and for matrices -/

section Final

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Crouzeix–Palencia on a convex polygon.** If `W(A)` lies strictly inside a convex polygon
`Ω`, then `‖f(A)‖ ≤ (1 + √2) max_{∂Ω} |f|` for every polynomial `f`. -/
theorem norm_aeval_le_one_add_sqrt_two_polygon {A : H →L[ℂ] H} {p : ℂ} {δ : ℝ}
    (hP : ConvexPolygonData v n p δ) (hA : Sep A v n δ) (f : ℂ[X]) {M : ℝ}
    (hM : ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖f.eval (edgePt v k u)‖ ≤ M) :
    ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M := by
  obtain ⟨r, φ, hpol⟩ := hP.angular
  have hn := two_lt_of_angular hpol
  have hd := hP.distinct
  have hδ := hP.pos
  have hp := hP.center
  set S : Set ℂ[X] := {g | ∀ k < n, ∀ u ∈ Icc (0 : ℝ) 1, ‖g.eval (edgePt v k u)‖ ≤ 1}
  have hθ : ∀ g ∈ S, ‖aeval A g‖ ≤ 1 + Real.sqrt 2 := by
    intro g hg
    refine norm_aeval_le_of_approx A S (fun k _ u _ => by simp) ?_ ?_ ?_ hg
    · intro f1 hf1 f2 hf2 k hk u hu
      rw [eval_mul, norm_mul]
      exact (mul_le_mul (hf1 k hk u hu) (hf2 k hk u hu) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    · intro g hg
      refine ⟨(2 * Real.pi * Complex.I)⁻¹ • contour v n (fun σ => conj (g.eval σ) • res A σ),
        by simpa using norm_aeval_add_star_le hδ hpol hd hA hp g hg, fun ε hε => ?_⟩
      obtain ⟨q, hq1, hq2⟩ := exists_poly_approx hP hA g hg hε
      have hε1 : (0 : ℝ) < 1 + ε := by linarith
      refine ⟨Polynomial.C (((1 + ε : ℝ) : ℂ)⁻¹) * q, fun k hk u hu => ?_, ?_⟩
      · rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hε1.le, inv_mul_le_iff₀ hε1, mul_one]
        exact hq1 k hk u hu
      · have hc : ((1 + ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε1.ne'
        rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_smul, mul_inv_cancel₀ hc, one_smul, norm_sub_rev]
        exact hq2
    · exact ⟨_, fun g hg => (norm_aeval_le_polygon hδ hpol hd hA hp g hg).trans_eq (mul_one _)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M' := M + ε / (1 + Real.sqrt 2)
  have hc : 0 < 1 + Real.sqrt 2 := by positivity
  have hM' : 0 < M' := by positivity
  have hg : Polynomial.C ((M' : ℂ)⁻¹) * f ∈ S := by
    intro k hk u hu
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le,
      inv_mul_le_iff₀ hM', mul_one]
    exact (hM k hk u hu).trans (by simp only [M']; linarith [div_pos hε hc])
  have h := hθ _ hg
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le, inv_mul_le_iff₀ hM'] at h
  calc ‖aeval A f‖ ≤ M' * (1 + Real.sqrt 2) := h
    _ = (1 + Real.sqrt 2) * M + ε := by simp only [M']; field_simp

end Final

section Matrices

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange
  OperatorTheoryNotes.CrouzeixPalenciaTheorem

/-- **The Crouzeix–Palencia theorem for matrices**: for every complex square matrix `T` and every
polynomial `f`, `‖f(T)‖_{2→2} ≤ (1 + √2) sup_{W(T)} |f|`. -/
theorem crouzeixPalenciaBound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    CrouzeixPalenciaBound T := by
  intro f M hM x
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity.lpN]
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T
  have hop : ‖aeval A f‖ ≤ (1 + Real.sqrt 2) * M := by
    have hc : 0 < 1 + Real.sqrt 2 := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨v, n, p, δ, hP, hA, hf⟩ := exists_polygon_of_matrix T f M hM (div_pos hε hc)
    have := norm_aeval_le_one_add_sqrt_two_polygon hP hA f hf
    calc _ ≤ (1 + Real.sqrt 2) * (M + ε / (1 + Real.sqrt 2)) := this
      _ = (1 + Real.sqrt 2) * M + ε := by field_simp
  have hT : aeval A f = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (aeval T f) :=
    (aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv T f)
  rw [lpN_two_eq_norm, lpN_two_eq_norm, ← Matrix.toEuclideanCLM_toLp, ← hT]
  calc _ ≤ ‖aeval A f‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := le_opNorm _ _
    _ ≤ _ := by gcongr

end Matrices

end

end OperatorTheoryNotes.CrouzeixPalenciaGeneral
