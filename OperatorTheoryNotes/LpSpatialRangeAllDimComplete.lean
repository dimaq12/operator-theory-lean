import Mathlib
import OperatorTheoryNotes.LpAlgebraRangeAllDimComplete

/-!
# Finiteness of the spatial-numerical-range constant on `ℓ_p^n` for every `n`

Let `W(T) = {φ(T x) : ‖x‖ = 1, ‖φ‖ = 1, φ(x) = 1}` be the spatial numerical range
(`spatialNumericalRange`); for `p ≠ 2` it need not be convex. For `E = ℓ_p^n`, `1 < p < ∞`,
and every `n` we prove that there is `C > 0` with `‖f(T)‖ ≤ C · sup_{z ∈ W(T)} |f(z)|` for all
`T ∈ L(E)` and all polynomials `f` (`crouzeix_spatialRange_lp_finite_all_dim`). This is the
finiteness of the constant `C^W_{n,p}` considered by V. Müller and Y. Tomilov
(arXiv:2606.22693, §4.6). The constant comes from a compactness argument and is not explicit;
its growth in `n` is not addressed. The result holds for every finite-dimensional complex
normed space with a continuous selection of norming functionals
(`exists_spatialRange_bound_of_normingSelection`).

## Relation to `LpAlgebraRangeAllDimComplete`

The induction of `OperatorTheoryNotes.LpAlgebraRangeAllDimComplete` is repeated with the
hypothesis `|f| ≤ 1` on the selected numerical range `selRange Φ P S` instead of its convex
hull (`SpatialCoreBound`). Normalisation, restriction to invariant subspaces and the case of
two distinct limit eigenvalues need no convexity. The only change is the case of a single
limit eigenvalue `μ`, where a disc around `μ` must be shown to satisfy `|f_k| ≤ 1`:

* Step A (`eventually_near_circle_of_jordan`). If `S₀ - μ` is nonzero and nilpotent on
  `range P₀`, take a Jordan pair `S₀ u = μ u`, `S₀ v = μ v + u`, `‖u‖ = 1`
  (`exists_jordan_pair`). For `x = (u + ζ v)/‖u + ζ v‖` one has
  `Φ_x(S₀ x) - μ = ζ Φ_x(u)/‖u + ζ v‖` (`loopPt_eq_of_jordan`), so for small `|ζ| = t` the
  closed curve `θ ↦ Φ_x(S₀ x)`, `ζ = t e^{iθ}`, lies within `t/4` of the circle
  `μ + t e^{iθ}`. By compactness of the circle the corresponding curves for `(P_k, S_k)` lie in
  `selRange Φ P_k S_k` and within `t/2` of the circle for all large `k`.
* Step B (`norm_eval_le_of_near_circle`). If a continuous closed curve stays within `t/2` of
  the circle `μ + t e^{iθ}` and `|h| ≤ M` on it, then `|h| ≤ M` on `|z - μ| ≤ t/4`. The proof
  uses an inscribed polygon, an explicit primitive of `(h^N - h(z)^N)/(w - z)`, the principal
  logarithm on each edge (its imaginary parts add up to `2π`, `log_ratio_eq`), the mean value
  inequality (`norm_segment_le`) and `N`-th roots (`le_of_forall_pow_le_mul_pow`). No winding
  numbers, Jordan curve theorem or smoothing are needed.

Steps A and B give `eventually_norm_eval_le_of_jordan`, which replaces the convex-hull
argument in `false_of_tendsto_single_selRange`.
-/

open Complex Polynomial Metric Filter Topology Set
open scoped Real

namespace OperatorTheoryNotes.LpSpatialRangeAllDimComplete

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
open OperatorTheoryNotes.SmoothBanachAlgebraRangeFiniteness
open OperatorTheoryNotes.LpAlgebraRangeAllDimComplete

/-! ### A maximum principle for closed curves near a circle -/

theorem le_of_forall_pow_le_mul_pow {a b K : ℝ} (hb : 0 < b)
    (h : ∀ N : ℕ, a ^ N ≤ K * b ^ N) : a ≤ b := by
  by_contra hab
  push Not at hab
  have h1 : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop K).exists
  have h2 := h N
  rw [div_pow, lt_div_iff₀ (by positivity)] at hN
  linarith

theorem abs_arg_lt_pi_div_three {ρ : ℂ} (hρ : ‖ρ - 1‖ ≤ 3 / 4) : |arg ρ| < π / 3 := by
  have hsq : ‖ρ - 1‖ ^ 2 = (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h916 : (ρ.re - 1) ^ 2 + ρ.im ^ 2 ≤ 9 / 16 := by
    rw [← hsq]; nlinarith [norm_nonneg (ρ - 1)]
  have hre : 0 ≤ ρ.re := by nlinarith [sq_nonneg ρ.im]
  have hn : 0 < ‖ρ‖ := by
    by_contra hc
    have h0 : ‖ρ‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [h0] at hsq2
    nlinarith [sq_nonneg ρ.im]
  have hkey : |ρ.im / ‖ρ‖| ≤ 3 / 4 := by
    rw [abs_div, abs_norm, div_le_iff₀ hn]
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (4 * ρ.re - 7 / 4)]
  have hs3 : (3 : ℝ) / 4 < Real.sin (π / 3) := by
    rw [Real.sin_pi_div_three]
    have : (3 : ℝ) / 2 < √3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hpi : π / 3 ∈ Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [Real.pi_pos]
  rw [arg_of_re_nonneg hre, abs_lt]
  have hx := abs_le.mp hkey
  constructor
  · have h1 : Real.arcsin (-(ρ.im / ‖ρ‖)) < π / 3 := by
      rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ hpi]; linarith
    rw [Real.arcsin_neg] at h1; linarith
  · rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ hpi]; linarith

theorem log_ratio_eq {ρ ρ' e e' : ℂ} {α : ℝ} (hα0 : 0 < α) (hα : α ≤ π / 3) (he : e ≠ 0)
    (he' : e' = e * exp (α * I)) (hρ : ‖ρ - 1‖ ≤ 3 / 4) (hρ' : ‖ρ' - 1‖ ≤ 3 / 4) :
    log (ρ' * e' / (ρ * e)) = α * I + log ρ' - log ρ ∧ ρ' * e' / (ρ * e) ∈ slitPlane := by
  have hne : ∀ x : ℂ, ‖x - 1‖ ≤ 3 / 4 → x ≠ 0 := by
    rintro x hx rfl
    simp at hx; norm_num at hx
  have h0 := hne ρ hρ
  have h0' := hne ρ' hρ'
  set L : ℂ := α * I + log ρ' - log ρ with hL
  have hexp : exp L = ρ' * e' / (ρ * e) := by
    rw [hL, exp_sub, exp_add, exp_log h0, exp_log h0', he']
    field_simp
  have hIm : L.im = α + arg ρ' - arg ρ := by
    simp [hL, log_im]
  have ha := abs_lt.mp (abs_arg_lt_pi_div_three hρ)
  have ha' := abs_lt.mp (abs_arg_lt_pi_div_three hρ')
  have hlt : L.im < π := by rw [hIm]; linarith
  have hgt : -π < L.im := by rw [hIm]; linarith
  have hlog : log (exp L) = L := log_exp hgt hlt.le
  refine ⟨by rw [← hexp, hlog], ?_⟩
  rw [← hexp, mem_slitPlane_iff_arg]
  refine ⟨?_, exp_ne_zero _⟩
  rw [← log_im, hlog]
  exact hlt.ne

/-- A primitive of a polynomial function. -/
noncomputable def polyPrim (q : ℂ[X]) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (w ^ (i + 1) / ((i : ℂ) + 1))

theorem hasDerivAt_polyPrim (q : ℂ[X]) (w : ℂ) : HasDerivAt (polyPrim q) (q.eval w) w := by
  have h : ∀ i ∈ Finset.range (q.natDegree + 1), HasDerivAt
      (fun w : ℂ => q.coeff i * (w ^ (i + 1) / ((i : ℂ) + 1))) (q.coeff i * w ^ i) w := by
    intro i _
    have hi : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have := ((hasDerivAt_pow (i + 1) w).div_const ((i : ℂ) + 1)).const_mul (q.coeff i)
    convert this using 1
    push_cast
    field_simp
  rw [eval_eq_sum_range]
  have := HasDerivAt.fun_sum h
  exact this

theorem one_add_mul_sub_one_mem_slitPlane {r : ℂ} (hr : r ∈ slitPlane) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : 1 + (s : ℂ) * (r - 1) ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hr ⊢
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, one_im, zero_mul,
    sub_zero, add_im, mul_im, zero_add]
  rcases hr with h | h
  · left
    rcases le_total r.re 1 with h1 | h1
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h1)]
  · rcases hs0.lt_or_eq with hs | hs
    · right; simpa using mul_ne_zero hs.ne' h
    · left; rw [← hs]; norm_num

/-- One edge of a polygon: the mean value inequality applied to a primitive of
`g(w)/(w - z)` along the segment `[a, b]`. -/
theorem norm_segment_le {g q : ℂ[X]} {z a b : ℂ}
    (hq : ∀ w, (w - z) * q.eval w = g.eval w - g.eval z) (haz : a ≠ z)
    (hr : (b - z) / (a - z) ∈ slitPlane) {B d : ℝ} (hd : 0 < d)
    (hdist : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → d ≤ ‖a + (s : ℂ) * (b - a) - z‖)
    (hB : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖g.eval (a + (s : ℂ) * (b - a))‖ ≤ B) :
    ‖polyPrim q b - polyPrim q a + g.eval z * log ((b - z) / (a - z))‖ ≤ ‖b - a‖ * B / d := by
  set r := (b - z) / (a - z) with hrdef
  set c := g.eval z with hc
  have haz' : a - z ≠ 0 := sub_ne_zero.mpr haz
  let Ψ : ℂ → ℂ := fun σ => polyPrim q (a + σ * (b - a)) + c * log (1 + σ * (r - 1))
  have hderiv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → HasDerivAt (fun y : ℝ => Ψ y)
      (q.eval (a + (s : ℂ) * (b - a)) * (b - a) + c * ((r - 1) / (1 + (s : ℂ) * (r - 1)))) s := by
    intro s hs0 hs1
    apply HasDerivAt.comp_ofReal
    have h1 : HasDerivAt (fun σ : ℂ => a + σ * (b - a)) (b - a) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (b - a)).const_add a
    have h2 : HasDerivAt (fun σ : ℂ => 1 + σ * (r - 1)) (r - 1) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (r - 1)).const_add 1
    have h3 := (hasDerivAt_polyPrim q (a + (s : ℂ) * (b - a))).comp (s : ℂ) h1
    have h4 := (h2.clog (one_add_mul_sub_one_mem_slitPlane hr hs0 hs1)).const_mul c
    exact h3.add h4
  have hval : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      q.eval (a + (s : ℂ) * (b - a)) * (b - a) + c * ((r - 1) / (1 + (s : ℂ) * (r - 1)))
        = (b - a) * g.eval (a + (s : ℂ) * (b - a)) / (a + (s : ℂ) * (b - a) - z) := by
    intro s hs0 hs1
    have hℓ : a + (s : ℂ) * (b - a) - z ≠ 0 := by
      intro h0; have := hdist s hs0 hs1; rw [h0, norm_zero] at this; linarith
    have h1 : 1 + (s : ℂ) * (r - 1) = (a + (s : ℂ) * (b - a) - z) / (a - z) := by
      rw [hrdef]; field_simp; ring
    have h2 : r - 1 = (b - a) / (a - z) := by rw [hrdef]; field_simp; ring
    rw [h1, h2, eq_div_iff hℓ]
    have hq' := hq (a + (s : ℂ) * (b - a))
    field_simp
    linear_combination (b - a) * hq'
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 le_rfl zero_le_one)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun y : ℝ => Ψ y)
    (C := ‖b - a‖ * B / d) (fun s hs => (hderiv s hs.1 hs.2).hasDerivWithinAt)
    (fun s hs => by
      rw [hval s hs.1 hs.2.le, norm_div, norm_mul]
      gcongr
      · exact hB s hs.1 hs.2.le
      · exact hdist s hs.1 hs.2.le)
  have e1 : Ψ ((1 : ℝ) : ℂ) = polyPrim q b + c * log r := by
    simp only [Ψ, ofReal_one, one_mul, add_sub_cancel]
  have e0 : Ψ ((0 : ℝ) : ℂ) = polyPrim q a := by
    simp [Ψ]
  simp only [e1, e0] at hmvt
  convert hmvt using 2
  ring

/-- **Maximum principle for a loop close to a circle.** Let `γ` be a continuous closed curve
(`γ(2π) = γ(0)`) with `|γ(θ) - (μ + t e^{iθ})| ≤ t/2` for all `θ`. If a polynomial satisfies
`|h| ≤ M` on the curve, then `|h| ≤ M` on the closed disc `|z - μ| ≤ t/4`.
Proof: an inscribed polygon, an exact primitive of `(h^N - h(z)^N)/(w - z)`, the principal
logarithm along each edge (the total change of argument is `2π`), the mean value inequality on
each edge, and `N`-th roots. -/
theorem norm_eval_le_of_near_circle {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hper : γ (2 * π) = γ 0) {μ : ℂ} {t : ℝ} (ht : 0 < t)
    (hnear : ∀ θ : ℝ, ‖γ θ - (μ + t * exp (θ * I))‖ ≤ t / 2) (h : ℂ[X]) {M : ℝ}
    (hM : ∀ θ : ℝ, ‖h.eval (γ θ)‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall μ (t / 4)) :
    ‖h.eval z‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hzμ : ‖z - μ‖ ≤ t / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huh := (isCompact_closedBall μ (2 * t)).uniformContinuousOn_of_continuous
    (Polynomial.continuous h).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huh
  obtain ⟨η₁, hη₁, hη₁h⟩ := huh ε hε
  set η := min (η₁ / 2) (t / 8) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < η₁ := (min_le_left _ _).trans_lt (by linarith)
  have hη2 : η ≤ t / 8 := min_le_right _ _
  have hγu := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).uniformContinuousOn_of_continuous
    hγ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hγu
  obtain ⟨δ, hδ, hδγ⟩ := hγu η hηpos
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * π / δ)
  set n : ℕ := m + 7 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hn7 : (7 : ℝ) ≤ n := by simp [hn]
  have hnδ : 2 * π / n < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hm
    have : (m : ℝ) ≤ n := by simp [hn]
    nlinarith
  set α : ℝ := 2 * π / n with hα
  have hα0 : 0 < α := by positivity
  have hα3 : α ≤ π / 3 := by
    rw [hα, div_le_iff₀ hnpos]; nlinarith [Real.pi_pos]
  set θ : ℕ → ℝ := fun j => 2 * π * j / n with hθ
  set w : ℕ → ℂ := fun j => γ (θ j) with hw
  set e : ℕ → ℂ := fun j => (t : ℂ) * exp ((θ j : ℂ) * I) with he
  have hen : ∀ j, ‖e j‖ = t := fun j => by
    rw [he, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ht.le,
      mul_one]
  have he0 : ∀ j, e j ≠ 0 := fun j h0 => by
    have := hen j; rw [h0, norm_zero] at this; linarith
  have hθsucc : ∀ j, θ (j + 1) = θ j + α := fun j => by
    simp only [hθ, hα]; push_cast; field_simp
  have hesucc : ∀ j, e (j + 1) = e j * exp (α * I) := fun j => by
    simp only [he, hθsucc]; push_cast; rw [add_mul, exp_add]; ring
  have hθmem : ∀ j ≤ n, θ j ∈ Icc 0 (2 * π) := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    rw [hθ, div_le_iff₀ hnpos]
    nlinarith [Real.pi_pos]
  have hstep : ∀ j < n, ‖w (j + 1) - w j‖ < η := by
    intro j hj
    have := hδγ (θ (j + 1)) (hθmem _ hj) (θ j) (hθmem _ hj.le) (by
      rw [hθsucc, Real.dist_eq, add_sub_cancel_left, abs_of_pos hα0]; exact hnδ)
    rwa [dist_eq_norm] at this
  have hwe : ∀ j, ‖w j - (μ + e j)‖ ≤ t / 2 := fun j => hnear (θ j)
  have hwz : ∀ j, t / 4 ≤ ‖w j - z‖ := by
    intro j
    have h1 : e j = (w j - z) - (w j - (μ + e j)) - (μ - z) := by ring
    have h2 := hen j
    rw [h1] at h2
    have h3 := norm_sub_le ((w j - z) - (w j - (μ + e j))) (μ - z)
    have h4 := norm_sub_le (w j - z) (w j - (μ + e j))
    rw [norm_sub_rev] at hzμ
    linarith [hwe j]
  have hwμ : ∀ j, ‖w j - μ‖ ≤ 3 * t / 2 := by
    intro j
    have h1 : w j - μ = (w j - (μ + e j)) + e j := by ring
    rw [h1]
    linarith [norm_add_le (w j - (μ + e j)) (e j), hwe j, hen j]
  set ρ : ℕ → ℂ := fun j => (w j - z) / e j with hρ
  have hρ1 : ∀ j, ‖ρ j - 1‖ ≤ 3 / 4 := by
    intro j
    have h1 : ρ j - 1 = ((w j - (μ + e j)) + (μ - z)) / e j := by
      simp only [hρ]; field_simp [he0 j]; ring
    rw [h1, norm_div, hen j, div_le_iff₀ ht]
    have := norm_add_le (w j - (μ + e j)) (μ - z)
    rw [norm_sub_rev μ z] at this
    linarith [hwe j]
  have hratio : ∀ j, (w (j + 1) - z) / (w j - z) = ρ (j + 1) * e (j + 1) / (ρ j * e j) := by
    intro j
    simp only [hρ]
    field_simp [he0 j, he0 (j + 1)]
  have hlog : ∀ j, log ((w (j + 1) - z) / (w j - z)) = α * I + log (ρ (j + 1)) - log (ρ j) ∧
      (w (j + 1) - z) / (w j - z) ∈ slitPlane := by
    intro j
    rw [hratio]
    exact log_ratio_eq hα0 hα3 (he0 j) (hesucc j) (hρ1 j) (hρ1 (j + 1))
  have hθn : θ n = 2 * π := by
    simp only [hθ]; field_simp
  have hθ0 : θ 0 = 0 := by simp [hθ]
  have hwn : w n = w 0 := by simp only [hw, hθn, hθ0, hper]
  have hen' : e n = e 0 := by
    simp only [he, hθn, hθ0, ofReal_zero, zero_mul, exp_zero]
    push_cast
    rw [exp_two_pi_mul_I]
  have hρn : ρ n = ρ 0 := by simp only [hρ, hwn, hen']
  have hbound : ∀ N : ℕ, ‖h.eval z‖ ^ N ≤ (n * η / (t / 8) / (2 * π)) * (M + ε) ^ N := by
    intro N
    set g : ℂ[X] := h ^ N with hg
    set q : ℂ[X] := (g - C (g.eval z)) /ₘ (X - C z) with hqdef
    have hq : ∀ v, (v - z) * q.eval v = g.eval v - g.eval z := by
      intro v
      have h1 := (mul_divByMonic_eq_iff_isRoot (a := z) (p := g - C (g.eval z))).mpr
        (by simp [IsRoot])
      have h2 := congrArg (eval v) h1
      simpa [hqdef] using h2
    have hseg : ∀ j < n, ‖polyPrim q (w (j + 1)) - polyPrim q (w j)
        + g.eval z * log ((w (j + 1) - z) / (w j - z))‖ ≤ η * (M + ε) ^ N / (t / 8) := by
      intro j hj
      have hdist : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          t / 8 ≤ ‖w j + (s : ℂ) * (w (j + 1) - w j) - z‖ := by
        intro s hs0 hs1
        have h1 : ‖(s : ℂ) * (w (j + 1) - w j)‖ ≤ η := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
          nlinarith [hstep j hj, norm_nonneg (w (j + 1) - w j)]
        have h2 : w j - z = (w j + (s : ℂ) * (w (j + 1) - w j) - z)
            - (s : ℂ) * (w (j + 1) - w j) := by ring
        have h3 := norm_sub_le (w j + (s : ℂ) * (w (j + 1) - w j) - z)
          ((s : ℂ) * (w (j + 1) - w j))
        rw [← h2] at h3
        linarith [hwz j]
      have hB : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          ‖g.eval (w j + (s : ℂ) * (w (j + 1) - w j))‖ ≤ (M + ε) ^ N := by
        intro s hs0 hs1
        have h1 : ‖(s : ℂ) * (w (j + 1) - w j)‖ ≤ η := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
          nlinarith [hstep j hj, norm_nonneg (w (j + 1) - w j)]
        have hm1 : w j ∈ closedBall μ (2 * t) := by
          rw [mem_closedBall, dist_eq_norm]; linarith [hwμ j]
        have hm2 : w j + (s : ℂ) * (w (j + 1) - w j) ∈ closedBall μ (2 * t) := by
          rw [mem_closedBall, dist_eq_norm]
          have := norm_add_le (w j - μ) ((s : ℂ) * (w (j + 1) - w j))
          rw [show w j - μ + (s : ℂ) * (w (j + 1) - w j)
            = w j + (s : ℂ) * (w (j + 1) - w j) - μ by ring] at this
          linarith [hwμ j]
        have hd := hη₁h _ hm2 _ hm1 (by
          rw [dist_eq_norm, add_sub_cancel_left]; linarith)
        rw [dist_eq_norm] at hd
        have hh : ‖h.eval (w j + (s : ℂ) * (w (j + 1) - w j))‖ ≤ M + ε := by
          have := norm_le_insert' (h.eval (w j + (s : ℂ) * (w (j + 1) - w j))) (h.eval (w j))
          linarith [hM (θ j)]
        rw [hg, eval_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hh N
      refine (norm_segment_le hq ?_ (hlog j).2 (by positivity) hdist hB).trans ?_
      · intro h0; have := hwz j; rw [h0, sub_self, norm_zero] at this; linarith
      · gcongr
        exact (hstep j hj).le
    have hsum : ∑ j ∈ Finset.range n, (polyPrim q (w (j + 1)) - polyPrim q (w j)
        + g.eval z * log ((w (j + 1) - z) / (w j - z))) = g.eval z * (2 * π * I) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j => polyPrim q (w j)), hwn,
        sub_self, zero_add, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_congr rfl (fun j _ => (hlog j).1)]
      have : ∑ j ∈ Finset.range n, ((α : ℂ) * I + log (ρ (j + 1)) - log (ρ j))
          = ∑ j ∈ Finset.range n, ((α : ℂ) * I)
            + ∑ j ∈ Finset.range n, (log (ρ (j + 1)) - log (ρ j)) := by
        rw [← Finset.sum_add_distrib]; congr 1; ext j; ring
      rw [this, Finset.sum_range_sub (fun j => log (ρ j)), hρn, sub_self, add_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hα]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      push_cast
      field_simp
    have hnorm : ‖g.eval z‖ * (2 * π) ≤ n * (η * (M + ε) ^ N / (t / 8)) := by
      have h1 : ‖g.eval z * (2 * π * I)‖ = ‖g.eval z‖ * (2 * π) := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [← h1, ← hsum]
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range n) => hseg j (Finset.mem_range.mp hj))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact this
    rw [hg, eval_pow, norm_pow] at hnorm
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    calc ‖h.eval z‖ ^ N = ‖h.eval z‖ ^ N * (2 * π) / (2 * π) := by field_simp
      _ ≤ n * (η * (M + ε) ^ N / (t / 8)) / (2 * π) := by gcongr
      _ = n * η / (t / 8) / (2 * π) * (M + ε) ^ N := by ring
  exact le_of_forall_pow_le_mul_pow (by positivity) hbound

/-! ### Selected numerical range: loops and the induction without convex hulls -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### A loop in the selected numerical range around a defective eigenvalue -/

/-- The normalised vector `x / ‖x‖`. -/
noncomputable def unitVec (x : E) : E := ((‖x‖ : ℂ))⁻¹ • x

theorem norm_unitVec {x : E} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unitVec_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : unitVec x = x := by
  simp [unitVec, hx]

/-- The point `Φ_x(S x)` with `x = (P u + ζ P v)/‖P u + ζ P v‖`. -/
noncomputable def loopPt (Φ : E → StrongDual ℂ E) (u v : E) (P S : E →L[ℂ] E) (ζ : ℂ) : ℂ :=
  Φ (unitVec (P u + ζ • P v)) (S (unitVec (P u + ζ • P v)))

theorem continuousAt_loopPt {Φ : E → StrongDual ℂ E} (hΦ : Continuous Φ) (u v : E)
    {q₀ : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ} (h0 : q₀.1.1 u + q₀.2 • q₀.1.1 v ≠ 0) :
    ContinuousAt (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => loopPt Φ u v q.1.1 q.1.2 q.2)
      q₀ := by
  have hP : Continuous (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hx : Continuous (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => q.1.1 u + q.2 • q.1.1 v) :=
    (hP.clm_apply continuous_const).add (continuous_snd.smul (hP.clm_apply continuous_const))
  have hn : ((‖q₀.1.1 u + q₀.2 • q₀.1.1 v‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr h0
  have hinv : ContinuousAt
      (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => ((‖q.1.1 u + q.2 • q.1.1 v‖ : ℂ))⁻¹) q₀ :=
    ((Complex.continuous_ofReal.comp (continuous_norm.comp hx)).continuousAt).inv₀ hn
  have hy : ContinuousAt
      (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => unitVec (q.1.1 u + q.2 • q.1.1 v)) q₀ :=
    hinv.smul hx.continuousAt
  have hS : ContinuousAt (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => q.1.2) q₀ :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hΦy : ContinuousAt
      (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => Φ (unitVec (q.1.1 u + q.2 • q.1.1 v))) q₀ :=
    hΦ.continuousAt.comp hy
  exact hΦy.clm_apply (hS.clm_apply hy)

theorem loopPt_mem_selRange {Φ : E → StrongDual ℂ E} {u v : E} {P S : E →L[ℂ] E} {ζ : ℂ}
    (hP : P * P = P) (h0 : P u + ζ • P v ≠ 0) : loopPt Φ u v P S ζ ∈ selRange Φ P S := by
  refine ⟨unitVec (P u + ζ • P v), ?_, norm_unitVec h0, rfl⟩
  rw [unitVec, map_smul, map_add, map_smul, ← clm_mul_apply, ← clm_mul_apply P P v, hP]

/-- On a Jordan pair `S u = μ u`, `S v = μ v + u`:
`loopPt - μ = ζ Φ_x(u) / ‖u + ζ v‖`. -/
theorem loopPt_eq_of_jordan {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) {u v : E}
    {P S : E →L[ℂ] E} {μ ζ : ℂ} (hPu : P u = u) (hPv : P v = v) (hSu : S u = μ • u)
    (hSv : S v = μ • v + u) (h0 : u + ζ • v ≠ 0) :
    loopPt Φ u v P S ζ
      = μ + ζ * (Φ (unitVec (u + ζ • v)) u * ((‖u + ζ • v‖ : ℂ))⁻¹) := by
  have hSx : S (unitVec (u + ζ • v))
      = μ • unitVec (u + ζ • v) + (((‖u + ζ • v‖ : ℂ))⁻¹ * ζ) • u := by
    simp only [unitVec, map_smul, map_add, hSu, hSv, smul_add, smul_smul]
    module
  rw [loopPt, hPu, hPv, hSx, map_add, map_smul, map_smul,
    hΦ.apply_self _ (norm_unitVec h0), smul_eq_mul, smul_eq_mul]
  ring

theorem exists_radius_of_jordan {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    {u v : E} (hu : ‖u‖ = 1) {P₀ S₀ : E →L[ℂ] E} {μ : ℂ} (hPu : P₀ u = u) (hPv : P₀ v = v)
    (hSu : S₀ u = μ • u) (hSv : S₀ v = μ • v + u) :
    ∃ t > 0, ∀ ζ : ℂ, ‖ζ‖ = t →
      P₀ u + ζ • P₀ v ≠ 0 ∧ ‖loopPt Φ u v P₀ S₀ ζ - (μ + ζ)‖ ≤ t / 4 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set g : ℂ → ℂ := fun ζ => Φ (unitVec (u + ζ • v)) u * ((‖u + ζ • v‖ : ℂ))⁻¹ with hg
  have hx : Continuous (fun ζ : ℂ => u + ζ • v) := continuous_const.add (continuous_id.smul
    continuous_const)
  have hgc : ContinuousAt g 0 := by
    have hn : ((‖u + (0 : ℂ) • v‖ : ℝ) : ℂ) ≠ 0 := by simp [hu]
    have hinv : ContinuousAt (fun ζ : ℂ => ((‖u + ζ • v‖ : ℂ))⁻¹) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_norm.comp hx)).continuousAt).inv₀ hn
    have hy : ContinuousAt (fun ζ : ℂ => unitVec (u + ζ • v)) 0 := hinv.smul hx.continuousAt
    exact ((hΦ.continuous.continuousAt.comp hy).clm_apply continuousAt_const).mul hinv
  have hg0 : g 0 = 1 := by
    simp only [hg, zero_smul, add_zero, unitVec_of_norm_eq_one hu, hu, ofReal_one, inv_one,
      mul_one]
    exact hΦ.apply_self u hu
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hgc (1 / 4) (by norm_num)
  set t : ℝ := min (δ / 2) (1 / (2 * (‖v‖ + 1))) with ht
  have htpos : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨t, htpos, fun ζ hζ => ?_⟩
  have hζv : ‖ζ • v‖ < 1 := by
    rw [norm_smul, hζ]
    have h1 : t ≤ 1 / (2 * (‖v‖ + 1)) := min_le_right _ _
    have h2 : t * ‖v‖ ≤ 1 / (2 * (‖v‖ + 1)) * ‖v‖ := by gcongr
    have h3 : 1 / (2 * (‖v‖ + 1)) * ‖v‖ < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith [norm_nonneg v]
    linarith
  have h0 : u + ζ • v ≠ 0 := by
    intro h
    have : u = -(ζ • v) := eq_neg_of_add_eq_zero_left h
    rw [this, norm_neg] at hu
    linarith
  refine ⟨by rwa [hPu, hPv], ?_⟩
  rw [loopPt_eq_of_jordan hΦ hPu hPv hSu hSv h0]
  have hgz : ‖g ζ - 1‖ < 1 / 4 := by
    have := hδg (x := ζ) (by rw [dist_zero_right, hζ]; linarith [min_le_left (δ / 2) (1 / (2 * (‖v‖ + 1)))])
    rwa [hg0, dist_eq_norm] at this
  have heq : μ + ζ * (Φ (unitVec (u + ζ • v)) u * ((‖u + ζ • v‖ : ℂ))⁻¹) - (μ + ζ)
      = ζ * (g ζ - 1) := by simp only [hg]; ring
  rw [heq, norm_mul, hζ]
  nlinarith [norm_nonneg (g ζ - 1)]

/-- **Step A.** Along `P_k → P₀`, `S_k → S₀`, for a Jordan pair of `S₀` there is `t > 0` such
that for all large `k` the closed curve `θ ↦ loopPt (P_k) (S_k) (t e^{iθ})` lies in the
selected numerical range of `S_k` and within `t/2` of the circle `μ + t e^{iθ}`. -/
theorem eventually_near_circle_of_jordan {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    {u v : E} (hu : ‖u‖ = 1) {P₀ S₀ : E →L[ℂ] E} {μ : ℂ} (hPu : P₀ u = u) (hPv : P₀ v = v)
    (hSu : S₀ u = μ • u) (hSv : S₀ v = μ • v + u) {P S : ℕ → E →L[ℂ] E}
    (hP : Tendsto P atTop (𝓝 P₀)) (hS : Tendsto S atTop (𝓝 S₀)) :
    ∃ t > 0, ∀ᶠ k in atTop, ∀ ζ : ℂ, ‖ζ‖ = t →
      P k u + ζ • P k v ≠ 0 ∧ ‖loopPt Φ u v (P k) (S k) ζ - (μ + ζ)‖ < t / 2 := by
  obtain ⟨t, ht, hlim⟩ := exists_radius_of_jordan hΦ hu hPu hPv hSu hSv
  refine ⟨t, ht, ?_⟩
  have hK : IsCompact (sphere (0 : ℂ) t) := isCompact_sphere 0 t
  have hloc : ∀ ζ₀ ∈ sphere (0 : ℂ) t, ∀ᶠ q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ in
      𝓝 ((P₀, S₀), ζ₀), q.1.1 u + q.2 • q.1.1 v ≠ 0 ∧
        ‖loopPt Φ u v q.1.1 q.1.2 q.2 - (μ + q.2)‖ < t / 2 := by
    intro ζ₀ hζ₀
    rw [mem_sphere_zero_iff_norm] at hζ₀
    obtain ⟨h0, hle⟩ := hlim ζ₀ hζ₀
    have hP' : Continuous (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => q.1.1) :=
      continuous_fst.comp continuous_fst
    have hx : Continuous
        (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ => q.1.1 u + q.2 • q.1.1 v) :=
      (hP'.clm_apply continuous_const).add (continuous_snd.smul (hP'.clm_apply continuous_const))
    have hne := hx.continuousAt.eventually_ne (x := ((P₀, S₀), ζ₀)) h0
    have hc : ContinuousAt (fun q : ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ =>
        ‖loopPt Φ u v q.1.1 q.1.2 q.2 - (μ + q.2)‖) ((P₀, S₀), ζ₀) :=
      ((continuousAt_loopPt hΦ.continuous u v (q₀ := ((P₀, S₀), ζ₀)) h0).sub
        (continuousAt_const.add continuous_snd.continuousAt)).norm
    have hlt := hc.eventually_lt (g := fun _ => t / 2) continuousAt_const
      (show _ < t / 2 by linarith)
    exact hne.and hlt
  have hall := hK.eventually_forall_of_forall_eventually (x₀ := (P₀, S₀))
    (P := fun PS ζ => PS.1 u + ζ • PS.1 v ≠ 0 ∧
      ‖loopPt Φ u v PS.1 PS.2 ζ - (μ + ζ)‖ < t / 2) hloc
  filter_upwards [(hP.prodMk_nhds hS).eventually hall] with k hk ζ hζ
  exact hk ζ (by rw [mem_sphere_zero_iff_norm]; exact hζ)

/-- **Steps A and B.** For a Jordan pair of the limit operator there is a fixed disc around
`μ` on which every polynomial bounded by `1` on the selected numerical range of `S_k` is
bounded by `1`, for all large `k`. No convexity is used. -/
theorem eventually_norm_eval_le_of_jordan {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    {u v : E} (hu : ‖u‖ = 1) {P₀ S₀ : E →L[ℂ] E} {μ : ℂ} (hPu : P₀ u = u) (hPv : P₀ v = v)
    (hSu : S₀ u = μ • u) (hSv : S₀ v = μ • v + u) {P S : ℕ → E →L[ℂ] E}
    (hPi : ∀ k, P k * P k = P k) (hP : Tendsto P atTop (𝓝 P₀)) (hS : Tendsto S atTop (𝓝 S₀)) :
    ∃ r > 0, ∀ᶠ k in atTop, ∀ f : ℂ[X], (∀ z ∈ selRange Φ (P k) (S k), ‖f.eval z‖ ≤ 1) →
      ∀ z ∈ closedBall μ r, ‖f.eval z‖ ≤ 1 := by
  obtain ⟨t, ht, hev⟩ := eventually_near_circle_of_jordan hΦ hu hPu hPv hSu hSv hP hS
  refine ⟨t / 4, by positivity, ?_⟩
  filter_upwards [hev] with k hk f hf z hz
  have hnorm : ∀ θ : ℝ, ‖(t : ℂ) * exp (θ * I)‖ = t := fun θ => by
    rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_one]
  set γ : ℝ → ℂ := fun θ => loopPt Φ u v (P k) (S k) ((t : ℂ) * exp (θ * I)) with hγ
  have hγc : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hin : Continuous (fun θ : ℝ => (((P k, S k), (t : ℂ) * exp (θ * I)) :
        ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ)) := by fun_prop
    have hc := continuousAt_loopPt hΦ.continuous u v
      (q₀ := ((P k, S k), (t : ℂ) * exp (θ * I))) (hk _ (hnorm θ)).1
    exact hc.comp (f := fun θ : ℝ => (((P k, S k), (t : ℂ) * exp (θ * I)) :
        ((E →L[ℂ] E) × (E →L[ℂ] E)) × ℂ)) (x := θ) hin.continuousAt
  have hper : γ (2 * π) = γ 0 := by
    simp only [hγ, ofReal_zero, zero_mul, exp_zero]
    push_cast
    rw [exp_two_pi_mul_I]
  exact norm_eval_le_of_near_circle hγc hper ht (fun θ => (hk _ (hnorm θ)).2.le) f
    (fun θ => hf _ (loopPt_mem_selRange (hPi k) (hk _ (hnorm θ)).1)) hz

/-- A nonzero nilpotent operator has a vector `y` with `B y ≠ 0` and `B² y = 0`. -/
theorem exists_apply_ne_zero_apply_apply_eq_zero {B : E →L[ℂ] E} (hB : B ≠ 0) {d : ℕ}
    (hd : B ^ d = 0) : ∃ y, B y ≠ 0 ∧ B (B y) = 0 := by
  by_contra H
  push Not at H
  have key : ∀ m : ℕ, ∀ y, B y ≠ 0 → (B ^ (m + 1)) y ≠ 0 := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      rw [pow_succ, clm_mul_apply]
      exact ih _ (H y hy)
  obtain ⟨y, hy⟩ : ∃ y, B y ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (ContinuousLinearMap.ext h)
  rcases d with _ | m
  · apply hy
    have : B = B * 1 := (mul_one B).symm
    rw [this, ← pow_zero B, hd, mul_zero, zero_apply]
  · exact key m y hy (by rw [hd, zero_apply])

/-- A Jordan pair `u, v ∈ range P₀` with `‖u‖ = 1`, `S₀ u = μ u`, `S₀ v = μ v + u`, when
`S₀ - μ` is nilpotent but nonzero on `range P₀`. -/
theorem exists_jordan_pair {P₀ S₀ : E →L[ℂ] E} (hP0i : ∀ x, P₀ (P₀ x) = P₀ x)
    (hP0S : ∀ x, P₀ (S₀ x) = S₀ x) {d : ℕ} (hd : 0 < d) {μ : ℂ}
    (hpow0 : (S₀ - μ • (1 : E →L[ℂ] E)) ^ d * P₀ = 0)
    (hA1 : ¬ (S₀ - μ • (1 : E →L[ℂ] E)) * P₀ = 0) :
    ∃ u v : E, ‖u‖ = 1 ∧ P₀ u = u ∧ P₀ v = v ∧ S₀ u = μ • u ∧ S₀ v = μ • v + u := by
  set A := S₀ - μ • (1 : E →L[ℂ] E) with hA
  set B := A * P₀ with hBdef
  have hBd : B ^ d = 0 := by
    ext x
    have hd' : d = (d - 1) + 1 := by omega
    rw [zero_apply, hd', hBdef, pow_succ_apply_eq hP0i hP0S μ (d - 1) x, ← hd', ← clm_mul_apply,
      hpow0, zero_apply]
  obtain ⟨y, hy, hyy⟩ := exists_apply_ne_zero_apply_apply_eq_zero hA1 hBd
  have hfix : ∀ x, P₀ x = x → P₀ (A x) = A x := fun x hx => by
    simp [hA, hP0S, hx]
  have hBy : P₀ (B y) = B y := hfix _ (hP0i y)
  have hAB : A (B y) = 0 := by
    have : B (B y) = A (B y) := by rw [hBdef, clm_mul_apply, hBy]
    rw [← this, hyy]
  set c : ℂ := ((‖B y‖ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast norm_ne_zero_iff.mpr hy
  refine ⟨unitVec (B y), c⁻¹ • P₀ y, norm_unitVec hy, ?_, ?_, ?_, ?_⟩
  · rw [unitVec, map_smul, hBy]
  · rw [map_smul, hP0i]
  · have : A (unitVec (B y)) = 0 := by rw [unitVec, map_smul, hAB, smul_zero]
    simpa [hA, sub_eq_zero] using this
  · have h1 : A (c⁻¹ • P₀ y) = unitVec (B y) := by
      rw [map_smul, unitVec, ← hc]; rfl
    have h2 : A (c⁻¹ • P₀ y) = S₀ (c⁻¹ • P₀ y) - μ • (c⁻¹ • P₀ y) := by
      show (S₀ - μ • (1 : E →L[ℂ] E)) (c⁻¹ • P₀ y) = _
      rw [sub_apply, smul_apply, one_apply_eq_self]
    rw [← h1, h2]
    abel

/-! ### The induction statement without convex hulls -/

/-- `SpatialCoreBound Φ κ d`: a uniform polynomial bound for all pairs `(P, S)` such that
`∏_{i < d} (S - λ_i)` vanishes on `range P`, in terms of the selected numerical range itself
(no convex hull). -/
def SpatialCoreBound (Φ : E → StrongDual ℂ E) (κ : ℝ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P S : E →L[ℂ] E) (lam : Fin d → ℂ), IsConfig κ P S →
    (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
    ∀ f : ℂ[X], (∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1) →
    ∀ y, P y = y → ‖aeval S f y‖ ≤ C * ‖y‖


/-- Restriction to the invariant subspace `range P ∩ ker g(S)` and use of the bound for
degree `d'`. -/
theorem norm_aeval_apply_le_of_restrict_selRange {Φ : E → StrongDual ℂ E} {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d' : ℕ} {C : ℝ}
    (hcore : ∀ (P S : E →L[ℂ] E) (lam : Fin d' → ℂ), IsConfig κ P S →
      (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
      ∀ f : ℂ[X], (∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1) →
      ∀ y, P y = y → ‖aeval S f y‖ ≤ C * ‖y‖)
    {P S : E →L[ℂ] E} (hc : IsConfig κ P S) (lam : Fin d' → ℂ) {f : ℂ[X]}
    (hf : ∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1) {y : E} (hy : P y = y)
    (hg : aeval S (rootPoly Finset.univ lam) y = 0) : ‖aeval S f y‖ ≤ C * ‖y‖ := by
  set g := rootPoly Finset.univ lam with hgdef
  let K1 : Submodule ℂ E := LinearMap.ker ((P - 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) ⊓
    LinearMap.ker ((aeval S g : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hK1 : ∀ z, z ∈ K1 ↔ P z = z ∧ aeval S g z = 0 := by
    intro z; simp [K1, sub_eq_zero]
  obtain ⟨P1, hP1i, hP1n, hP1m, hP1f⟩ := hκ K1
  have hcomm : ∀ z, aeval S g (S z) = S (aeval S g z) := by
    intro z
    have h := congrArg (fun T : E →L[ℂ] E => T z)
      (show aeval S (g * X) = aeval S (X * g) by rw [mul_comm])
    simpa only [map_mul, aeval_X, clm_mul_apply] using h
  have hSK1 : ∀ z ∈ K1, S z ∈ K1 := by
    intro z hz
    rw [hK1] at hz ⊢
    exact ⟨hc.left_apply z, by rw [hcomm, hz.2, map_zero]⟩
  have hP1K : ∀ z, P1 z = z ↔ z ∈ K1 := by
    intro z
    exact ⟨fun h => h ▸ hP1m z, hP1f z⟩
  let S1 : E →L[ℂ] E := S * P1
  have hS1K : ∀ z ∈ K1, S1 z = S z := fun z hz => by
    show S (P1 z) = S z
    rw [hP1f z hz]
  have hc1 : IsConfig κ P1 S1 := by
    refine ⟨hP1i, hP1n, ?_, ?_⟩
    · show S * P1 * P1 = S * P1
      rw [mul_assoc, hP1i]
    · ext z
      show P1 (S (P1 z)) = S (P1 z)
      exact hP1f _ (hSK1 _ (hP1m z))
  have hS1inv : ∀ z, z ∈ K1 → S1 z ∈ K1 := fun z hz => by rw [hS1K z hz]; exact hSK1 z hz
  have hagree : ∀ (h : ℂ[X]) z, z ∈ K1 → aeval S1 h z = aeval S h z := fun h z hz =>
    aeval_apply_eq_of_eqOn (p := fun v => v ∈ K1) hS1inv hS1K h hz
  have hann1 : ∀ z, P1 z = z → aeval S1 g z = 0 := by
    intro z hz
    have hzK := (hP1K z).mp hz
    rw [hagree g z hzK]
    exact ((hK1 z).mp hzK).2
  have hsub : selRange Φ P1 S1 ⊆ selRange Φ P S := by
    rintro _ ⟨w, hw, hw1, rfl⟩
    have hwK := (hP1K w).mp hw
    exact ⟨w, ((hK1 w).mp hwK).1, hw1, by rw [hS1K w hwK]⟩
  have hf1 : ∀ z ∈ selRange Φ P1 S1, ‖f.eval z‖ ≤ 1 :=
    fun z hz => hf z (hsub hz)
  have hyK : y ∈ K1 := (hK1 y).mpr ⟨hy, hg⟩
  have := hcore P1 S1 lam hc1 hann1 f hf1 y ((hP1K y).mpr hyK)
  rwa [hagree f y hyK] at this

/-! ### Normalisation of a violating configuration -/

theorem exists_normalized_selRange {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) {κ : ℝ}
    {m : ℕ} {C0 : ℝ}
    (h0 : ∀ (P S : E →L[ℂ] E) (lam : Fin m → ℂ), IsConfig κ P S →
      (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
      ∀ f : ℂ[X], (∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1) →
      ∀ y, P y = y → ‖aeval S f y‖ ≤ C0 * ‖y‖)
    {Cst : ℝ} (hC1 : 1 ≤ Cst) (hC0 : C0 ≤ Cst)
    {P S : E →L[ℂ] E} {lam : Fin (m + 1) → ℂ} (hc : IsConfig κ P S)
    (hann : ∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0)
    {f : ℂ[X]} (hf : ∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1)
    {y : E} (hy : P y = y) (hviol : Cst * ‖y‖ < ‖aeval S f y‖) :
    ∃ (S' : E →L[ℂ] E) (lam' : Fin (m + 1) → ℂ) (f' : ℂ[X]) (y' : E),
      IsConfig κ P S' ∧ ‖S'‖ = 1 ∧ (∀ i, ‖lam' i‖ ≤ 1) ∧
      (∀ z, P z = z → aeval S' (rootPoly Finset.univ lam') z = 0) ∧
      (∀ z ∈ selRange Φ P S', ‖f'.eval z‖ ≤ 1) ∧
      P y' = y' ∧ ‖y'‖ = 1 ∧ Φ y' (S' y') = 0 ∧ Cst < ‖aeval S' f' y'‖ := by
  classical
  have hPP := hc.idem_apply
  have hPS := hc.left_apply
  -- a unit vector
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hviol
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨y1, hy1n, hPy1, hviol1⟩ : ∃ y1 : E, ‖y1‖ = 1 ∧ P y1 = y1 ∧ Cst < ‖aeval S f y1‖ := by
    refine ⟨((‖y‖ : ℂ)⁻¹) • y, ?_, by rw [map_smul, hy], ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hyn.ne']
    · rw [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
        lt_inv_mul_iff₀ hyn, mul_comm]
      exact hviol
  -- every `λ_i` is an eigenvalue on `range P`
  have heig : ∀ i, ∃ z : E, P z = z ∧ z ≠ 0 ∧ S z = lam i • z := by
    intro i
    by_contra hne
    push Not at hne
    have hsplit : rootPoly Finset.univ lam = (X - C (lam i)) *
        rootPoly Finset.univ (fun j : Fin m => lam (i.succAbove j)) := by
      simp only [rootPoly]
      exact Fin.prod_univ_succAbove _ i
    have hann' : ∀ z, P z = z →
        aeval S (rootPoly Finset.univ (fun j : Fin m => lam (i.succAbove j))) z = 0 := by
      intro z hz
      have hw := hc.aeval_fix (rootPoly Finset.univ (fun j : Fin m => lam (i.succAbove j))) hz
      have h1 := hann z hz
      rw [hsplit, aeval_X_sub_C_mul_apply] at h1
      by_contra hw0
      exact hne _ hw hw0 (sub_eq_zero.mp h1)
    have := h0 P S _ hc hann' f hf y1 hPy1
    rw [hy1n, mul_one] at this
    linarith
  -- the base point
  set a : ℂ := Φ y1 (S y1) with ha
  have haW : a ∈ selRange Φ P S := ⟨y1, hPy1, hy1n, rfl⟩
  set s : ℝ := ‖(S - a • (1 : E →L[ℂ] E)) * P‖ with hs
  have hs0 : s ≠ 0 := by
    intro hs0
    have hzero : (S - a • (1 : E →L[ℂ] E)) * P = 0 := norm_eq_zero.mp hs0
    have hSK : ∀ z, P z = z → S z = (a • (1 : E →L[ℂ] E)) z := by
      intro z hz
      have := congrArg (fun T : E →L[ℂ] E => T z) hzero
      simp only [clm_mul_apply, hz, sub_apply, zero_apply] at this
      exact sub_eq_zero.mp this
    have hev : aeval S f y1 = f.eval a • y1 := by
      rw [aeval_apply_eq_of_eqOn (p := fun v => P v = v) (fun v _ => hPS v) hSK f hPy1,
        ← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval,
        Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rw [hev, norm_smul, hy1n, mul_one] at hviol1
    have := hf a haW
    linarith
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  obtain ⟨S', hS'def⟩ : ∃ S' : E →L[ℂ] E,
      S' = (s : ℂ)⁻¹ • ((S - a • (1 : E →L[ℂ] E)) * P) := ⟨_, rfl⟩
  have hS'apply : ∀ z, S' z = (s : ℂ)⁻¹ • (S (P z) - a • P z) := fun z => by
    rw [hS'def]; simp
  have hS'K : ∀ z, P z = z → S' z = (s : ℂ)⁻¹ • (S z - a • z) := fun z hz => by
    rw [hS'apply, hz]
  have hSeq : ∀ z, P z = z → S z = ((s : ℂ) • S' + a • (1 : E →L[ℂ] E)) z := by
    intro z hz
    rw [add_apply, smul_apply, hS'K z hz, smul_smul, mul_inv_cancel₀ hsc, one_smul,
      smul_apply, one_apply_eq_self]
    abel
  have hcomp : ∀ (h : ℂ[X]) z, P z = z →
      aeval S h z = aeval S' (h.comp (C (s : ℂ) * X + C a)) z := by
    intro h z hz
    rw [← aeval_smul_add_smul_one]
    exact aeval_apply_eq_of_eqOn (p := fun v => P v = v) (fun v _ => hPS v) hSeq h hz
  have hc' : IsConfig κ P S' := by
    refine ⟨hc.idem, hc.norm_le, ?_, ?_⟩
    · ext z
      rw [clm_mul_apply, hS'apply, hS'apply, hPP]
    · ext z
      rw [clm_mul_apply, hS'apply, map_smul, map_sub, map_smul, hPS, hPP]
  have hS'n : ‖S'‖ = 1 := by
    rw [hS'def, norm_smul, norm_inv, Complex.norm_of_nonneg hspos.le, ← hs,
      inv_mul_cancel₀ hs0]
  set lam' : Fin (m + 1) → ℂ := fun i => (s : ℂ)⁻¹ * (lam i - a) with hlam'
  have hpoly : (rootPoly Finset.univ lam).comp (C (s : ℂ) * X + C a)
      = C ((s : ℂ) ^ (m + 1)) * rootPoly Finset.univ lam' := by
    simp only [rootPoly, prod_comp, sub_comp, X_comp, C_comp]
    have hfac : ∀ i, C (s : ℂ) * X + C a - C (lam i) = C (s : ℂ) * (X - C (lam' i)) := by
      intro i
      rw [hlam', mul_sub, ← C_mul, mul_inv_cancel_left₀ hsc, C_sub]
      ring
    simp only [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_pow]
  refine ⟨S', lam', f.comp (C (s : ℂ) * X + C a), y1, hc', hS'n, ?_, ?_, ?_, hPy1, hy1n,
    ?_, ?_⟩
  · intro i
    obtain ⟨z, hz, hz0, hSz⟩ := heig i
    have hS'z : S' z = lam' i • z := by
      rw [hS'K z hz, hSz, ← sub_smul, smul_smul]
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1 : ‖lam' i‖ * ‖z‖ ≤ 1 * ‖z‖ := by
      rw [← norm_smul, ← hS'z, ← hS'n]
      exact S'.le_opNorm z
    exact le_of_mul_le_mul_right h1 hzn
  · intro z hz
    have h1 := hann z hz
    rw [hcomp _ z hz, hpoly, map_mul, aeval_C, clm_mul_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at h1
    exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hsc)
  · have hmap : ∀ z ∈ selRange Φ P S', (s : ℂ) * z + a ∈ selRange Φ P S := by
      rintro _ ⟨w, hw, hw1, rfl⟩
      refine ⟨w, hw, hw1, ?_⟩
      rw [hSeq w hw, add_apply, smul_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
        map_smul, hΦ.apply_self w hw1, smul_eq_mul, smul_eq_mul, mul_one]
    intro z hz
    have := hf _ (hmap z hz)
    simpa [eval_comp] using this
  · rw [hS'K y1 hPy1, map_smul, map_sub, map_smul, hΦ.apply_self y1 hy1n, ← ha]
    simp
  · rw [← hcomp f y1 hPy1]
    exact hviol1


/-! ### The limit analysis -/

/-- Limit case with a single eigenvalue `μ`: contradiction. -/
theorem false_of_tendsto_single_selRange {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) {κ : ℝ}
    {d : ℕ} (hd : 0 < d) (P S : ℕ → E →L[ℂ] E) (f : ℕ → ℂ[X]) (y : ℕ → E)
    (hc : ∀ k, IsConfig κ (P k) (S k)) (hS1 : ∀ k, ‖S k‖ = 1)
    (hf : ∀ k, ∀ z ∈ selRange Φ (P k) (S k), ‖(f k).eval z‖ ≤ 1)
    (hPy : ∀ k, P k (y k) = y k) (hy1 : ∀ k, ‖y k‖ = 1)
    (hbig : ∀ k : ℕ, (k : ℝ) < ‖aeval (S k) (f k) (y k)‖)
    {P₀ S₀ : E →L[ℂ] E} {y₀ : E} (hP : Tendsto P atTop (𝓝 P₀)) (hS : Tendsto S atTop (𝓝 S₀))
    (hP0i : ∀ x, P₀ (P₀ x) = P₀ x) (hP0S : ∀ x, P₀ (S₀ x) = S₀ x) (hS0P : S₀ * P₀ = S₀)
    (hS0n : ‖S₀‖ = 1) (hPy0 : P₀ y₀ = y₀) (hy0n : ‖y₀‖ = 1) (hΦy0 : Φ y₀ (S₀ y₀) = 0)
    {μ : ℂ} (hpow0 : (S₀ - μ • (1 : E →L[ℂ] E)) ^ d * P₀ = 0) : False := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hc 0).norm_le
  by_cases hA1 : (S₀ - μ • (1 : E →L[ℂ] E)) * P₀ = 0
  · have hSy : S₀ y₀ = μ • y₀ := by
      have := congrArg (fun T : E →L[ℂ] E => T y₀) hA1
      simp only [clm_mul_apply, hPy0, sub_apply, smul_apply, one_apply_eq_self,
        zero_apply] at this
      exact sub_eq_zero.mp this
    have hμ : μ = 0 := by
      rw [hSy, map_smul, hΦ.apply_self y₀ hy0n, smul_eq_mul, mul_one] at hΦy0
      exact hΦy0
    rw [hμ, zero_smul, sub_zero, hS0P] at hA1
    rw [hA1, norm_zero] at hS0n
    exact zero_ne_one hS0n
  obtain ⟨u, v, hu, hPu, hPv, hSu, hSv⟩ := exists_jordan_pair hP0i hP0S hd hpow0 hA1
  obtain ⟨r, hr, hdisc0⟩ := eventually_norm_eval_le_of_jordan hΦ hu hPu hPv hSu hSv
    (fun k => (hc k).idem) hP hS
  set ρ : ℝ := 2 * r with hρ
  have hρpos : 0 < ρ := by positivity
  have hdisc : ∀ᶠ k in atTop, ∀ z ∈ closedBall μ (ρ / 2), ‖(f k).eval z‖ ≤ 1 := by
    filter_upwards [hdisc0] with k hk z hz
    exact hk (f k) (hf k) z (by rwa [hρ, show 2 * r / 2 = r by ring] at hz)
  set N : ℕ → E →L[ℂ] E := fun k => (S k - μ • (1 : E →L[ℂ] E)) * P k with hN
  have hNt : Tendsto N atTop (𝓝 ((S₀ - μ • (1 : E →L[ℂ] E)) * P₀)) :=
    (hS.sub tendsto_const_nhds).mul hP
  have hN0d : ((S₀ - μ • (1 : E →L[ℂ] E)) * P₀) ^ d = 0 := by
    ext x
    have hd' : d = (d - 1) + 1 := by omega
    rw [zero_apply, hd', pow_succ_apply_eq hP0i hP0S μ (d - 1) x, ← hd', ← clm_mul_apply, hpow0,
      zero_apply]
  have hNdt : Tendsto (fun k => N k ^ d) atTop (𝓝 0) := by
    have := ((continuous_pow d).tendsto _).comp hNt
    rw [hN0d] at this
    exact this
  have hsmall : ∀ᶠ k in atTop, ‖N k ^ d‖ ≤ (ρ / 4) ^ d := by
    have := hNdt.norm
    rw [norm_zero] at this
    exact this.eventually (Iic_mem_nhds (by positivity))
  have hNb : ∀ k, ‖N k‖ ≤ (1 + ‖μ‖) * κ := by
    intro k
    have h1 : ‖S k - μ • (1 : E →L[ℂ] E)‖ ≤ 1 + ‖μ‖ := by
      calc ‖S k - μ • (1 : E →L[ℂ] E)‖ ≤ ‖S k‖ + ‖μ • (1 : E →L[ℂ] E)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖μ‖ := by
          rw [hS1 k]
          gcongr
          calc ‖μ • (1 : E →L[ℂ] E)‖ ≤ ‖μ‖ * ‖(1 : E →L[ℂ] E)‖ := ContinuousLinearMap.opNorm_smul_le _ _
            _ ≤ ‖μ‖ * 1 := by gcongr; exact norm_one_clm_le
            _ = ‖μ‖ := mul_one _
    calc ‖N k‖ ≤ ‖S k - μ • (1 : E →L[ℂ] E)‖ * ‖P k‖ := norm_mul_le _ _
      _ ≤ (1 + ‖μ‖) * κ := by
        gcongr
        exact (hc k).norm_le
  set L : ℝ := max 1 ((1 + ‖μ‖) * κ / (ρ / 4)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hNL : ∀ k, ‖N k‖ ≤ L * ((ρ / 2) / 2) := by
    intro k
    have h1 : (1 + ‖μ‖) * κ = (1 + ‖μ‖) * κ / (ρ / 4) * (ρ / 4) := by field_simp
    calc ‖N k‖ ≤ (1 + ‖μ‖) * κ := hNb k
      _ = (1 + ‖μ‖) * κ / (ρ / 4) * (ρ / 4) := h1
      _ ≤ L * (ρ / 4) := by gcongr; exact le_max_right _ _
      _ = L * ((ρ / 2) / 2) := by ring
  have hbound : ∀ᶠ k in atTop, ‖aeval (S k) (f k) (y k)‖ ≤ 2 * L ^ d := by
    filter_upwards [hdisc, hsmall] with k hk1 hk2
    have hcoef : ∀ j, ‖(taylor μ (f k)).coeff j‖ ≤ 1 / (ρ / 2) ^ j :=
      norm_taylor_coeff_le (by positivity)
        (fun z hz => hk1 z (sphere_subset_closedBall hz))
    have hN' : ‖N k ^ d‖ ≤ ((ρ / 2) / 2) ^ d := by
      have : (ρ / 2) / 2 = ρ / 4 := by ring
      rw [this]; exact hk2
    have hmain := norm_aeval_le_of_coeff_le hd (by positivity : 0 < ρ / 2) hL1 (hNL k) hN' _ hcoef
    have heq : aeval (S k) (f k) (y k) = aeval (N k) (taylor μ (f k)) (y k) := by
      rw [taylor_apply, aeval_comp]
      have : aeval (N k) (X + C μ) = N k + μ • (1 : E →L[ℂ] E) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [this]
      refine aeval_apply_eq_of_eqOn (p := fun v => P k v = v)
        (fun v _ => (hc k).left_apply v) ?_ (f k) (hPy k)
      intro v hv
      simp only [hN, add_apply, clm_mul_apply, hv, sub_apply, smul_apply, one_apply_eq_self,
        sub_add_cancel]
    rw [heq]
    calc ‖aeval (N k) (taylor μ (f k)) (y k)‖ ≤ ‖aeval (N k) (taylor μ (f k))‖ * ‖y k‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * L ^ d * 1 := by rw [hy1 k]; gcongr
      _ = 2 * L ^ d := mul_one _
  obtain ⟨k, hk1, hk2⟩ := (hbound.and (eventually_ge_atTop ⌈2 * L ^ d⌉₊)).exists
  have h1 := hbig k
  have h2 : (⌈2 * L ^ d⌉₊ : ℝ) ≤ k := by exact_mod_cast hk2
  linarith [Nat.le_ceil (2 * L ^ d)]


/-- Limit case with at least two distinct eigenvalues: splitting along a coprime factorisation
and the bounds for smaller degrees give a contradiction. -/
theorem false_of_tendsto_split_selRange [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E} {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d : ℕ} (ih : ∀ d' < d, SpatialCoreBound Φ κ d')
    (P S : ℕ → E →L[ℂ] E) (lam : ℕ → Fin d → ℂ) (f : ℕ → ℂ[X]) (y : ℕ → E)
    (hc : ∀ k, IsConfig κ (P k) (S k))
    (hann : ∀ k z, P k z = z → aeval (S k) (rootPoly Finset.univ (lam k)) z = 0)
    (hf : ∀ k, ∀ z ∈ selRange Φ (P k) (S k), ‖(f k).eval z‖ ≤ 1)
    (hPy : ∀ k, P k (y k) = y k) (hy1 : ∀ k, ‖y k‖ = 1)
    (hbig : ∀ k : ℕ, (k : ℝ) < ‖aeval (S k) (f k) (y k)‖)
    {S₀ : E →L[ℂ] E} {lam₀ : Fin d → ℂ} {y₀ : E} (hS : Tendsto S atTop (𝓝 S₀))
    (hl : Tendsto lam atTop (𝓝 lam₀)) (hy : Tendsto y atTop (𝓝 y₀))
    {i0 i1 : Fin d} (hne : lam₀ i1 ≠ lam₀ i0) : False := by
  classical
  set I1 := Finset.univ.filter (fun i => lam₀ i = lam₀ i0) with hI1
  set I2 := Finset.univ.filter (fun i => ¬ lam₀ i = lam₀ i0) with hI2
  have hcard : I1.card + I2.card = d := by
    rw [hI1, hI2, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h1pos : 0 < I1.card := Finset.card_pos.mpr ⟨i0, by simp [hI1]⟩
  have h2pos : 0 < I2.card := Finset.card_pos.mpr ⟨i1, by simp [hI2, hne]⟩
  obtain ⟨C1, hC1, hcore1⟩ := ih I1.card (by omega)
  obtain ⟨C2, hC2, hcore2⟩ := ih I2.card (by omega)
  have hb1 : ∀ k z, P k z = z → aeval (S k) (rootPoly I1 (lam k)) z = 0 →
      ‖aeval (S k) (f k) z‖ ≤ C1 * ‖z‖ := by
    intro k z hz hg
    obtain ⟨lam1, hlam1⟩ := exists_fin_rootPoly I1 (lam k) rfl
    exact norm_aeval_apply_le_of_restrict_selRange hκ hcore1 (hc k) lam1 (hf k) hz (by rw [hlam1]; exact hg)
  have hb2 : ∀ k z, P k z = z → aeval (S k) (rootPoly I2 (lam k)) z = 0 →
      ‖aeval (S k) (f k) z‖ ≤ C2 * ‖z‖ := by
    intro k z hz hg
    obtain ⟨lam2, hlam2⟩ := exists_fin_rootPoly I2 (lam k) rfl
    exact norm_aeval_apply_le_of_restrict_selRange hκ hcore2 (hc k) lam2 (hf k) hz (by rw [hlam2]; exact hg)
  have hlamt : ∀ i, Tendsto (fun k => lam k i) atTop (𝓝 (lam₀ i)) :=
    fun i => ((continuous_apply i).tendsto _).comp hl
  have hpair : ∀ i j : Fin d, ∀ᶠ k in atTop, lam₀ i ≠ lam₀ j → lam k i ≠ lam k j := by
    intro i j
    by_cases hij : lam₀ i = lam₀ j
    · exact Eventually.of_forall fun k h => absurd hij h
    · filter_upwards [((hlamt i).sub (hlamt j)).eventually_ne (sub_ne_zero.mpr hij)] with k hk _
      exact sub_ne_zero.mp hk
  have hsep : ∀ᶠ k in atTop, ∀ i ∈ I1, ∀ j ∈ I2, lam k i ≠ lam k j := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hpair i)] with k hk
    intro i hi j hj
    rw [hI1, Finset.mem_filter] at hi
    rw [hI2, Finset.mem_filter] at hj
    exact hk i j (by rw [hi.2]; exact fun h => hj.2 h.symm)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hsep
  have hsplit : ∀ k, rootPoly Finset.univ (lam k) = rootPoly I1 (lam k) * rootPoly I2 (lam k) := by
    intro k
    simp only [rootPoly, hI1, hI2]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
  have hdec : ∀ k, ∃ y1 : E, N0 ≤ k → (P k y1 = y1 ∧ P k (y k - y1) = y k - y1 ∧
      aeval (S k) (rootPoly I1 (lam k)) y1 = 0 ∧
      aeval (S k) (rootPoly I2 (lam k)) (y k - y1) = 0) := by
    intro k
    by_cases hk : N0 ≤ k
    · obtain ⟨u, v, huv⟩ := isCoprime_rootPoly I1 I2 (lam k) (hN0 k hk)
      have hsum : aeval (S k) (u * rootPoly I1 (lam k)) (y k)
          + aeval (S k) (v * rootPoly I2 (lam k)) (y k) = y k := by
        rw [← add_apply, ← map_add, huv, map_one, one_apply_eq_self]
      have hrest : y k - aeval (S k) (v * rootPoly I2 (lam k)) (y k)
          = aeval (S k) (u * rootPoly I1 (lam k)) (y k) :=
        (eq_sub_of_add_eq hsum).symm
      refine ⟨aeval (S k) (v * rootPoly I2 (lam k)) (y k), fun _ =>
        ⟨(hc k).aeval_fix _ (hPy k), ?_, ?_, ?_⟩⟩
      · rw [hrest]; exact (hc k).aeval_fix _ (hPy k)
      · rw [← aeval_mul_comm_apply,
          show rootPoly I1 (lam k) * (v * rootPoly I2 (lam k))
            = v * rootPoly Finset.univ (lam k) by rw [hsplit]; ring,
          aeval_mul_comm_apply, hann k _ (hPy k), map_zero]
      · rw [hrest, ← aeval_mul_comm_apply,
          show rootPoly I2 (lam k) * (u * rootPoly I1 (lam k))
            = u * rootPoly Finset.univ (lam k) by rw [hsplit]; ring,
          aeval_mul_comm_apply, hann k _ (hPy k), map_zero]
    · exact ⟨0, fun h => absurd h hk⟩
  choose Y1 hY1 using hdec
  have hbnd : ∀ k, N0 ≤ k →
      ‖aeval (S k) (f k) (y k)‖ ≤ C1 * ‖Y1 k‖ + C2 * (1 + ‖Y1 k‖) := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hY1 k hk
    have hsplit' : aeval (S k) (f k) (y k)
        = aeval (S k) (f k) (Y1 k) + aeval (S k) (f k) (y k - Y1 k) := by
      rw [← map_add]; congr 1; abel
    have hn : ‖y k - Y1 k‖ ≤ 1 + ‖Y1 k‖ := by
      have := norm_sub_le (y k) (Y1 k)
      rwa [hy1 k] at this
    rw [hsplit']
    calc _ ≤ ‖aeval (S k) (f k) (Y1 k)‖ + ‖aeval (S k) (f k) (y k - Y1 k)‖ := norm_add_le _ _
      _ ≤ C1 * ‖Y1 k‖ + C2 * ‖y k - Y1 k‖ := add_le_add (hb1 k _ h1 h3) (hb2 k _ h2 h4)
      _ ≤ C1 * ‖Y1 k‖ + C2 * (1 + ‖Y1 k‖) := by gcongr
  -- second extraction
  set t : ℕ → ℝ := fun k => 1 / (1 + ‖Y1 k‖) with ht
  set w : ℕ → E := fun k => ((t k : ℝ) : ℂ) • Y1 k with hw
  have htpos : ∀ k, 0 < t k := fun k => by simp only [ht]; positivity
  have hwn : ∀ k, ‖w k‖ = 1 - t k := by
    intro k
    have h0 : (0 : ℝ) ≤ 1 / (1 + ‖Y1 k‖) := by positivity
    simp only [hw, ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
    field_simp
    ring
  have hmem2 : ∀ k, (w k, t k) ∈ closedBall (0 : E) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro k
    refine ⟨?_, (htpos k).le, ?_⟩
    · rw [mem_closedBall, dist_zero_right, hwn]; linarith [htpos k]
    · simp only [ht]
      rw [div_le_one (by positivity)]
      linarith [norm_nonneg (Y1 k)]
  obtain ⟨⟨w₀, t₀⟩, ⟨-, ht0, -⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc).tendsto_subseq hmem2
  have hwt : Tendsto (fun m => w (φ m)) atTop (𝓝 w₀) := (continuous_fst.tendsto _).comp hlim
  have htt : Tendsto (fun m => t (φ m)) atTop (𝓝 t₀) := (continuous_snd.tendsto _).comp hlim
  rcases ht0.lt_or_eq with ht0pos | ht00
  · have hev : ∀ᶠ m in atTop, t₀ / 2 < t (φ m) := htt.eventually (lt_mem_nhds (by linarith))
    set Bd : ℝ := C1 * (2 / t₀) + C2 * (1 + 2 / t₀) with hBd
    obtain ⟨m, hm1, hm2⟩ := (hev.and (eventually_ge_atTop (max N0 ⌈Bd⌉₊))).exists
    have hφm : m ≤ φ m := hφ.id_le m
    have hY : ‖Y1 (φ m)‖ ≤ 2 / t₀ := by
      have h := hm1
      simp only [ht] at h
      rw [lt_div_iff₀ (by positivity)] at h
      rw [le_div_iff₀ ht0pos]
      nlinarith [norm_nonneg (Y1 (φ m))]
    have hb := hbnd (φ m) (le_trans (le_max_left _ _) (hm2.trans hφm))
    have hb' : ‖aeval (S (φ m)) (f (φ m)) (y (φ m))‖ ≤ Bd := by
      refine hb.trans ?_
      rw [hBd]
      gcongr
    have hceil : Bd ≤ (φ m : ℝ) := by
      have h1 : Bd ≤ (⌈Bd⌉₊ : ℝ) := Nat.le_ceil Bd
      have h2 : ⌈Bd⌉₊ ≤ φ m := le_trans (le_max_right _ _) (hm2.trans hφm)
      have h3 : (⌈Bd⌉₊ : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast h2
      linarith
    have := hbig (φ m)
    linarith
  · have ht0z : t₀ = 0 := by simpa using ht00.symm
    have hwn0 : ‖w₀‖ = 1 := by
      have h1 : Tendsto (fun m => ‖w (φ m)‖) atTop (𝓝 ‖w₀‖) := hwt.norm
      have h2 : Tendsto (fun m => ‖w (φ m)‖) atTop (𝓝 (1 - t₀)) := by
        simp only [hwn]
        exact tendsto_const_nhds.sub htt
      rw [ht0z, sub_zero] at h2
      exact tendsto_nhds_unique h1 h2
    have hS' : Tendsto (fun m => S (φ m)) atTop (𝓝 S₀) := hS.comp hφ.tendsto_atTop
    have hl' : Tendsto (fun m => lam (φ m)) atTop (𝓝 lam₀) := hl.comp hφ.tendsto_atTop
    have hy' : Tendsto (fun m => y (φ m)) atTop (𝓝 y₀) := hy.comp hφ.tendsto_atTop
    have hg1 : aeval S₀ (rootPoly I1 lam₀) w₀ = 0 := by
      have hT := tendsto_clm_apply (tendsto_aeval_rootPoly I1 hS' hl') hwt
      refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop N0] with m hm
      obtain ⟨-, -, h3, -⟩ := hY1 (φ m) (hm.trans (hφ.id_le m))
      simp only [hw, map_smul, h3, smul_zero]
    have hg2 : aeval S₀ (rootPoly I2 lam₀) w₀ = 0 := by
      have hc' : Tendsto (fun m => ((t (φ m) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp htt
        rw [ht0z, Complex.ofReal_zero] at this
        exact this
      have harg : Tendsto (fun m => ((t (φ m) : ℝ) : ℂ) • y (φ m) - w (φ m)) atTop
          (𝓝 (-w₀)) := by
        have := (hc'.smul hy').sub hwt
        simpa using this
      have hT := tendsto_clm_apply (tendsto_aeval_rootPoly I2 hS' hl') harg
      have h0 : aeval S₀ (rootPoly I2 lam₀) (-w₀) = 0 := by
        refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop N0] with m hm
        obtain ⟨-, -, -, h4⟩ := hY1 (φ m) (hm.trans (hφ.id_le m))
        have e : ((t (φ m) : ℝ) : ℂ) • y (φ m) - w (φ m)
            = ((t (φ m) : ℝ) : ℂ) • (y (φ m) - Y1 (φ m)) := by
          simp only [hw, smul_sub]
        rw [e, map_smul, h4, smul_zero]
      rwa [map_neg, neg_eq_zero] at h0
    have hcop : IsCoprime (rootPoly I1 lam₀) (rootPoly I2 lam₀) := by
      apply isCoprime_rootPoly
      intro i hi j hj
      rw [hI1, Finset.mem_filter] at hi
      rw [hI2, Finset.mem_filter] at hj
      rw [hi.2]
      exact fun h => hj.2 h.symm
    have := eq_zero_of_isCoprime hcop hg1 hg2
    rw [this, norm_zero] at hwn0
    exact zero_ne_one hwn0


/-! ### The induction on the degree -/

theorem spatialCoreBound_of_lt [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d : ℕ} (ih : ∀ d' < d, SpatialCoreBound Φ κ d') : SpatialCoreBound Φ κ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, le_rfl, fun P S lam _ hann f _ y hy => ?_⟩
    have hy0 : y = 0 := by simpa [rootPoly] using hann y hy
    simp [hy0]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C0, hC0, h0⟩ := ih m (by omega)
  by_contra hcon
  have hviol : ∀ k : ℕ, ∃ (P S : E →L[ℂ] E) (lam : Fin (m + 1) → ℂ) (f : ℂ[X]) (y : E),
      IsConfig κ P S ∧ ‖S‖ = 1 ∧ (∀ i, ‖lam i‖ ≤ 1) ∧
      (∀ z, P z = z → aeval S (rootPoly Finset.univ lam) z = 0) ∧
      (∀ z ∈ selRange Φ P S, ‖f.eval z‖ ≤ 1) ∧
      P y = y ∧ ‖y‖ = 1 ∧ Φ y (S y) = 0 ∧ (k : ℝ) < ‖aeval S f y‖ := by
    intro k
    have h := hcon
    unfold SpatialCoreBound at h
    push Not at h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨P, S, lam, hc, hann, f, hf, y, hy, hlt⟩ := h ((k : ℝ) + max 1 C0) (by positivity)
    obtain ⟨S', lam', f', y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_normalized_selRange hΦ h0 (Cst := (k : ℝ) + max 1 C0)
        (by linarith [le_max_left 1 C0]) (by linarith [le_max_right 1 C0]) hc hann hf hy hlt
    exact ⟨P, S', lam', f', y', h1, h2, h3, h4, h5, h6, h7, h8,
      by linarith [le_max_left 1 C0]⟩
  choose P S lam f y hc hS1 hlam hann hf hPy hy1 hΦ0 hbig using hviol
  have hmem : ∀ k, (P k, S k, lam k, y k) ∈ closedBall (0 : E →L[ℂ] E) κ ×ˢ
      (closedBall (0 : E →L[ℂ] E) 1 ×ˢ (closedBall (0 : Fin (m + 1) → ℂ) 1 ×ˢ
        closedBall (0 : E) 1)) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]; exact (hc k).norm_le
    · rw [mem_closedBall, dist_zero_right, hS1 k]
    · rw [mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hlam k)
    · rw [mem_closedBall, dist_zero_right, hy1 k]
  have hcpt := (isCompact_closedBall (0 : E →L[ℂ] E) κ).prod
    ((isCompact_closedBall (0 : E →L[ℂ] E) 1).prod
      ((isCompact_closedBall (0 : Fin (m + 1) → ℂ) 1).prod (isCompact_closedBall (0 : E) 1)))
  obtain ⟨⟨P₀, S₀, lam₀, y₀⟩, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hmem
  have hP : Tendsto (fun k => P (φ k)) atTop (𝓝 P₀) := (continuous_fst.tendsto _).comp hlim
  have hS : Tendsto (fun k => S (φ k)) atTop (𝓝 S₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hl : Tendsto (fun k => lam (φ k)) atTop (𝓝 lam₀) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hy : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have hbig' : ∀ k : ℕ, (k : ℝ) < ‖aeval (S (φ k)) (f (φ k)) (y (φ k))‖ := fun k =>
    lt_of_le_of_lt (by exact_mod_cast hφ.id_le k) (hbig (φ k))
  have hP0i : P₀ * P₀ = P₀ :=
    tendsto_nhds_unique ((hP.mul hP).congr fun k => (hc (φ k)).idem) hP
  have hS0P : S₀ * P₀ = S₀ :=
    tendsto_nhds_unique ((hS.mul hP).congr fun k => (hc (φ k)).right) hS
  have hP0S : P₀ * S₀ = S₀ :=
    tendsto_nhds_unique ((hP.mul hS).congr fun k => (hc (φ k)).left) hS
  have hS0n : ‖S₀‖ = 1 :=
    tendsto_nhds_unique hS.norm (tendsto_const_nhds.congr fun k => (hS1 (φ k)).symm)
  have hPy0 : P₀ y₀ = y₀ :=
    tendsto_nhds_unique ((tendsto_clm_apply hP hy).congr fun k => hPy (φ k)) hy
  have hy0n : ‖y₀‖ = 1 :=
    tendsto_nhds_unique hy.norm (tendsto_const_nhds.congr fun k => (hy1 (φ k)).symm)
  have hΦy0 : Φ y₀ (S₀ y₀) = 0 :=
    tendsto_nhds_unique (tendsto_clm_apply ((hΦ.continuous.tendsto _).comp hy)
      (tendsto_clm_apply hS hy)) (tendsto_const_nhds.congr fun k => (hΦ0 (φ k)).symm)
  have hann0 : aeval S₀ (rootPoly Finset.univ lam₀) * P₀ = 0 := by
    have hT := (tendsto_aeval_rootPoly Finset.univ hS hl).mul hP
    refine tendsto_nhds_unique hT (tendsto_const_nhds.congr fun k => ?_)
    ext x
    rw [zero_apply, clm_mul_apply, hann (φ k) _ ((hc (φ k)).idem_apply x)]
  by_cases hall : ∀ i, lam₀ i = lam₀ ⟨0, by omega⟩
  · set μ := lam₀ ⟨0, by omega⟩ with hμ
    have hpoly : rootPoly Finset.univ lam₀ = (X - C μ) ^ (m + 1) := by
      rw [rootPoly, Finset.prod_congr rfl (g := fun _ => X - C μ) (fun i _ => by rw [hall i]),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpoly, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hann0
    exact false_of_tendsto_single_selRange hΦ (Nat.succ_pos m) (fun k => P (φ k)) (fun k => S (φ k))
      (fun k => f (φ k)) (fun k => y (φ k)) (fun k => hc (φ k)) (fun k => hS1 (φ k))
      (fun k => hf (φ k)) (fun k => hPy (φ k)) (fun k => hy1 (φ k)) hbig' hP hS
      (fun x => by rw [← clm_mul_apply, hP0i]) (fun x => by rw [← clm_mul_apply, hP0S])
      hS0P hS0n hPy0 hy0n hΦy0 hann0
  · push Not at hall
    obtain ⟨i1, hi1⟩ := hall
    exact false_of_tendsto_split_selRange hκ ih (fun k => P (φ k)) (fun k => S (φ k))
      (fun k => lam (φ k)) (fun k => f (φ k)) (fun k => y (φ k)) (fun k => hc (φ k))
      (fun k => hann (φ k)) (fun k => hf (φ k)) (fun k => hPy (φ k)) (fun k => hy1 (φ k))
      hbig' hS hl hy hi1

theorem spatialCoreBound [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y) (d : ℕ) :
    SpatialCoreBound Φ κ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih => exact spatialCoreBound_of_lt hΦ hκ ih

/-! ### The main theorem for a smooth finite-dimensional space -/

/-- **Finiteness of the spatial-numerical-range constant for smooth finite-dimensional
spaces.** If a finite-dimensional complex normed space has a continuous selection of
norming functionals on its unit sphere, then there is `C > 0` such that
`‖f(T)‖ ≤ C sup_{W(T)} |f|` for every operator `T` and every polynomial `f`, where `W(T)` is
the (non-convex) spatial numerical range. -/
theorem exists_spatialRange_bound_of_normingSelection [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) :
    ∃ C > 0, ∀ (T : E →L[ℂ] E) (f : ℂ[X]) (M : ℝ), 0 ≤ M →
      (∀ z ∈ spatialNumericalRange T, ‖f.eval z‖ ≤ M) → ‖aeval T f‖ ≤ C * M := by
  obtain ⟨κ, hκ1, hκ⟩ := exists_projection_bound (E := E)
  obtain ⟨Kc, hK0, hK⟩ := spatialCoreBound hΦ hκ (Module.finrank ℂ E)
  refine ⟨Kc + 1, by linarith, fun T f M hM hfM => ?_⟩
  obtain ⟨lam, hlam⟩ := exists_rootPoly_annihilates T
  have hc : IsConfig κ 1 T := ⟨one_mul _, norm_one_clm_le.trans hκ1, mul_one _, one_mul _⟩
  have hsub := selRange_subset_spatialNumericalRange hΦ T
  have key : ∀ M' > 0, (∀ z ∈ spatialNumericalRange T, ‖f.eval z‖ ≤ M') →
      ∀ y, ‖aeval T f y‖ ≤ Kc * M' * ‖y‖ := by
    intro M' hM' hf' y
    have hg : ∀ z ∈ selRange Φ 1 T, ‖(C (M'⁻¹ : ℂ) * f).eval z‖ ≤ 1 := by
      intro z hz
      rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le]
      rw [inv_mul_le_iff₀ hM', mul_one]
      exact hf' z (hsub hz)
    have h := hK 1 T lam hc (fun z _ => hlam z) _ hg y rfl
    rw [map_mul, aeval_C, clm_mul_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le,
      inv_mul_le_iff₀ hM'] at h
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hlim : ∀ ε > 0, ‖aeval T f y‖ ≤ Kc * (M + ε) * ‖y‖ := fun ε hε =>
    key (M + ε) (by linarith) (fun z hz => (hfM z hz).trans (by linarith)) y
  have hle : ‖aeval T f y‖ ≤ Kc * M * ‖y‖ := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hδ : 0 < ε / (Kc * ‖y‖ + 1) := by positivity
    have h1 := hlim _ hδ
    have h2 : Kc * (ε / (Kc * ‖y‖ + 1)) * ‖y‖ < ε := by
      rw [mul_comm Kc, mul_assoc, div_mul_eq_mul_div, mul_comm ε, mul_div_assoc]
      have : Kc * ‖y‖ / (Kc * ‖y‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc (Kc * ‖y‖) * (ε / (Kc * ‖y‖ + 1)) = ε * (Kc * ‖y‖ / (Kc * ‖y‖ + 1)) := by ring
        _ < ε * 1 := by gcongr
        _ = ε := mul_one ε
    nlinarith
  calc ‖aeval T f y‖ ≤ Kc * M * ‖y‖ := hle
    _ ≤ (Kc + 1) * M * ‖y‖ := by gcongr; linarith

/-- The same statement with the supremum written out:
`‖f(T)‖ ≤ C · sup_{z ∈ W(T)} |f(z)|` (with `sup ∅ = 0`). -/
theorem exists_spatialRange_bound_sSup_of_normingSelection [FiniteDimensional ℂ E]
    {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) :
    ∃ C > 0, ∀ (T : E →L[ℂ] E) (f : ℂ[X]),
      ‖aeval T f‖ ≤ C * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) := by
  obtain ⟨C, hC, h⟩ := exists_spatialRange_bound_of_normingSelection hΦ
  refine ⟨C, hC, fun T f => ?_⟩
  have hbdd : BddAbove ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) := by
    have hV : spatialNumericalRange T ⊆ closedBall 0 ‖T‖ := by
      rintro _ ⟨x, φ, hx, hφ, -, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      calc ‖φ (T x)‖ ≤ ‖φ‖ * ‖T x‖ := φ.le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖x‖) := by rw [hφ]; gcongr; exact T.le_opNorm x
        _ = ‖T‖ := by rw [hx]; ring
    exact ((isCompact_closedBall (0 : ℂ) ‖T‖).bddAbove_image
      (Polynomial.continuous f).norm.continuousOn).mono (Set.image_mono hV)
  rcases (spatialNumericalRange T).eq_empty_or_nonempty with hV | hV
  · have hsub : Subsingleton E := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
      have hmem : Φ x (T x) ∈ spatialNumericalRange T :=
        selRange_subset_spatialNumericalRange hΦ T ⟨x, rfl, hx, rfl⟩
      rw [hV] at hmem
      exact hmem
    have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, hV, Set.image_empty, Real.sSup_empty, mul_zero]
  · obtain ⟨z0, hz0⟩ := hV
    have hM : 0 ≤ sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨z0, hz0, rfl⟩)
    exact h T f _ hM fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩


/-! ### `ℓ_p^n`, `1 < p < ∞`: the duality map is a continuous norming selection -/

/-! ### `ℓ_p^n`, `1 < p < ∞` -/

section Lp

open scoped ENNReal

/-- **Finiteness of `C^W_{n,p}` for every `n` and every `1 < p < ∞`.** There is `C > 0` such
that for every operator `T` on `ℓ_p^n` and every polynomial `f`,
`‖f(T)‖ ≤ C · sup_{z ∈ W(T)} |f(z)|`, where `W(T)` is the spatial numerical range. -/
theorem crouzeix_spatialRange_lp_finite_all_dim (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    ∃ C > 0, ∀ (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (f : ℂ[X]),
      ‖aeval T f‖ ≤ C * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  exists_spatialRange_bound_sSup_of_normingSelection (isNormingSelection_lpDualSel hp)

/-- The same result in the form `|f| ≤ M` on `W(T)` implies `‖f(T)‖ ≤ C M`. -/
theorem crouzeix_spatialRange_lp_finite_all_dim_of_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    ∃ C > 0, ∀ (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (f : ℂ[X]) (M : ℝ),
      0 ≤ M → (∀ z ∈ spatialNumericalRange T, ‖f.eval z‖ ≤ M) → ‖aeval T f‖ ≤ C * M :=
  exists_spatialRange_bound_of_normingSelection (isNormingSelection_lpDualSel hp)

end Lp

end OperatorTheoryNotes.LpSpatialRangeAllDimComplete
