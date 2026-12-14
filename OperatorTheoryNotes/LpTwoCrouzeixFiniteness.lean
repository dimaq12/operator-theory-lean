import Mathlib
import OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

/-!
# Finiteness of the Crouzeix-type constant on `ℓ_p^2`

Let `1 < p < ∞` and let `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` be the spatial numerical range of
`T ∈ M₂(ℂ)` acting on `ℓ_p^2`. V. Müller and Y. Tomilov (arXiv:2606.22693, §4.6) introduce
`C^W_{n,p} = sup_T sup_f ‖f(T)‖ / sup_{W(T)} |f|` and note that it is not known whether
`C^W_{n,p}` is finite. This module settles the case `n = 2`: `C^W_{2,p} ≤ 65` for every
`1 < p < ∞` (polynomial `f`), with a constant independent of `p`. The closest earlier result
known to us is T. Kania (arXiv:2609.18963, Theorem B): the analogous bound for the algebra
numerical range `V` and elements of degree 2, with constant `Γ₂ < 4.55`.

Main statements (all machine-checked):

* `abs_betaF_sub_gammaF_le`: `|β(r) - γ(r)| ≤ |1 - 2/p| |2r - 1|` for the Müller–Tomilov
  weights `β(r) = r^{1/q}(1-r)^{1/p}`, `γ(r) = r^{1/p}(1-r)^{1/q}` (via `sinh(cx) ≤ c sinh x`);
  `mul_one_sub_le_betaF`, `mul_one_sub_le_gammaF`: `r(1-r) ≤ β(r), γ(r)`.
* `aeval_eq_of_mul_sub_eq_zero`: if `(T - λ₁)(T - λ₂) = 0` then
  `f(T) = f(λ₁) + Δ_f(λ₁, λ₂)(T - λ₁)`, with `divDiff_self` (`Δ_f(λ, λ) = f'(λ)`) and
  `eval_sub_eval_eq_mul_divDiff`.
* `norm_divDiff_le_of_ne`, `norm_divDiff_le_of_closedBall`: bounds for `Δ_f` from separated
  eigenvalues, resp. from a disc `D̄(τ, ρ)` on which `|f| ≤ M` (Cauchy estimate).
* `eigenvalue_mem_spatialRangeN`: eigenvalues lie in `W(T)` on `ℓ_p^ι`.
* `closedBall_subset_slice_half`: `D̄(τ, ||b| - |c||/2) ⊆ W(T)`, `τ = (a + d)/2`;
  `closedBall_subset_balanced`: if `||b| - |c|| < N/4` and `|μ| < N/32` (eigenvalues `τ ± μ`,
  `N = |α| + |b| + |c| + |μ|`, `α = (a - d)/2`) then `D̄(τ, N/16) ⊆ W(T)`.
  Both use the filled-slice description of `W(T)` (`filled_tube`).
* `lpN_aeval_le`, `hasWBound_two`: `‖f(T)‖_{p→p} ≤ 65 sup_{W(T)} |f|`;
  `crouzeix_two_finite`: `p^{1/p} q^{1/q} ≤ C^W_{2,p} ≤ 65`.

Finiteness for every `n` was proved later in `LpSpatialRangeAllDimComplete`
(`crouzeix_spatialRange_lp_finite_all_dim`). Question 4.18 of Müller–Tomilov on the growth
`C^W_{n,p} ≲ n^{|1/p - 1/2|}` remains open and is not addressed here.
-/

open Real Complex Set Polynomial

namespace OperatorTheoryNotes.LpTwoCrouzeixFiniteness

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

noncomputable section

/-! ## The two-point weight inequality -/

/-- `sinh (c x) ≤ c sinh x` for `0 ≤ c ≤ 1`, `x ≥ 0`. -/
theorem sinh_mul_le_mul_sinh {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.sinh x := by
  let g : ℝ → ℝ := fun y => c * Real.sinh y - Real.sinh (c * y)
  have hd : ∀ y, HasDerivAt g (c * Real.cosh y - Real.cosh (c * y) * c) y := by
    intro y
    have h1 := (Real.hasDerivAt_sinh y).const_mul c
    have h2 := (Real.hasDerivAt_sinh (c * y)).comp y ((hasDerivAt_id y).const_mul c)
    have := h1.sub h2
    rw [mul_one] at this
    exact this
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    have : Real.cosh (c * y) ≤ Real.cosh y := by
      rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1
    nlinarith
  have := hmono hx
  simp only [g, mul_zero, Real.sinh_zero, sub_zero] at this
  linarith

/-- `|sinh (c x)| ≤ |c| |sinh x|` for `|c| ≤ 1`. -/
theorem abs_sinh_mul_le {c x : ℝ} (hc : |c| ≤ 1) :
    |Real.sinh (c * x)| ≤ |c| * |Real.sinh x| := by
  rw [Real.abs_sinh, Real.abs_sinh, abs_mul]
  exact sinh_mul_le_mul_sinh (abs_nonneg c) hc (abs_nonneg x)

/-- **Two-point weight inequality.** For `1 < p` and `r ∈ [0, 1]`,
`|β(r) - γ(r)| ≤ |1 - 2/p| |2r - 1|`, where `β(r) = r^{1/q}(1-r)^{1/p}` and
`γ(r) = r^{1/p}(1-r)^{1/q}`. Writing `r = e^{m+δ}`, `1 - r = e^{m-δ}` one has
`β - γ = 2e^m sinh((1-2/p)δ)` and `2r - 1 = 2e^m sinh δ`. -/
theorem abs_betaF_sub_gammaF_le {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |betaF p r - gammaF p r| ≤ |1 - 2 / p| * |2 * r - 1| := by
  have hp0 : 0 < p := by linarith
  have hc : |1 - 2 / p| ≤ 1 := by
    rw [abs_le]
    have : 0 < 2 / p := by positivity
    have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
    constructor <;> linarith
  rcases eq_or_lt_of_le hr0 with h0 | h0
  · subst h0; simp [betaF_zero hp, gammaF_zero hp]
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · subst h1; simp [betaF_one hp, gammaF_one hp]; positivity
  have h1r : 0 < 1 - r := by linarith
  set L1 := Real.log r
  set L2 := Real.log (1 - r)
  set m := (L1 + L2) / 2
  set δ := (L1 - L2) / 2
  set c := 1 - 2 / p
  have hβ : betaF p r = Real.exp (m + c * δ) := by
    unfold betaF
    rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1r, ← Real.exp_add]
    congr 1; simp only [m, δ, c, L1, L2]; field_simp; ring
  have hγ : gammaF p r = Real.exp (m - c * δ) := by
    unfold gammaF
    rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1r, ← Real.exp_add]
    congr 1; simp only [m, δ, c, L1, L2]; field_simp; ring
  have hr : r = Real.exp (m + δ) := by
    rw [show m + δ = L1 by simp only [m, δ]; ring]; exact (Real.exp_log h0).symm
  have hr' : 1 - r = Real.exp (m - δ) := by
    rw [show m - δ = L2 by simp only [m, δ]; ring]; exact (Real.exp_log h1r).symm
  have e1 : betaF p r - gammaF p r = 2 * Real.exp m * Real.sinh (c * δ) := by
    rw [hβ, hγ, Real.sinh_eq, sub_eq_add_neg m, Real.exp_add, Real.exp_add]; ring
  have e2 : 2 * r - 1 = 2 * Real.exp m * Real.sinh δ := by
    have : 2 * r - 1 = r - (1 - r) := by ring
    rw [this, hr', hr, Real.sinh_eq, sub_eq_add_neg m, Real.exp_add, Real.exp_add]
    ring
  rw [e1, e2]
  simp only [abs_mul, abs_two, abs_of_pos (Real.exp_pos m)]
  have := abs_sinh_mul_le (x := δ) hc
  have hE : 0 < 2 * Real.exp m := by positivity
  nlinarith

/-- `r (1 - r) ≤ β(r)` on `[0, 1]`. -/
theorem mul_one_sub_le_betaF {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * (1 - r) ≤ betaF p r := by
  have hp0 : 0 < p := by linarith
  unfold betaF
  have h1 : r ≤ r ^ (1 - 1 / p) := Real.self_le_rpow_of_le_one hr0 hr1 (by
    have : 0 < 1 / p := by positivity
    linarith)
  have h2 : 1 - r ≤ (1 - r) ^ (1 / p) := Real.self_le_rpow_of_le_one (by linarith) (by linarith)
    (by rw [div_le_one hp0]; linarith)
  exact mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hr0 _)

/-- `r (1 - r) ≤ γ(r)` on `[0, 1]`. -/
theorem mul_one_sub_le_gammaF {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * (1 - r) ≤ gammaF p r := by
  have hp0 : 0 < p := by linarith
  unfold gammaF
  have h1 : r ≤ r ^ (1 / p) := Real.self_le_rpow_of_le_one hr0 hr1
    (by rw [div_le_one hp0]; linarith)
  have h2 : 1 - r ≤ (1 - r) ^ (1 - 1 / p) := Real.self_le_rpow_of_le_one (by linarith)
    (by linarith) (by
    have : 0 < 1 / p := by positivity
    linarith)
  exact mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hr0 _)

/-! ## Divided differences and the quadratic functional calculus -/

/-- `f = f(λ) + (X - λ) (f /ₘ (X - λ))`. -/
theorem eq_C_eval_add_mul_divByMonic (f : ℂ[X]) (l : ℂ) :
    f = C (f.eval l) + (X - C l) * (f /ₘ (X - C l)) := by
  conv_lhs => rw [← modByMonic_add_div f (X - C l)]
  rw [modByMonic_X_sub_C_eq_C_eval]

/-- The divided difference `Δ_f(λ₁, λ₂) = (f /ₘ (X - λ₁))(λ₂)`. -/
def divDiff (f : ℂ[X]) (l₁ l₂ : ℂ) : ℂ := (f /ₘ (X - C l₁)).eval l₂

/-- `f(λ₂) - f(λ₁) = (λ₂ - λ₁) Δ_f(λ₁, λ₂)`. -/
theorem eval_sub_eval_eq_mul_divDiff (f : ℂ[X]) (l₁ l₂ : ℂ) :
    f.eval l₂ - f.eval l₁ = (l₂ - l₁) * divDiff f l₁ l₂ := by
  have h := congrArg (eval l₂) (eq_C_eval_add_mul_divByMonic f l₁)
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at h
  unfold divDiff
  linear_combination h

/-- `Δ_f(λ, λ) = f'(λ)`. -/
theorem divDiff_self (f : ℂ[X]) (l : ℂ) : divDiff f l l = (derivative f).eval l := by
  unfold divDiff
  conv_rhs => rw [eq_C_eval_add_mul_divByMonic f l]
  simp

/-- **Quadratic functional calculus.** If `(T - λ₁)(T - λ₂) = 0` in a `ℂ`-algebra, then for every
polynomial `f`, `f(T) = f(λ₁) + Δ_f(λ₁, λ₂) (T - λ₁)`. For a `2 × 2` matrix with eigenvalues
`λ₁, λ₂` this is the Cayley–Hamilton form of the functional calculus (including `λ₁ = λ₂`, where
`Δ_f(λ, λ) = f'(λ)`). -/
theorem aeval_eq_of_mul_sub_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] (T : A) (l₁ l₂ : ℂ)
    (h : (T - algebraMap ℂ A l₁) * (T - algebraMap ℂ A l₂) = 0) (f : ℂ[X]) :
    aeval T f = f.eval l₁ • (1 : A) + divDiff f l₁ l₂ • (T - algebraMap ℂ A l₁) := by
  set g := f /ₘ (X - C l₁) with hg
  have e1 : aeval T f = algebraMap ℂ A (f.eval l₁) + (T - algebraMap ℂ A l₁) * aeval T g := by
    conv_lhs => rw [eq_C_eval_add_mul_divByMonic f l₁]
    simp [g]
  have e2 : aeval T g = algebraMap ℂ A (g.eval l₂)
      + (T - algebraMap ℂ A l₂) * aeval T (g /ₘ (X - C l₂)) := by
    conv_lhs => rw [eq_C_eval_add_mul_divByMonic g l₂]
    simp
  rw [e1, e2, mul_add, ← mul_assoc, h, zero_mul, add_zero, Algebra.algebraMap_eq_smul_one (g.eval l₂),
    mul_smul_comm, mul_one, Algebra.algebraMap_eq_smul_one (f.eval l₁)]
  rfl

/-! ## Bounds for the divided difference -/

/-- Separated eigenvalues: `|Δ_f(λ₁, λ₂)| ≤ 2M / |λ₂ - λ₁|` when `|f(λᵢ)| ≤ M`. -/
theorem norm_divDiff_le_of_ne {f : ℂ[X]} {l₁ l₂ : ℂ} {M : ℝ} (hne : l₁ ≠ l₂)
    (h1 : ‖f.eval l₁‖ ≤ M) (h2 : ‖f.eval l₂‖ ≤ M) :
    ‖divDiff f l₁ l₂‖ ≤ 2 * M / ‖l₂ - l₁‖ := by
  have hpos : 0 < ‖l₂ - l₁‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have he := eval_sub_eval_eq_mul_divDiff f l₁ l₂
  have hn : ‖l₂ - l₁‖ * ‖divDiff f l₁ l₂‖ ≤ 2 * M := by
    rw [← norm_mul, ← he]
    calc ‖f.eval l₂ - f.eval l₁‖ ≤ ‖f.eval l₂‖ + ‖f.eval l₁‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
  rw [le_div_iff₀ hpos]; linarith

/-- **Cauchy estimate for the divided difference.** If `|f| ≤ M` on a set containing the closed
disc `D̄(τ, ρ)` and `λ₁, λ₂ ∈ D̄(τ, ρ/2)`, then `|Δ_f(λ₁, λ₂)| ≤ 2M/ρ`. -/
theorem norm_divDiff_le_of_closedBall {S : Set ℂ} {f : ℂ[X]} {M ρ : ℝ} {τ l₁ l₂ : ℂ}
    (hρ : 0 < ρ) (hS : Metric.closedBall τ ρ ⊆ S) (hM : ∀ z ∈ S, ‖f.eval z‖ ≤ M)
    (h1 : l₁ ∈ Metric.closedBall τ (ρ / 2)) (h2 : l₂ ∈ Metric.closedBall τ (ρ / 2)) :
    ‖divDiff f l₁ l₂‖ ≤ 2 * M / ρ := by
  have hder : ∀ w ∈ Metric.closedBall τ (ρ / 2), ‖(derivative f).eval w‖ ≤ 2 * M / ρ := by
    intro w hw
    have hs : ∀ z ∈ Metric.sphere w (ρ / 2), ‖f.eval z‖ ≤ M := by
      intro z hz
      apply hM z (hS _)
      rw [Metric.mem_closedBall] at hw ⊢
      rw [Metric.mem_sphere] at hz
      calc dist z τ ≤ dist z w + dist w τ := dist_triangle _ _ _
        _ ≤ ρ := by linarith
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := ρ / 2)
      (f := fun z => f.eval z) (by positivity) (Polynomial.differentiable _).diffContOnCl hs
    rw [Polynomial.deriv] at this
    calc _ ≤ M / (ρ / 2) := this
      _ = 2 * M / ρ := by field_simp
  by_cases h : l₁ = l₂
  · subst h; rw [divDiff_self]; exact hder _ h1
  · have hpos : 0 < ‖l₂ - l₁‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun z => f.eval z)
      (s := Metric.closedBall τ (ρ / 2))
      (fun z _ => (Polynomial.differentiable f).differentiableAt)
      (fun z hz => by rw [Polynomial.deriv]; exact hder z hz) (convex_closedBall _ _) h1 h2
    rw [eval_sub_eval_eq_mul_divDiff, norm_mul] at hmvt
    have : ‖l₂ - l₁‖ * ‖divDiff f l₁ l₂‖ ≤ ‖l₂ - l₁‖ * (2 * M / ρ) := by linarith
    exact le_of_mul_le_mul_left this hpos

/-! ## `2 × 2` matrices on `ℓ_p^2` -/

lemma mul_conj_eq_sq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ : ℂ)) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

theorem norm_le_lpN {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p) (x : ι → ℂ) (j : ι) :
    ‖x j‖ ≤ lpN p x := by
  unfold lpN
  calc ‖x j‖ = (‖x j‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (∑ i, ‖x i‖ ^ p) ^ (1 / p) := by
        apply Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) _ (by positivity)
        exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ p)
          (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)

lemma lpN_vec_zero {p : ℝ} (hp : 0 < p) (u : ℂ) : lpN p ![u, 0] = ‖u‖ := by
  simp [lpN, Fin.sum_univ_two, Real.zero_rpow hp.ne', ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ hp.ne']

lemma lpN_zero_vec {p : ℝ} (hp : 0 < p) (u : ℂ) : lpN p ![0, u] = ‖u‖ := by
  simp [lpN, Fin.sum_univ_two, Real.zero_rpow hp.ne', ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ hp.ne']

/-- Entrywise bound for the `ℓ_p^2` operator norm: `‖A x‖_p ≤ (∑ |aᵢⱼ|) ‖x‖_p`. -/
theorem lpN_mulVec_le {p : ℝ} (hp : 1 ≤ p) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    lpN p (A.mulVec x) ≤ (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖) * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hdec : A.mulVec x = (![A 0 0 * x 0, 0] + ![A 0 1 * x 1, 0])
      + (![0, A 1 0 * x 0] + ![0, A 1 1 * x 1]) := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hdec]
  have h0 := norm_le_lpN hp0 x 0
  have h1 := norm_le_lpN hp0 x 1
  calc _ ≤ (lpN p ![A 0 0 * x 0, 0] + lpN p ![A 0 1 * x 1, 0])
        + (lpN p ![0, A 1 0 * x 0] + lpN p ![0, A 1 1 * x 1]) :=
        (lpN_add_le hp _ _).trans (add_le_add (lpN_add_le hp _ _) (lpN_add_le hp _ _))
    _ = ‖A 0 0‖ * ‖x 0‖ + ‖A 0 1‖ * ‖x 1‖ + (‖A 1 0‖ * ‖x 0‖ + ‖A 1 1‖ * ‖x 1‖) := by
        rw [lpN_vec_zero hp0, lpN_vec_zero hp0, lpN_zero_vec hp0, lpN_zero_vec hp0]
        simp
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h0 (norm_nonneg (A 0 0))
        have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (A 0 1))
        have := mul_le_mul_of_nonneg_left h0 (norm_nonneg (A 1 0))
        have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (A 1 1))
        nlinarith

/-- An eigenvalue of a matrix lies in its spatial numerical range on `ℓ_p^ι`. -/
theorem eigenvalue_mem_spatialRangeN {ι : Type} [Fintype ι] {p : ℝ} (hp : 0 < p)
    (T : Matrix ι ι ℂ) {l : ℂ} {x : ι → ℂ} (hx : x ≠ 0) (hTx : T.mulVec x = l • x) :
    l ∈ spatialRangeN p T := by
  set m := ∑ j, ‖x j‖ ^ p with hm
  have hm0 : 0 < m := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ‖x j‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hj) p
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun i => ‖x i‖ ^ p)
      (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j))
  have hpair : pairingN p T x = l * (m : ℂ) := by
    unfold pairingN
    rw [hTx, hm, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (norm_nonneg (x j)) with h | h
    · have hx0 : x j = 0 := norm_eq_zero.1 h.symm
      simp [hx0, Real.zero_rpow hp.ne']
    · rw [mul_assoc l (x j), mul_conj_eq_sq, mul_assoc l, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, mul_comm (‖x j‖ ^ 2), rpow_sub_two_mul_sq h]
  set c : ℝ := m ^ (-(1 / p))
  have hc0 : 0 ≤ c := Real.rpow_nonneg hm0.le _
  have hcp : c ^ p = m⁻¹ := by
    rw [← Real.rpow_mul hm0.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  refine ⟨(c : ℂ) • x, ?_, ?_⟩
  · rw [norm_rpow_smul_sum x hc0, hcp, ← hm, inv_mul_cancel₀ hm0.ne']
  · rw [pairingN_smul hp T x hc0, hpair, hcp]
    have : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
    push_cast
    field_simp

/-- A root of the characteristic polynomial of a `2 × 2` matrix is an eigenvalue. -/
theorem exists_eigenvector_two (T : Matrix (Fin 2) (Fin 2) ℂ) {l : ℂ}
    (hl : l ^ 2 - (T 0 0 + T 1 1) * l + (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0) :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ T.mulVec x = l • x := by
  have hdet : (T - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply]
    linear_combination hl
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hTv
  exact hTv

/-- Every point of every filled slice ellipse lies in `W(T)` (from `filled_tube`). -/
theorem filled_mem_spatialRangeN {p : ℝ} (hp : 1 < p) (T : Matrix (Fin 2) (Fin 2) ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {ω : ℂ} (hω : ‖ω‖ ≤ 1) :
    T 0 0 * r + T 1 1 * (1 - r) + T 0 1 * betaF p r * ω + T 1 0 * gammaF p r * starRingEnd ℂ ω
      ∈ spatialRangeN p T := by
  rw [spatialRangeN_two, mem_spatialRange_iff hp]
  have h := filled_tube hp (T 0 0) (T 1 1) (norm_nonneg (T 0 1)) (norm_nonneg (T 1 0))
    (arg (T 0 1)) (arg (T 1 0)) hr0 hr1 ω hω
  rwa [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I] at h

lemma betaF_half_eq (p : ℝ) : betaF p (1 / 2) = 1 / 2 := by
  unfold betaF
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num)]
  norm_num

lemma gammaF_half_eq (p : ℝ) : gammaF p (1 / 2) = 1 / 2 := by
  rw [← betaF_half]; exact betaF_half_eq p

/-- **Unbalanced case.** The middle slice `r = 1/2` of `W(T)` is a filled ellipse with centre
`τ = (a + d)/2` and minor semi-axis `||b| - |c|| / 2`; hence `W(T)` contains the closed disc
`D̄(τ, ||b| - |c||/2)`. -/
theorem closedBall_subset_slice_half {p : ℝ} (hp : 1 < p) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Metric.closedBall ((T 0 0 + T 1 1) / 2) (|‖T 0 1‖ - ‖T 1 0‖| / 2) ⊆ spatialRangeN p T := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hβ := betaF_half_eq p
  have hγ := gammaF_half_eq p
  set B := ‖T 0 1‖ with hBdef
  set C := ‖T 1 0‖ with hCdef
  set w : ℂ := 2 * (z - (T 0 0 + T 1 1) / 2) with hwdef
  have hw : ‖w‖ ≤ |B - C| := by
    rw [hwdef, norm_mul]; norm_num; linarith
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  by_cases hBC : B = C
  · have hw0 : w = 0 := by
      rw [hBC, sub_self, abs_zero] at hw
      exact norm_eq_zero.1 (le_antisymm hw (norm_nonneg _))
    have := filled_mem_spatialRangeN hp T (r := 1 / 2) (by norm_num) (by norm_num) (ω := 0)
      (by simp)
    convert this using 1
    rw [hwdef] at hw0
    simp only [map_zero, mul_zero, add_zero]
    push_cast
    linear_combination hw0 / 2
  · have hD : (B : ℂ) ^ 2 - (C : ℂ) ^ 2 ≠ 0 := by
      intro h
      have h' : ((B ^ 2 - C ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
      have : B ^ 2 - C ^ 2 = 0 := by exact_mod_cast h'
      have : (B - C) * (B + C) = 0 := by linarith [this]
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hBC (by linarith)
      · exact hBC (by linarith)
    set D : ℂ := (B : ℂ) ^ 2 - (C : ℂ) ^ 2 with hDdef
    have hDn : ‖D‖ = |B ^ 2 - C ^ 2| := by
      rw [hDdef, show (B : ℂ) ^ 2 - (C : ℂ) ^ 2 = ((B ^ 2 - C ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    set ω : ℂ := (starRingEnd ℂ (T 0 1) * w - T 1 0 * starRingEnd ℂ w) / D with hωdef
    have hω : ‖ω‖ ≤ 1 := by
      rw [hωdef, norm_div, div_le_one (norm_pos_iff.2 hD)]
      calc ‖starRingEnd ℂ (T 0 1) * w - T 1 0 * starRingEnd ℂ w‖
          ≤ ‖starRingEnd ℂ (T 0 1) * w‖ + ‖T 1 0 * starRingEnd ℂ w‖ := norm_sub_le _ _
        _ = (B + C) * ‖w‖ := by simp [hBdef, hCdef]; ring
        _ ≤ (B + C) * |B - C| := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = |B ^ 2 - C ^ 2| := by
          rw [show B ^ 2 - C ^ 2 = (B + C) * (B - C) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ B + C)]
        _ = ‖D‖ := hDn.symm
    have hcω : starRingEnd ℂ ω = (T 0 1 * starRingEnd ℂ w - starRingEnd ℂ (T 1 0) * w) / D := by
      rw [hωdef, map_div₀, hDdef]
      simp [map_sub, map_mul, map_pow, Complex.conj_ofReal]
    have hbb := mul_conj_eq_sq (T 0 1)
    have hcc := mul_conj_eq_sq (T 1 0)
    have hkey : T 0 1 * ω + T 1 0 * starRingEnd ℂ ω = w := by
      rw [hcω, hωdef]
      field_simp
      rw [hDdef]
      linear_combination w * hbb - w * hcc
    have := filled_mem_spatialRangeN hp T (r := 1 / 2) (by norm_num) (by norm_num) hω
    convert this using 1
    rw [hβ, hγ]
    push_cast
    linear_combination (-1 / 2 : ℂ) * hkey - (1 / 2 : ℂ) * hwdef

/-- Real estimates behind the balanced case. -/
theorem balanced_real_bounds {A B C m x y wr wi N : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hm0 : 0 ≤ m) (hN : N = A + B + C + m) (hNpos : 0 < N)
    (hsmall : 32 * m < N) (hbal : 4 * |B - C| < N) (hA2 : A ^ 2 ≤ m ^ 2 + B * C)
    (hre : x ^ 2 - y ^ 2 = wr - B * C) (him : 2 * x * y = wi) (hwr : |wr| ≤ m ^ 2)
    (hwi : |wi| ≤ m ^ 2) :
    N / 2 ≤ B + C ∧ N / 8 ≤ |y| ∧ |x| ≤ N / 256 := by
  have hm' : m < N / 32 := by linarith
  have hm2 : m ^ 2 < N ^ 2 / 1024 := by nlinarith
  have hS : N / 2 ≤ B + C := by
    by_contra h
    push Not at h
    have hA : 15 * N / 32 < A := by linarith
    have hA2' : (15 * N / 32) ^ 2 < A ^ 2 := by
      have : 0 < 15 * N / 32 := by positivity
      nlinarith
    have hBC : B * C ≤ (B + C) ^ 2 / 4 := by nlinarith [sq_nonneg (B - C)]
    have hS2 : (B + C) ^ 2 < N ^ 2 / 4 := by nlinarith
    nlinarith
  have hBC2 : (B - C) ^ 2 < N ^ 2 / 16 := by
    have h1 : |B - C| < N / 4 := by linarith
    have h2 : (B - C) ^ 2 = |B - C| ^ 2 := (sq_abs _).symm
    rw [h2]
    have := abs_nonneg (B - C)
    nlinarith
  have hBC : 3 * N ^ 2 / 64 < B * C := by nlinarith
  have hwr' : wr ≤ m ^ 2 := (le_abs_self wr).trans hwr
  have hy2 : N ^ 2 / 64 < y ^ 2 := by nlinarith [sq_nonneg x]
  have hy : N / 8 ≤ |y| := by
    by_contra h
    push Not at h
    have : y ^ 2 = |y| ^ 2 := (sq_abs _).symm
    have := abs_nonneg y
    nlinarith
  refine ⟨hS, hy, ?_⟩
  have hxy : |x| * |y| ≤ m ^ 2 / 2 := by
    have : |wi| = 2 * (|x| * |y|) := by rw [← him, abs_mul, abs_mul]; norm_num; ring
    linarith
  have hx0 := abs_nonneg x
  have : |x| * (N / 8) ≤ |x| * |y| := mul_le_mul_of_nonneg_left hy hx0
  nlinarith

/-- **Balanced case.** If `||b| - |c|| < N/4` and `|μ| < N/32`, where `±μ` are the eigenvalues of
`T - τ` (`τ = (a + d)/2`) and `N = |α| + |b| + |c| + |μ|`, `α = (a - d)/2`, then `W(T)` contains
the closed disc `D̄(τ, N/16)`. The disc is swept out by the major axes of the slices
`r ∈ [1/4, 3/4]`, which are all parallel. -/
theorem closedBall_subset_balanced {p : ℝ} (hp : 1 < p) (T : Matrix (Fin 2) (Fin 2) ℂ) {μ : ℂ}
    (hμ : μ ^ 2 = ((T 0 0 - T 1 1) / 2) ^ 2 + T 0 1 * T 1 0)
    (hNpos : 0 < ‖(T 0 0 - T 1 1) / 2‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖μ‖)
    (hsmall : 32 * ‖μ‖ < ‖(T 0 0 - T 1 1) / 2‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖μ‖)
    (hbal : 4 * |‖T 0 1‖ - ‖T 1 0‖| < ‖(T 0 0 - T 1 1) / 2‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖μ‖) :
    Metric.closedBall ((T 0 0 + T 1 1) / 2)
      ((‖(T 0 0 - T 1 1) / 2‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖μ‖) / 16) ⊆ spatialRangeN p T := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set α : ℂ := (T 0 0 - T 1 1) / 2 with hαdef
  set τ : ℂ := (T 0 0 + T 1 1) / 2 with hτdef
  set B := ‖T 0 1‖ with hBdef
  set C := ‖T 1 0‖ with hCdef
  set A := ‖α‖ with hAdef
  set m := ‖μ‖ with hmdef
  set N := A + B + C + m with hNdef
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hm0 : 0 ≤ m := norm_nonneg _
  have hα2 : α ^ 2 = μ ^ 2 - T 0 1 * T 1 0 := by rw [hμ]; ring
  have hA2 : A ^ 2 ≤ m ^ 2 + B * C := by
    calc A ^ 2 = ‖μ ^ 2 - T 0 1 * T 1 0‖ := by rw [← hα2, norm_pow]
      _ ≤ ‖μ ^ 2‖ + ‖T 0 1 * T 1 0‖ := norm_sub_le _ _
      _ = m ^ 2 + B * C := by rw [norm_pow, norm_mul]
  -- `B, C > 0`
  have hBpos : 0 < B ∧ 0 < C := by
    have hS : N / 2 ≤ B + C := by
      by_contra h
      push Not at h
      have hA : 15 * N / 32 < A := by linarith
      have hA2' : (15 * N / 32) ^ 2 < A ^ 2 := by
        have : 0 < 15 * N / 32 := by positivity
        nlinarith
      nlinarith [sq_nonneg (B - C)]
    have h1 := abs_lt.1 (show |B - C| < N / 4 by linarith)
    constructor <;> linarith
  have hBne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hBpos.1.ne'
  have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hBpos.2.ne'
  -- the aligning unit `e`
  have hcb0 : (‖T 1 0 * starRingEnd ℂ (T 0 1)‖ : ℂ) ≠ 0 := by
    rw [norm_mul, Complex.norm_conj]; push_cast; exact mul_ne_zero hCne hBne
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq
    (T 1 0 * starRingEnd ℂ (T 0 1) / (‖T 1 0 * starRingEnd ℂ (T 0 1)‖ : ℂ)) two_pos
  have he1 : ‖e‖ = 1 := by
    have h2 : ‖e‖ ^ 2 = 1 := by
      rw [← norm_pow, he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (by simpa using hcb0)]
    have := norm_nonneg e
    nlinarith
  have hee : e * starRingEnd ℂ e = 1 := by rw [mul_conj_eq_sq, he1]; simp
  have he0 : e ≠ 0 := by intro h; rw [h] at he1; simp at he1
  have hce' : starRingEnd ℂ e = e⁻¹ := eq_inv_of_mul_eq_one_right hee
  set u : ℂ := T 0 1 * e / B with hudef
  have hbe : T 0 1 * e = B * u := by rw [hudef]; field_simp
  have hbb := mul_conj_eq_sq (T 0 1)
  rw [← hBdef] at hbb
  have hce : T 1 0 * starRingEnd ℂ e = C * u := by
    rw [hce', hudef]
    have hcbn : (‖T 1 0 * starRingEnd ℂ (T 0 1)‖ : ℂ) = C * B := by
      rw [norm_mul, Complex.norm_conj]; push_cast; ring
    rw [hcbn] at he
    field_simp
    have : T 0 1 * e ^ 2 * C = T 1 0 * B := by
      rw [he]; field_simp; linear_combination T 1 0 * hbb
    linear_combination -this
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_div, norm_mul, he1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hBpos.1, mul_one, ← hBdef, div_self hBpos.1.ne']
  have huu : u * starRingEnd ℂ u = 1 := by rw [mul_conj_eq_sq, hu1]; simp
  -- coordinates of `α` along `u`
  set w0 : ℂ := α * starRingEnd ℂ u with hw0def
  set x := w0.re
  set y := w0.im
  have hα : α = u * w0 := by rw [hw0def]; linear_combination (-α) * huu
  have hw0xy : w0 = x + y * I := (Complex.re_add_im w0).symm
  have hAxy : A ^ 2 = x ^ 2 + y ^ 2 := by
    have : A = ‖w0‖ := by
      rw [hw0def, norm_mul, Complex.norm_conj, hu1, mul_one]
    rw [this, Complex.sq_norm, Complex.normSq_apply]; ring
  have hbc : T 0 1 * T 1 0 = B * C * u ^ 2 := by
    calc T 0 1 * T 1 0 = (T 0 1 * e) * (T 1 0 * starRingEnd ℂ e) := by
          linear_combination (-(T 0 1 * T 1 0)) * hee
      _ = B * C * u ^ 2 := by rw [hbe, hce]; ring
  set wv : ℂ := μ ^ 2 * starRingEnd ℂ u ^ 2 with hwvdef
  have hw0sq : w0 ^ 2 = wv - B * C := by
    have : w0 ^ 2 = α ^ 2 * starRingEnd ℂ u ^ 2 := by rw [hw0def]; ring
    rw [this, hα2, hbc, hwvdef]
    linear_combination (-(B * C) * (u * starRingEnd ℂ u + 1)) * huu
  have hre : x ^ 2 - y ^ 2 = wv.re - B * C := by
    have := congrArg Complex.re hw0sq
    simp [sq, Complex.mul_re] at this
    rw [sq, sq]; linarith
  have him : 2 * x * y = wv.im := by
    have := congrArg Complex.im hw0sq
    simp [sq, Complex.mul_im] at this
    linarith
  have hwvn : ‖wv‖ = m ^ 2 := by
    rw [hwvdef, norm_mul, norm_pow, norm_pow, Complex.norm_conj, hu1]; ring
  have hwr : |wv.re| ≤ m ^ 2 := hwvn ▸ Complex.abs_re_le_norm wv
  have hwi : |wv.im| ≤ m ^ 2 := hwvn ▸ Complex.abs_im_le_norm wv
  obtain ⟨hS, hy, hx⟩ := balanced_real_bounds hA0 hB0 hC0 hm0 rfl hNpos hsmall hbal hA2 hre him
    hwr hwi
  -- the target point
  set v : ℂ := starRingEnd ℂ u * (z - τ) with hvdef
  have hvn : ‖v‖ ≤ N / 16 := by
    rw [hvdef, norm_mul, Complex.norm_conj, hu1, one_mul]; exact hz
  set X := v.re
  set Y := v.im
  have hX : |X| ≤ N / 16 := (Complex.abs_re_le_norm v).trans hvn
  have hY : |Y| ≤ N / 16 := (Complex.abs_im_le_norm v).trans hvn
  have hvXY : v = X + Y * I := (Complex.re_add_im v).symm
  have huv : u * v = z - τ := by rw [hvdef]; linear_combination (z - τ) * huu
  have hy0 : 0 < |y| := lt_of_lt_of_le (by positivity) hy
  have hyne : y ≠ 0 := abs_pos.1 hy0
  set t := Y / y with htdef
  have hty : t * y = Y := by rw [htdef]; field_simp
  have ht : |t| ≤ 1 / 2 := by
    rw [htdef, abs_div, div_le_iff₀ hy0]
    linarith
  set r := (1 + t) / 2 with hrdef
  have ht' := abs_le.1 ht
  have hr0 : 0 ≤ r := by rw [hrdef]; linarith
  have hr1 : r ≤ 1 := by rw [hrdef]; linarith
  have hrr : 3 / 16 ≤ r * (1 - r) := by
    have ht2 : |t| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at ht2
    have : r * (1 - r) = (1 - t ^ 2) / 4 := by rw [hrdef]; ring
    rw [this]; linarith
  set L := B * betaF p r + C * gammaF p r with hLdef
  have hL : 3 * N / 32 ≤ L := by
    have h1 := mul_one_sub_le_betaF hp hr0 hr1
    have h2 := mul_one_sub_le_gammaF hp hr0 hr1
    have k1 := mul_le_mul_of_nonneg_left h1 hB0
    have k2 := mul_le_mul_of_nonneg_left h2 hC0
    have : (B + C) * (r * (1 - r)) ≤ L := by
      rw [hLdef]; linarith
    have k3 : N / 2 * (3 / 16) ≤ (B + C) * (r * (1 - r)) :=
      mul_le_mul hS hrr (by norm_num) (by linarith)
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set s := (X - t * x) / L with hsdef
  have hsL : s * L = X - t * x := by rw [hsdef]; field_simp
  have hs : |s| ≤ 1 := by
    rw [hsdef, abs_div, abs_of_pos hLpos, div_le_one hLpos]
    calc |X - t * x| ≤ |X| + |t| * |x| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ N / 16 + 1 / 2 * (N / 256) := by
          have := mul_le_mul ht hx (abs_nonneg x) (by norm_num)
          linarith
      _ ≤ L := by linarith
  set ω : ℂ := (s : ℂ) * e with hωdef
  have hω : ‖ω‖ ≤ 1 := by
    rw [hωdef, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hmem := filled_mem_spatialRangeN hp T hr0 hr1 hω
  convert hmem using 1
  have hcω : starRingEnd ℂ ω = s * starRingEnd ℂ e := by
    rw [hωdef, map_mul, Complex.conj_ofReal]
  rw [hcω, hωdef]
  have hLc : (L : ℂ) = B * (betaF p r : ℂ) + C * (gammaF p r : ℂ) := by rw [hLdef]; push_cast; ring
  have hsLc : (s : ℂ) * L = X - t * x := by exact_mod_cast hsL
  have htyc : (t : ℂ) * y = Y := by exact_mod_cast hty
  have hrc : (r : ℂ) = (1 + t) / 2 := by rw [hrdef]; push_cast; ring
  rw [hrc]
  linear_combination (-(s : ℂ) * (betaF p r : ℂ)) * hbe - (s : ℂ) * (gammaF p r : ℂ) * hce
    - (t : ℂ) * hα - u * (t : ℂ) * hw0xy - u * hsLc + u * (s : ℂ) * hLc - u * I * htyc
    + u * hvXY - huv

/-! ## The uniform bound -/

/-- **Finiteness of the `ℓ_p^2` Crouzeix-type constant.** For `1 < p < ∞`, every
`T ∈ M₂(ℂ)` acting on `ℓ_p^2` and every polynomial `f`,
`‖f(T) x‖_p ≤ 65 · sup_{W(T)} |f| · ‖x‖_p`, where `W(T)` is the spatial numerical range.
The constant does not depend on `p`.

Proof: `f(T) = f(λ₁) + Δ_f(λ₁, λ₂)(T - λ₁)` and `‖T - λ₁‖ ≤ 2N`,
`N = |α| + |b| + |c| + |μ|`, eigenvalues `τ ± μ`. If `|μ| ≥ N/32` the eigenvalues (which lie in
`W(T)`) are separated; otherwise `W(T)` contains a disc around `τ` of radius `≥ N/16`
(`closedBall_subset_slice_half`, `closedBall_subset_balanced`) and Cauchy's estimate applies. -/
theorem lpN_aeval_le {p : ℝ} (hp : 1 < p) (T : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ[X]) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ spatialRangeN p T, ‖f.eval z‖ ≤ M) (x : Fin 2 → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ 65 * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  obtain ⟨μ, hμ⟩ :=
    IsAlgClosed.exists_pow_nat_eq (((T 0 0 - T 1 1) / 2) ^ 2 + T 0 1 * T 1 0) two_pos
  set τ : ℂ := (T 0 0 + T 1 1) / 2 with hτ
  set N := ‖(T 0 0 - T 1 1) / 2‖ + ‖T 0 1‖ + ‖T 1 0‖ + ‖μ‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hroot1 : (τ + μ) ^ 2 - (T 0 0 + T 1 1) * (τ + μ) + (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0 := by
    rw [hτ]; linear_combination hμ
  have hroot2 : (τ - μ) ^ 2 - (T 0 0 + T 1 1) * (τ - μ) + (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0 := by
    rw [hτ]; linear_combination hμ
  have hW1 : τ + μ ∈ spatialRangeN p T := by
    obtain ⟨v, hv, hTv⟩ := exists_eigenvector_two T hroot1
    exact eigenvalue_mem_spatialRangeN hp0 T hv hTv
  have hW2 : τ - μ ∈ spatialRangeN p T := by
    obtain ⟨v, hv, hTv⟩ := exists_eigenvector_two T hroot2
    exact eigenvalue_mem_spatialRangeN hp0 T hv hTv
  have hquad : (T - algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ + μ))
      * (T - algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ - μ)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hτ] <;>
      first | ring1 | linear_combination (-1 : ℂ) * hμ
  have hdec := aeval_eq_of_mul_sub_eq_zero T (τ + μ) (τ - μ) hquad f
  set Δ := divDiff f (τ + μ) (τ - μ) with hΔ
  have hTl : lpN p ((T - algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ + μ)).mulVec x)
      ≤ 2 * N * lpN p x := by
    refine (lpN_mulVec_le hp1 _ x).trans (mul_le_mul_of_nonneg_right ?_ (lpN_nonneg _ _))
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne
      (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    have e1 : T 0 0 - (τ + μ) = (T 0 0 - T 1 1) / 2 - μ := by rw [hτ]; ring
    have e2 : T 1 1 - (τ + μ) = -((T 0 0 - T 1 1) / 2) - μ := by rw [hτ]; ring
    rw [e1, e2]
    have n1 := norm_sub_le ((T 0 0 - T 1 1) / 2) μ
    have n2 := norm_sub_le (-((T 0 0 - T 1 1) / 2)) μ
    rw [norm_neg] at n2
    have := norm_nonneg (T 0 1)
    have := norm_nonneg (T 1 0)
    linarith
  have hmain : ‖Δ‖ * (2 * N) ≤ 64 * M := by
    rcases eq_or_lt_of_le hN0 with hN | hNpos
    · rw [← hN]; simp; positivity
    by_cases hI : μ ≠ 0 ∧ N ≤ 32 * ‖μ‖
    · have hne : τ + μ ≠ τ - μ := by
        intro h; apply hI.1; linear_combination h / 2
      have hd := norm_divDiff_le_of_ne hne (hM _ hW1) (hM _ hW2)
      have hn : ‖(τ - μ) - (τ + μ)‖ = 2 * ‖μ‖ := by
        rw [show (τ - μ) - (τ + μ) = (-2 : ℂ) * μ by ring, norm_mul]; norm_num
      rw [hn] at hd
      have hm : 0 < ‖μ‖ := norm_pos_iff.2 hI.1
      rw [le_div_iff₀ (by positivity)] at hd
      have hΔ0 := norm_nonneg Δ
      have : ‖Δ‖ * N ≤ ‖Δ‖ * (32 * ‖μ‖) := mul_le_mul_of_nonneg_left hI.2 hΔ0
      nlinarith
    · have hsmall : 32 * ‖μ‖ < N := by
        by_contra h
        push Not at h
        apply hI
        refine ⟨fun hμ0 => ?_, h⟩
        rw [hμ0, norm_zero] at h; linarith
      have hball : ∀ ρ : ℝ, N / 16 ≤ ρ →
          τ + μ ∈ Metric.closedBall τ (ρ / 2) ∧ τ - μ ∈ Metric.closedBall τ (ρ / 2) := by
        intro ρ hρ
        constructor <;> rw [Metric.mem_closedBall, dist_eq_norm]
        · rw [show τ + μ - τ = μ by ring]; linarith
        · rw [show τ - μ - τ = -μ by ring, norm_neg]; linarith
      by_cases hIIa : N ≤ 4 * |‖T 0 1‖ - ‖T 1 0‖|
      · set ρ := |‖T 0 1‖ - ‖T 1 0‖| / 2 with hρ
        have hρN : N / 8 ≤ ρ := by rw [hρ]; linarith
        have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρN
        obtain ⟨h1, h2⟩ := hball ρ (by linarith)
        have hd := norm_divDiff_le_of_closedBall hρpos (closedBall_subset_slice_half hp T) hM h1 h2
        rw [le_div_iff₀ hρpos] at hd
        have hΔ0 := norm_nonneg Δ
        have : ‖Δ‖ * (N / 8) ≤ ‖Δ‖ * ρ := mul_le_mul_of_nonneg_left hρN hΔ0
        nlinarith
      · push Not at hIIa
        have hρpos : 0 < N / 16 := by positivity
        obtain ⟨h1, h2⟩ := hball (N / 16) le_rfl
        have hd := norm_divDiff_le_of_closedBall hρpos
          (closedBall_subset_balanced hp T hμ hNpos hsmall hIIa) hM h1 h2
        rw [le_div_iff₀ hρpos] at hd
        nlinarith
  have hx0 := lpN_nonneg p x
  calc lpN p ((aeval T f).mulVec x)
      = lpN p (f.eval (τ + μ) • x
          + Δ • (T - algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ + μ)).mulVec x) := by
        rw [hdec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    _ ≤ ‖f.eval (τ + μ)‖ * lpN p x
          + ‖Δ‖ * lpN p ((T - algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ + μ)).mulVec x) := by
        refine (lpN_add_le hp1 _ _).trans ?_
        rw [lpN_smul hp1, lpN_smul hp1]
    _ ≤ M * lpN p x + ‖Δ‖ * (2 * N * lpN p x) :=
        add_le_add (mul_le_mul_of_nonneg_right (hM _ hW1) hx0)
          (mul_le_mul_of_nonneg_left hTl (norm_nonneg _))
    _ = M * lpN p x + (‖Δ‖ * (2 * N)) * lpN p x := by ring
    _ ≤ M * lpN p x + (64 * M) * lpN p x := by
        gcongr
    _ = 65 * M * lpN p x := by ring

/-- `C^W_{2,p} ≤ 65` for every `1 < p < ∞`, in the form `HasWBound p (Fin 2) 65`. -/
theorem hasWBound_two {p : ℝ} (hp : 1 < p) : HasWBound p (Fin 2) 65 := by
  intro T f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lpN_aeval_le hp T f hM0 hM x
  have key : ∀ y : Fin 2 → ℂ, ∑ j, ‖y j‖ ^ p = lpN p y ^ p := fun y => by
    unfold lpN
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [key, key, ← Real.mul_rpow (by positivity) (lpN_nonneg _ _)]
  exact Real.rpow_le_rpow (lpN_nonneg _ _) h hp0.le

/-- **Two-sided bounds for `C^W_{2,p}`.** For `1 < p < ∞` the `ℓ_p^2` Crouzeix-type inequality
holds with the constant `65`, and every admissible constant `K` satisfies
`K ≥ 1/κ_p = p^{1/p} q^{1/q}` (`kappa_mul_ge_one_of_hasWBound`). In particular `C^W_{2,p}` is
finite and `p^{1/p} q^{1/q} ≤ C^W_{2,p} ≤ 65`. -/
theorem crouzeix_two_finite {p : ℝ} (hp : 1 < p) :
    HasWBound p (Fin 2) 65 ∧ ∀ K : ℝ, 0 ≤ K → HasWBound p (Fin 2) K → 1 ≤ K * kappa p :=
  ⟨hasWBound_two hp, fun _ hK h => kappa_mul_ge_one_of_hasWBound hp hK h⟩

end

end OperatorTheoryNotes.LpTwoCrouzeixFiniteness
