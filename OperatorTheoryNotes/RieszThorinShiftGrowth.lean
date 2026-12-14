import Mathlib
import OperatorTheoryNotes.LpWeightedCrouzeixTransfer

/-!
# Riesz–Thorin on `ℂ^ι` and the exact growth `n^{α_p}` on the shift family

Part I is the Riesz–Thorin interpolation theorem for matrices acting on the finite-dimensional
spaces `ℓ_p^ι`, proved by the complex method. Exponents are parametrised by `α = 1/p ∈ [0, 1]`
(`α = 0` is `ℓ_∞`). For a fixed `x` and the extremal dual vector `y` of `B x` one builds the
entire functions `x(z)`, `y(z)` (finite sums of exponentials `a^{s(z)}`), applies Hölder's
inequality on the two boundary lines of the strip `0 ≤ Re z ≤ 1`, and concludes with the
Hadamard three-lines theorem of Mathlib (`Complex.HadamardThreeLines`); the strip is unbounded,
but `z ↦ ⟨B x(z), y(z)⟩` is bounded on it because `Re s(z)` stays in a compact interval.

Part II treats `T = λ + c S` on `ℓ_p^n`, `S` the truncated forward shift (`truncShift`). Put
`n = m + 1`, `ρ = m/(m+1)` and let `M` bound `|f|` on the circle `|z - λ| = |c| ρ`. This circle is
contained in `W_p(T)` for every `1 < p < ∞`; thus `M` is a `p`-independent quantity with
`M ≤ sup_{W_p(T)} |f|` for each `p`.

## Main results

* `holder_nrm`: `|∑ w_j y_j| ≤ ‖w‖_{1/α} ‖y‖_{1/(1-α)}` for `0 ≤ α ≤ 1`.
* `riesz_thorin`: if `‖B x‖_{1/α₀} ≤ M₀ ‖x‖_{1/α₀}` and `‖B x‖_{1/α₁} ≤ M₁ ‖x‖_{1/α₁}` for all
  `x`, then `‖B x‖_{1/α_θ} ≤ M₀^{1-θ} M₁^θ ‖x‖_{1/α_θ}`, `α_θ = (1-θ) α₀ + θ α₁ ∈ (0,1)`.
* `lpN_two_aeval_truncShift_le`: von Neumann's inequality for the truncated shift,
  `‖g(S)‖_{2→2} ≤ max_{|ω|=1} |g(ω)|` (compression of a larger cyclic shift).
* `lpN_two_aeval_shift_le`: `‖f(λ + c S)‖_{2→2} ≤ e M` (diagonal similarity
  `D S D⁻¹ = ρ S` of condition number `ρ^{-m} ≤ e`).
* `circle_subset_spatialRangeN_shift`: the circle `|z - λ| = |c| ρ` lies in `W_p(λ + c S)` for
  every `1 < p < ∞`.
* `lpN_aeval_shift_le`: `‖f(λ + c S)‖_{p→p} ≤ e n^{|1/p - 1/2|} M` for all `1 ≤ p < ∞`.
* `shift_hasWBoundFor`: `‖f(λ + c S)‖_{p→p} ≤ e n^{α_p} sup_{W_p(λ + c S)} |f|`.
* `truncShift_optimal_constant_bounds`: for `S = S_n`, the best constant `K` in
  `‖f(S)‖ ≤ K sup_{W_p(S)} |f|` satisfies `n^{α_p}/2 ≤ K ≤ e n^{α_p}`.
* `lpN_aeval_shift_le_of_interpolation`: for `1 < p ≤ 2` the same bound obtained through
  `riesz_thorin` from the endpoint estimates at `p = 1` (`≤ e √n M`) and `p = 2` (`≤ e M`).

## Remarks

The upper bound in Part II does not need interpolation: the comparison `‖B‖_p ≤ n^{α_p} ‖B‖_2`
(Müller–Tomilov, eq. (4.7) in arXiv:2606.22693v1; `lp_l2_operator_norm_comparison`) and the `ℓ_2` estimate already give
it. Riesz–Thorin gives an independent derivation for `1 < p ≤ 2`.

This settles the order of growth of the Crouzeix-type constant on the family `{λ + c S_n}`
only. Question 4.18 of Müller–Tomilov (arXiv:2606.22693), i.e. `C^W_{n,p} ≤ C'_p n^{α_p}` for
all operators on `ℓ_p^n`, remains OPEN.
-/

open Complex Polynomial Set
open scoped ComplexConjugate

namespace OperatorTheoryNotes.RieszThorinShiftGrowth

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.LpWeightedCrouzeixTransfer

noncomputable section

/-! ## Part I. Riesz–Thorin on `ℂ^ι` -/

section RieszThorin

variable {ι : Type} [Fintype ι]

/-- The `ℓ_{1/α}` norm on `ℂ^ι` for `α ∈ [0, 1]`; `α = 0` is the sup norm. -/
def nrm (α : ℝ) (x : ι → ℂ) : ℝ :=
  if α = 0 then ⨆ j, ‖x j‖ else (∑ j, ‖x j‖ ^ α⁻¹) ^ α

lemma nrm_zero_eq (x : ι → ℂ) : nrm 0 x = ⨆ j, ‖x j‖ := by simp [nrm]

lemma nrm_of_ne {α : ℝ} (hα : α ≠ 0) (x : ι → ℂ) : nrm α x = (∑ j, ‖x j‖ ^ α⁻¹) ^ α := by
  simp [nrm, hα]

lemma nrm_one (x : ι → ℂ) : nrm 1 x = ∑ j, ‖x j‖ := by simp [nrm]

lemma norm_le_nrm_zero (x : ι → ℂ) (j : ι) : ‖x j‖ ≤ nrm 0 x := by
  rw [nrm_zero_eq]
  exact le_ciSup (f := fun i => ‖x i‖) (Set.finite_range _).bddAbove j

lemma nrm_zero_le {x : ι → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖x j‖ ≤ C) : nrm 0 x ≤ C := by
  rw [nrm_zero_eq]; exact Real.iSup_le h hC

lemma nrm_nonneg (α : ℝ) (x : ι → ℂ) : 0 ≤ nrm α x := by
  unfold nrm
  split_ifs
  · exact Real.iSup_nonneg fun j : ι => norm_nonneg (x j)
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- For `α > 0`, `nrm α = lpN (1/α)`. -/
lemma nrm_eq_lpN {α : ℝ} (hα : 0 < α) (x : ι → ℂ) : nrm α x = lpN (1 / α) x := by
  rw [nrm_of_ne hα.ne', lpN, one_div, one_div, inv_inv]

lemma lpN_eq_nrm {p : ℝ} (hp : 0 < p) (x : ι → ℂ) : lpN p x = nrm (1 / p) x := by
  rw [nrm_eq_lpN (by positivity), one_div_one_div]

/-- **Hölder's inequality** in the `α`-parametrisation, including the endpoints `α = 0, 1`. -/
theorem holder_nrm {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (w y : ι → ℂ) :
    ‖∑ j, w j * y j‖ ≤ nrm α w * nrm (1 - α) y := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    rw [sub_zero, nrm_one, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (norm_le_nrm_zero w j) (norm_nonneg _)
  rcases eq_or_lt_of_le h1 with h' | h'
  · subst h'
    rw [sub_self, nrm_one, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (norm_le_nrm_zero y j) (norm_nonneg _)
  have hc := Real.HolderConjugate.inv_one_sub_inv h h'
  have := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hc (f := fun j => ‖w j‖)
    (g := fun j => ‖y j‖) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  rw [nrm_of_ne h.ne', nrm_of_ne (by linarith)]
  simpa only [one_div, inv_inv] using this

/-! ### Complex powers of nonnegative reals -/

/-- `a^s = exp(s log a)` for `a ≠ 0`, and `0^s = 0`. -/
def cpw (a : ℝ) (s : ℂ) : ℂ := if a = 0 then 0 else Complex.exp (s * (Real.log a : ℂ))

lemma differentiable_cpw (a : ℝ) : Differentiable ℂ (cpw a) := by
  unfold cpw
  split_ifs
  · exact differentiable_const _
  · exact (differentiable_id.mul_const _).cexp

lemma norm_cpw_of_pos {a : ℝ} (ha : 0 < a) (s : ℂ) : ‖cpw a s‖ = a ^ s.re := by
  simp only [cpw, ha.ne', ↓reduceIte]
  rw [Complex.norm_exp, Real.rpow_def_of_pos ha]
  congr 1
  simp [Complex.mul_re, mul_comm]

lemma norm_cpw_le_exp (a : ℝ) (s : ℂ) : ‖cpw a s‖ ≤ Real.exp (|Real.log a| * |s.re|) := by
  unfold cpw
  split_ifs
  · simpa using (Real.exp_pos _).le
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (s * (Real.log a : ℂ)).re = s.re * Real.log a := by simp [Complex.mul_re]
    rw [this, mul_comm, ← abs_mul]
    exact le_abs_self _

lemma cpw_ofReal {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) : cpw a t = ((a ^ t : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp [cpw, Real.zero_rpow ht.ne']
  · simp only [cpw, h.ne', ↓reduceIte]
    rw [Real.rpow_def_of_pos h, Complex.ofReal_exp]
    congr 1; push_cast; ring

lemma cpw_one {a : ℝ} (ha : 0 ≤ a) : cpw a 1 = a := by
  have := cpw_ofReal ha one_pos
  simpa using this

/-- Bound on `|a^s|` used on the boundary lines. -/
lemma norm_cpw_le_of_re {a : ℝ} (ha : 0 ≤ a) {s : ℂ} {t : ℝ} (hs : s.re = t) :
    ‖cpw a s‖ ≤ (if t = 0 then 1 else a ^ t) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [cpw, ite_true, norm_zero]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg le_rfl _
  · rw [norm_cpw_of_pos h, hs]
    split_ifs with h0
    · rw [h0, Real.rpow_zero]
    · exact le_rfl

/-- The analytic family has `nrm γ ≤ 1` on a boundary line. -/
lemma nrm_family_le_one {p γ : ℝ} (hp : 0 < p) (hγ0 : 0 ≤ γ) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ j, a j ^ p = 1) (u : ι → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) {s : ℂ} (hs : s.re = p * γ) :
    nrm γ (fun j => u j * cpw (a j) s) ≤ 1 := by
  have hbd : ∀ j, ‖u j * cpw (a j) s‖ ≤ (if p * γ = 0 then 1 else a j ^ (p * γ)) := by
    intro j
    rw [norm_mul]
    calc ‖u j‖ * ‖cpw (a j) s‖ ≤ 1 * ‖cpw (a j) s‖ :=
          mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact norm_cpw_le_of_re (ha j) hs
  rcases eq_or_lt_of_le hγ0 with h | h
  · subst h
    refine nrm_zero_le zero_le_one fun j => ?_
    simpa using hbd j
  · have hpγ : p * γ ≠ 0 := by positivity
    rw [nrm_of_ne h.ne']
    have hle : ∑ j, ‖u j * cpw (a j) s‖ ^ γ⁻¹ ≤ 1 := by
      calc ∑ j, ‖u j * cpw (a j) s‖ ^ γ⁻¹ ≤ ∑ j, (a j ^ (p * γ)) ^ γ⁻¹ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := hbd j
            simp only [hpγ, ↓reduceIte] at this
            exact Real.rpow_le_rpow (norm_nonneg _) this (by positivity)
        _ = ∑ j, a j ^ p := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Real.rpow_mul (ha j), mul_assoc, mul_inv_cancel₀ h.ne', mul_one]
        _ = 1 := hsum
    calc (∑ j, ‖u j * cpw (a j) s‖ ^ γ⁻¹) ^ γ ≤ 1 ^ γ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            hle h.le
      _ = 1 := Real.one_rpow _

/-- The phase `x / |x|` (with phase `1` at `0`). -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma norm_phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

lemma phase_mul_norm (z : ℂ) : phase z * (‖z‖ : ℂ) = z := by
  unfold phase
  split_ifs with h
  · simp [h]
  · rw [div_mul_cancel₀]; exact_mod_cast norm_ne_zero_iff.mpr h

lemma mul_conj_phase (z : ℂ) : z * conj (phase z) = (‖z‖ : ℂ) := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    field_simp
    push_cast; ring


/-- The affine exponent `α(z) = (1 - z) α₀ + z α₁`. -/
def alphaZ (α₀ α₁ : ℝ) (z : ℂ) : ℂ := (1 - z) * α₀ + z * α₁

lemma alphaZ_re (α₀ α₁ : ℝ) (z : ℂ) :
    (alphaZ α₀ α₁ z).re = (1 - z.re) * α₀ + z.re * α₁ := by
  simp [alphaZ, Complex.mul_re]

lemma differentiable_alphaZ (α₀ α₁ : ℝ) : Differentiable ℂ (alphaZ α₀ α₁) := by
  unfold alphaZ; fun_prop

lemma convex_comb_mem {α₀ α₁ t : ℝ} (h₀0 : 0 ≤ α₀) (h₀1 : α₀ ≤ 1) (h₁0 : 0 ≤ α₁)
    (h₁1 : α₁ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (1 - t) * α₀ + t * α₁ ∧ (1 - t) * α₀ + t * α₁ ≤ 1 := by
  constructor <;> nlinarith

/-- **Riesz–Thorin, normalised form.** Here `Σ |x_j|^{p_θ} = 1`, `p_θ = 1/α_θ`. -/
theorem riesz_thorin_normalized {α₀ α₁ θ : ℝ} (h₀0 : 0 ≤ α₀) (h₀1 : α₀ ≤ 1) (h₁0 : 0 ≤ α₁)
    (h₁1 : α₁ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < (1 - θ) * α₀ + θ * α₁) (hlt : (1 - θ) * α₀ + θ * α₁ < 1)
    (B : Matrix ι ι ℂ) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hB₀ : ∀ x, nrm α₀ (B.mulVec x) ≤ M₀ * nrm α₀ x)
    (hB₁ : ∀ x, nrm α₁ (B.mulVec x) ≤ M₁ * nrm α₁ x)
    (x : ι → ℂ) (hx : ∑ j, ‖x j‖ ^ ((1 - θ) * α₀ + θ * α₁)⁻¹ = 1) :
    nrm ((1 - θ) * α₀ + θ * α₁) (B.mulVec x) ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  set αθ := (1 - θ) * α₀ + θ * α₁ with hαθ
  set p := αθ⁻¹ with hp
  have hp0 : 0 < p := inv_pos.mpr hpos
  have hp1 : 1 < p := (one_lt_inv₀ hpos).mpr hlt
  have hpα : p * αθ = 1 := inv_mul_cancel₀ hpos.ne'
  set w := B.mulVec x with hw
  have hS0' : 0 ≤ ∑ k, ‖w k‖ ^ p := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hS0' with hw0 | hS0
  · rw [nrm_of_ne hpos.ne', ← hp, ← hw0, Real.zero_rpow hpos.ne']
    positivity
  set ρ := (∑ k, ‖w k‖ ^ p) ^ αθ with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hS0 _
  have hρp : ρ ^ p = ∑ k, ‖w k‖ ^ p := by
    rw [hρ, ← Real.rpow_mul hS0', mul_comm, hpα, Real.rpow_one]
  set b : ι → ℝ := fun k => ‖w k‖ / ρ with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => div_nonneg (norm_nonneg _) hρ0.le
  have hbsum : ∑ k, b k ^ p = 1 := by
    simp_rw [hb, Real.div_rpow (norm_nonneg _) hρ0.le]
    rw [← Finset.sum_div, ← hρp, div_self (Real.rpow_pos_of_pos hρ0 _).ne']
  set xz : ℂ → ι → ℂ := fun z j => phase (x j) * cpw ‖x j‖ (p * alphaZ α₀ α₁ z) with hxz
  set yz : ℂ → ι → ℂ := fun z k => conj (phase (w k)) * cpw (b k) (p * (1 - alphaZ α₀ α₁ z))
    with hyz
  set F : ℂ → ℂ := fun z => ∑ k, (B.mulVec (xz z)) k * yz z k with hF
  -- real parts of the exponents
  have hre1 : ∀ z : ℂ, ((p : ℂ) * alphaZ α₀ α₁ z).re = p * ((1 - z.re) * α₀ + z.re * α₁) := by
    intro z; rw [Complex.re_ofReal_mul, alphaZ_re]
  have hre2 : ∀ z : ℂ, ((p : ℂ) * (1 - alphaZ α₀ α₁ z)).re
      = p * (1 - ((1 - z.re) * α₀ + z.re * α₁)) := by
    intro z; rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, alphaZ_re]
  -- analyticity
  have hdiff : Differentiable ℂ F := by
    have hα := differentiable_alphaZ α₀ α₁
    have hx' : ∀ j, Differentiable ℂ (fun z => xz z j) := fun j =>
      (differentiable_const _).mul
        ((differentiable_cpw _).comp ((differentiable_const _).mul hα))
    have hy' : ∀ k, Differentiable ℂ (fun z => yz z k) := fun k =>
      (differentiable_const _).mul
        ((differentiable_cpw _).comp ((differentiable_const _).mul
          ((differentiable_const _).sub hα)))
    have : F = fun z => ∑ k, (∑ j, B k j * xz z j) * yz z k := by
      funext z; simp only [hF, Matrix.mulVec, dotProduct]
    rw [this]
    fun_prop
  -- boundedness on the closed strip
  set C : ℝ := ∑ k, (∑ j, ‖B k j‖ * Real.exp (|Real.log ‖x j‖| * p))
      * Real.exp (|Real.log (b k)| * p) with hC
  have hbdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have ht : 0 ≤ z.re ∧ z.re ≤ 1 := hz
    obtain ⟨hA0, hA1⟩ := convex_comb_mem h₀0 h₀1 h₁0 h₁1 ht.1 ht.2
    have hxb : ∀ j, ‖xz z j‖ ≤ Real.exp (|Real.log ‖x j‖| * p) := by
      intro j
      simp only [hxz, norm_mul]
      calc ‖phase (x j)‖ * ‖cpw ‖x j‖ (p * alphaZ α₀ α₁ z)‖
          ≤ 1 * Real.exp (|Real.log ‖x j‖| * |((p : ℂ) * alphaZ α₀ α₁ z).re|) :=
            mul_le_mul (norm_phase_le _) (norm_cpw_le_exp _ _) (norm_nonneg _) zero_le_one
        _ ≤ Real.exp (|Real.log ‖x j‖| * p) := by
            rw [one_mul, hre1, abs_of_nonneg (mul_nonneg hp0.le hA0)]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    have hyb : ∀ k, ‖yz z k‖ ≤ Real.exp (|Real.log (b k)| * p) := by
      intro k
      simp only [hyz, norm_mul]
      calc ‖conj (phase (w k))‖ * ‖cpw (b k) (p * (1 - alphaZ α₀ α₁ z))‖
          ≤ 1 * Real.exp (|Real.log (b k)| * |((p : ℂ) * (1 - alphaZ α₀ α₁ z)).re|) :=
            mul_le_mul (by rw [Complex.norm_conj]; exact norm_phase_le _) (norm_cpw_le_exp _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ Real.exp (|Real.log (b k)| * p) := by
            rw [one_mul, hre2, abs_of_nonneg (mul_nonneg hp0.le (by linarith))]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    show ‖F z‖ ≤ C
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    refine mul_le_mul ?_ (hyb k) (norm_nonneg _) (Finset.sum_nonneg fun j _ => by positivity)
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hxb j) (norm_nonneg _)
  -- boundary estimates
  have hedge : ∀ (t α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (M : ℝ), 0 ≤ M →
      (∀ y, nrm α (B.mulVec y) ≤ M * nrm α y) →
      (∀ z : ℂ, z.re = t → (1 - z.re) * α₀ + z.re * α₁ = α) →
      ∀ z : ℂ, z.re = t → ‖F z‖ ≤ M := by
    intro t α hα0 hα1 M hM hBM hαt z hz
    have hz' := hαt z hz
    have h1 : nrm α (xz z) ≤ 1 :=
      nrm_family_le_one hp0 hα0 (fun j => ‖x j‖) (fun j => norm_nonneg _) hx
        (fun j => phase (x j)) (fun j => norm_phase_le _) (by rw [hre1, hz'])
    have h2 : nrm (1 - α) (yz z) ≤ 1 :=
      nrm_family_le_one hp0 (by linarith) b hb0 hbsum (fun k => conj (phase (w k)))
        (fun k => by rw [Complex.norm_conj]; exact norm_phase_le _) (by rw [hre2, hz'])
    calc ‖F z‖ ≤ nrm α (B.mulVec (xz z)) * nrm (1 - α) (yz z) := holder_nrm hα0 hα1 _ _
      _ ≤ (M * nrm α (xz z)) * 1 :=
          mul_le_mul (hBM _) h2 (nrm_nonneg _ _) (mul_nonneg hM (nrm_nonneg _ _))
      _ ≤ M * 1 * 1 := by gcongr
      _ = M := by ring
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ M₀ := fun z hz =>
    hedge 0 α₀ h₀0 h₀1 M₀ hM₀ hB₀ (fun z hz => by rw [hz]; ring) z hz
  have hb' : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ M₁ := fun z hz =>
    hedge 1 α₁ h₁0 h₁1 M₁ hM₁ hB₁ (fun z hz => by rw [hz]; ring) z hz
  have hθmem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    show (θ : ℂ).re ∈ Icc (0 : ℝ) 1
    simp [hθ0, hθ1]
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hθmem
    hdiff.diffContOnCl hbdd ha hb'
  simp only [Complex.ofReal_re] at h3
  -- evaluation at `θ`
  have hpαC : (p : ℂ) * alphaZ α₀ α₁ θ = 1 := by
    rw [alphaZ]
    have h : ((p * ((1 - θ) * α₀ + θ * α₁) : ℝ) : ℂ) = 1 := by rw [← hαθ, hpα]; simp
    push_cast at h
    exact h
  have hpβC : (p : ℂ) * (1 - alphaZ α₀ α₁ θ) = ((p - 1 : ℝ) : ℂ) := by
    rw [mul_sub, hpαC]; push_cast; ring
  have hxθ : xz θ = x := by
    funext j
    simp only [hxz, hpαC, cpw_one (norm_nonneg _), phase_mul_norm]
  have hyθ : ∀ k, yz θ k = conj (phase (w k)) * ((b k ^ (p - 1) : ℝ) : ℂ) := by
    intro k
    simp only [hyz, hpβC, cpw_ofReal (hb0 k) (by linarith : (0 : ℝ) < p - 1)]
  have hFθ : F θ = (ρ : ℂ) := by
    simp only [hF, hxθ, hyθ, ← hw]
    have : ∀ k, w k * (conj (phase (w k)) * ((b k ^ (p - 1) : ℝ) : ℂ))
        = ((ρ * b k ^ p : ℝ) : ℂ) := by
      intro k
      rw [← mul_assoc, mul_conj_phase]
      have hwk : ‖w k‖ = ρ * b k := by
        rw [hb]; field_simp
      rw [hwk, ← Complex.ofReal_mul, mul_assoc,
        ← Real.rpow_one_add' (hb0 k) (by linarith), add_sub_cancel]
    simp_rw [this]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, hbsum, mul_one]
  rw [hFθ, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h3
  rw [nrm_of_ne hpos.ne']
  exact h3

/-- **Riesz–Thorin interpolation theorem for matrices on `ℓ_p^ι`.** Let `0 ≤ α₀, α₁ ≤ 1`,
`θ ∈ [0, 1]` and `α_θ = (1 - θ) α₀ + θ α₁ ∈ (0, 1)`. If `‖B x‖_{1/α_i} ≤ M_i ‖x‖_{1/α_i}`
(`i = 0, 1`) for all `x`, then `‖B x‖_{1/α_θ} ≤ M₀^{1-θ} M₁^θ ‖x‖_{1/α_θ}` for all `x`. -/
theorem riesz_thorin {α₀ α₁ θ : ℝ} (h₀0 : 0 ≤ α₀) (h₀1 : α₀ ≤ 1) (h₁0 : 0 ≤ α₁)
    (h₁1 : α₁ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpos : 0 < (1 - θ) * α₀ + θ * α₁) (hlt : (1 - θ) * α₀ + θ * α₁ < 1)
    (B : Matrix ι ι ℂ) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hB₀ : ∀ x, nrm α₀ (B.mulVec x) ≤ M₀ * nrm α₀ x)
    (hB₁ : ∀ x, nrm α₁ (B.mulVec x) ≤ M₁ * nrm α₁ x) (x : ι → ℂ) :
    nrm ((1 - θ) * α₀ + θ * α₁) (B.mulVec x)
      ≤ M₀ ^ (1 - θ) * M₁ ^ θ * nrm ((1 - θ) * α₀ + θ * α₁) x := by
  set αθ := (1 - θ) * α₀ + θ * α₁ with hαθ
  have hq : 1 ≤ 1 / αθ := by rw [le_div_iff₀ hpos]; linarith
  have hsmul : ∀ (c : ℂ) (y : ι → ℂ), nrm αθ (c • y) = ‖c‖ * nrm αθ y := by
    intro c y
    rw [nrm_eq_lpN hpos, nrm_eq_lpN hpos, lpN_smul hq]
  set N := nrm αθ x with hN
  have hN0 : 0 ≤ N := nrm_nonneg _ _
  rcases eq_or_lt_of_le hN0 with h0 | h0
  · -- `x = 0`
    have hx0 : x = 0 := by
      have hsum : ∑ j, ‖x j‖ ^ αθ⁻¹ = 0 := by
        have := h0.symm
        rw [hN, nrm_of_ne hpos.ne'] at this
        exact (Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _) hpos.ne').1 this
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        Real.rpow_nonneg (norm_nonneg (x j)) αθ⁻¹)).1 hsum j (Finset.mem_univ _)
      rw [Real.rpow_eq_zero (norm_nonneg _) (inv_pos.mpr hpos).ne'] at this
      simpa using this
    rw [hx0, Matrix.mulVec_zero, ← h0, mul_zero]
    have : nrm αθ (0 : ι → ℂ) = 0 := by
      have := hsmul 0 0
      simpa using this
    rw [this]
  · set x' : ι → ℂ := ((N⁻¹ : ℝ) : ℂ) • x with hx'
    have hnx' : nrm αθ x' = 1 := by
      rw [hx', hsmul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN0),
        inv_mul_cancel₀ h0.ne']
    have hsum' : ∑ j, ‖x' j‖ ^ αθ⁻¹ = 1 := by
      have h := hnx'
      rw [nrm_of_ne hpos.ne'] at h
      have h2 := congrArg (fun t : ℝ => t ^ αθ⁻¹) h
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
        mul_inv_cancel₀ hpos.ne', Real.rpow_one, Real.one_rpow] at h2
    have key := riesz_thorin_normalized h₀0 h₀1 h₁0 h₁1 hθ0 hθ1 hpos hlt B hM₀ hM₁ hB₀ hB₁ x'
      hsum'
    rw [hx', Matrix.mulVec_smul, hsmul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN0)] at key
    have := mul_le_mul_of_nonneg_left key hN0
    rwa [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul, mul_comm N] at this

end RieszThorin

/-! ## Part II. The shift family `λ + c S` -/

section Shift

lemma truncShift_mulVec_zero (m : ℕ) (x : Fin (m + 1) → ℂ) :
    ((truncShift (m + 1)).mulVec x) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct, truncShift]

lemma truncShift_mulVec_succ (m : ℕ) (x : Fin (m + 1) → ℂ) (k : Fin m) :
    ((truncShift (m + 1)).mulVec x) k.succ = x k.castSucc := by
  simp only [Matrix.mulVec, dotProduct, truncShift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single k.castSucc]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    apply hj
    ext
    simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega
  · simp

/-- For `|v| = 1` the point `λ + c v m/(m+1)` lies in `W_p(λ + c S)` on `ℓ_p^{m+1}`; it is
attained at `x_j = (m+1)^{-1/p} \bar v^j`. -/
theorem shift_point_mem_spatialRangeN {p : ℝ} (hp : 0 < p) (m : ℕ) (lam c v : ℂ)
    (hv : ‖v‖ = 1) :
    lam + c * v * ((m : ℂ) / ((m : ℂ) + 1))
      ∈ spatialRangeN p (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
        + c • truncShift (m + 1)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set c0 : ℝ := ((m : ℝ) + 1) ^ (-(1 / p)) with hc0
  have hc0pos : 0 < c0 := Real.rpow_pos_of_pos hm1 _
  have hc0p : c0 ^ p = 1 / ((m : ℝ) + 1) := by
    rw [hc0, ← Real.rpow_mul hm1.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one,
      one_div]
  set cv := conj v with hcv
  have hcv1 : ‖cv‖ = 1 := by rw [hcv, Complex.norm_conj, hv]
  have hvv : cv * v = 1 := by
    rw [hcv, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  have hpow : ∀ k : ℕ, cv ^ k * v ^ k = 1 := fun k => by rw [← mul_pow, hvv, one_pow]
  set x : Fin (m + 1) → ℂ := fun j => (c0 : ℂ) * cv ^ (j : ℕ) with hx
  have hxn : ∀ j, ‖x j‖ = c0 := fun j => by
    simp [hx, norm_pow, hcv1, abs_of_pos hc0pos]
  have hxc : ∀ j, conj (x j) = (c0 : ℂ) * v ^ (j : ℕ) := fun j => by
    simp [hx, hcv, map_pow]
  have hsum : ∑ j, ‖x j‖ ^ p = 1 := by
    simp only [hxn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc0p]
    push_cast; field_simp
  set E : ℂ := ((c0 ^ (p - 2) : ℝ) : ℂ) * (c0 : ℂ) ^ 2 with hE
  have hE1 : E = 1 / ((m : ℂ) + 1) := by
    rw [hE, ← Complex.ofReal_pow, ← Complex.ofReal_mul, rpow_sub_two_mul_sq hc0pos, hc0p]
    push_cast; ring
  refine ⟨x, hsum, ?_⟩
  unfold pairingN
  have hT : ∀ j, ((lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      + c • truncShift (m + 1)).mulVec x) j = lam * x j + c * ((truncShift (m + 1)).mulVec x) j := by
    intro j
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp_rw [hT, hxn, hxc]
  rw [Fin.sum_univ_succ]
  simp_rw [truncShift_mulVec_zero, truncShift_mulVec_succ]
  have h0 : (lam * x 0 + c * 0) * ((c0 : ℂ) * v ^ ((0 : Fin (m + 1)) : ℕ))
      * ((c0 ^ (p - 2) : ℝ) : ℂ) = lam * E := by
    simp only [hx, hE, Fin.val_zero, pow_zero]; ring
  have hs : ∀ k : Fin m, (lam * x k.succ + c * x k.castSucc)
      * ((c0 : ℂ) * v ^ ((k.succ : Fin (m + 1)) : ℕ)) * ((c0 ^ (p - 2) : ℝ) : ℂ)
      = (lam + c * v) * E := by
    intro k
    simp only [hx, hE, Fin.val_succ, Fin.val_castSucc]
    linear_combination (lam * (c0 : ℂ) ^ 2 * ((c0 ^ (p - 2) : ℝ) : ℂ)) * hpow ((k : ℕ) + 1)
      + (c * v * (c0 : ℂ) ^ 2 * ((c0 ^ (p - 2) : ℝ) : ℂ)) * hpow (k : ℕ)
  rw [h0]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hE1]
  have hm1C : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

/-- **The circle `|z - λ| = |c| m/(m+1)` lies in `W_p(λ + c S)` for every `p > 0`.** In particular
`sup_{circle} |f| ≤ sup_{W_p(λ + c S)} |f|` for every `1 < p < ∞`, with a circle independent
of `p`. -/
theorem circle_subset_spatialRangeN_shift {p : ℝ} (hp : 0 < p) (m : ℕ) (lam c : ℂ) (z : ℂ)
    (hz : ‖z - lam‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1))) :
    z ∈ spatialRangeN p (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
        + c • truncShift (m + 1)) := by
  by_cases hdeg : c = 0 ∨ m = 0
  · have hzl : z = lam := by
      have : ‖z - lam‖ = 0 := by rcases hdeg with h | h <;> simp [hz, h]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    have h := shift_point_mem_spatialRangeN hp m lam c 1 (by simp)
    have : lam + c * 1 * ((m : ℂ) / ((m : ℂ) + 1)) = z := by
      rcases hdeg with h | h <;> simp [h, hzl]
    rwa [this] at h
  · rw [not_or] at hdeg
    obtain ⟨hc, hm0⟩ := hdeg
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hden : c * ((m : ℂ) / ((m : ℂ) + 1)) ≠ 0 := mul_ne_zero hc (div_ne_zero hmC hm1)
    have hnden : ‖c * ((m : ℂ) / ((m : ℂ) + 1))‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) := by
      rw [norm_mul, norm_div]
      congr 2
      · exact Complex.norm_natCast m
      · rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
    set v := (z - lam) / (c * ((m : ℂ) / ((m : ℂ) + 1))) with hvdef
    have hv : ‖v‖ = 1 := by
      rw [hvdef, norm_div, hz, ← hnden, div_self (norm_ne_zero_iff.mpr hden)]
    have h := shift_point_mem_spatialRangeN hp m lam c v hv
    have hz' : lam + c * v * ((m : ℂ) / ((m : ℂ) + 1)) = z := by
      rw [hvdef]; field_simp; ring
    rwa [hz'] at h

/-! ### Von Neumann's inequality for the truncated shift -/

lemma aeval_cyclicShift_apply_castAdd {n d : ℕ} (g : ℂ[X]) (hd : g.natDegree < d)
    (i j : Fin n) :
    (aeval (cyclicShift (n + d)) g) (Fin.castAdd d i) (Fin.castAdd d j)
      = (aeval (truncShift n) g) i j := by
  have hdeg : g.natDegree < n + d := by omega
  rw [aeval_cyclicShift_apply g hdeg, aeval_truncShift_apply]
  simp only [Fin.val_castAdd]
  have hterm : ∀ k ∈ Finset.range (n + d),
      (if (i : ℕ) = ((j : ℕ) + k) % (n + d) then g.coeff k else 0)
        = if (i : ℕ) - j = k ∧ (j : ℕ) ≤ i then g.coeff k else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hi := i.isLt
    have hj := j.isLt
    by_cases hlt : (j : ℕ) + k < n + d
    · rw [Nat.mod_eq_of_lt hlt]
      by_cases h1 : (i : ℕ) = j + k
      · rw [ite_eq_left h1, ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    · have hmod : ((j : ℕ) + k) % (n + d) = (j : ℕ) + k - (n + d) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hc : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc]
      simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hji : (j : ℕ) ≤ i
  · rw [ite_eq_left hji]
    simp only [hji, and_true]
    rw [Finset.sum_ite_eq]
    rw [ite_eq_left (Finset.mem_range.mpr (by have := i.isLt; omega))]
  · rw [ite_eq_right hji]
    simp [hji]

/-- **Von Neumann's inequality for the truncated shift**: `‖g(S_n) x‖_2 ≤ M ‖x‖_2` whenever
`|g| ≤ M` on the unit circle. Proof: `g(S_n)` is a compression of `g(U_{n+d})`, `U` the
cyclic shift, `d > deg g`. -/
theorem lpN_two_aeval_truncShift_le {n : ℕ} (g : ℂ[X]) {M : ℝ}
    (hM : ∀ ω : ℂ, ‖ω‖ = 1 → ‖g.eval ω‖ ≤ M) (x : Fin n → ℂ) :
    lpN 2 ((aeval (truncShift n) g).mulVec x) ≤ M * lpN 2 x := by
  set d := g.natDegree + 1 with hd
  have hdeg : g.natDegree < d := by omega
  set xt : Fin (n + d) → ℂ := Fin.append x 0 with hxt
  have hN : 1 ≤ n + d := by omega
  have hroot : ∀ ω : ℂ, ω ^ (n + d) = 1 → ‖g.eval ω‖ ≤ M :=
    fun ω hω => hM ω (Complex.norm_eq_one_of_pow_eq_one hω (by omega))
  have hcyc := lpN_two_aeval_cyclicShift_le hN g hroot xt
  have hcomp : ∀ i : Fin n, ((aeval (cyclicShift (n + d)) g).mulVec xt) (Fin.castAdd d i)
      = ((aeval (truncShift n) g).mulVec x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    simp only [hxt, Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, aeval_cyclicShift_apply_castAdd g hdeg]
  have hle : lpN 2 ((aeval (truncShift n) g).mulVec x)
      ≤ lpN 2 ((aeval (cyclicShift (n + d)) g).mulVec xt) := by
    unfold lpN
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by norm_num)
    rw [Fin.sum_univ_add]
    simp_rw [hcomp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hxe : lpN 2 xt = lpN 2 x := by
    unfold lpN
    rw [Fin.sum_univ_add]
    simp [hxt, Fin.append_left, Fin.append_right]
  rw [hxe] at hcyc
  exact hle.trans hcyc

/-! ### The `ℓ_2` estimate via a diagonal similarity -/

lemma one_add_inv_pow_le_exp {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) :
    (((m : ℝ) + 1) / m) ^ j ≤ Real.exp 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : ((m : ℝ) + 1) / m = 1 / m + 1 := by field_simp; ring
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) / m := by
    rw [hb]; have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  calc (((m : ℝ) + 1) / m) ^ j ≤ (((m : ℝ) + 1) / m) ^ m := pow_le_pow_right₀ h1 hj
    _ ≤ (Real.exp (1 / m)) ^ m := by
        rw [hb]; exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- The shift family as a polynomial in `S`: `f(λ + a S) = g(S)` with `g(w) = f(λ + a w)`. -/
lemma aeval_shift_eq_comp {n : ℕ} (lam a : ℂ) (f : ℂ[X]) :
    aeval (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + a • truncShift n) f
      = aeval (truncShift n) (f.comp (C lam + C a * X)) := by
  rw [Polynomial.aeval_comp]
  congr 1
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- Diagonal similarity `D (λ + c S) D⁻¹ = λ + c ρ S`, `D = diag(ρ^i)`. -/
lemma diag_conj_shift {n : ℕ} (lam c ρ : ℂ) (hρ : ρ ≠ 0) :
    Matrix.diagonal (fun i : Fin n => ρ ^ (i : ℕ))
        * (lam • (1 : Matrix (Fin n) (Fin n) ℂ) + c • truncShift n)
        * Matrix.diagonal (fun i : Fin n => ρ⁻¹ ^ (i : ℕ))
      = lam • (1 : Matrix (Fin n) (Fin n) ℂ) + (c * ρ) • truncShift n := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, truncShift, Matrix.of_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have : ¬ ((i : ℕ) = i + 1) := by omega
    simp only [↓reduceIte, this, mul_one, mul_zero, add_zero]
    rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ, one_pow, one_mul]
  · simp only [hij, ↓reduceIte, mul_zero, zero_add]
    by_cases h1 : (i : ℕ) = j + 1
    · simp only [h1, ↓reduceIte, mul_one]
      rw [pow_succ, inv_pow]
      field_simp
    · simp [h1]

/-- **`ℓ_2` estimate on the shift family.** On `ℂ^{m+1}`, if `|f| ≤ M` on the circle
`|z - λ| = |c| m/(m+1)`, then `‖f(λ + c S)‖_{2→2} ≤ e M`. -/
theorem lpN_two_aeval_shift_le (m : ℕ) (lam c : ℂ) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z, ‖z - lam‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) → ‖f.eval z‖ ≤ M)
    (x : Fin (m + 1) → ℂ) :
    lpN 2 ((aeval (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      + c • truncShift (m + 1)) f).mulVec x) ≤ Real.exp 1 * M * lpN 2 x := by
  set ρ : ℝ := (m : ℝ) / ((m : ℝ) + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith
  have hfM : ∀ ω : ℂ, ‖ω‖ = 1 → ‖(f.comp (C lam + C (c * ρ) * X)).eval ω‖ ≤ M := by
    intro ω hω
    simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X]
    refine hf _ ?_
    rw [add_sub_cancel_left, norm_mul, norm_mul, hω, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hfM 1 (by simp))
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- `S = 0` on `ℂ^1`
    subst hm
    have hS : truncShift 1 = 0 := by
      ext i j; simp [truncShift]
    have heq : aeval (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ) + c • truncShift 1) f
        = aeval (truncShift 1) (f.comp (C lam + C (c * ρ) * X)) := by
      rw [aeval_shift_eq_comp, hS]
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [heq]
    refine (lpN_two_aeval_truncShift_le _ hfM x).trans ?_
    have h0 := mul_le_mul_of_nonneg_right he1 (mul_nonneg hM0 (lpN_nonneg 2 x))
    linarith
  · have hρpos : 0 < ρ := by positivity
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
    set D := Matrix.diagonal (fun i : Fin (m + 1) => (ρ : ℂ) ^ (i : ℕ)) with hD
    set Dinv := Matrix.diagonal (fun i : Fin (m + 1) => (ρ : ℂ)⁻¹ ^ (i : ℕ)) with hDinv
    have hDD : D * Dinv = 1 := by
      rw [hD, hDinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      rw [← mul_pow, mul_inv_cancel₀ hρC, one_pow]
    have hDD' : Dinv * D = 1 := by
      rw [hD, hDinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      rw [← mul_pow, inv_mul_cancel₀ hρC, one_pow]
    set A := lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + c • truncShift (m + 1) with hA
    have hconj := aeval_conj D Dinv A hDD hDD' f
    rw [hD, hDinv, hA, diag_conj_shift lam c (ρ : ℂ) hρC, ← hD, ← hDinv, ← hA,
      aeval_shift_eq_comp] at hconj
    set G := aeval (truncShift (m + 1)) (f.comp (C lam + C (c * ρ) * X)) with hG
    have hfA : aeval A f = Dinv * G * D := by
      calc aeval A f = (Dinv * D) * aeval A f * (Dinv * D) := by
            rw [hDD', Matrix.one_mul, Matrix.mul_one]
        _ = Dinv * (D * aeval A f * Dinv) * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * G * D := by rw [← hconj]
    rw [hfA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : lpN 2 (D.mulVec x) ≤ 1 * lpN 2 x :=
      lpN_diagonal_mulVec_le (by norm_num) _ zero_le_one (fun i => by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
        exact pow_le_one₀ hρ0 hρ1) x
    have h2 := lpN_two_aeval_truncShift_le _ hfM (D.mulVec x)
    have h3 : lpN 2 (Dinv.mulVec (G.mulVec (D.mulVec x)))
        ≤ Real.exp 1 * lpN 2 (G.mulVec (D.mulVec x)) :=
      lpN_diagonal_mulVec_le (by norm_num) _ (Real.exp_pos 1).le (fun i => by
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0, inv_pow,
          ← inv_pow, hρ, inv_div]
        exact one_add_inv_pow_le_exp hm (by have := i.isLt; omega)) _
    calc lpN 2 (Dinv.mulVec (G.mulVec (D.mulVec x)))
        ≤ Real.exp 1 * lpN 2 (G.mulVec (D.mulVec x)) := h3
      _ ≤ Real.exp 1 * (M * lpN 2 (D.mulVec x)) := by gcongr
      _ ≤ Real.exp 1 * (M * (1 * lpN 2 x)) := by gcongr
      _ = Real.exp 1 * M * lpN 2 x := by ring

/-! ### Exact growth on `ℓ_p` -/

/-- **`‖f(λ + c S)‖_{p→p} ≤ e n^{|1/p - 1/2|} M`** on `ℓ_p^n`, `n = m + 1`, `1 ≤ p < ∞`, where
`M` bounds `|f|` on the `p`-independent circle `|z - λ| = |c| m/(m+1)`. -/
theorem lpN_aeval_shift_le {p : ℝ} (hp : 1 ≤ p) (m : ℕ) (lam c : ℂ) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z, ‖z - lam‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) → ‖f.eval z‖ ≤ M)
    (x : Fin (m + 1) → ℂ) :
    lpN p ((aeval (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      + c • truncShift (m + 1)) f).mulVec x)
      ≤ Real.exp 1 * ((m : ℝ) + 1) ^ |1 / p - 1 / 2| * M * lpN p x := by
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hf (lam + c * ((m : ℝ) / ((m : ℝ) + 1) : ℝ)) ?_)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := lp_l2_operator_norm_comparison hp _ (mul_nonneg (Real.exp_pos 1).le hM0)
    (lpN_two_aeval_shift_le m lam c f hf) x
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  calc _ ≤ ((m : ℝ) + 1) ^ |1 / p - 1 / 2| * (Real.exp 1 * M) * lpN p x := h
    _ = _ := by ring

/-- **Crouzeix-type bound with exact exponent on the shift family.** For `1 < p < ∞`,
`‖f(λ + c S)‖_{p→p} ≤ e n^{|1/p - 1/2|} sup_{W_p(λ + c S)} |f|` on `ℓ_p^n`, `n = m + 1`. -/
theorem shift_hasWBoundFor {p : ℝ} (hp : 1 < p) (m : ℕ) (lam c : ℂ) :
    HasWBoundFor p (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + c • truncShift (m + 1))
      (Real.exp 1 * ((m : ℝ) + 1) ^ |1 / p - 1 / 2|) := by
  intro f M hM0 hM x
  have hp0 : 0 < p := by linarith
  have h := lpN_aeval_shift_le hp.le m lam c f
    (fun z hz => hM z (circle_subset_spatialRangeN_shift hp0 m lam c z hz)) x
  have hK : 0 ≤ Real.exp 1 * ((m : ℝ) + 1) ^ |1 / p - 1 / 2| * M := by positivity
  exact (lpN_le_iff_sum_rpow hp0 hK).1 h

/-- **Two-sided bound for the truncated shift.** For `1 < p < ∞` and `n ≥ 1`, the inequality
`‖f(S_n)‖ ≤ K sup_{W_p(S_n)} |f|` holds with `K = e n^{α_p}`, and every admissible `K` satisfies
`K ≥ n^{α_p}/2`, `α_p = |1/p - 1/2|`. Hence the optimal constant for `S_n` is of exact order
`n^{α_p}` (the lower bound is Müller–Tomilov, Proposition 4.16). -/
theorem truncShift_optimal_constant_bounds {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    HasWBoundFor p (truncShift n) (Real.exp 1 * (n : ℝ) ^ |1 / p - 1 / 2|) ∧
      ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (truncShift n) K → (n : ℝ) ^ |1 / p - 1 / 2| ≤ 2 * K := by
  refine ⟨?_, fun K hK h => truncShift_crouzeix_ge_half_n_pow_alpha hp hn hK h⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := shift_hasWBoundFor hp m 0 1
  simp only [zero_smul, one_smul, zero_add] at h
  simpa using h

/-! ### The interpolation route -/

/-- If `‖g(S_n)‖_{2→2} ≤ K`, then `‖g(S_n)‖_{1→1} ≤ √n K`: the first column of the Toeplitz
matrix `g(S_n)` has `ℓ_2` norm `≤ K`, hence `ℓ_1` norm `≤ √n K`. -/
theorem nrm_one_aeval_truncShift_le {m : ℕ} (g : ℂ[X]) {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ y, lpN 2 ((aeval (truncShift (m + 1)) g).mulVec y) ≤ K * lpN 2 y)
    (x : Fin (m + 1) → ℂ) :
    nrm 1 ((aeval (truncShift (m + 1)) g).mulVec x) ≤ √((m : ℝ) + 1) * K * nrm 1 x := by
  set a : ℕ → ℂ := fun k => g.coeff k with ha
  -- the first column
  set e0 : Fin (m + 1) → ℂ := Pi.single 0 1 with he0
  have hcol : ∀ i : Fin (m + 1), ((aeval (truncShift (m + 1)) g).mulVec e0) i = a i := by
    intro i
    simp [he0, Matrix.mulVec, dotProduct, Pi.single_apply, aeval_truncShift_apply, ha]
  have hsq : ∑ i : Fin (m + 1), ‖a i‖ ^ 2 ≤ K ^ 2 := by
    have h := (lpN_le_iff_sum_rpow (by norm_num : (0 : ℝ) < 2) hK).1 (h2 e0)
    have he : ∑ j, ‖e0 j‖ ^ (2 : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [he0]
      · intro j _ hj; simp [he0, hj]
      · simp
    simp_rw [hcol, he, mul_one, Real.rpow_two] at h
    exact h
  have hA : ∑ i : Fin (m + 1), ‖a i‖ ≤ √((m : ℝ) + 1) * K := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (m + 1) => (1 : ℝ))
      (fun i => ‖a i‖)
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hCS
    have h3 : (∑ i : Fin (m + 1), ‖a i‖) ^ 2 ≤ ((m : ℝ) + 1) * K ^ 2 := by
      refine hCS.trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have h4 := Real.abs_le_sqrt h3
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK] at h4
    exact (le_abs_self _).trans h4
  -- the Toeplitz `ℓ_1` estimate
  rw [nrm_one, nrm_one]
  have hrow : ∀ j : Fin (m + 1),
      ∑ i : Fin (m + 1), (if (j : ℕ) ≤ i then ‖a ((i : ℕ) - j)‖ else 0)
        ≤ ∑ i : Fin (m + 1), ‖a i‖ := by
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) ≤ i then ‖a (i - j)‖ else 0),
      Fin.sum_univ_eq_sum_range (fun i => ‖a i‖)]
    rw [← Finset.sum_range_add_sum_Ico _ (show (j : ℕ) ≤ m + 1 by have := j.isLt; omega)]
    have h1 : ∑ i ∈ Finset.range j, (if (j : ℕ) ≤ i then ‖a (i - j)‖ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi; simp [show ¬ ((j : ℕ) ≤ i) by omega]
    have h2 : ∑ i ∈ Finset.Ico (j : ℕ) (m + 1), (if (j : ℕ) ≤ i then ‖a (i - j)‖ else 0)
        = ∑ k ∈ Finset.range (m + 1 - j), ‖a k‖ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [h1, h2, zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun _ _ _ => norm_nonneg _
  calc ∑ i, ‖((aeval (truncShift (m + 1)) g).mulVec x) i‖
      ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if (j : ℕ) ≤ i then ‖a ((i : ℕ) - j)‖ else 0) * ‖x j‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, aeval_truncShift_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        split_ifs <;> simp [ha]
    _ = ∑ j : Fin (m + 1), (∑ i : Fin (m + 1),
          (if (j : ℕ) ≤ i then ‖a ((i : ℕ) - j)‖ else 0)) * ‖x j‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin (m + 1), (√((m : ℝ) + 1) * K) * ‖x j‖ :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right ((hrow j).trans hA) (norm_nonneg _)
    _ = √((m : ℝ) + 1) * K * ∑ j, ‖x j‖ := by rw [Finset.mul_sum]

/-- **The exact growth via Riesz–Thorin** (`1 < p ≤ 2`). Interpolating the endpoint bounds
`‖f(λ + c S)‖_{1→1} ≤ e √n M` and `‖f(λ + c S)‖_{2→2} ≤ e M` with `riesz_thorin`
(`α₀ = 1`, `α₁ = 1/2`, `θ = 2 - 2/p`) gives `‖f(λ + c S)‖_{p→p} ≤ e n^{1/p - 1/2} M`. -/
theorem lpN_aeval_shift_le_of_interpolation {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (m : ℕ)
    (lam c : ℂ) (f : ℂ[X]) {M : ℝ}
    (hf : ∀ z, ‖z - lam‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) → ‖f.eval z‖ ≤ M)
    (x : Fin (m + 1) → ℂ) :
    lpN p ((aeval (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      + c • truncShift (m + 1)) f).mulVec x)
      ≤ Real.exp 1 * ((m : ℝ) + 1) ^ (1 / p - 1 / 2) * M * lpN p x := by
  have hp0 : 0 < p := by linarith
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hf (lam + c * ((m : ℝ) / ((m : ℝ) + 1) : ℝ)) ?_)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set K := Real.exp 1 * M with hKdef
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos 1).le hM0
  set B := aeval (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + c • truncShift (m + 1)) f
    with hB
  have h2 : ∀ y, lpN 2 (B.mulVec y) ≤ K * lpN 2 y := lpN_two_aeval_shift_le m lam c f hf
  have hB' : B = aeval (truncShift (m + 1)) (f.comp (C lam + C c * X)) := by
    rw [hB, aeval_shift_eq_comp]
  have h1 : ∀ y, nrm 1 (B.mulVec y) ≤ √((m : ℝ) + 1) * K * nrm 1 y := by
    rw [hB']
    rw [hB'] at h2
    exact nrm_one_aeval_truncShift_le _ hK h2
  have h2' : ∀ y, nrm (1 / 2) (B.mulVec y) ≤ K * nrm (1 / 2) y := by
    intro y
    rw [nrm_eq_lpN (by norm_num), nrm_eq_lpN (by norm_num)]
    norm_num
    exact h2 y
  set θ := 2 - 2 / p with hθ
  have hθ0 : 0 < θ := by
    rw [hθ, sub_pos, div_lt_iff₀ hp0]; linarith
  have hθ1 : θ ≤ 1 := by
    have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    rw [hθ]; linarith
  have hαθ : (1 - θ) * 1 + θ * (1 / 2) = 1 / p := by rw [hθ]; ring
  have hlt : (1 - θ) * 1 + θ * (1 / 2) < 1 := by linarith
  have hpos : 0 < (1 - θ) * 1 + θ * (1 / 2) := by rw [hαθ]; positivity
  have hRT := riesz_thorin (α₀ := 1) (α₁ := 1 / 2) zero_le_one le_rfl (by norm_num) (by norm_num)
    hθ0.le hθ1 hpos hlt B (mul_nonneg (Real.sqrt_nonneg _) hK) hK h1 h2' x
  rw [hαθ, ← lpN_eq_nrm hp0, ← lpN_eq_nrm hp0] at hRT
  have hconst : (√((m : ℝ) + 1) * K) ^ (1 - θ) * K ^ θ
      = ((m : ℝ) + 1) ^ (1 / p - 1 / 2) * K := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hK, mul_assoc, ← Real.rpow_add' hK (by ring_nf; norm_num),
      show 1 - θ + θ = 1 by ring, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hm1]
    congr 2
    rw [hθ]; ring
  rw [hconst] at hRT
  calc _ ≤ ((m : ℝ) + 1) ^ (1 / p - 1 / 2) * K * lpN p x := hRT
    _ = _ := by rw [hKdef]; ring

end Shift

end

end OperatorTheoryNotes.RieszThorinShiftGrowth
