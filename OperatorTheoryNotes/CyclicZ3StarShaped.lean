import Mathlib
import OperatorTheoryNotes.UpperOnesHilbertInclusion

/-!
# The `ℤ₃`-graded cyclic family on `ℓ_p^3`: reductions and a path criterion for star-shapedness

Let `1 < p < ∞`, `ω = e^{2πi/3}` and, for `a, b ∈ ℂ`,
`T_{jk} = ω^j c_{(k - j) mod 3}` with `c = (1, a, b)` (`z3Mat a b`), i.e. `diag(1, ω, ω²)` times the
circulant `I + a S + b S⁻¹`. Its support digraph contains both directed `3`-cycles, so no vertex is
a source or a sink. More generally we call `T` *`ℤ₃`-covariant* if `T (j+1) (k+1) = ω T j k`;
`z3Mat a b` is covariant (`z3Mat_covariant`).

Notation: `Φ_p(m, θ) = massPairing p T m θ` is the mass–phase form of the spatial pairing, and
`sh f j = f (j - 1)` is the cyclic shift of masses and phases.

* `massPairing_sh`: `Φ_p(sh m, sh θ) = ω Φ_p(m, θ)` for covariant `T`. Hence
  `omega_mul_mem` / `image_omega_mul_spatialRangeN`: `ω · W_p(T) = W_p(T)`.
* `massPairing_const_eq_zero`, `zero_mem_spatialRangeN`: constant masses and phases give `0`,
  so `0 ∈ W_p(T)`.
* `starConvex_combo`: the set of star centres of any set in a real vector space is convex.
  `starConvex_zero_of_starConvex`: if a set `S ⊆ ℂ` with `ω S ⊆ S` is star-shaped about some
  point, it is star-shaped about `0` (the centroid of `c, ωc, ω²c`).
  `exists_starConvex_iff_zero`: for covariant `T`, `W_p(T)` is star-shaped about some point iff it
  is star-shaped about `0`.
* **Edge-path criterion** (`segment_subset_of_edgePath`). Let `z₀ = Φ_p(m, θ)` and
  `ν = (1 + ω) z₀`, the outer normal of the side `[z₀, ω z₀]` of the triangle `z₀, ωz₀, ω²z₀`. If a
  continuous path of mass–phase points runs from `(m, θ)` to `(sh m, sh θ)` with values in the
  closed half-plane `Re(ν̄ (w - z₀)) ≥ 0`, then `[0, z₀] ⊆ W_p(T)`. The path, its two rotations by
  `sh`, and three pauses in which the reference direction turns by `2π/3`, form a closed loop to
  which `UpperOnesHilbertInclusion.mem_spatialRangeN_of_path` applies.
  `starConvex_zero_of_edgePaths`: if every mass–phase point has such a path, `W_p(T)` is
  star-shaped about `0`.
* `starConvex_zero_diag`: for `a = b = 0` the linear path satisfies the criterion (the values run
  along the chord `[z₀, ω z₀]`), so the criterion is not vacuous. This case is elementary
  (`W_p` is the triangle with vertices `1, ω, ω²`).

Scope. Star-shapedness of `W_p(z3Mat a b)` for `(a, b) ≠ (0, 0)`, `p ≠ 2`, is OPEN here: the
existence of edge paths is not proved. NUMERICAL evidence (stand
`g108_cyclic_z3_star_proof_checks.py`): on grids of the mass–phase space the superlevel set
`{Re(ν̄ (Φ_p - z₀)) ≥ 0}` connects `(m, θ)` to `(sh m, sh θ)` in every tested case, whereas the
naive path that moves the masses linearly to the uniform vector does not keep the slice
`s z₀` reachable in general.
-/

open Real Complex Set

namespace OperatorTheoryNotes.CyclicZ3StarShaped

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange
open OperatorTheoryNotes.UpperOnesHilbertInclusion
open ComplexConjugate

noncomputable section

/-! ### The cube root of unity -/

/-- `ω = -1/2 + (√3/2) i = e^{2πi/3}` (`exp_two_pi_div_three_mul_I`). -/
def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma sqrt_three_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma omega_sq : omega ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  apply Complex.ext <;> simp [omega, sq] <;> nlinarith [sqrt_three_sq]

lemma omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  rw [omega_sq]; apply Complex.ext <;> simp [omega]

lemma omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add

lemma omega_ne_one : omega ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [omega] at this
  norm_num at this

theorem exp_two_pi_div_three_mul_I : exp (((2 * π / 3 : ℝ) : ℂ) * I) = omega := by
  have h : (2 * π / 3 : ℝ) = π - π / 3 := by ring
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [omega]

lemma exp_neg_two_pi_div_three_mul_I : exp (((-(2 * π / 3) : ℝ) : ℂ) * I) = omega ^ 2 := by
  have h1 : exp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omega = 1 := by
    rw [← exp_two_pi_div_three_mul_I, ← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  linear_combination (omega ^ 2) * h1 - exp (((-(2 * π / 3) : ℝ) : ℂ) * I) * omega_cube

lemma omega_pow_cases (k : ℕ) : omega ^ k = 1 ∨ omega ^ k = omega ∨ omega ^ k = omega ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h | h <;> rw [h]
    · simp
    · right; right; ring
    · left; rw [← pow_succ]; exact omega_cube

/-! ### The family and its covariance -/

/-- `T_{jk} = ω^j c_{(k - j) mod 3}`, `c = (1, a, b)`. -/
def z3Mat (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun j k => omega ^ (j : ℕ) * ![1, a, b] (k - j)

/-- `ℤ₃`-covariance: `T (j + 1) (k + 1) = ω T j k`. -/
def IsZ3Covariant (T : Matrix (Fin 3) (Fin 3) ℂ) : Prop := ∀ j k, T (j + 1) (k + 1) = omega * T j k

theorem z3Mat_covariant (a b : ℂ) : IsZ3Covariant (z3Mat a b) := by
  intro j k
  have h3 := omega_cube
  fin_cases j <;> fin_cases k <;> simp [z3Mat] <;> ring_nf <;> simp [h3]

/-- Cyclic shift `(sh f) j = f (j - 1)`; on vectors it is the permutation `(P x)_j = x_{j-1}`. -/
def sh (f : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => f (j - 1)

lemma continuous_sh : Continuous sh := continuous_pi fun _ => continuous_apply _

lemma sh_nonneg {f : Fin 3 → ℝ} (h : ∀ j, 0 ≤ f j) (j : Fin 3) : 0 ≤ sh f j := h _

lemma sum_sh (f : Fin 3 → ℝ) : ∑ j, sh f j = ∑ j, f j :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin 3)) f

lemma sh_iter_nonneg {f : Fin 3 → ℝ} (h : ∀ j, 0 ≤ f j) (k : ℕ) (j : Fin 3) : 0 ≤ sh^[k] f j := by
  induction k generalizing f with
  | zero => exact h j
  | succ k ih => exact ih (sh_nonneg h)

lemma sum_sh_iter (f : Fin 3 → ℝ) (k : ℕ) : ∑ j, sh^[k] f j = ∑ j, f j := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, sum_sh]

lemma sh_iter_three (f : Fin 3 → ℝ) : sh^[3] f = f := by
  funext j; fin_cases j <;> rfl

variable {p : ℝ} {T : Matrix (Fin 3) (Fin 3) ℂ}

/-- **Covariance of the pairing.** `Φ_p(sh m, sh θ) = ω Φ_p(m, θ)`. -/
theorem massPairing_sh (hT : IsZ3Covariant T) (m θ : Fin 3 → ℝ) :
    massPairing p T (sh m) (sh θ) = omega * massPairing p T m θ := by
  unfold massPairing sh
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : Fin 3))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : Fin 3))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hT]
  ring

theorem massPairing_sh_iter (hT : IsZ3Covariant T) (k : ℕ) (m θ : Fin 3 → ℝ) :
    massPairing p T (sh^[k] m) (sh^[k] θ) = omega ^ k * massPairing p T m θ := by
  induction k generalizing m θ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, massPairing_sh hT, pow_succ]
    ring

theorem omega_mul_mem (hp : 1 < p) (hT : IsZ3Covariant T) {z : ℂ}
    (hz : z ∈ spatialRangeN p T) : omega * z ∈ spatialRangeN p T := by
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem hp T hz
  rw [← massPairing_sh hT]
  exact massPairing_mem hp T (sh_nonneg hm) (by rw [sum_sh]; exact hs) _

/-- **`ω`-symmetry.** `ω · W_p(T) = W_p(T)` for covariant `T`. -/
theorem image_omega_mul_spatialRangeN (hp : 1 < p) (hT : IsZ3Covariant T) :
    (fun z => omega * z) '' spatialRangeN p T = spatialRangeN p T := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact omega_mul_mem hp hT hz
  · refine ⟨omega * (omega * z), omega_mul_mem hp hT (omega_mul_mem hp hT hz), ?_⟩
    linear_combination z * omega_cube

/-- Constant masses and phases give the value `0`. -/
theorem massPairing_const_eq_zero (hT : IsZ3Covariant T) (c φ : ℝ) :
    massPairing p T (fun _ => c) (fun _ => φ) = 0 := by
  have h := massPairing_sh (p := p) hT (fun _ => c) (fun _ => φ)
  have h' : massPairing p T (sh fun _ => c) (sh fun _ => φ) =
      massPairing p T (fun _ => c) (fun _ => φ) := rfl
  rw [h'] at h
  have h1 : (1 - omega) * massPairing p T (fun _ => c) (fun _ => φ) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (sub_eq_zero.mp h2).symm omega_ne_one
  · exact h2

theorem zero_mem_spatialRangeN (hp : 1 < p) (hT : IsZ3Covariant T) :
    (0 : ℂ) ∈ spatialRangeN p T := by
  rw [← massPairing_const_eq_zero (p := p) hT (1 / 3) 0]
  exact massPairing_mem hp T (fun _ => by norm_num) (by simp) _

/-! ### Star centres -/

/-- **Convexity of the set of star centres** (of an arbitrary set). -/
theorem starConvex_combo {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {c₁ c₂ : E}
    (h₁ : StarConvex ℝ c₁ S) (h₂ : StarConvex ℝ c₂ S) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (hlμ : l + μ = 1) : StarConvex ℝ (l • c₁ + μ • c₂) S := by
  intro z hz s t hs ht hst
  have hr0 : 0 ≤ s * μ + t := by positivity
  rcases eq_or_lt_of_le hr0 with hr | hr
  · have ht0 : t = 0 := by nlinarith [mul_nonneg hs hμ]
    have hsμ : s * μ = 0 := by linarith
    have hsl : s * l = 1 := by nlinarith
    have hc : c₁ ∈ S := h₁.mem ⟨z, hz⟩
    convert hc using 1
    rw [smul_add, smul_smul, smul_smul, hsl, hsμ, ht0]
    simp
  · have hy : (s * μ / (s * μ + t)) • c₂ + (t / (s * μ + t)) • z ∈ S :=
      h₂ hz (by positivity) (by positivity) (by rw [← add_div, div_self hr.ne'])
    have := h₁ hy (a := s * l) (b := s * μ + t) (by positivity) hr.le
      (by linear_combination s * hlμ + hst)
    convert this using 1
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
    abel

/-- If `ω S ⊆ S` and `S` is star-shaped about `c`, it is star-shaped about `ω c`. -/
theorem starConvex_omega_mul {S : Set ℂ} (hS : ∀ z ∈ S, omega * z ∈ S) {c : ℂ}
    (hc : StarConvex ℝ c S) : StarConvex ℝ (omega * c) S := by
  intro z hz s t hs ht hst
  have h2 : omega * (omega * z) ∈ S := hS _ (hS _ hz)
  have := hS _ (hc h2 hs ht hst)
  convert this using 1
  simp only [Complex.real_smul]
  linear_combination (-((t : ℂ) * z)) * omega_cube

/-- **Kernel reduction.** If `ω S ⊆ S` and `S` is star-shaped about some point, then `S` is
star-shaped about `0`. -/
theorem starConvex_zero_of_starConvex {S : Set ℂ} (hS : ∀ z ∈ S, omega * z ∈ S) {c : ℂ}
    (hc : StarConvex ℝ c S) : StarConvex ℝ 0 S := by
  have h1 := starConvex_omega_mul hS hc
  have h2 := starConvex_omega_mul hS h1
  have h12 := starConvex_combo hc h1 (l := 1 / 2) (μ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h := starConvex_combo h12 h2 (l := 2 / 3) (μ := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  convert h using 1
  simp only [Complex.real_smul]
  push_cast
  linear_combination (-(c / 3)) * omega_sq_add

/-- For covariant `T`, `W_p(T)` is star-shaped about some point iff it is star-shaped about `0`. -/
theorem exists_starConvex_iff_zero (hp : 1 < p) (hT : IsZ3Covariant T) :
    (∃ c, StarConvex ℝ c (spatialRangeN p T)) ↔ StarConvex ℝ 0 (spatialRangeN p T) :=
  ⟨fun ⟨_, hc⟩ => starConvex_zero_of_starConvex (fun _ hz => omega_mul_mem hp hT hz) hc,
    fun h => ⟨0, h⟩⟩

/-! ### The edge-path criterion -/

lemma re_exp_neg_mul (ψ : ℝ) (X : ℂ) :
    (exp (((-ψ : ℝ) : ℂ) * I) * X).re = Real.cos ψ * X.re + Real.sin ψ * X.im := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

/-- Positivity of `Re(e^{-iψ} X)` on an arc of length `< π` follows from its two endpoints. -/
lemma arc_pos {X : ℂ} {α β ψ : ℝ} (hαψ : α ≤ ψ) (hψβ : ψ ≤ β) (hαβ : α < β) (hβα : β - α < π)
    (hα : 0 < (exp (((-α : ℝ) : ℂ) * I) * X).re) (hβ : 0 < (exp (((-β : ℝ) : ℂ) * I) * X).re) :
    0 < (exp (((-ψ : ℝ) : ℂ) * I) * X).re := by
  rw [re_exp_neg_mul] at hα hβ ⊢
  have key : Real.sin (β - α) * (Real.cos ψ * X.re + Real.sin ψ * X.im) =
      Real.sin (β - ψ) * (Real.cos α * X.re + Real.sin α * X.im) +
        Real.sin (ψ - α) * (Real.cos β * X.re + Real.sin β * X.im) := by
    simp only [Real.sin_sub]; ring
  have hs : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hβα
  have h1 : 0 ≤ Real.sin (β - ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hR : 0 < Real.sin (β - ψ) * (Real.cos α * X.re + Real.sin α * X.im) +
      Real.sin (ψ - α) * (Real.cos β * X.re + Real.sin β * X.im) := by
    rcases eq_or_lt_of_le hαψ with h | h
    · rw [← h, sub_self, Real.sin_zero, zero_mul, add_zero]
      exact mul_pos hs hα
    · have h2 : 0 < Real.sin (ψ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      nlinarith [mul_pos h2 hβ, mul_nonneg h1 hα.le]
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hs.le

lemma norm_mul_exp_neg_arg (ν : ℂ) : (‖ν‖ : ℂ) * exp (((-arg ν : ℝ) : ℂ) * I) = conj ν := by
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I ν]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf

lemma one_add_omega_ne_zero : 1 + omega ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [omega] at this
  norm_num at this

lemma key_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {u : ℂ}
    (hu : u = 1 ∨ u = omega ∨ u = omega ^ 2) : 0 < (conj (1 + omega) * (1 - s * u ^ 2)).re := by
  have h4 : (omega ^ 2) ^ 2 = omega := by linear_combination omega * omega_cube
  rcases hu with rfl | rfl | rfl
  · simp [omega]; linarith
  · rw [omega_sq]; simp [omega]; nlinarith [sqrt_three_sq]
  · rw [h4]; simp [omega]; nlinarith [sqrt_three_sq]

/-- Positivity along the `k`-th rotated edge, with direction `ψ_k = arg ν + k·2π/3`. -/
theorem edge_pos {z0 F : ℂ} (hz0 : z0 ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hF : 0 ≤ (conj ((1 + omega) * z0) * (F - z0)).re) (k : ℕ) :
    0 < (exp (((-(arg ((1 + omega) * z0) + k * (2 * π / 3)) : ℝ) : ℂ) * I) *
      (omega ^ k * F - s * z0)).re := by
  have hexp : exp (((-(arg ((1 + omega) * z0) + k * (2 * π / 3)) : ℝ) : ℂ) * I) =
      exp (((-arg ((1 + omega) * z0) : ℝ) : ℂ) * I) * (omega ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← exp_neg_two_pi_div_three_mul_I,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hν0 : (1 + omega) * z0 ≠ 0 := mul_ne_zero one_add_omega_ne_zero hz0
  have hnorm : 0 < ‖(1 + omega) * z0‖ := norm_pos_iff.mpr hν0
  have hu3 : (omega ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
  have hid : (‖(1 + omega) * z0‖ : ℂ) *
      (exp (((-(arg ((1 + omega) * z0) + k * (2 * π / 3)) : ℝ) : ℂ) * I) *
        (omega ^ k * F - s * z0)) =
      conj ((1 + omega) * z0) * (F - z0) +
        (conj (1 + omega) * (1 - s * (omega ^ k) ^ 2)) * (normSq z0 : ℂ) := by
    rw [hexp, ← mul_assoc, ← mul_assoc, norm_mul_exp_neg_arg, Complex.normSq_eq_conj_mul_self,
      map_mul]
    linear_combination (conj (1 + omega) * conj z0 * F) * hu3
  have hre := congrArg Complex.re hid
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal] at hre
  have hk := key_pos hs0 hs1 (omega_pow_cases k)
  have hn := Complex.normSq_pos.mpr hz0
  have hpos : 0 < ‖(1 + omega) * z0‖ *
      (exp (((-(arg ((1 + omega) * z0) + k * (2 * π / 3)) : ℝ) : ℂ) * I) *
        (omega ^ k * F - s * z0)).re := by
    rw [hre]; nlinarith [mul_pos hk hn]
  exact pos_of_mul_pos_right hpos hnorm.le

lemma forall_trans {X : Type*} [TopologicalSpace X] {a b c : X} {P : X → Prop}
    (γ₁ : Path a b) (γ₂ : Path b c) (h1 : ∀ t, P (γ₁ t)) (h2 : ∀ t, P (γ₂ t)) :
    ∀ t, P (γ₁.trans γ₂ t) := by
  intro t
  have : γ₁.trans γ₂ t ∈ range (γ₁.trans γ₂) := ⟨t, rfl⟩
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h1 s
  · rw [← hs]; exact h2 s

/-- The mass–phase–direction point `(sh^k m, sh^k θ, ψ₀ + k·2π/3)`. -/
def liftK (ψ₀ : ℝ) (k : ℕ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ :=
  (sh^[k] y.1, sh^[k] y.2, ψ₀ + k * (2 * π / 3))

lemma continuous_liftK (ψ₀ : ℝ) (k : ℕ) : Continuous (liftK ψ₀ k) := by
  have h := continuous_sh.iterate k
  exact (h.comp continuous_fst).prodMk ((h.comp continuous_snd).prodMk continuous_const)

/-- A pause: fixed masses and phases, direction turning by `2π/3`. -/
def pausePath (M Θ : Fin 3 → ℝ) (ψ₀ : ℝ) (k : ℕ) :
    Path (M, Θ, ψ₀ + (k : ℝ) * (2 * π / 3)) (M, Θ, ψ₀ + ((k + 1 : ℕ) : ℝ) * (2 * π / 3)) where
  toFun t := (M, Θ, ψ₀ + (k : ℝ) * (2 * π / 3) + (t : ℝ) * (2 * π / 3))
  continuous_toFun := continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.add (continuous_subtype_val.mul continuous_const)))
  source' := by simp
  target' := by simp only [Set.Icc.coe_one, one_mul, Prod.mk.injEq, true_and]; push_cast; ring

/-- The closed loop: edge path, pause, rotated edge path, pause, rotated edge path, pause. -/
def edgeLoop {m θ : Fin 3 → ℝ} (γ : Path (m, θ) (sh m, sh θ)) (ψ₀ : ℝ) :
    Path (liftK ψ₀ 0 (m, θ)) (sh^[3] m, sh^[3] θ, ψ₀ + ((2 + 1 : ℕ) : ℝ) * (2 * π / 3)) :=
  (γ.map (continuous_liftK ψ₀ 0)).trans ((pausePath (sh^[1] m) (sh^[1] θ) ψ₀ 0).trans
    ((γ.map (continuous_liftK ψ₀ 1)).trans ((pausePath (sh^[2] m) (sh^[2] θ) ψ₀ 1).trans
      ((γ.map (continuous_liftK ψ₀ 2)).trans (pausePath (sh^[3] m) (sh^[3] θ) ψ₀ 2)))))

/-- **Edge-path criterion.** Let `z₀ = Φ_p(m, θ)`. If a path of mass–phase points runs from
`(m, θ)` to `(sh m, sh θ)` with values in the closed half-plane `Re(conj((1+ω)z₀)(w - z₀)) ≥ 0`
beyond the side `[z₀, ω z₀]`, then the segment `[0, z₀]` lies in `W_p(T)`. -/
theorem segment_subset_of_edgePath (hp : 1 < p) (hT : IsZ3Covariant T) {m θ : Fin 3 → ℝ}
    (γ : Path (m, θ) (sh m, sh θ)) (hγm : ∀ τ j, 0 ≤ (γ τ).1 j)
    (hγs : ∀ τ, ∑ j, (γ τ).1 j = 1)
    (hγ : ∀ τ, 0 ≤ (conj ((1 + omega) * massPairing p T m θ) *
      (massPairing p T (γ τ).1 (γ τ).2 - massPairing p T m θ)).re) :
    segment ℝ 0 (massPairing p T m θ) ⊆ spatialRangeN p T := by
  have hm : ∀ j, 0 ≤ m j := by have := hγm 0; rwa [γ.source] at this
  have hs : ∑ j, m j = 1 := by have := hγs 0; rwa [γ.source] at this
  set z0 := massPairing p T m θ with hz0def
  have hz0W : z0 ∈ spatialRangeN p T := massPairing_mem hp T hm hs θ
  rintro z ⟨a', s, ha', hs0, has, rfl⟩
  rw [smul_zero, zero_add]
  rcases eq_or_ne z0 0 with h0 | h0
  · rw [h0, smul_zero, ← h0]; exact hz0W
  rcases eq_or_lt_of_le (show s ≤ 1 by linarith) with h1 | h1
  · rw [h1, one_smul]; exact hz0W
  rw [Complex.real_smul]
  set ψ₀ := arg ((1 + omega) * z0) with hψ₀
  set G : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ → Prop := fun x => (∀ j, 0 ≤ x.1 j) ∧
    ∑ j, x.1 j = 1 ∧
      0 < (exp (((-x.2.2 : ℝ) : ℂ) * I) * (massPairing p T x.1 x.2.1 - (s : ℂ) * z0)).re
    with hG
  have hlift : ∀ (k : ℕ) (τ : unitInterval), G (liftK ψ₀ k (γ τ)) := by
    intro k τ
    refine ⟨sh_iter_nonneg (hγm τ) k, ?_, ?_⟩
    · show ∑ j, sh^[k] (γ τ).1 j = 1
      rw [sum_sh_iter]; exact hγs τ
    simp only [liftK]
    rw [massPairing_sh_iter hT]
    exact edge_pos h0 hs0 h1 (hγ τ) k
  have hend : 0 ≤ (conj ((1 + omega) * z0) * (omega * z0 - z0)).re := by
    have := hγ 1
    rwa [γ.target, massPairing_sh hT] at this
  have hpause : ∀ (k : ℕ) (t : unitInterval),
      G (pausePath (sh^[k + 1] m) (sh^[k + 1] θ) ψ₀ k t) := by
    intro k t
    refine ⟨sh_iter_nonneg hm _, ?_, ?_⟩
    · show ∑ j, sh^[k + 1] m j = 1
      rw [sum_sh_iter]; exact hs
    have hF : massPairing p T (sh^[k + 1] m) (sh^[k + 1] θ) = omega ^ k * (omega * z0) := by
      rw [massPairing_sh_iter hT, pow_succ]; ring
    have hF' : massPairing p T (sh^[k + 1] m) (sh^[k + 1] θ) = omega ^ (k + 1) * z0 := by
      rw [massPairing_sh_iter hT]
    show 0 < (exp (((-(ψ₀ + (k : ℝ) * (2 * π / 3) + (t : ℝ) * (2 * π / 3)) : ℝ) : ℂ) * I) *
      (massPairing p T (sh^[k + 1] m) (sh^[k + 1] θ) - (s : ℂ) * z0)).re
    have ht0 := t.2.1
    have ht1 := t.2.2
    apply arc_pos (α := ψ₀ + (k : ℝ) * (2 * π / 3)) (β := ψ₀ + ((k + 1 : ℕ) : ℝ) * (2 * π / 3))
    · nlinarith [Real.pi_pos]
    · push_cast; nlinarith [Real.pi_pos]
    · push_cast; nlinarith [Real.pi_pos]
    · push_cast; nlinarith [Real.pi_pos]
    · rw [hF]; exact edge_pos h0 hs0 h1 hend k
    · rw [hF']
      have h00 : 0 ≤ (conj ((1 + omega) * z0) * (z0 - z0)).re := by simp
      have := edge_pos h0 hs0 h1 h00 (k + 1)
      rwa [hψ₀]
  have hall : ∀ t, G (edgeLoop γ ψ₀ t) :=
    forall_trans _ _ (hlift 0) (forall_trans _ _ (hpause 0) (forall_trans _ _ (hlift 1)
      (forall_trans _ _ (hpause 1) (forall_trans _ _ (hlift 2) (hpause 2)))))
  exact mem_spatialRangeN_of_path hp T _ (edgeLoop γ ψ₀)
    (fun t j => (hall t).1 j) (fun t => (hall t).2.1)
    (sh_iter_three m) (fun j => by rw [show sh^[3] θ = θ from sh_iter_three θ]; rfl)
    (by simp only [liftK]; push_cast; ring) (fun t => (hall t).2.2)

/-- An edge path at the mass–phase point `(m, θ)`. -/
def HasEdgePath (p : ℝ) (T : Matrix (Fin 3) (Fin 3) ℂ) (m θ : Fin 3 → ℝ) : Prop :=
  ∃ γ : Path (m, θ) (sh m, sh θ), (∀ τ j, 0 ≤ (γ τ).1 j) ∧ (∀ τ, ∑ j, (γ τ).1 j = 1) ∧
    ∀ τ, 0 ≤ (conj ((1 + omega) * massPairing p T m θ) *
      (massPairing p T (γ τ).1 (γ τ).2 - massPairing p T m θ)).re

/-- If every mass–phase point has an edge path, `W_p(T)` is star-shaped about `0`. -/
theorem starConvex_zero_of_edgePaths (hp : 1 < p) (hT : IsZ3Covariant T)
    (h : ∀ m θ : Fin 3 → ℝ, (∀ j, 0 ≤ m j) → ∑ j, m j = 1 → HasEdgePath p T m θ) :
    StarConvex ℝ 0 (spatialRangeN p T) := by
  rw [starConvex_iff_segment_subset]
  intro z hz
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem hp T hz
  obtain ⟨γ, h1, h2, h3⟩ := h m θ hm hs
  exact segment_subset_of_edgePath hp hT γ h1 h2 h3

/-! ### The diagonal member `a = b = 0` -/

lemma rpow_inv_mul_rpow_one_sub {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x ^ p⁻¹ * x ^ (1 - p⁻¹) = x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Real.zero_rpow (inv_ne_zero hp.ne'), zero_mul]
  · rw [← Real.rpow_add h]; simp

lemma massPairing_diag (hp : 1 < p) {m : Fin 3 → ℝ} (hm : ∀ j, 0 ≤ m j) (θ : Fin 3 → ℝ) :
    massPairing p (z3Mat 0 0) m θ = m 0 + omega * m 1 + omega ^ 2 * m 2 := by
  have hp0 : 0 < p := by linarith
  unfold massPairing
  simp only [Fin.sum_univ_three, z3Mat]
  simp
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    rpow_inv_mul_rpow_one_sub hp0 (hm 0), rpow_inv_mul_rpow_one_sub hp0 (hm 1),
    rpow_inv_mul_rpow_one_sub hp0 (hm 2)]

/-- The linear path `t ↦ ((1-t) m + t sh m, (1-t) θ + t sh θ)`. -/
def linPath (m θ : Fin 3 → ℝ) : Path (m, θ) (sh m, sh θ) where
  toFun t := (fun j => (1 - (t : ℝ)) * m j + (t : ℝ) * sh m j,
    fun j => (1 - (t : ℝ)) * θ j + (t : ℝ) * sh θ j)
  continuous_toFun := by fun_prop
  source' := by ext j <;> simp
  target' := by ext j <;> simp

lemma conj_one_add_omega_mul : conj (1 + omega) * (omega - 1) = √3 * I := by
  apply Complex.ext <;> simp [omega] <;> nlinarith [sqrt_three_sq]

/-- **The diagonal member.** For `T = diag(1, ω, ω²)` the linear paths are edge paths, so the
criterion yields star-shapedness about `0` (here `W_p(T)` is the triangle `conv{1, ω, ω²}`). -/
theorem starConvex_zero_diag (hp : 1 < p) : StarConvex ℝ 0 (spatialRangeN p (z3Mat 0 0)) := by
  refine starConvex_zero_of_edgePaths hp (z3Mat_covariant 0 0) fun m θ hm hs => ?_
  have hnn : ∀ (t : unitInterval) j, 0 ≤ (linPath m θ t).1 j := fun t j => by
    have := t.2.1; have := t.2.2; have := hm j; have := hm (j - 1)
    show 0 ≤ (1 - (t : ℝ)) * m j + (t : ℝ) * m (j - 1)
    nlinarith
  refine ⟨linPath m θ, hnn, fun t => ?_, fun t => ?_⟩
  · show ∑ j, ((1 - (t : ℝ)) * m j + (t : ℝ) * sh m j) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sh, hs]; ring
  · have hsh := massPairing_sh (p := p) (z3Mat_covariant 0 0) m θ
    rw [massPairing_diag hp (sh_nonneg hm), massPairing_diag hp hm] at hsh
    rw [massPairing_diag hp (hnn t), massPairing_diag hp hm]
    set z0 : ℂ := m 0 + omega * m 1 + omega ^ 2 * m 2
    have hlin : (((1 - (t : ℝ)) * m 0 + (t : ℝ) * sh m 0 : ℝ) : ℂ) +
        omega * (((1 - (t : ℝ)) * m 1 + (t : ℝ) * sh m 1 : ℝ) : ℂ) +
        omega ^ 2 * (((1 - (t : ℝ)) * m 2 + (t : ℝ) * sh m 2 : ℝ) : ℂ) - z0 =
        (t : ℂ) * ((omega - 1) * z0) := by
      push_cast
      linear_combination (t : ℂ) * hsh
    show 0 ≤ (conj ((1 + omega) * z0) * ((((1 - (t : ℝ)) * m 0 + (t : ℝ) * sh m 0 : ℝ) : ℂ) +
        omega * (((1 - (t : ℝ)) * m 1 + (t : ℝ) * sh m 1 : ℝ) : ℂ) +
        omega ^ 2 * (((1 - (t : ℝ)) * m 2 + (t : ℝ) * sh m 2 : ℝ) : ℂ) - z0)).re
    rw [hlin, map_mul]
    have : conj (1 + omega) * conj z0 * ((t : ℂ) * ((omega - 1) * z0)) =
        (conj (1 + omega) * (omega - 1)) * ((t * normSq z0 : ℝ) : ℂ) := by
      push_cast; rw [Complex.normSq_eq_conj_mul_self]; ring
    rw [this, conj_one_add_omega_mul]
    simp

end

end OperatorTheoryNotes.CyclicZ3StarShaped
