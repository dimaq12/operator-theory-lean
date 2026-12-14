import Mathlib
import OperatorTheoryNotes.AcyclicStarShaped

/-!
# Layers and holonomy of `W_p` for `3 × 3` upper triangular matrices

Let `1 < p < ∞`, `1/p + 1/q = 1`, and let
`S = [[d₀, a, c], [0, d₁, b], [0, 0, d₂]]` act on `ℓ_p^3`. Writing a unit vector as
`xⱼ = tⱼ^{1/p} e^{iθⱼ}` with `t` in the standard simplex `Δ₂`, the spatial pairing is
`⟨S x, J x⟩ = ∑ tⱼ dⱼ + A e^{iα} + B e^{iβ} + C e^{i(α+β+Φ)}` with
`A = |a| t₀^{1/q} t₁^{1/p}`, `B = |b| t₁^{1/q} t₂^{1/p}`, `C = |c| t₀^{1/q} t₂^{1/p}`,
`α = arg a + θ₁ - θ₀`, `β = arg b + θ₂ - θ₁` and the holonomy `Φ = arg c - arg a - arg b`.

* `triSet A B C Φ = {A e^{iα} + B e^{iβ} + C e^{i(α+β+Φ)} : α, β ∈ ℝ}`;
  `triSet_holonomy`: `triSet A B C Φ = e^{-iΦ} · triSet A B C 0` (substitute `α ↦ α + Φ`,
  `β ↦ β + Φ`).
* `zero_mem_triSet_iff`: for `A, B, C ≥ 0`, `0 ∈ triSet A B C 0` iff `A, B, C` satisfy the three
  triangle inequalities (equivalently `0 ∈ triSet A B C Φ` for any `Φ`).
* `spatialRangeN_upperTriangular_eq`: `W_p(S) = ⋃_{t ∈ Δ₂} (∑ tⱼ dⱼ + triSet A(t) B(t) C(t) Φ)`,
  and `spatialRangeN_upperTriangular_eq_rot`: the same with `e^{-iΦ} · triSet A(t) B(t) C(t) 0`.
  Thus the moduli `|a|, |b|, |c|`, the diagonal and the single phase `Φ` determine `W_p(S)`.
* `center_mem_layer_iff`: the layer centre `∑ tⱼ dⱼ` belongs to its own layer iff
  `A(t), B(t), C(t)` satisfy the triangle inequalities.

Scope: these are exact identities. The dependence of star-shapedness of `W_p(S)` about `d₁` on
`Φ` is studied only numerically (stand `g98_triangular_holonomy_scan.py`); no criterion is proved
here.
-/

open Real Complex Set Matrix

namespace OperatorTheoryNotes.TriangularHolonomyLayers

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.AcyclicStarShaped

noncomputable section

/-- The phase set `{A e^{iα} + B e^{iβ} + C e^{i(α+β+Φ)} : α, β ∈ ℝ}`. -/
def triSet (A B C Φ : ℝ) : Set ℂ :=
  {z | ∃ α β : ℝ, z = A * exp (α * I) + B * exp (β * I) + C * exp (((α + β + Φ : ℝ) : ℂ) * I)}

/-- **Holonomy lemma.** `triSet A B C Φ = e^{-iΦ} · triSet A B C 0`. -/
theorem triSet_holonomy (A B C Φ : ℝ) :
    triSet A B C Φ = (fun z => exp (-Φ * I) * z) '' triSet A B C 0 := by
  ext z
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨_, ⟨α + Φ, β + Φ, rfl⟩, ?_⟩
    simp only [mul_add]
    have h1 : exp (-Φ * I) * (A * exp ((α + Φ : ℝ) * I)) = A * exp (α * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : exp (-Φ * I) * (B * exp ((β + Φ : ℝ) * I)) = B * exp (β * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have h3 : exp (-Φ * I) * (C * exp ((α + Φ + (β + Φ) + 0 : ℝ) * I)) =
        C * exp ((α + β + Φ : ℝ) * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, h2, h3]
  · rintro ⟨w, ⟨α, β, rfl⟩, rfl⟩
    refine ⟨α - Φ, β - Φ, ?_⟩
    simp only [mul_add]
    have h1 : exp (-Φ * I) * (A * exp (α * I)) = A * exp ((α - Φ : ℝ) * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have h2 : exp (-Φ * I) * (B * exp (β * I)) = B * exp ((β - Φ : ℝ) * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have h3 : exp (-Φ * I) * (C * exp ((α + β + 0 : ℝ) * I)) =
        C * exp ((α - Φ + (β - Φ) + Φ : ℝ) * I) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, h2, h3]

/-- Zero membership does not depend on the holonomy. -/
theorem zero_mem_triSet_iff_zero_mem_triSet_zero (A B C Φ : ℝ) :
    (0 : ℂ) ∈ triSet A B C Φ ↔ (0 : ℂ) ∈ triSet A B C 0 := by
  rw [triSet_holonomy]
  constructor
  · rintro ⟨w, hw, h0⟩
    have : w = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (Complex.exp_ne_zero _)
      · exact h
    exact this ▸ hw
  · intro h
    exact ⟨0, h, by simp⟩

lemma norm_real_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

lemma exp_arg_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : exp ((arg u : ℂ) * I) = u := by
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu] at this
  simpa using this

/-- Three vectors `A`, `B u`, `C v` (`|u| = |v| = 1`) closing up to zero exist iff the
triangle inequalities hold. Construction half. -/
lemma exists_units_of_triangle {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : A ≤ B + C) (h2 : B ≤ A + C) (h3 : C ≤ A + B) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (A : ℂ) + B * u + C * v = 0 := by
  rcases hB.eq_or_lt with hB0 | hBp
  · subst hB0
    have : A = C := by linarith
    refine ⟨1, -1, by simp, by simp, ?_⟩
    rw [this]; push_cast; ring
  rcases hC.eq_or_lt with hC0 | hCp
  · subst hC0
    have : A = B := by linarith
    refine ⟨-1, 1, by simp, by simp, ?_⟩
    rw [this]; push_cast; ring
  rcases hA.eq_or_lt with hA0 | hAp
  · subst hA0
    have : B = C := by linarith
    refine ⟨1, -1, by simp, by simp, ?_⟩
    rw [this]; push_cast; ring
  -- general case: intersect the circles `|P| = B` and `|P + A| = C`
  set x : ℝ := (C ^ 2 - B ^ 2 - A ^ 2) / (2 * A) with hx
  have hxB : x ^ 2 ≤ B ^ 2 := by
    have hlo : -(2 * A * B) ≤ C ^ 2 - B ^ 2 - A ^ 2 := by nlinarith
    have hhi : C ^ 2 - B ^ 2 - A ^ 2 ≤ 2 * A * B := by nlinarith
    have h2A : 0 < 2 * A := by linarith
    have hl : -B ≤ x := by rw [hx, le_div_iff₀ h2A]; nlinarith
    have hh : x ≤ B := by rw [hx, div_le_iff₀ h2A]; nlinarith
    nlinarith
  set y : ℝ := Real.sqrt (B ^ 2 - x ^ 2) with hy
  have hy2 : y ^ 2 = B ^ 2 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hxA : 2 * A * x = C ^ 2 - B ^ 2 - A ^ 2 := by
    rw [hx]; field_simp
  set P : ℂ := ⟨x, y⟩ with hP
  set Q : ℂ := ⟨-A - x, -y⟩ with hQ
  have hnP : ‖P‖ = B := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show x * x + y * y = B ^ 2 by nlinarith]
    exact Real.sqrt_sq hB
  have hnQ : ‖Q‖ = C := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show (-A - x) * (-A - x) + -y * -y = C ^ 2 by nlinarith]
    exact Real.sqrt_sq hC
  refine ⟨P / B, Q / C, ?_, ?_, ?_⟩
  · rw [norm_div, hnP, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBp, div_self hBp.ne']
  · rw [norm_div, hnQ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCp, div_self hCp.ne']
  · have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hBp.ne'
    have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hCp.ne'
    rw [mul_div_cancel₀ _ hB', mul_div_cancel₀ _ hC']
    apply Complex.ext <;> simp [hP, hQ]

/-- **Triangle criterion.** For `A, B, C ≥ 0`: `0 ∈ triSet A B C 0` iff `A ≤ B + C`,
`B ≤ A + C` and `C ≤ A + B`. -/
theorem zero_mem_triSet_iff {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (0 : ℂ) ∈ triSet A B C 0 ↔ A ≤ B + C ∧ B ≤ A + C ∧ C ≤ A + B := by
  constructor
  · rintro ⟨α, β, h⟩
    have nA := norm_real_mul_exp hA α
    have nB := norm_real_mul_exp hB β
    have nC := norm_real_mul_exp hC (α + β + 0)
    have eA : (A : ℂ) * exp (α * I) = -((B : ℂ) * exp (β * I) + C * exp ((α + β + 0 : ℝ) * I)) := by
      push_cast at h ⊢; linear_combination -h
    have eB : (B : ℂ) * exp (β * I) = -((A : ℂ) * exp (α * I) + C * exp ((α + β + 0 : ℝ) * I)) := by
      push_cast at h ⊢; linear_combination -h
    have eC : (C : ℂ) * exp ((α + β + 0 : ℝ) * I) = -((A : ℂ) * exp (α * I) + B * exp (β * I)) := by
      push_cast at h ⊢; linear_combination -h
    refine ⟨?_, ?_, ?_⟩
    · have := norm_add_le ((B : ℂ) * exp (β * I)) (C * exp ((α + β + 0 : ℝ) * I))
      rw [← norm_neg, ← eA, nA, nB, nC] at this; exact this
    · have := norm_add_le ((A : ℂ) * exp (α * I)) (C * exp ((α + β + 0 : ℝ) * I))
      rw [← norm_neg, ← eB, nA, nB, nC] at this; exact this
    · have := norm_add_le ((A : ℂ) * exp (α * I)) (B * exp (β * I))
      rw [← norm_neg, ← eC, nA, nB, nC] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u, v, hu, hv, h⟩ := exists_units_of_triangle hA hB hC h1 h2 h3
    refine ⟨arg v - arg u, arg v, ?_⟩
    have key : (A : ℂ) * exp (((arg v - arg u : ℝ)) * I) + B * exp ((arg v : ℝ) * I) +
        C * exp ((((arg v - arg u : ℝ)) + arg v + 0 : ℝ) * I) =
        exp (((arg v - arg u : ℝ)) * I) * (A + B * exp ((arg u : ℝ) * I) + C * exp ((arg v : ℝ) * I)) := by
      have e1 : exp ((arg v : ℝ) * I) = exp (((arg v - arg u : ℝ)) * I) * exp ((arg u : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : exp ((((arg v - arg u : ℝ)) + arg v + 0 : ℝ) * I) =
          exp (((arg v - arg u : ℝ)) * I) * exp ((arg v : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e2, e1]; ring
    rw [eq_comm, key, exp_arg_of_norm_one hu, exp_arg_of_norm_one hv, h, mul_zero]

/-! ### Polar form of the pairing -/

lemma dualC_polar {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dualC p ((r : ℂ) * exp (θ * I)) = ((r ^ (p - 1) : ℝ) : ℂ) * exp (-θ * I) := by
  unfold dualC
  rw [norm_real_mul_exp hr]
  have hc : starRingEnd ℂ ((r : ℂ) * exp (θ * I)) = (r : ℂ) * exp (-θ * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2; ring
  rw [hc]
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
  · have : r * r ^ (p - 2) = r ^ (p - 1) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [← this]; push_cast; ring

lemma rpow_one_add {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r) : r * r ^ (p - 1) = r ^ p := by
  rw [← Real.rpow_one_add' hr (by linarith)]; congr 1; ring

/-- The pairing of an upper triangular `3 × 3` matrix in polar coordinates `xⱼ = rⱼ e^{iθⱼ}`. -/
theorem pairingN_polar {p : ℝ} (hp : 1 < p) (S : Matrix (Fin 3) (Fin 3) ℂ)
    (h10 : S 1 0 = 0) (h20 : S 2 0 = 0) (h21 : S 2 1 = 0) (r θ : Fin 3 → ℝ) (hr : ∀ j, 0 ≤ r j) :
    pairingN p S (fun j => (r j : ℂ) * exp (θ j * I)) =
      ∑ j, ((r j ^ p : ℝ) : ℂ) * S j j
      + ((‖S 0 1‖ * r 0 ^ (p - 1) * r 1 : ℝ) : ℂ) * exp ((arg (S 0 1) + θ 1 - θ 0 : ℝ) * I)
      + ((‖S 1 2‖ * r 1 ^ (p - 1) * r 2 : ℝ) : ℂ) * exp ((arg (S 1 2) + θ 2 - θ 1 : ℝ) * I)
      + ((‖S 0 2‖ * r 0 ^ (p - 1) * r 2 : ℝ) : ℂ) * exp ((arg (S 0 2) + θ 2 - θ 0 : ℝ) * I) := by
  rw [pairingN_eq_sum_dualC]
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, dualC_polar hp (hr _), h10, h20, h21]
  have pa := Complex.norm_mul_exp_arg_mul_I (S 0 1)
  have pb := Complex.norm_mul_exp_arg_mul_I (S 1 2)
  have pc := Complex.norm_mul_exp_arg_mul_I (S 0 2)
  have eE : ∀ s t u : ℝ, exp ((s + t - u : ℝ) * I) = exp (s * I) * exp (t * I) * exp (-u * I) := by
    intro s t u; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have eF : ∀ t : ℝ, exp (t * I) * exp (-t * I) = 1 := by
    intro t; rw [← Complex.exp_add]; simp
  have q0 : ((r 0 : ℂ) * ((r 0 ^ (p - 1) : ℝ) : ℂ)) = ((r 0 ^ p : ℝ) : ℂ) := by
    rw [← rpow_one_add hp (hr 0)]; push_cast; ring
  have q1 : ((r 1 : ℂ) * ((r 1 ^ (p - 1) : ℝ) : ℂ)) = ((r 1 ^ p : ℝ) : ℂ) := by
    rw [← rpow_one_add hp (hr 1)]; push_cast; ring
  have q2 : ((r 2 : ℂ) * ((r 2 ^ (p - 1) : ℝ) : ℂ)) = ((r 2 ^ p : ℝ) : ℂ) := by
    rw [← rpow_one_add hp (hr 2)]; push_cast; ring
  rw [eE, eE, eE]
  push_cast
  linear_combination
    (S 0 0 * exp (θ 0 * I) * exp (-θ 0 * I)) * q0 + S 0 0 * ((r 0 ^ p : ℝ) : ℂ) * eF (θ 0)
    + (S 1 1 * exp (θ 1 * I) * exp (-θ 1 * I)) * q1 + S 1 1 * ((r 1 ^ p : ℝ) : ℂ) * eF (θ 1)
    + (S 2 2 * exp (θ 2 * I) * exp (-θ 2 * I)) * q2 + S 2 2 * ((r 2 ^ p : ℝ) : ℂ) * eF (θ 2)
    - (r 1 : ℂ) * ((r 0 ^ (p - 1) : ℝ) : ℂ) * exp (θ 1 * I) * exp (-θ 0 * I) * pa
    - (r 2 : ℂ) * ((r 1 ^ (p - 1) : ℝ) : ℂ) * exp (θ 2 * I) * exp (-θ 1 * I) * pb
    - (r 2 : ℂ) * ((r 0 ^ (p - 1) : ℝ) : ℂ) * exp (θ 2 * I) * exp (-θ 0 * I) * pc

/-! ### The layered description -/

/-- The modulus `|a| s^{1/q} t^{1/p}` (`1/q = 1 - 1/p`) of an off-diagonal term. -/
def amp (p : ℝ) (a : ℂ) (s t : ℝ) : ℝ := ‖a‖ * s ^ (1 - 1 / p) * t ^ (1 / p)

/-- The holonomy `Φ = arg c - arg a - arg b` of `S = [[·, a, c], [0, ·, b], [0, 0, ·]]`. -/
def holonomy (S : Matrix (Fin 3) (Fin 3) ℂ) : ℝ := arg (S 0 2) - arg (S 0 1) - arg (S 1 2)

/-- The layer centre `∑ tⱼ dⱼ`. -/
def center (S : Matrix (Fin 3) (Fin 3) ℂ) (t : Fin 3 → ℝ) : ℂ := ∑ j, (t j : ℂ) * S j j

/-- The standard simplex `Δ₂ = {t : tⱼ ≥ 0, t₀ + t₁ + t₂ = 1}`. -/
def simplex3 : Set (Fin 3 → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1}

/-- The layer of `W_p(S)` over `t ∈ Δ₂`. -/
def layer (p : ℝ) (S : Matrix (Fin 3) (Fin 3) ℂ) (t : Fin 3 → ℝ) : Set ℂ :=
  (fun w => center S t + w) ''
    triSet (amp p (S 0 1) (t 0) (t 1)) (amp p (S 1 2) (t 1) (t 2)) (amp p (S 0 2) (t 0) (t 2))
      (holonomy S)

lemma rpow_p_pow {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r) : (r ^ p) ^ (1 / p) = r := by
  rw [one_div]; exact Real.rpow_rpow_inv hr (by linarith)

lemma rpow_p_pow' {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ p) ^ (1 - 1 / p) = r ^ (p - 1) := by
  rw [← Real.rpow_mul hr]; congr 1; field_simp

lemma inv_rpow_pow {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / p)) ^ p = t := by
  rw [one_div]; exact Real.rpow_inv_rpow ht (by linarith)

lemma inv_rpow_pow' {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (1 / p)) ^ (p - 1) = t ^ (1 - 1 / p) := by
  rw [← Real.rpow_mul ht]; congr 1; field_simp

/-- **Layered description.** For `S` upper triangular on `ℓ_p^3`, `1 < p`:
`W_p(S) = ⋃_{t ∈ Δ₂} (∑ tⱼ dⱼ + triSet A(t) B(t) C(t) Φ)`. -/
theorem spatialRangeN_upperTriangular_eq {p : ℝ} (hp : 1 < p) (S : Matrix (Fin 3) (Fin 3) ℂ)
    (h10 : S 1 0 = 0) (h20 : S 2 0 = 0) (h21 : S 2 1 = 0) :
    spatialRangeN p S = ⋃ t ∈ simplex3, layer p S t := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    set r : Fin 3 → ℝ := fun j => ‖x j‖
    set θ : Fin 3 → ℝ := fun j => arg (x j)
    have hxr : x = fun j => (r j : ℂ) * exp (θ j * I) := by
      funext j; exact (Complex.norm_mul_exp_arg_mul_I (x j)).symm
    have hr : ∀ j, 0 ≤ r j := fun j => norm_nonneg _
    refine ⟨fun j => r j ^ p, ⟨fun j => Real.rpow_nonneg (hr j) _, by simpa using hx⟩, ?_⟩
    refine ⟨_, ⟨arg (S 0 1) + θ 1 - θ 0, arg (S 1 2) + θ 2 - θ 1, rfl⟩, ?_⟩
    rw [hxr, pairingN_polar hp S h10 h20 h21 r θ hr]
    simp only [center, amp, rpow_p_pow hp (hr _), rpow_p_pow' hp (hr _), holonomy]
    have e3 : (arg (S 0 2) + θ 2 - θ 0 : ℝ) =
        (arg (S 0 1) + θ 1 - θ 0) + (arg (S 1 2) + θ 2 - θ 1) + (arg (S 0 2) - arg (S 0 1) - arg (S 1 2)) := by
      ring
    rw [e3]; push_cast; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, w, ⟨α, β, rfl⟩, rfl⟩
    set r : Fin 3 → ℝ := fun j => t j ^ (1 / p)
    have hr : ∀ j, 0 ≤ r j := fun j => Real.rpow_nonneg (ht0 j) _
    set θ : Fin 3 → ℝ := ![0, α - arg (S 0 1), α - arg (S 0 1) + β - arg (S 1 2)]
    refine ⟨fun j => (r j : ℂ) * exp (θ j * I), ?_, ?_⟩
    · simp only [norm_real_mul_exp (hr _)]
      simp only [r, inv_rpow_pow hp (ht0 _)]; exact ht1
    rw [pairingN_polar hp S h10 h20 h21 r θ hr]
    simp only [center, amp, r, inv_rpow_pow hp (ht0 _), inv_rpow_pow' hp (ht0 _), holonomy]
    have e1 : (arg (S 0 1) + θ 1 - θ 0 : ℝ) = α := by simp [θ]
    have e2 : (arg (S 1 2) + θ 2 - θ 1 : ℝ) = β := by simp [θ]
    have e3 : (arg (S 0 2) + θ 2 - θ 0 : ℝ) =
        α + β + (arg (S 0 2) - arg (S 0 1) - arg (S 1 2)) := by simp [θ]; ring_nf
    rw [e1, e2, e3]; push_cast; ring

lemma layer_eq_rot (p : ℝ) (S : Matrix (Fin 3) (Fin 3) ℂ) (t : Fin 3 → ℝ) :
    layer p S t = (fun w => center S t + exp (-holonomy S * I) * w) ''
        triSet (amp p (S 0 1) (t 0) (t 1)) (amp p (S 1 2) (t 1) (t 2))
          (amp p (S 0 2) (t 0) (t 2)) 0 := by
  rw [layer, triSet_holonomy, Set.image_image]

/-- **Layered description with the holonomy factored out.**
`W_p(S) = ⋃_{t ∈ Δ₂} (∑ tⱼ dⱼ + e^{-iΦ} · triSet A(t) B(t) C(t) 0)`. -/
theorem spatialRangeN_upperTriangular_eq_rot {p : ℝ} (hp : 1 < p) (S : Matrix (Fin 3) (Fin 3) ℂ)
    (h10 : S 1 0 = 0) (h20 : S 2 0 = 0) (h21 : S 2 1 = 0) :
    spatialRangeN p S = ⋃ t ∈ simplex3,
      (fun w => center S t + exp (-holonomy S * I) * w) ''
        triSet (amp p (S 0 1) (t 0) (t 1)) (amp p (S 1 2) (t 1) (t 2))
          (amp p (S 0 2) (t 0) (t 2)) 0 := by
  rw [spatialRangeN_upperTriangular_eq hp S h10 h20 h21]
  simp_rw [layer_eq_rot]

lemma amp_nonneg (p : ℝ) (a : ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ amp p a s t :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs _)) (Real.rpow_nonneg ht _)

/-- **Centre of a layer.** For `t ∈ Δ₂`, `∑ tⱼ dⱼ` lies in the layer over `t` iff
`A(t), B(t), C(t)` satisfy the triangle inequalities (for every value of the holonomy). -/
theorem center_mem_layer_iff {p : ℝ} (S : Matrix (Fin 3) (Fin 3) ℂ) {t : Fin 3 → ℝ}
    (ht : ∀ j, 0 ≤ t j) :
    center S t ∈ layer p S t ↔
      amp p (S 0 1) (t 0) (t 1) ≤ amp p (S 1 2) (t 1) (t 2) + amp p (S 0 2) (t 0) (t 2) ∧
      amp p (S 1 2) (t 1) (t 2) ≤ amp p (S 0 1) (t 0) (t 1) + amp p (S 0 2) (t 0) (t 2) ∧
      amp p (S 0 2) (t 0) (t 2) ≤ amp p (S 0 1) (t 0) (t 1) + amp p (S 1 2) (t 1) (t 2) := by
  rw [← zero_mem_triSet_iff (amp_nonneg _ _ (ht 0) (ht 1)) (amp_nonneg _ _ (ht 1) (ht 2))
    (amp_nonneg _ _ (ht 0) (ht 2)), ← zero_mem_triSet_iff_zero_mem_triSet_zero _ _ _ (holonomy S)]
  constructor
  · rintro ⟨w, hw, h⟩
    have : w = 0 := by simpa using h
    exact this ▸ hw
  · intro h; exact ⟨0, h, by simp⟩

end

end OperatorTheoryNotes.TriangularHolonomyLayers
