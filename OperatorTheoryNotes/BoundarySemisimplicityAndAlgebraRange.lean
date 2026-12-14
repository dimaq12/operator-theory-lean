import Mathlib

/-!
# Boundary semisimplicity for numerical ranges on normed spaces

Let `E` be a complex normed space and `T : E →L[ℂ] E`.  We consider the spatial
(Lumer) numerical range
`W(T) = {φ (T x) : ‖x‖ = 1, ‖φ‖ = 1, φ x = 1}`
and the algebra numerical range
`V(T) = {Φ T : Φ ∈ (E →L[ℂ] E)^*, ‖Φ‖ ≤ 1, Φ 1 = 1}`, so that `W(T) ⊆ V(T)`.

Main results.

* `norm_mul_le_norm_smul_sub`: if `B` is dissipative in the weak Lumer sense (every vector has
  a norming functional `φ` with `Re φ (B x) ≤ 0`), then `η ‖w‖ ≤ ‖η w - B w‖` for `η ≥ 0`.
* `norm_le_norm_add_apply`: for such `B`, `ker B` is Birkhoff–James orthogonal to `range B`:
  `B u = 0 → ‖u‖ ≤ ‖u + B v‖`.
* `ker_inf_range_eq_bot`, `ker_pow_eq_ker`: no Jordan chains, `ker B^(k+1) = ker B`.
* `boundary_numericalRange_no_jordan_chain`: if `λ₀` lies on a supporting line of the algebra
  numerical range `V(T)` (equivalently, of its subset `W(T)` via
  `spatialSupport_of_algebraSupport`), then `ker (T - λ₀)^2 = ker (T - λ₀)`; same for all powers.
* `exists_contractive_split`: in finite dimension `E = ker (T - λ₀) ⊕ range (T - λ₀)` with
  contractive projection onto the kernel.
* `polynomial_norm_le_of_split`: splitting off a boundary eigenvalue in a polynomial
  functional-calculus estimate costs `‖f‖ ↦ |f(λ₀)| + 2 K`.

The uniform finiteness of the constants `sup_T sup_f ‖f(T)‖ / ‖f‖_{V(T)}` on `ℓ_p^n`,
`n ≥ 3`, `p ≠ 2` (Müller–Tomilov) is not formalized here. The results above supply the two
algebraic inputs of a compactness argument (boundary eigenvalues are semisimple with
contractive spectral projection); the analytic part of such an argument (continuity of
`V` and uniform resolvent bounds along convergent sequences) and any explicit constant are
not treated in this file.
-/

open Complex Polynomial

namespace OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Weak Lumer dissipativity: every vector `x` has a functional `φ` with `‖φ‖ ≤ 1`,
`φ x = ‖x‖` and `Re φ (B x) ≤ 0`. -/
def IsLumerDissipative (B : E →L[ℂ] E) : Prop :=
  ∀ x : E, ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ 1 ∧ φ x = (‖x‖ : ℂ) ∧ (φ (B x)).re ≤ 0

/-- The spatial (Lumer) numerical range. -/
def spatialNumericalRange (T : E →L[ℂ] E) : Set ℂ :=
  {z | ∃ x : E, ∃ φ : StrongDual ℂ E, ‖x‖ = 1 ∧ ‖φ‖ = 1 ∧ φ x = 1 ∧ φ (T x) = z}

/-- The algebra numerical range `V(T)` in the Banach algebra `E →L[ℂ] E`. -/
def algebraNumericalRange (T : E →L[ℂ] E) : Set ℂ :=
  {z | ∃ Φ : StrongDual ℂ (E →L[ℂ] E), ‖Φ‖ ≤ 1 ∧ Φ 1 = 1 ∧ Φ T = z}

/-- `λ₀` lies on the supporting line of `S ⊆ ℂ` with outer normal `e^{iθ}`. -/
def SupportsAt (S : Set ℂ) (lam : ℂ) (θ : ℝ) : Prop :=
  ∀ z ∈ S, (exp (-(θ : ℂ) * I) * (z - lam)).re ≤ 0

theorem clm_mul_apply (A C : E →L[ℂ] E) (y : E) : (A * C) y = A (C y) := rfl

/-- Dissipative lower bound: `η ‖w‖ ≤ ‖η w - B w‖` for every `η ≥ 0`. -/
theorem norm_mul_le_norm_smul_sub {B : E →L[ℂ] E} (hB : IsLumerDissipative B) (w : E)
    {η : ℝ} (_hη : 0 ≤ η) : η * ‖w‖ ≤ ‖(η : ℂ) • w - B w‖ := by
  obtain ⟨φ, hφ, hφx, hre⟩ := hB w
  have h1 : (φ ((η : ℂ) • w - B w)).re = η * ‖w‖ - (φ (B w)).re := by
    rw [map_sub, map_smul, hφx, smul_eq_mul, sub_re, ← ofReal_mul, ofReal_re]
  have h2 : (φ ((η : ℂ) • w - B w)).re ≤ ‖(η : ℂ) • w - B w‖ :=
    calc _ ≤ ‖φ ((η : ℂ) • w - B w)‖ := Complex.re_le_norm _
      _ ≤ ‖φ‖ * ‖(η : ℂ) • w - B w‖ := φ.le_opNorm _
      _ ≤ 1 * ‖(η : ℂ) • w - B w‖ := by gcongr
      _ = _ := one_mul _
  linarith

/-- Birkhoff–James orthogonality of `ker B` to `range B` for a dissipative `B`. -/
theorem norm_le_norm_add_apply {B : E →L[ℂ] E} (hB : IsLumerDissipative B) {u : E}
    (hu : B u = 0) (v : E) : ‖u‖ ≤ ‖u + B v‖ := by
  have key : ∀ η : ℝ, 0 < η → ‖u‖ ≤ ‖u + B v‖ + 2 * η * ‖v‖ := by
    intro η hη
    have hl := norm_mul_le_norm_smul_sub hB (u - (η : ℂ) • v) hη.le
    have heq : (η : ℂ) • (u - (η : ℂ) • v) - B (u - (η : ℂ) • v)
        = (η : ℂ) • (u + B v - (η : ℂ) • v) := by
      rw [map_sub, map_smul, hu]; module
    rw [heq, norm_smul, Complex.norm_of_nonneg hη.le] at hl
    have h3 : ‖u - (η : ℂ) • v‖ ≤ ‖u + B v - (η : ℂ) • v‖ := le_of_mul_le_mul_left hl hη
    have h4 : ‖u + B v - (η : ℂ) • v‖ ≤ ‖u + B v‖ + η * ‖v‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_of_nonneg hη.le]
    have h5 : ‖u‖ ≤ ‖u - (η : ℂ) • v‖ + η * ‖v‖ := by
      have := norm_le_insert' u ((η : ℂ) • v)
      rw [norm_smul, Complex.norm_of_nonneg hη.le] at this
      linarith [norm_sub_rev u ((η : ℂ) • v)]
    linarith
  by_contra hcon
  push Not at hcon
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  set δ := ‖u‖ - ‖u + B v‖ with hδ
  have hδpos : 0 < δ := by linarith
  have := key (δ / (4 * (‖v‖ + 1))) (by positivity)
  have hfrac : 2 * (δ / (4 * (‖v‖ + 1))) * ‖v‖ ≤ δ / 2 := by
    rw [show 2 * (δ / (4 * (‖v‖ + 1))) * ‖v‖ = δ / 2 * (‖v‖ / (‖v‖ + 1)) by
      field_simp; ring]
    have : ‖v‖ / (‖v‖ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  linarith

/-- No Jordan chains for a dissipative operator: `B u = 0`, `B v = u` force `u = 0`. -/
theorem eq_zero_of_jordan_chain {B : E →L[ℂ] E} (hB : IsLumerDissipative B) {u v : E}
    (hu : B u = 0) (hv : B v = u) : u = 0 := by
  have h := norm_le_norm_add_apply hB hu (-v)
  rw [map_neg, hv, add_neg_cancel, norm_zero] at h
  exact norm_le_zero_iff.mp h

theorem ker_inf_range_eq_bot {B : E →L[ℂ] E} (hB : IsLumerDissipative B) :
    LinearMap.ker (B : E →ₗ[ℂ] E) ⊓ LinearMap.range (B : E →ₗ[ℂ] E) = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hu, v, hv⟩
  exact eq_zero_of_jordan_chain hB hu hv

/-- `B^(k+1) x = 0 → B x = 0` for a dissipative `B`. -/
theorem apply_eq_zero_of_pow_apply_eq_zero {B : E →L[ℂ] E} (hB : IsLumerDissipative B) :
    ∀ (k : ℕ) (x : E), (B ^ (k + 1)) x = 0 → B x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    apply ih
    apply eq_zero_of_jordan_chain hB (v := (B ^ k) x)
    · rw [← clm_mul_apply, ← pow_succ']; exact hx
    · rw [← clm_mul_apply, ← pow_succ']

theorem ker_pow_eq_ker {B : E →L[ℂ] E} (hB : IsLumerDissipative B) (k : ℕ) :
    LinearMap.ker ((B ^ (k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E) = LinearMap.ker (B : E →ₗ[ℂ] E) := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨apply_eq_zero_of_pow_apply_eq_zero hB k x, fun hx => ?_⟩
  rw [pow_succ, clm_mul_apply, hx, map_zero]

/-! ### From supporting lines of `W(T)` / `V(T)` to dissipativity -/

theorem spatialNumericalRange_subset_algebraNumericalRange (T : E →L[ℂ] E) :
    spatialNumericalRange T ⊆ algebraNumericalRange T := by
  rintro z ⟨x, φ, hx, hφ, hφx, rfl⟩
  let Φ : StrongDual ℂ (E →L[ℂ] E) :=
    LinearMap.mkContinuous
      { toFun := fun S => φ (S x)
        map_add' := fun S R => by simp
        map_smul' := fun c S => by simp } 1
      (fun S => by
        show ‖φ (S x)‖ ≤ 1 * ‖S‖
        calc ‖φ (S x)‖ ≤ ‖φ‖ * ‖S x‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
          _ = 1 * ‖S‖ := by rw [hφ, hx]; ring)
  refine ⟨Φ, ?_, ?_, rfl⟩
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · show φ ((1 : E →L[ℂ] E) x) = 1
    simpa using hφx

/-- The shifted, rotated operator `e^{-iθ} (T - λ₀)`. -/
noncomputable def rotShift (T : E →L[ℂ] E) (lam : ℂ) (θ : ℝ) : E →L[ℂ] E :=
  exp (-(θ : ℂ) * I) • (T - lam • (1 : E →L[ℂ] E))

/-- A supporting line of the spatial numerical range at `λ₀` yields weak Lumer
dissipativity of `e^{-iθ}(T - λ₀)`. -/
theorem isLumerDissipative_of_spatialSupport {T : E →L[ℂ] E} {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (spatialNumericalRange T) lam θ) :
    IsLumerDissipative (rotShift T lam θ) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx], by simp⟩
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℂ x hxn
  refine ⟨g, hg.le, hgx, ?_⟩
  set u : E := ((‖x‖ : ℂ)⁻¹) • x with hu
  have hxc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hxn
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hxn]
  have hgu : g u = 1 := by rw [hu, map_smul, hgx, smul_eq_mul]; exact inv_mul_cancel₀ hxc
  have hmem : g (T u) ∈ spatialNumericalRange T := ⟨u, g, hun, hg, hgu, rfl⟩
  have hsup := h _ hmem
  have hxu : x = (‖x‖ : ℂ) • u := by rw [hu, smul_smul, mul_inv_cancel₀ hxc, one_smul]
  have hcalc : g (rotShift T lam θ x)
      = (‖x‖ : ℂ) * (exp (-(θ : ℂ) * I) * (g (T u) - lam)) := by
    simp only [rotShift, smul_apply, sub_apply,
      one_apply_eq_self, map_smul, map_sub, smul_eq_mul]
    conv_lhs => rw [hxu]
    simp only [map_smul, hgu, smul_eq_mul]
    ring
  rw [hcalc, re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) hsup

theorem spatialSupport_of_algebraSupport {T : E →L[ℂ] E} {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (algebraNumericalRange T) lam θ) :
    SupportsAt (spatialNumericalRange T) lam θ :=
  fun z hz => h z (spatialNumericalRange_subset_algebraNumericalRange T hz)

theorem sub_apply_eq_zero_iff_rotShift {T : E →L[ℂ] E} {lam : ℂ} {θ : ℝ} (x : E) :
    rotShift T lam θ x = 0 ↔ (T - lam • (1 : E →L[ℂ] E)) x = 0 := by
  simp only [rotShift, smul_apply, smul_eq_zero, exp_ne_zero, false_or]

/-- **No Jordan chains at boundary points of the spatial numerical range.** If
`λ₀` lies on a supporting line of `W(T)` and `(T - λ₀)^2 x = 0` then `(T - λ₀) x = 0`. -/
theorem spatial_boundary_no_jordan_chain {T : E →L[ℂ] E} {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (spatialNumericalRange T) lam θ) (k : ℕ) :
    LinearMap.ker (((T - lam • (1 : E →L[ℂ] E)) ^ (k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E)
      = LinearMap.ker ((T - lam • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
  have hB := isLumerDissipative_of_spatialSupport h
  have hpow : rotShift T lam θ ^ (k + 1)
      = exp (-(θ : ℂ) * I) ^ (k + 1) • (T - lam • (1 : E →L[ℂ] E)) ^ (k + 1) := by
    rw [rotShift, _root_.smul_pow]
  have := ker_pow_eq_ker hB k
  ext x
  have e1 := congrArg (x ∈ ·) this
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, eq_iff_iff] at e1 ⊢
  rw [hpow, smul_apply, smul_eq_zero, sub_apply_eq_zero_iff_rotShift] at e1
  simpa [pow_ne_zero, exp_ne_zero] using e1

/-- **No Jordan chains at boundary points of the algebra numerical range `V(T)`**:
`ker (T - λ₀)^2 = ker (T - λ₀)` whenever `λ₀` lies on a supporting line of `V(T)`.
The mechanism is the same as in Nirschl–Schneider, *The Bauer fields of values of a matrix*,
Numer. Math. 6 (1964) 355–365, Theorem 4. -/
theorem boundary_numericalRange_no_jordan_chain {T : E →L[ℂ] E} {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (algebraNumericalRange T) lam θ) :
    LinearMap.ker (((T - lam • (1 : E →L[ℂ] E)) ^ 2 : E →L[ℂ] E) : E →ₗ[ℂ] E)
      = LinearMap.ker ((T - lam • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) :=
  spatial_boundary_no_jordan_chain (spatialSupport_of_algebraSupport h) 1

/-! ### Finite dimension: contractive splitting off a boundary eigenvalue -/

theorem isCompl_ker_range {B : E →L[ℂ] E} [FiniteDimensional ℂ E] (hB : IsLumerDissipative B) :
    IsCompl (LinearMap.ker (B : E →ₗ[ℂ] E)) (LinearMap.range (B : E →ₗ[ℂ] E)) := by
  rw [Submodule.isCompl_iff_disjoint]
  · rw [disjoint_iff]; exact ker_inf_range_eq_bot hB
  · rw [← LinearMap.finrank_range_add_finrank_ker (B : E →ₗ[ℂ] E), add_comm]

/-- In finite dimension, `x = a + b` with `B a = 0`, `b ∈ range B`, `‖a‖ ≤ ‖x‖`, `‖b‖ ≤ 2‖x‖`. -/
theorem exists_contractive_split_of_dissipative {B : E →L[ℂ] E} [FiniteDimensional ℂ E]
    (hB : IsLumerDissipative B) (x : E) :
    ∃ a b : E, B a = 0 ∧ b ∈ LinearMap.range (B : E →ₗ[ℂ] E) ∧ x = a + b ∧
      ‖a‖ ≤ ‖x‖ ∧ ‖b‖ ≤ 2 * ‖x‖ := by
  have hc := (isCompl_ker_range hB).codisjoint
  rw [codisjoint_iff] at hc
  have hx : x ∈ LinearMap.ker (B : E →ₗ[ℂ] E) ⊔ LinearMap.range (B : E →ₗ[ℂ] E) := by
    rw [hc]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have ha' : B a = 0 := ha
  obtain ⟨v, hv⟩ := hb
  have hna : ‖a‖ ≤ ‖a + b‖ := by
    have := norm_le_norm_add_apply hB ha' v
    simpa [← hv] using this
  refine ⟨a, b, ha', ⟨v, hv⟩, rfl, hna, ?_⟩
  have : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
    have := norm_sub_le (a + b) a
    simpa using this
  linarith

theorem exists_contractive_split {T : E →L[ℂ] E} [FiniteDimensional ℂ E] {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (algebraNumericalRange T) lam θ) (x : E) :
    ∃ a b : E, (T - lam • (1 : E →L[ℂ] E)) a = 0 ∧
      b ∈ LinearMap.range ((T - lam • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) ∧
      x = a + b ∧ ‖a‖ ≤ ‖x‖ ∧ ‖b‖ ≤ 2 * ‖x‖ := by
  have hB := isLumerDissipative_of_spatialSupport (spatialSupport_of_algebraSupport h)
  obtain ⟨a, b, ha, ⟨v, hv⟩, hx, h1, h2⟩ := exists_contractive_split_of_dissipative hB x
  refine ⟨a, b, (sub_apply_eq_zero_iff_rotShift a).mp ha, ?_, hx, h1, h2⟩
  refine ⟨exp (-(θ : ℂ) * I) • v, ?_⟩
  rw [← hv]
  simp [rotShift, map_smul]

theorem aeval_apply_of_apply_eq {T : E →L[ℂ] E} {lam : ℂ} {a : E} (ha : T a = lam • a)
    (f : ℂ[X]) : (aeval T f) a = f.eval lam • a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    have hpow : ∀ m : ℕ, (T ^ m) a = lam ^ m • a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', clm_mul_apply, ih, map_smul, ha, smul_smul, pow_succ']
        ring_nf
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]

/-- Splitting off a boundary eigenvalue in a polynomial estimate: if `f(T)` is bounded by
`K` on `range (T - λ₀)`, then `‖f(T) x‖ ≤ (|f(λ₀)| + 2K) ‖x‖`. -/
theorem polynomial_norm_le_of_split {T : E →L[ℂ] E} [FiniteDimensional ℂ E] {lam : ℂ} {θ : ℝ}
    (h : SupportsAt (algebraNumericalRange T) lam θ) (f : ℂ[X]) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ LinearMap.range ((T - lam • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E),
      ‖(aeval T f) y‖ ≤ K * ‖y‖) (x : E) :
    ‖(aeval T f) x‖ ≤ (‖f.eval lam‖ + 2 * K) * ‖x‖ := by
  obtain ⟨a, b, ha, hb, rfl, h1, h2⟩ := exists_contractive_split h x
  have ha' : T a = lam • a := by
    have := ha
    simp only [sub_apply, smul_apply,
      one_apply_eq_self] at this
    exact sub_eq_zero.mp this
  rw [map_add, aeval_apply_of_apply_eq ha' f]
  calc ‖f.eval lam • a + (aeval T f) b‖ ≤ ‖f.eval lam‖ * ‖a‖ + K * ‖b‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]; gcongr; exact hK b hb
    _ ≤ ‖f.eval lam‖ * ‖a + b‖ + K * (2 * ‖a + b‖) := by gcongr
    _ = _ := by ring

end OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
