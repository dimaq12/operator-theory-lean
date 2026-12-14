import Mathlib

/-!
# Numerical ranges, polynomial calculi and invariant subspaces

This file formalizes the operator-theoretic steps of the invariant-subspace criterion of
V. Müller and Y. Tomilov (arXiv:2606.22715, Theorem 1.3, Lemma 1.4, Corollary 1.5 and
Example 3.3): an operator `T` on a complex Hilbert space with `∂W(T) ⊆ σ(T)` has a nontrivial
invariant subspace.

## Machine-checked here

* `selfAdjoint_of_inner_im_eq_zero`, `selfAdjoint_of_numericalRange_subset_real`,
  `affine_selfAdjoint_of_numericalRange`, `affine_selfAdjoint_of_numericalRange_collinear`:
  if `W(T)` lies on a straight line, then `η T + a I` is self-adjoint for some `|η| = 1`
  (the degenerate case of Theorem 1.3).
* `mem_spectrum_of_tendsto_aeval`, `image_subset_spectrum_of_uniform_limit`,
  `circle_subset_spectrum_of_uniform_limit`: in a complex Banach algebra, if `q_n(T) → S` and
  `q_n → φ` uniformly on a part `B` of `σ(T)`, then `φ(B) ⊆ σ(S)` (the spectral step of
  Theorem 1.3, via openness of the group of units).
* `polyHull`, `polyHull_subset_of_convex`: the polynomial hull of a bounded set lies in every
  closed convex set containing it (one inclusion used in Lemma 1.4).
* `PolyBounded`, `exists_tendsto_aeval_of_uniform`, `invariant_of_conformal_pullback`,
  `invariant_of_uniform_closure`, `invariant_inverse_of_conformal_pullback`,
  `invariant_resolvent_of_conformal_pullback`: if `T` has a `K`-bounded polynomial calculus on a
  bounded set `Ω`, `S = lim q_n(T)` with `q_n → φ` uniformly on `Ω`, and polynomials `p_n` satisfy
  `p_n ∘ φ → id` uniformly on `Ω`, then every closed `S`-invariant subspace is invariant under
  `T`, under every `g(T)` with `g` a uniform limit of polynomials on `Ω`, and in particular under
  `T⁻¹` and `(z₀ - T)⁻¹` whenever polynomial approximations of `1/z` and `1/(z₀ - z)` on `Ω` are
  supplied (the final steps of Theorem 1.3 and Corollary 1.5).
* `geomPoly_tendstoUniformlyOn`, `invariant_resolvent_outside_disk`: unconditionally, for `z₀`
  outside a disk containing `Ω`.
* `rough_integral_lower_bound`, `rough_loglog_dini_integral_diverges`,
  `rough_loglog_dini_not_integrable`, `dini_log_sq_not_integrable_of_lower_bound`: for
  `ω(δ) = c (log log (e^e/δ))^{-1/2}` the square Dini-log integral
  `∫_0^{δ₀} ω(δ)² / (δ log(1/δ)) dδ` diverges for every `δ₀ ∈ (0, 1)`, with the explicit lower
  bound `c² (log log (e - log ε) - log log (e - log δ₀))` (Example 3.3).

## Not formalized here

* The spectral-set constant: `PolyBounded T Ω K` is a hypothesis. For `Ω = closure W(T)` it holds
  with `K = 1 + √2` by the theorem of Crouzeix and Palencia, which is not formalized. `K = 2` is
  Crouzeix's conjecture, proved by E. Lorist and F. L. Schwenninger (*A solution to Crouzeix's
  conjecture*, arXiv:2608.03841v2) and independently by S. Jin (*The numerical range is a
  2-spectral set*, 2026); neither proof is formalized here, so `K` stays a parameter. The module
  `CrouzeixPerturbedDilation` proves the bound `2` only under an explicit dilation hypothesis.
  The method of Lorist–Schwenninger does not give the completely bounded (matrix-valued) version
  (arXiv:2608.03841v2, §3(iv)); that version has been proved by a different method in manuscripts
  of OpenAI (Sep 2026, github.com/openai/math, family 325; formalized in Lean, not peer reviewed).
* The Riemann mapping and Carathéodory theorems, Mergelyan's and Runge's theorems (which supply
  the polynomials `q_n`, `p_n` and the approximations of `1/z`), and the theorem of
  Ambrozie and Müller on polynomially bounded operators with `𝕋 ⊆ σ(S)`. Theorem 1.3 itself is
  therefore not formalized; the general invariant subspace problem remains open.
* The equality `\widehat{∂C} = C` for compact convex `C` with nonempty interior and the converse
  direction of Lemma 1.4.
-/

open Polynomial Filter Topology Set ComplexConjugate MeasureTheory

namespace OperatorTheoryNotes.NumericalRangeInvariantSubspaces

/-! ## 1. Numerical ranges contained in a line -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The numerical range `W(T) = {⟨Tx, x⟩ : ‖x‖ = 1}`. With Mathlib's convention (the inner product
is conjugate-linear in the first slot) the paper's `⟨Tx, x⟩` is `⟪x, T x⟫`. -/
def numRange (T : H →L[ℂ] H) : Set ℂ := {z | ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (T x) = z}

/-- If every value `⟪x, T x⟫` is real, then `T` is self-adjoint (complex polarization). -/
theorem selfAdjoint_of_inner_im_eq_zero (T : H →L[ℂ] H)
    (h : ∀ x : H, (inner ℂ x (T x)).im = 0) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hv := h v
  have hsym : inner ℂ (T v) v = conj (inner ℂ v (T v)) := (inner_conj_symm (T v) v).symm
  simp only [ContinuousLinearMap.coe_coe]
  rw [Complex.conj_eq_iff_im, hsym, Complex.conj_im, hv, neg_zero]

omit [CompleteSpace H] in
/-- Scaling a nonzero vector to the unit sphere multiplies `⟪x, T x⟫` by a positive real. -/
theorem inner_unit_eq (T : H →L[ℂ] H) (x : H) :
    inner ℂ (((‖x‖⁻¹ : ℝ) : ℂ) • x) (T (((‖x‖⁻¹ : ℝ) : ℂ) • x)) =
      ((‖x‖⁻¹ * ‖x‖⁻¹ : ℝ) : ℂ) * inner ℂ x (T x) := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast; ring

omit [CompleteSpace H] in
theorem norm_unit_eq_one {x : H} (hx : x ≠ 0) : ‖(((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- `W(T) ⊆ ℝ` implies `T = T†`. -/
theorem selfAdjoint_of_numericalRange_subset_real (T : H →L[ℂ] H)
    (h : numRange T ⊆ {z : ℂ | z.im = 0}) : IsSelfAdjoint T := by
  apply selfAdjoint_of_inner_im_eq_zero
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hu := h ⟨_, norm_unit_eq_one hx, rfl⟩
  simp only [Set.mem_ofPred_eq] at hu
  rw [inner_unit_eq T x, Complex.im_ofReal_mul] at hu
  have hpos : 0 < ‖x‖⁻¹ * ‖x‖⁻¹ := by have := norm_pos_iff.mpr hx; positivity
  exact (mul_eq_zero.mp hu).resolve_left hpos.ne'

/-- If the numerical range lies on the real line after the affine map `z ↦ η z + a`, then
`η T + a I` is self-adjoint (the reduction in the degenerate case of Theorem 1.3 of
Müller–Tomilov). -/
theorem affine_selfAdjoint_of_numericalRange (T : H →L[ℂ] H) (η a : ℂ)
    (h : ∀ z ∈ numRange T, (η * z + a).im = 0) :
    IsSelfAdjoint (η • T + a • (1 : H →L[ℂ] H)) := by
  apply selfAdjoint_of_numericalRange_subset_real
  rintro _ ⟨x, hx, rfl⟩
  have hxx : inner ℂ x x = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have := h _ ⟨x, hx, rfl⟩
  simpa [inner_add_right, inner_smul_right, hxx, hx] using this

/-- A set lying on a straight line `{z₀ + t v : t ∈ ℝ}` is rotated onto the real axis by a
unimodular `η` and a translation `a`. -/
theorem exists_rotation_of_subset_line (z₀ v : ℂ) (hv : v ≠ 0) (S : Set ℂ)
    (hS : S ⊆ {z | ∃ t : ℝ, z = z₀ + t * v}) :
    ∃ η a : ℂ, ‖η‖ = 1 ∧ ∀ z ∈ S, (η * z + a).im = 0 := by
  refine ⟨conj v * ((‖v‖ : ℝ) : ℂ)⁻¹, -(conj v * ((‖v‖ : ℝ) : ℂ)⁻¹ * z₀), ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, RCLike.norm_conj,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · intro z hz
    obtain ⟨t, rfl⟩ := hS hz
    have : conj v * ((‖v‖ : ℝ) : ℂ)⁻¹ * (z₀ + t * v) + -(conj v * ((‖v‖ : ℝ) : ℂ)⁻¹ * z₀) =
        ((t * Complex.normSq v * ‖v‖⁻¹ : ℝ) : ℂ) := by
      rw [show (((t * Complex.normSq v * ‖v‖⁻¹ : ℝ)) : ℂ)
          = (t : ℂ) * (Complex.normSq v : ℂ) * ((‖v‖ : ℝ) : ℂ)⁻¹ by push_cast; ring,
        Complex.normSq_eq_conj_mul_self]
      ring
    rw [this, Complex.ofReal_im]

/-- Degenerate case of Theorem 1.3 of Müller–Tomilov: if `W(T)` lies on a line, an affine
transform `η T + a I` with `|η| = 1` is self-adjoint. -/
theorem affine_selfAdjoint_of_numericalRange_collinear (T : H →L[ℂ] H) (z₀ v : ℂ) (hv : v ≠ 0)
    (hW : numRange T ⊆ {z | ∃ t : ℝ, z = z₀ + t * v}) :
    ∃ η a : ℂ, ‖η‖ = 1 ∧ IsSelfAdjoint (η • T + a • (1 : H →L[ℂ] H)) := by
  obtain ⟨η, a, hη, h⟩ := exists_rotation_of_subset_line z₀ v hv _ hW
  exact ⟨η, a, hη, affine_selfAdjoint_of_numericalRange T η a h⟩

end SelfAdjoint

/-! ## 2. Spectral transfer along norm limits of polynomials -/

section Spectrum

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Upper semicontinuity of the spectrum along polynomial approximations: if `q_n(T) → S` in
norm, `λ ∈ σ(T)` and `q_n(λ) → w`, then `w ∈ σ(S)`. -/
theorem mem_spectrum_of_tendsto_aeval (T S : A) (q : ℕ → ℂ[X])
    (hq : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) {lam w : ℂ}
    (hlam : lam ∈ spectrum ℂ T) (hw : Tendsto (fun n => (q n).eval lam) atTop (𝓝 w)) :
    w ∈ spectrum ℂ S := by
  have hmem : ∀ n, (q n).eval lam ∈ spectrum ℂ (aeval T (q n)) := fun n =>
    spectrum.subset_polynomial_aeval T (q n) ⟨lam, hlam, rfl⟩
  have hclosed : IsClosed {x : A | ¬ IsUnit x} := by
    have := (Units.isOpen (R := A)).isClosed_compl
    simpa [Set.compl_ofPred] using this
  have ht : Tendsto (fun n => algebraMap ℂ A ((q n).eval lam) - aeval T (q n)) atTop
      (𝓝 (algebraMap ℂ A w - S)) :=
    (((continuous_algebraMap ℂ A).tendsto w).comp hw).sub hq
  rw [spectrum.mem_iff]
  exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun n => spectrum.mem_iff.1 (hmem n))

/-- Image form: if `q_n → φ` uniformly on `B ⊆ σ(T)` and `q_n(T) → S`, then `φ(B) ⊆ σ(S)`. -/
theorem image_subset_spectrum_of_uniform_limit (T S : A) (q : ℕ → ℂ[X]) (B : Set ℂ)
    (hB : B ⊆ spectrum ℂ T) (φ : ℂ → ℂ)
    (hφ : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop B)
    (hq : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) :
    φ '' B ⊆ spectrum ℂ S := by
  rintro _ ⟨lam, hlam, rfl⟩
  exact mem_spectrum_of_tendsto_aeval T S q hq (hB hlam) (hφ.tendsto_at hlam)

/-- The step of Theorem 1.3 of Müller–Tomilov: if the boundary `B` of `W(T)` lies in `σ(T)`,
`φ` maps `B` onto the unit circle, `q_n → φ` uniformly on `B` and `q_n(T) → S`, then the unit
circle lies in `σ(S)`. -/
theorem circle_subset_spectrum_of_uniform_limit (T S : A) (q : ℕ → ℂ[X]) (B : Set ℂ)
    (hB : B ⊆ spectrum ℂ T) (φ : ℂ → ℂ) (hcirc : Metric.sphere (0 : ℂ) 1 ⊆ φ '' B)
    (hφ : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop B)
    (hq : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) :
    Metric.sphere (0 : ℂ) 1 ⊆ spectrum ℂ S :=
  hcirc.trans (image_subset_spectrum_of_uniform_limit T S q B hB φ hφ hq)

end Spectrum


/-! ## 3. Polynomial hulls -/

section PolyHull

/-- The polynomial hull `K̂ = {z : |p(z)| ≤ sup_K |p| for every polynomial p}`, written without
suprema: `z ∈ K̂` iff every bound `M` for `|p|` on `K` also bounds `|p(z)|`. -/
def polyHull (K : Set ℂ) : Set ℂ :=
  {z | ∀ (p : ℂ[X]) (M : ℝ), (∀ w ∈ K, ‖p.eval w‖ ≤ M) → ‖p.eval z‖ ≤ M}

theorem subset_polyHull (K : Set ℂ) : K ⊆ polyHull K := fun _ hz _ _ hM => hM _ hz

theorem polyHull_mono {K L : Set ℂ} (h : K ⊆ L) : polyHull K ⊆ polyHull L :=
  fun _ hz p M hM => hz p M fun w hw => hM w (h hw)

/-- Every real-linear functional on `ℂ` is `w ↦ Re(v w)`. -/
theorem realFunctional_eq (f : ℂ →L[ℝ] ℝ) (w : ℂ) :
    f w = ((((f 1 : ℝ) : ℂ) - ((f Complex.I : ℝ) : ℂ) * Complex.I) * w).re := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [show ((w.re : ℂ) + (w.im : ℂ) * Complex.I) = w.re • (1 : ℂ) + w.im • Complex.I by
    simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- The polynomial hull of a bounded set lies in every closed convex set containing it. -/
theorem polyHull_subset_of_convex {K C : Set ℂ} (hK : Bornology.IsBounded K) (hKC : K ⊆ C)
    (hC : Convex ℝ C) (hCc : IsClosed C) : polyHull K ⊆ C := by
  intro z hz
  by_contra hzC
  obtain ⟨f, u, hfz, hfC⟩ := geometric_hahn_banach_point_closed hC hCc hzC
  obtain ⟨ρ, hρ⟩ := hK.subset_closedBall 0
  set v : ℂ := ((f 1 : ℝ) : ℂ) - ((f Complex.I : ℝ) : ℂ) * Complex.I with hv_def
  have hf : ∀ w, f w = (v * w).re := realFunctional_eq f
  set B : ℝ := ‖v‖ * max ρ 0 with hB
  have hB0 : 0 ≤ B := by positivity
  set d : ℝ := u - f z with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set R : ℝ := |u| + B + B ^ 2 / (2 * d) + 1 with hR
  have hR0 : 0 ≤ R - |u| - B := by
    have : 0 ≤ B ^ 2 / (2 * d) := by positivity
    linarith
  -- p(w) = R + u - v w
  set p : ℂ[X] := Polynomial.C ((R : ℂ) + (u : ℂ)) - Polynomial.C v * Polynomial.X with hp
  have hpe : ∀ w, p.eval w = (R : ℂ) + (u : ℂ) - v * w := by intro w; simp [hp]
  have hbound : ∀ w ∈ K, ‖v * w‖ ≤ B := by
    intro w hw
    have hw' : ‖w‖ ≤ max ρ 0 := by
      have := hρ hw
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    rw [norm_mul, hB]
    exact mul_le_mul_of_nonneg_left hw' (norm_nonneg _)
  have hK' : ∀ w ∈ K, ‖p.eval w‖ ≤ Real.sqrt (R ^ 2 + B ^ 2) := by
    intro w hw
    have hb := hbound w hw
    have hre1 : (v * w).re ≤ B := (Complex.re_le_norm _).trans hb
    have hre2 : -B ≤ (v * w).re := by
      have := Complex.abs_re_le_norm (v * w); rw [abs_le] at this; linarith
    have him : |(v * w).im| ≤ B := (Complex.abs_im_le_norm _).trans hb
    have hfw : u < (v * w).re := by rw [← hf]; exact hfC w (hKC hw)
    have hre : (p.eval w).re = R + u - (v * w).re := by rw [hpe]; simp
    have him' : (p.eval w).im = -(v * w).im := by rw [hpe]; simp
    have hu : -|u| ≤ u := neg_abs_le u
    have h0 : 0 ≤ (p.eval w).re := by rw [hre]; linarith
    have h1 : (p.eval w).re ≤ R := by rw [hre]; linarith
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    have : (p.eval w).im * (p.eval w).im ≤ B ^ 2 := by
      rw [him', neg_mul_neg, ← sq]; exact sq_le_sq' (abs_le.mp him).1 (abs_le.mp him).2
    nlinarith
  have hzb := hz p _ hK'
  have hzre : (p.eval z).re = R + d := by
    rw [hpe]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rw [← hf, hd]; ring
  have hlow : R + d ≤ ‖p.eval z‖ := hzre ▸ Complex.re_le_norm _
  have hlt : Real.sqrt (R ^ 2 + B ^ 2) < R + d := by
    rw [Real.sqrt_lt' (by positivity)]
    have hRB : B ^ 2 < 2 * R * d := by
      have h2d : 0 < 2 * d := by positivity
      have : B ^ 2 / (2 * d) < R := by
        have := abs_nonneg u; rw [hR]; linarith
      rw [div_lt_iff₀ h2d] at this; linarith
    nlinarith
  linarith

end PolyHull

/-! ## 4. Invariant subspaces and bounded polynomial calculi -/

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- `T` has a `K`-bounded polynomial calculus on `Ω`: `‖p(T)‖ ≤ K sup_Ω |p|` for every
polynomial `p`. For `Ω = closure W(T)` on a Hilbert space this holds with `K = 1 + √2`
(Crouzeix–Palencia; not formalized here), and conjecturally with `K = 2` (Crouzeix). -/
def PolyBounded (T : E →L[ℂ] E) (Ω : Set ℂ) (K : ℝ) : Prop :=
  ∀ (p : ℂ[X]) (M : ℝ), (∀ z ∈ Ω, ‖p.eval z‖ ≤ M) → ‖aeval T p‖ ≤ K * M

omit [CompleteSpace E] in
/-- The operators leaving a closed subspace invariant form a closed set. -/
theorem isClosed_invariant (M : Submodule ℂ E) (hM : IsClosed (M : Set E)) :
    IsClosed {X : E →L[ℂ] E | ∀ x ∈ M, X x ∈ M} := by
  have : {X : E →L[ℂ] E | ∀ x ∈ M, X x ∈ M} = ⋂ x ∈ M, (fun X : E →L[ℂ] E => X x) ⁻¹' M := by
    ext X; simp
  rw [this]
  exact isClosed_biInter fun x _ => hM.preimage ((ContinuousLinearMap.apply ℂ E x).continuous)

omit [CompleteSpace E] in
/-- An `S`-invariant subspace is invariant under every polynomial in `S`. -/
theorem invariant_aeval (M : Submodule ℂ E) (S : E →L[ℂ] E) (hS : ∀ x ∈ M, S x ∈ M)
    (p : ℂ[X]) : ∀ x ∈ M, aeval S p x ∈ M := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro x hx
    simpa [Algebra.algebraMap_eq_smul_one] using M.smul_mem a hx
  | add p q hp hq =>
    intro x hx
    simpa using M.add_mem (hp x hx) (hq x hx)
  | monomial n a h =>
    intro x hx
    have : aeval S (Polynomial.C a * Polynomial.X ^ (n + 1)) x =
        aeval S (Polynomial.C a * Polynomial.X ^ n) (S x) := by
      simp [pow_succ]
    rw [this]
    exact h _ (hS x hx)

omit [CompleteSpace E] in
/-- Invariance passes to norm limits of polynomials in `S`. -/
theorem invariant_of_tendsto_aeval (M : Submodule ℂ E) (hMc : IsClosed (M : Set E))
    (S Y : E →L[ℂ] E) (hS : ∀ x ∈ M, S x ∈ M) (r : ℕ → ℂ[X])
    (hr : Tendsto (fun n => aeval S (r n)) atTop (𝓝 Y)) : ∀ x ∈ M, Y x ∈ M :=
  (isClosed_invariant M hMc).mem_of_tendsto hr
    (Eventually.of_forall fun n => invariant_aeval M S hS (r n))

/-- A `K`-bounded calculus extends to uniform limits of polynomials on `Ω`. -/
theorem exists_tendsto_aeval_of_uniform (T : E →L[ℂ] E) (Ω : Set ℂ) (K : ℝ)
    (hT : PolyBounded T Ω K) (r : ℕ → ℂ[X]) (g : ℂ → ℂ)
    (hr : TendstoUniformlyOn (fun n z => (r n).eval z) g atTop Ω) :
    ∃ Y : E →L[ℂ] E, Tendsto (fun n => aeval T (r n)) atTop (𝓝 Y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hK1 : 0 < |K| + 1 := by positivity
  have hc := hr.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hc
  obtain ⟨N, hN⟩ := hc (ε / (2 * (|K| + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hb : ∀ z ∈ Ω, ‖(r n - r N).eval z‖ ≤ ε / (2 * (|K| + 1)) := by
    intro z hz
    have := hN n hn N le_rfl z hz
    rw [dist_eq_norm] at this
    simpa using this.le
  have := hT _ _ hb
  calc ‖aeval T (r n - r N)‖ ≤ K * (ε / (2 * (|K| + 1))) := this
    _ ≤ (|K| + 1) * (ε / (2 * (|K| + 1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [le_abs_self K]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

omit [CompleteSpace E] in
/-- Inverses through the calculus: if polynomials `r_n` satisfy `r_n a → 1` uniformly on `Ω`,
then `a(T)` is invertible and its inverse is the norm limit of `r_n(T)`. -/
theorem inverse_of_uniform_approx (T : E →L[ℂ] E) (Ω : Set ℂ) (K : ℝ)
    (hT : PolyBounded T Ω K) (a : ℂ[X]) (r : ℕ → ℂ[X]) (Y : E →L[ℂ] E)
    (hY : Tendsto (fun n => aeval T (r n)) atTop (𝓝 Y))
    (hra : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Ω, ‖(r n * a).eval z - 1‖ ≤ ε) :
    Y * aeval T a = 1 ∧ aeval T a * Y = 1 := by
  have hone : Tendsto (fun n => aeval T (r n * a)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (hra (ε / (2 * (|K| + 1))) (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hb : ∀ z ∈ Ω, ‖(r n * a - 1).eval z‖ ≤ ε / (2 * (|K| + 1)) := by
      intro z hz; simpa using hN n hn z hz
    have h1 := hT _ _ hb
    rw [map_sub, map_one] at h1
    calc ‖aeval T (r n * a) - 1‖ ≤ K * (ε / (2 * (|K| + 1))) := h1
      _ ≤ (|K| + 1) * (ε / (2 * (|K| + 1))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [le_abs_self K]
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hL : Tendsto (fun n => aeval T (r n * a)) atTop (𝓝 (Y * aeval T a)) := by
    simp only [map_mul]; exact hY.mul_const _
  have hR : Tendsto (fun n => aeval T (r n * a)) atTop (𝓝 (aeval T a * Y)) := by
    simp only [map_mul]
    have : ∀ n, aeval T (r n) * aeval T a = aeval T a * aeval T (r n) := fun n => by
      rw [← map_mul, ← map_mul, mul_comm]
    simp only [this]; exact hY.const_mul _
  exact ⟨tendsto_nhds_unique hL hone, tendsto_nhds_unique hR hone⟩

/-- Uniform approximation of `1/a` on a set where `|a| ≤ A` gives the hypothesis of
`inverse_of_uniform_approx`. -/
theorem uniform_approx_of_inv (Ω : Set ℂ) (a : ℂ[X]) (A : ℝ) (hA : ∀ z ∈ Ω, ‖a.eval z‖ ≤ A)
    (ha : ∀ z ∈ Ω, a.eval z ≠ 0) (r : ℕ → ℂ[X])
    (hr : TendstoUniformlyOn (fun n z => (r n).eval z) (fun z => (a.eval z)⁻¹) atTop Ω) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Ω, ‖(r n * a).eval z - 1‖ ≤ ε := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hr
  filter_upwards [hr (ε / (|A| + 1)) (by positivity)] with n hn z hz
  have h1 : (r n * a).eval z - 1 = a.eval z * ((r n).eval z - (a.eval z)⁻¹) := by
    rw [eval_mul, mul_sub, mul_inv_cancel₀ (ha z hz)]; ring
  rw [h1, norm_mul]
  have h2 := hn z hz
  rw [dist_eq_norm, norm_sub_rev] at h2
  calc ‖a.eval z‖ * ‖(r n).eval z - (a.eval z)⁻¹‖ ≤ (|A| + 1) * (ε / (|A| + 1)) := by
        apply mul_le_mul ((hA z hz).trans (by linarith [le_abs_self A])) h2.le (norm_nonneg _)
          (by positivity)
    _ = ε := by field_simp

/-- Compositions of uniformly convergent sequences with a fixed polynomial converge uniformly
on bounded sets. -/
theorem tendstoUniformlyOn_comp (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω) (q : ℕ → ℂ[X])
    (φ : ℂ → ℂ) (hq : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop Ω) (s : ℂ[X]) :
    TendstoUniformlyOn (fun n z => (s.comp (q n)).eval z) (fun z => s.eval (φ z)) atTop Ω := by
  -- the values `φ(Ω)` are bounded
  rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
  obtain ⟨N, hN⟩ := (hq 1 one_pos).exists_forall_of_atTop
  obtain ⟨ρ, hρ⟩ := ((hΩ.isCompact_closure.image (q N).continuous).isBounded.subset
    (Set.image_mono subset_closure)).subset_closedBall 0
  set R := ρ + 1
  have hφ : ∀ z ∈ Ω, φ z ∈ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    have h1 := hρ ⟨z, hz, rfl⟩
    have h2 := hN N le_rfl z hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    rw [dist_eq_norm] at h2
    calc ‖φ z‖ = ‖(φ z - (q N).eval z) + (q N).eval z‖ := by ring_nf
      _ ≤ ‖φ z - (q N).eval z‖ + ‖(q N).eval z‖ := norm_add_le _ _
      _ ≤ 1 + ρ := by linarith
      _ = R := by ring
  have huc := (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
    s.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  filter_upwards [hq (min δ 1) (by positivity)] with n hn z hz
  have hd := hn z hz
  have hφz := hφ z hz
  have hqz : (q n).eval z ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hφz ⊢
    rw [dist_eq_norm] at hd
    calc ‖(q n).eval z‖ = ‖φ z - (φ z - (q n).eval z)‖ := by ring_nf
      _ ≤ ‖φ z‖ + ‖φ z - (q n).eval z‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith [min_le_right δ 1]
  have hφz' : φ z ∈ Metric.closedBall (0 : ℂ) (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hφz
  rw [eval_comp]
  exact hδε _ hφz' _ hqz (lt_of_lt_of_le hd (min_le_left _ _))

omit [CompleteSpace E] in
/-- **Conformal pull-back of invariant subspaces** (the final step of Theorem 1.3 and of
Corollary 1.5 of Müller–Tomilov, with the spectral-set constant as a hypothesis). Let `T` have a
`K`-bounded polynomial calculus on a bounded set `Ω`, let polynomials `q_n` converge uniformly on
`Ω` to `φ` with `q_n(T) → S`, and let polynomials `p_n` satisfy `p_n ∘ φ → id` uniformly on `Ω`.
Then every closed `S`-invariant subspace is `T`-invariant. -/
theorem invariant_of_conformal_pullback (T S : E →L[ℂ] E) (Ω : Set ℂ)
    (hΩ : Bornology.IsBounded Ω) (K : ℝ) (hT : PolyBounded T Ω K) (φ : ℂ → ℂ) (q : ℕ → ℂ[X])
    (hq : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop Ω)
    (hS : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) (p : ℕ → ℂ[X])
    (hp : TendstoUniformlyOn (fun n z => (p n).eval (φ z)) id atTop Ω)
    (M : Submodule ℂ E) (hMc : IsClosed (M : Set E)) (hMS : ∀ x ∈ M, S x ∈ M) :
    ∀ x ∈ M, T x ∈ M := by
  have hK1 : 0 < |K| + 1 := by positivity
  -- `p_n(S) → T`
  have hconv : Tendsto (fun n => aeval S (p n)) atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hp
    obtain ⟨N, hN⟩ := (hp (ε / (4 * (|K| + 1))) (by positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have hlim : Tendsto (fun m => aeval T ((p n).comp (q m))) atTop (𝓝 (aeval S (p n))) := by
      have := ((Polynomial.continuous_aeval (p n)).tendsto S).comp hS
      simpa [Function.comp_def, aeval_comp] using this
    have hcomp := tendstoUniformlyOn_comp Ω hΩ q φ hq (p n)
    rw [Metric.tendstoUniformlyOn_iff] at hcomp
    have hev : ∀ᶠ m in atTop, ‖aeval T ((p n).comp (q m)) - T‖ ≤ ε / 2 := by
      filter_upwards [hcomp (ε / (4 * (|K| + 1))) (by positivity)] with m hm
      have hb : ∀ z ∈ Ω, ‖((p n).comp (q m) - Polynomial.X).eval z‖ ≤ ε / (2 * (|K| + 1)) := by
        intro z hz
        have h1 := hm z hz
        have h2 := hN n hn z hz
        rw [dist_eq_norm] at h1 h2
        simp only [id] at h2
        rw [eval_sub, eval_X]
        calc ‖((p n).comp (q m)).eval z - z‖
            = ‖((p n).eval (φ z) - z) - ((p n).eval (φ z) - ((p n).comp (q m)).eval z)‖ := by
              ring_nf
          _ ≤ ‖(p n).eval (φ z) - z‖ + ‖(p n).eval (φ z) - ((p n).comp (q m)).eval z‖ :=
              norm_sub_le _ _
          _ ≤ ε / (4 * (|K| + 1)) + ε / (4 * (|K| + 1)) := by
              rw [norm_sub_rev ((p n).eval (φ z)) z]; linarith
          _ = ε / (2 * (|K| + 1)) := by field_simp; ring
      have h3 := hT _ _ hb
      rw [map_sub, aeval_X] at h3
      calc ‖aeval T ((p n).comp (q m)) - T‖ ≤ K * (ε / (2 * (|K| + 1))) := h3
        _ ≤ (|K| + 1) * (ε / (2 * (|K| + 1))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [le_abs_self K]
        _ = ε / 2 := by field_simp
    have hle : ‖aeval S (p n) - T‖ ≤ ε / 2 :=
      le_of_tendsto ((hlim.sub_const T).norm) hev
    rw [dist_eq_norm]; linarith
  exact invariant_of_tendsto_aeval M hMc S T hMS p hconv

omit [CompleteSpace E] in
/-- In the situation of `invariant_of_conformal_pullback`, the subspace is invariant under every
operator `g(T)` obtained from uniform polynomial approximation of `g` on `Ω`. -/
theorem invariant_of_uniform_closure (T S : E →L[ℂ] E) (Ω : Set ℂ)
    (hΩ : Bornology.IsBounded Ω) (K : ℝ) (hT : PolyBounded T Ω K) (φ : ℂ → ℂ) (q : ℕ → ℂ[X])
    (hq : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop Ω)
    (hS : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) (p : ℕ → ℂ[X])
    (hp : TendstoUniformlyOn (fun n z => (p n).eval (φ z)) id atTop Ω)
    (M : Submodule ℂ E) (hMc : IsClosed (M : Set E)) (hMS : ∀ x ∈ M, S x ∈ M)
    (r : ℕ → ℂ[X]) (Y : E →L[ℂ] E) (hY : Tendsto (fun n => aeval T (r n)) atTop (𝓝 Y)) :
    ∀ x ∈ M, Y x ∈ M :=
  invariant_of_tendsto_aeval M hMc T Y
    (invariant_of_conformal_pullback T S Ω hΩ K hT φ q hq hS p hp M hMc hMS) r hY

/-- Two-sided version (Corollary 1.5 of Müller–Tomilov, with the approximation of `1/z` on `Ω`
as a hypothesis; for a compact convex `Ω` not containing `0` such polynomials exist by Runge's
theorem, which is not formalized here). The subspace is invariant under `T` and `T⁻¹`. -/
theorem invariant_inverse_of_conformal_pullback (T S : E →L[ℂ] E) (Ω : Set ℂ)
    (hΩ : Bornology.IsBounded Ω) (K : ℝ) (hT : PolyBounded T Ω K) (φ : ℂ → ℂ) (q : ℕ → ℂ[X])
    (hq : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop Ω)
    (hS : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) (p : ℕ → ℂ[X])
    (hp : TendstoUniformlyOn (fun n z => (p n).eval (φ z)) id atTop Ω)
    (M : Submodule ℂ E) (hMc : IsClosed (M : Set E)) (hMS : ∀ x ∈ M, S x ∈ M)
    (h0 : (0 : ℂ) ∉ Ω) (r : ℕ → ℂ[X])
    (hr : TendstoUniformlyOn (fun n z => (r n).eval z) (fun z => z⁻¹) atTop Ω) :
    ∃ Y : E →L[ℂ] E, Y * T = 1 ∧ T * Y = 1 ∧ (∀ x ∈ M, T x ∈ M) ∧ ∀ x ∈ M, Y x ∈ M := by
  obtain ⟨Y, hY⟩ := exists_tendsto_aeval_of_uniform T Ω K hT r _ hr
  obtain ⟨ρ, hρ⟩ := hΩ.subset_closedBall 0
  have hA : ∀ z ∈ Ω, ‖(Polynomial.X : ℂ[X]).eval z‖ ≤ ρ := by
    intro z hz; have := hρ hz; simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hne : ∀ z ∈ Ω, (Polynomial.X : ℂ[X]).eval z ≠ 0 := by
    intro z hz h; rw [eval_X] at h; exact h0 (h ▸ hz)
  have hr' : TendstoUniformlyOn (fun n z => (r n).eval z)
      (fun z => ((Polynomial.X : ℂ[X]).eval z)⁻¹) atTop Ω := by simpa using hr
  have hinv := inverse_of_uniform_approx T Ω K hT Polynomial.X r Y hY
    (uniform_approx_of_inv Ω Polynomial.X ρ hA hne r hr')
  rw [aeval_X] at hinv
  exact ⟨Y, hinv.1, hinv.2,
    invariant_of_conformal_pullback T S Ω hΩ K hT φ q hq hS p hp M hMc hMS,
    invariant_of_uniform_closure T S Ω hΩ K hT φ q hq hS p hp M hMc hMS r Y hY⟩

/-- Resolvents through the calculus: if polynomials `r_n → 1/(z₀ - z)` uniformly on a bounded
set `Ω ∌ z₀` on which `T` has a bounded calculus, then `r_n(T)` converges to the inverse of
`z₀ - T`. -/
theorem resolvent_of_uniform_approx (T : E →L[ℂ] E) (Ω : Set ℂ) (hΩ : Bornology.IsBounded Ω)
    (K : ℝ) (hT : PolyBounded T Ω K) (z₀ : ℂ) (hz₀ : z₀ ∉ Ω) (r : ℕ → ℂ[X])
    (hr : TendstoUniformlyOn (fun n z => (r n).eval z) (fun z => (z₀ - z)⁻¹) atTop Ω) :
    ∃ Y : E →L[ℂ] E, Tendsto (fun n => aeval T (r n)) atTop (𝓝 Y) ∧
      Y * (z₀ • 1 - T) = 1 ∧ (z₀ • 1 - T) * Y = 1 := by
  obtain ⟨Y, hY⟩ := exists_tendsto_aeval_of_uniform T Ω K hT r _ hr
  obtain ⟨ρ, hρ⟩ := hΩ.subset_closedBall 0
  set a : ℂ[X] := Polynomial.C z₀ - Polynomial.X
  have hA : ∀ z ∈ Ω, ‖a.eval z‖ ≤ ‖z₀‖ + ρ := by
    intro z hz
    have := hρ hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    simp only [a, eval_sub, eval_C, eval_X]
    exact (norm_sub_le _ _).trans (by linarith)
  have hne : ∀ z ∈ Ω, a.eval z ≠ 0 := by
    intro z hz h
    simp only [a, eval_sub, eval_C, eval_X, sub_eq_zero] at h
    exact hz₀ (h ▸ hz)
  have hr' : TendstoUniformlyOn (fun n z => (r n).eval z) (fun z => (a.eval z)⁻¹) atTop Ω := by
    simpa [a] using hr
  have hinv := inverse_of_uniform_approx T Ω K hT a r Y hY
    (uniform_approx_of_inv Ω a _ hA hne r hr')
  have ha : aeval T a = z₀ • 1 - T := by
    simp [a, Algebra.algebraMap_eq_smul_one]
  rw [ha] at hinv
  exact ⟨Y, hY, hinv.1, hinv.2⟩

/-- Resolvents in the conformal setting (with the approximation of `1/(z₀ - z)` on `Ω` as a
hypothesis; Runge's theorem is not formalized here): the subspace is invariant under
`(z₀ - T)⁻¹`. -/
theorem invariant_resolvent_of_conformal_pullback (T S : E →L[ℂ] E) (Ω : Set ℂ)
    (hΩ : Bornology.IsBounded Ω) (K : ℝ) (hT : PolyBounded T Ω K) (φ : ℂ → ℂ) (q : ℕ → ℂ[X])
    (hq : TendstoUniformlyOn (fun n z => (q n).eval z) φ atTop Ω)
    (hS : Tendsto (fun n => aeval T (q n)) atTop (𝓝 S)) (p : ℕ → ℂ[X])
    (hp : TendstoUniformlyOn (fun n z => (p n).eval (φ z)) id atTop Ω)
    (M : Submodule ℂ E) (hMc : IsClosed (M : Set E)) (hMS : ∀ x ∈ M, S x ∈ M)
    (z₀ : ℂ) (hz₀ : z₀ ∉ Ω) (r : ℕ → ℂ[X])
    (hr : TendstoUniformlyOn (fun n z => (r n).eval z) (fun z => (z₀ - z)⁻¹) atTop Ω) :
    ∃ Y : E →L[ℂ] E, Y * (z₀ • 1 - T) = 1 ∧ (z₀ • 1 - T) * Y = 1 ∧ ∀ x ∈ M, Y x ∈ M := by
  obtain ⟨Y, hY, h1, h2⟩ := resolvent_of_uniform_approx T Ω hΩ K hT z₀ hz₀ r hr
  exact ⟨Y, h1, h2, invariant_of_uniform_closure T S Ω hΩ K hT φ q hq hS p hp M hMc hMS r Y hY⟩

/-- The geometric polynomials `r_n(z) = ∑_{k<n} (z - c)^k / (z₀ - c)^{k+1}`. -/
noncomputable def geomPoly (c z₀ : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C ((z₀ - c) ^ (k + 1))⁻¹ * (Polynomial.X - Polynomial.C c) ^ k

theorem geomPoly_eval_mul (c z₀ z : ℂ) (hζ : z₀ - c ≠ 0) (n : ℕ) :
    (geomPoly c z₀ n).eval z * (z₀ - z) = 1 - ((z - c) / (z₀ - c)) ^ n := by
  rw [← mul_neg_geom_sum]
  simp only [geomPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  have h : ∀ k, ((z₀ - c) ^ (k + 1))⁻¹ * (z - c) ^ k = (z₀ - c)⁻¹ * ((z - c) / (z₀ - c)) ^ k := by
    intro k; rw [div_pow, pow_succ]; field_simp
  simp_rw [h, ← Finset.mul_sum]
  field_simp
  ring

/-- An unconditional instance: outside a disk containing `Ω` the geometric polynomials converge
to `1/(z₀ - z)` uniformly on `Ω`. -/
theorem geomPoly_tendstoUniformlyOn (Ω : Set ℂ) (c : ℂ) (R : ℝ)
    (hΩ : Ω ⊆ Metric.closedBall c R) (z₀ : ℂ) (hz₀ : R < ‖z₀ - c‖) :
    TendstoUniformlyOn (fun n z => (geomPoly c z₀ n).eval z) (fun z => (z₀ - z)⁻¹) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases Ω.eq_empty_or_nonempty with hE | ⟨w, hw⟩
  · exact Eventually.of_forall fun n z hz => by simp [hE] at hz
  have hR0 : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.mp (hΩ hw))
  have hζpos : 0 < ‖z₀ - c‖ := lt_of_le_of_lt hR0 hz₀
  have hζ : z₀ - c ≠ 0 := norm_pos_iff.mp hζpos
  set θ := R / ‖z₀ - c‖
  have hθ0 : 0 ≤ θ := div_nonneg hR0 hζpos.le
  have hθ1 : θ < 1 := (div_lt_one hζpos).mpr hz₀
  set d := ‖z₀ - c‖ - R
  have hd : 0 < d := by simp only [d]; linarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε * d by positivity))] with n hn
  intro z hz
  have hzc : ‖z - c‖ ≤ R := by
    have := hΩ hz; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hzz : d ≤ ‖z₀ - z‖ := by
    have : ‖z₀ - c‖ ≤ ‖z₀ - z‖ + ‖z - c‖ := by
      calc ‖z₀ - c‖ = ‖(z₀ - z) + (z - c)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    simp only [d]; linarith
  have hz0 : z₀ - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd hzz)
  have hx : ‖(z - c) / (z₀ - c)‖ ≤ θ := by
    rw [norm_div]; exact div_le_div_of_nonneg_right hzc hζpos.le
  have heq : (z₀ - z)⁻¹ - (geomPoly c z₀ n).eval z = ((z - c) / (z₀ - c)) ^ n / (z₀ - z) := by
    have := geomPoly_eval_mul c z₀ z hζ n
    field_simp
    linear_combination -this
  rw [dist_eq_norm, heq, norm_div, norm_pow]
  calc ‖(z - c) / (z₀ - c)‖ ^ n / ‖z₀ - z‖ ≤ θ ^ n / d := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx n) hd hzz
    _ < ε := by rw [div_lt_iff₀ hd]; exact hn

/-- Resolvents outside a disk containing `Ω`: with a bounded calculus on `Ω`, every closed
`T`-invariant subspace is invariant under `(z₀ - T)⁻¹`, with no further hypothesis. -/
theorem invariant_resolvent_outside_disk (T : E →L[ℂ] E) (Ω : Set ℂ) (K : ℝ)
    (hT : PolyBounded T Ω K) (c : ℂ) (R : ℝ) (hΩ : Ω ⊆ Metric.closedBall c R) (z₀ : ℂ)
    (hz₀ : R < ‖z₀ - c‖) (M : Submodule ℂ E) (hMc : IsClosed (M : Set E))
    (hMT : ∀ x ∈ M, T x ∈ M) :
    ∃ Y : E →L[ℂ] E, Y * (z₀ • 1 - T) = 1 ∧ (z₀ • 1 - T) * Y = 1 ∧ ∀ x ∈ M, Y x ∈ M := by
  have hb : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ
  have hz : z₀ ∉ Ω := by
    intro h; have := hΩ h
    rw [Metric.mem_closedBall, dist_eq_norm] at this; linarith
  obtain ⟨Y, hY, h1, h2⟩ := resolvent_of_uniform_approx T Ω hb K hT z₀ hz _
    (geomPoly_tendstoUniformlyOn Ω c R hΩ z₀ hz₀)
  exact ⟨Y, h1, h2, invariant_of_tendsto_aeval M hMc T Y hMT _ hY⟩

end Invariance

/-! ## 5. The square Dini-log integral of a rough symbol -/

section DiniLog

/-- The modulus `ω(δ) = c (log log (e^e / δ))^{-1/2}` of Example 3.3 of Müller–Tomilov. -/
noncomputable def omegaRough (c δ : ℝ) : ℝ :=
  c / Real.sqrt (Real.log (Real.log (Real.exp (Real.exp 1) / δ)))

/-- The integrand `ω(δ)² / (δ log(1/δ))` of the square Dini-log condition of Peller. -/
noncomputable def diniLogIntegrand (ω : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ω δ ^ 2 / (δ * Real.log (1 / δ))

/-- The explicit form of the integrand for the rough modulus. -/
noncomputable def roughIntegrand (c δ : ℝ) : ℝ :=
  c ^ 2 / (Real.log (Real.exp 1 - Real.log δ) * δ * (-Real.log δ))

/-- The lower comparison function, an exact derivative. -/
noncomputable def roughLower (δ : ℝ) : ℝ :=
  1 / (δ * (Real.exp 1 - Real.log δ) * Real.log (Real.exp 1 - Real.log δ))

/-- Its antiderivative `G(δ) = -log log (e - log δ)`. -/
noncomputable def roughPrimitive (δ : ℝ) : ℝ :=
  -Real.log (Real.log (Real.exp 1 - Real.log δ))

theorem one_lt_exp_one_sub_log {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    1 < Real.exp 1 - Real.log δ := by
  have := Real.log_neg h0 h1
  have := Real.exp_one_gt_d9
  linarith

theorem log_exp_one_sub_log_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    0 < Real.log (Real.exp 1 - Real.log δ) :=
  Real.log_pos (one_lt_exp_one_sub_log h0 h1)

theorem diniLogIntegrand_omegaRough {c δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    diniLogIntegrand (omegaRough c) δ = roughIntegrand c δ := by
  have hL := log_exp_one_sub_log_pos h0 h1
  have hlog : Real.log (Real.exp (Real.exp 1) / δ) = Real.exp 1 - Real.log δ := by
    rw [Real.log_div (Real.exp_pos _).ne' h0.ne', Real.log_exp]
  unfold diniLogIntegrand omegaRough roughIntegrand
  rw [hlog, div_pow, Real.sq_sqrt hL.le, one_div, Real.log_inv]
  field_simp

theorem roughIntegrand_nonneg (c : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    0 ≤ roughIntegrand c δ := by
  have hL := log_exp_one_sub_log_pos h0 h1
  have hl : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg h0 h1)
  unfold roughIntegrand; positivity

theorem hasDerivAt_roughPrimitive {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    HasDerivAt roughPrimitive (roughLower δ) δ := by
  have hu := one_lt_exp_one_sub_log h0 h1
  have hL := log_exp_one_sub_log_pos h0 h1
  have h := (((Real.hasDerivAt_log h0.ne').const_sub (Real.exp 1)).log
    (by linarith)).log hL.ne' |>.neg
  have hf : roughPrimitive = fun y => -Real.log (Real.log (Real.exp 1 - Real.log y)) := rfl
  rw [hf]
  convert h using 1
  unfold roughLower
  field_simp

theorem continuousAt_roughIntegrand (c : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ContinuousAt (roughIntegrand c) δ := by
  have hu := one_lt_exp_one_sub_log h0 h1
  have hL := log_exp_one_sub_log_pos h0 h1
  have hl : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg h0 h1)
  have hcu : ContinuousAt (fun x => Real.exp 1 - Real.log x) δ :=
    continuousAt_const.sub (Real.continuousAt_log h0.ne')
  unfold roughIntegrand
  refine continuousAt_const.div ((((hcu.log (by linarith)).mul continuousAt_id).mul
    (Real.continuousAt_log h0.ne').neg)) ?_
  exact mul_ne_zero (mul_ne_zero hL.ne' h0.ne') hl.ne'

theorem continuousAt_roughLower {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ContinuousAt roughLower δ := by
  have hu := one_lt_exp_one_sub_log h0 h1
  have hL := log_exp_one_sub_log_pos h0 h1
  have hcu : ContinuousAt (fun x => Real.exp 1 - Real.log x) δ :=
    continuousAt_const.sub (Real.continuousAt_log h0.ne')
  unfold roughLower
  refine continuousAt_const.div ((continuousAt_id.mul hcu).mul (hcu.log (by linarith))) ?_
  have : 0 < Real.exp 1 - Real.log δ := by linarith
  exact mul_ne_zero (mul_ne_zero h0.ne' this.ne') hL.ne'

theorem roughLower_le (c : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    c ^ 2 * roughLower δ ≤ roughIntegrand c δ := by
  have hu := one_lt_exp_one_sub_log h0 h1
  have hL := log_exp_one_sub_log_pos h0 h1
  have hl : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg h0 h1)
  have hle : -Real.log δ ≤ Real.exp 1 - Real.log δ := by linarith [Real.exp_pos 1]
  unfold roughLower roughIntegrand
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (sq_nonneg c) (by positivity)
  calc Real.log (Real.exp 1 - Real.log δ) * δ * -Real.log δ
      ≤ Real.log (Real.exp 1 - Real.log δ) * δ * (Real.exp 1 - Real.log δ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = δ * (Real.exp 1 - Real.log δ) * Real.log (Real.exp 1 - Real.log δ) := by ring

theorem intervalIntegrable_of_continuousAt {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hf : ∀ δ, 0 < δ → δ < 1 → ContinuousAt f δ) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  exact (hf x (by linarith [hx.1]) (by linarith [hx.2])).continuousWithinAt

/-- Quantitative lower bound: for `0 < ε ≤ δ₀ < 1`,
`∫_ε^{δ₀} ω(δ)² / (δ log(1/δ)) dδ ≥ c² (log log (e - log ε) - log log (e - log δ₀))`. -/
theorem rough_integral_lower_bound (c : ℝ) {ε δ₀ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ₀)
    (hδ₀ : δ₀ < 1) :
    c ^ 2 * (Real.log (Real.log (Real.exp 1 - Real.log ε)) -
        Real.log (Real.log (Real.exp 1 - Real.log δ₀))) ≤
      ∫ δ in ε..δ₀, diniLogIntegrand (omegaRough c) δ := by
  have hcongr : ∫ δ in ε..δ₀, diniLogIntegrand (omegaRough c) δ =
      ∫ δ in ε..δ₀, roughIntegrand c δ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hεδ] at hx
    exact diniLogIntegrand_omegaRough (by linarith [hx.1]) (by linarith [hx.2])
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun δ => c ^ 2 * roughLower δ) volume ε δ₀ :=
    intervalIntegrable_of_continuousAt hε hεδ hδ₀ fun δ h0 h1 =>
      continuousAt_const.mul (continuousAt_roughLower h0 h1)
  have hint2 : IntervalIntegrable (roughIntegrand c) volume ε δ₀ :=
    intervalIntegrable_of_continuousAt hε hεδ hδ₀ fun δ h0 h1 =>
      continuousAt_roughIntegrand c h0 h1
  have hFTC : ∫ δ in ε..δ₀, roughLower δ = roughPrimitive δ₀ - roughPrimitive ε := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hεδ] at hx
      exact hasDerivAt_roughPrimitive (by linarith [hx.1]) (by linarith [hx.2])
    · exact intervalIntegrable_of_continuousAt hε hεδ hδ₀ fun δ h0 h1 =>
        continuousAt_roughLower h0 h1
  calc c ^ 2 * (Real.log (Real.log (Real.exp 1 - Real.log ε)) -
        Real.log (Real.log (Real.exp 1 - Real.log δ₀)))
      = ∫ δ in ε..δ₀, c ^ 2 * roughLower δ := by
        rw [intervalIntegral.integral_const_mul, hFTC]; unfold roughPrimitive; ring
    _ ≤ ∫ δ in ε..δ₀, roughIntegrand c δ := by
        apply intervalIntegral.integral_mono_on hεδ hint1 hint2
        intro x hx
        exact roughLower_le c (by linarith [hx.1]) (by linarith [hx.2])

theorem tendsto_loglog_rough :
    Tendsto (fun ε => Real.log (Real.log (Real.exp 1 - Real.log ε))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Filter.tendsto_atTop_add_const_left _ (Real.exp 1)
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      |>.congr fun x => by simp [sub_eq_add_neg]))

/-- **Divergence of the square Dini-log integral** for the rough modulus of Example 3.3 of
Müller–Tomilov: for `c ≠ 0` and `0 < δ₀ < 1`, `∫_ε^{δ₀} ω(δ)² / (δ log(1/δ)) dδ → ∞` as
`ε ↓ 0`. -/
theorem rough_loglog_dini_integral_diverges (c : ℝ) (hc : c ≠ 0) {δ₀ : ℝ} (h0 : 0 < δ₀)
    (h1 : δ₀ < 1) :
    Tendsto (fun ε => ∫ δ in ε..δ₀, diniLogIntegrand (omegaRough c) δ) (𝓝[>] 0) atTop := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hlow : Tendsto (fun ε => c ^ 2 * (Real.log (Real.log (Real.exp 1 - Real.log ε)) -
      Real.log (Real.log (Real.exp 1 - Real.log δ₀)))) (𝓝[>] 0) atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_loglog_rough).const_mul_atTop hc2
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsGT h0] with ε hε
  exact rough_integral_lower_bound c hε.1 hε.2.le h1

/-- Equivalently, the integrand is not integrable near `0`. -/
theorem rough_loglog_dini_not_integrable (c : ℝ) (hc : c ≠ 0) {δ₀ : ℝ} (h0 : 0 < δ₀)
    (h1 : δ₀ < 1) :
    ¬ IntegrableOn (diniLogIntegrand (omegaRough c)) (Set.Ioc 0 δ₀) := by
  intro hI
  set I := ∫ δ in Set.Ioc 0 δ₀, diniLogIntegrand (omegaRough c) δ
  have hev := (rough_loglog_dini_integral_diverges c hc h0 h1).eventually (eventually_gt_atTop I)
  obtain ⟨ε, hεI, hε⟩ := (hev.and (Ioo_mem_nhdsGT h0)).exists
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 δ₀)] diniLogIntegrand (omegaRough c) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun δ hδ => ?_
    rw [Pi.zero_apply, diniLogIntegrand_omegaRough hδ.1 (lt_of_le_of_lt hδ.2 h1)]
    exact roughIntegrand_nonneg c hδ.1 (lt_of_le_of_lt hδ.2 h1)
  have hsub : Set.Ioc ε δ₀ ⊆ Set.Ioc 0 δ₀ := Set.Ioc_subset_Ioc_left hε.1.le
  have hle := MeasureTheory.setIntegral_mono_set hI hnn (ae_of_all _ hsub)
  rw [← intervalIntegral.integral_of_le hε.2.le] at hle
  linarith

/-- The same divergence for every modulus dominating the rough one, as in Example 3.3: if
`c (log log (e^e/δ))^{-1/2} ≤ ω(δ)` on `(0, δ₀]` with `c > 0`, the square Dini-log integrand
of `ω` is not integrable near `0`. -/
theorem dini_log_sq_not_integrable_of_lower_bound (ω : ℝ → ℝ) (c : ℝ) (hc : 0 < c) {δ₀ : ℝ}
    (h0 : 0 < δ₀) (h1 : δ₀ < 1) (hω : ∀ δ ∈ Set.Ioc 0 δ₀, omegaRough c δ ≤ ω δ) :
    ¬ IntegrableOn (diniLogIntegrand ω) (Set.Ioc 0 δ₀) := by
  intro hI
  apply rough_loglog_dini_not_integrable c hc.ne' h0 h1
  have hcont : ContinuousOn (diniLogIntegrand (omegaRough c)) (Set.Ioc 0 δ₀) := by
    intro δ hδ
    have hδ1 : δ < 1 := lt_of_le_of_lt hδ.2 h1
    have heq : diniLogIntegrand (omegaRough c) =ᶠ[𝓝 δ] roughIntegrand c := by
      filter_upwards [Ioo_mem_nhds hδ.1 hδ1] with x hx
      exact diniLogIntegrand_omegaRough hx.1 hx.2
    exact ((continuousAt_roughIntegrand c hδ.1 hδ1).congr heq.symm).continuousWithinAt
  refine hI.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun δ hδ => ?_
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ.2 h1
  have hl : 0 < δ * Real.log (1 / δ) := by
    have : 0 < Real.log (1 / δ) := by
      rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hδ.1 hδ1)
    exact mul_pos hδ.1 this
  have hω0 : 0 ≤ omegaRough c δ := by unfold omegaRough; positivity
  rw [Real.norm_of_nonneg (by unfold diniLogIntegrand; positivity)]
  unfold diniLogIntegrand
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hω0 (hω δ hδ) 2) hl.le

end DiniLog

end OperatorTheoryNotes.NumericalRangeInvariantSubspaces
