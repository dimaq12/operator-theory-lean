import Mathlib
import OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange

/-!
# Ingredients for finiteness of the algebra-numerical-range Crouzeix constant

Let `E` be a complex normed space, `T : E →L[ℂ] E`, and let
`V(T) = {Φ T : Φ ∈ (E →L[ℂ] E)^*, ‖Φ‖ ≤ 1, Φ 1 = 1}` be the algebra numerical range
(`algebraNumericalRange`). V. Müller and Y. Tomilov (arXiv:2606.22693, §4.6) consider
`C^V_{n,p} = sup_T sup_f ‖f(T)‖ / sup_{V(T)} |f|` for `T ∈ L(ℓ_p^n)`.

A compactness argument (induction over the subspaces of `ℓ_p^n`, splitting along Riesz
projections when a limit operator has two or more eigenvalues, and a Cauchy estimate on a
disc inside `V` when it has a single eigenvalue) suggests `C^V_{n,p} < ∞` for every fixed `n`
and `1 < p < ∞`. This file machine-checks the algebraic and planar-geometric ingredients of
that argument.

Main results.

* `convex_algebraNumericalRange`: `V(T)` is convex.
* `algebraNumericalRange_subset_of_intertwining`: if `J : F → E` is an isometric embedding
  (`F` finite-dimensional) and `A J = J B`, then `V(B) ⊆ V(A)` (Hahn–Banach extension of
  states from the subalgebra of operators leaving `J F` invariant). In particular the
  algebra numerical range of a restriction to an invariant subspace is contained in that
  of the operator.
* `aeval_comp_eq_comp_aeval`, `norm_aeval_le_of_split`: splitting along a decomposition
  `∑ J_i R_i = 1` with `S J_i = J_i B_i`:
  `‖f(S)‖ ≤ (∑ K_i ‖R_i‖) sup_{V(S)} |f|` whenever `‖f(B_i)‖ ≤ K_i sup_{V(B_i)} |f|`.
* `closedBall_subset_convexHull_of_square`, `closedBall_subset_of_square`: four points within
  `r/4` of the vertices `μ ± 2r`, `μ ± 2ri` have convex hull containing `D̄(μ, r/2)`.
* `supportsAt_of_linear`, `exists_closedBall_subset_of_forall_not_supportsAt`: a convex subset
  of `ℂ` with no supporting line through `μ` contains a closed disc around `μ`.
* `not_supportsAt_of_isNilpotent`, `exists_closedBall_subset_algebraNumericalRange`: if
  `T - μ` is nilpotent and nonzero then `μ` lies on no supporting line of `V(T)` (via
  `boundary_numericalRange_no_jordan_chain`), hence `D̄(μ, r) ⊆ V(T)` for some `r > 0`.
* `norm_taylor_coeff_le`, `norm_aeval_le_of_pow_eq_zero`: if `(T - μ)^m = 0` and `|f| ≤ M` on
  `|z - μ| = r`, then `‖f(T)‖ ≤ (∑_{j<m} ‖(T - μ)^j‖ / r^j) M`.
* `exists_bound_of_isNilpotent`: for a single operator with one eigenvalue the ratio
  `‖f(T)‖ / sup_{V(T)} |f|` is bounded over all polynomials `f` (non-uniform in `T`).

The uniform statement `C^V_{n,p} < ∞` for every `n` and `1 < p < ∞` is proved in
`LpAlgebraRangeAllDimComplete` (`crouzeix_algebraRange_lp_finite_all_dim`) by a different
route (idempotents in a fixed space, compactness, Bezout splitting, Taylor bounds). The growth
question `C^V_{n,p} ≤ C_p n^{α_p}` is not addressed.
-/

open Complex Polynomial Metric

namespace OperatorTheoryNotes.SmoothBanachAlgebraRangeFiniteness

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Convexity of `V(T)` -/

theorem convex_algebraNumericalRange (T : E →L[ℂ] E) :
    Convex ℝ (algebraNumericalRange T) := by
  rintro _ ⟨Φ, hΦ, hΦ1, rfl⟩ _ ⟨Ψ, hΨ, hΨ1, rfl⟩ a b ha hb hab
  refine ⟨(a : ℂ) • Φ + (b : ℂ) • Ψ, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
    calc ‖((a : ℂ) • Φ + (b : ℂ) • Ψ) X‖ = ‖(a : ℂ) * Φ X + (b : ℂ) * Ψ X‖ := rfl
      _ ≤ ‖(a : ℂ) * Φ X‖ + ‖(b : ℂ) * Ψ X‖ := norm_add_le _ _
      _ = a * ‖Φ X‖ + b * ‖Ψ X‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb]
      _ ≤ a * (1 * ‖X‖) + b * (1 * ‖X‖) := by
          gcongr
          · exact (Φ.le_opNorm X).trans (by gcongr)
          · exact (Ψ.le_opNorm X).trans (by gcongr)
      _ = 1 * ‖X‖ := by rw [← add_mul, hab, one_mul]
  · show (a : ℂ) * Φ 1 + (b : ℂ) * Ψ 1 = 1
    rw [hΦ1, hΨ1, mul_one, mul_one]
    exact_mod_cast hab
  · simp [Complex.real_smul]

/-! ### Monotonicity of `V` under isometric intertwining -/

/-- If `J : F → E` is isometric (`F` finite-dimensional) and `A J = J B`, then
`V(B) ⊆ V(A)`. -/
theorem algebraNumericalRange_subset_of_intertwining [FiniteDimensional ℂ F]
    (J : F →L[ℂ] E) (hJ : ∀ y, ‖J y‖ = ‖y‖) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (hAB : A.comp J = J.comp B) :
    algebraNumericalRange B ⊆ algebraNumericalRange A := by
  rintro z ⟨Φ, hΦ, hΦ1, rfl⟩
  have hinj : LinearMap.ker (J : F →ₗ[ℂ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h := hJ y
    rw [show J y = 0 from hy, norm_zero] at h
    exact norm_eq_zero.mp h.symm
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (J : F →ₗ[ℂ] E) hinj
  have hgJ : ∀ y, g (J y) = y := fun y => by simpa using LinearMap.congr_fun hg y
  let ρ : (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F) :=
    { toFun := fun X =>
        LinearMap.toContinuousLinearMap (g ∘ₗ (X : E →ₗ[ℂ] E) ∘ₗ (J : F →ₗ[ℂ] E))
      map_add' := fun X Y => by ext y; simp
      map_smul' := fun c X => by ext y; simp }
  have hρ : ∀ X : E →L[ℂ] E, ∀ y, ρ X y = g (X (J y)) := fun X y => rfl
  let L : (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] E) :=
    { toFun := fun X => X.comp J - J.comp (ρ X)
      map_add' := fun X Y => by
        ext y
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          add_apply, map_add]
        abel
      map_smul' := fun c X => by
        ext y
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          smul_apply, map_smul, RingHom.id_apply, smul_sub] }
  let D : Submodule ℂ (E →L[ℂ] E) := LinearMap.ker L
  have hD : ∀ X ∈ D, ∀ y, J (ρ X y) = X (J y) := by
    intro X hX y
    have h0 : X.comp J - J.comp (ρ X) = 0 := LinearMap.mem_ker.mp hX
    have := congrArg (fun Z : F →L[ℂ] E => Z y) h0
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      zero_apply, sub_eq_zero] at this
    exact this.symm
  have hρle : ∀ X ∈ D, ‖ρ X‖ ≤ ‖X‖ := by
    intro X hX
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun y => ?_
    rw [← hJ, hD X hX y, ← hJ y]
    exact X.le_opNorm _
  have hρ1 : ρ 1 = 1 := by
    ext y; rw [hρ]; simp [hgJ]
  have hρA : ρ A = B := by
    ext y
    rw [hρ]
    have := congrArg (fun Z : F →L[ℂ] E => Z y) hAB
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this, hgJ]
  have h1D : (1 : E →L[ℂ] E) ∈ D := by
    show (1 : E →L[ℂ] E).comp J - J.comp (ρ 1) = 0
    rw [hρ1]; ext y; simp
  have hAD : A ∈ D := by
    show A.comp J - J.comp (ρ A) = 0
    rw [hρA, hAB, sub_self]
  let ψ : StrongDual ℂ D :=
    LinearMap.mkContinuous ((Φ : (F →L[ℂ] F) →ₗ[ℂ] ℂ) ∘ₗ ρ ∘ₗ D.subtype) 1 (fun X => by
      show ‖Φ (ρ X)‖ ≤ 1 * ‖X‖
      calc ‖Φ (ρ X)‖ ≤ ‖Φ‖ * ‖ρ X‖ := Φ.le_opNorm _
        _ ≤ 1 * ‖(X : E →L[ℂ] E)‖ := by
            gcongr
            exact hρle X X.2
        _ = 1 * ‖X‖ := rfl)
  obtain ⟨G, hGext, hGnorm⟩ := exists_extension_norm_eq D ψ
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hGnorm]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have := hGext ⟨1, h1D⟩
    rw [this]
    show Φ (ρ 1) = 1
    rw [hρ1, hΦ1]
  · have := hGext ⟨A, hAD⟩
    rw [this]
    show Φ (ρ A) = Φ B
    rw [hρA]

/-! ### Splitting along a decomposition of the identity -/

theorem pow_comp_eq_comp_pow {A : E →L[ℂ] E} {B : F →L[ℂ] F} {J : F →L[ℂ] E}
    (h : A.comp J = J.comp B) (n : ℕ) : (A ^ n).comp J = J.comp (B ^ n) := by
  have h' : ∀ y, A (J y) = J (B y) := fun y => by
    simpa using congrArg (fun Z : F →L[ℂ] E => Z y) h
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    have ih' : ∀ y, (A ^ n) (J y) = J ((B ^ n) y) := fun y => by
      simpa using congrArg (fun Z : F →L[ℂ] E => Z y) ih
    ext y
    simp only [ContinuousLinearMap.comp_apply, pow_succ, mul_apply_eq_comp, h', ih']

theorem aeval_comp_eq_comp_aeval {A : E →L[ℂ] E} {B : F →L[ℂ] F} {J : F →L[ℂ] E}
    (h : A.comp J = J.comp B) (f : ℂ[X]) :
    (aeval A f).comp J = J.comp (aeval B f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
  | monomial n a =>
    have hp := pow_comp_eq_comp_pow h n
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hp]

theorem norm_comp_le_of_isometry (J : F →L[ℂ] E) (hJ : ∀ y, ‖J y‖ = ‖y‖) (Y : F →L[ℂ] F) :
    ‖J.comp Y‖ ≤ ‖Y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun y => by
    rw [ContinuousLinearMap.comp_apply, hJ]; exact Y.le_opNorm y

/-- Splitting bound: if `∑ J_i R_i = 1`, each `J_i` is isometric with `S J_i = J_i B_i`, and
`‖f(B_i)‖ ≤ K_i sup_{V(B_i)} |f|`, then `‖f(S)‖ ≤ (∑ K_i ‖R_i‖) sup_{V(S)} |f|`. -/
theorem norm_aeval_le_of_split {κ : Type*} [Fintype κ] {Fi : κ → Type*}
    [∀ i, NormedAddCommGroup (Fi i)] [∀ i, NormedSpace ℂ (Fi i)]
    [∀ i, FiniteDimensional ℂ (Fi i)]
    (S : E →L[ℂ] E) (J : ∀ i, Fi i →L[ℂ] E) (hJ : ∀ i y, ‖J i y‖ = ‖y‖)
    (R : ∀ i, E →L[ℂ] Fi i) (hsum : ∑ i, (J i).comp (R i) = 1)
    (B : ∀ i, Fi i →L[ℂ] Fi i) (hint : ∀ i, S.comp (J i) = (J i).comp (B i))
    (K : κ → ℝ)
    (hK : ∀ i (f : ℂ[X]) (M : ℝ), (∀ z ∈ algebraNumericalRange (B i), ‖f.eval z‖ ≤ M) →
      ‖aeval (B i) f‖ ≤ K i * M)
    (f : ℂ[X]) (M : ℝ) (hM : ∀ z ∈ algebraNumericalRange S, ‖f.eval z‖ ≤ M) :
    ‖aeval S f‖ ≤ (∑ i, K i * ‖R i‖) * M := by
  have hdec : aeval S f = ∑ i, (J i).comp ((aeval (B i) f).comp (R i)) := by
    calc aeval S f = aeval S f * ∑ i, (J i).comp (R i) := by rw [hsum, mul_one]
      _ = ∑ i, (aeval S f).comp ((J i).comp (R i)) := Finset.mul_sum _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ContinuousLinearMap.comp_assoc, aeval_comp_eq_comp_aeval (hint i) f,
            ContinuousLinearMap.comp_assoc]
  rw [hdec, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hMi : ∀ z ∈ algebraNumericalRange (B i), ‖f.eval z‖ ≤ M := fun z hz =>
    hM z (algebraNumericalRange_subset_of_intertwining (J i) (hJ i) (hint i) hz)
  calc ‖(J i).comp ((aeval (B i) f).comp (R i))‖
      ≤ ‖(aeval (B i) f).comp (R i)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        rw [ContinuousLinearMap.comp_apply, hJ]; exact ContinuousLinearMap.le_opNorm _ x
    _ ≤ ‖aeval (B i) f‖ * ‖R i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (K i * M) * ‖R i‖ := by gcongr; exact hK i f M hMi
    _ = K i * ‖R i‖ * M := by ring

/-! ### Planar geometry: a perturbed inscribed square -/

theorem re_im_functional (f : StrongDual ℝ ℂ) (z : ℂ) : f z = f 1 * z.re + f I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Four points within `r/4` of the vertices `μ ± 2r`, `μ ± 2ri` of a square have convex
hull containing `D̄(μ, r/2)`. -/
theorem closedBall_subset_convexHull_of_square {μ q₁ q₂ q₃ q₄ : ℂ} {r : ℝ}
    (h₁ : ‖q₁ - (μ + (2 * r : ℝ))‖ ≤ r / 4) (h₂ : ‖q₂ - (μ + (-(2 * r) : ℝ))‖ ≤ r / 4)
    (h₃ : ‖q₃ - (μ + ((2 * r : ℝ) : ℂ) * I)‖ ≤ r / 4)
    (h₄ : ‖q₄ - (μ + ((-(2 * r) : ℝ) : ℂ) * I)‖ ≤ r / 4) :
    closedBall μ (r / 2) ⊆ convexHull ℝ {q₁, q₂, q₃, q₄} := by
  intro w hw
  by_contra hwn
  have hr : 0 ≤ r := by
    have := dist_nonneg.trans (mem_closedBall.mp hw); linarith
  have hcl : IsClosed (convexHull ℝ ({q₁, q₂, q₃, q₄} : Set ℂ)) :=
    ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfw, hfq⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hwn
  have hq : ∀ q ∈ ({q₁, q₂, q₃, q₄} : Set ℂ), f w < f q := fun q hq =>
    hfw.trans (hfq q (subset_convexHull ℝ _ hq))
  set a := f 1
  set b := f I
  have hbd : ∀ z : ℂ, |a * z.re + b * z.im| ≤ (|a| + |b|) * ‖z‖ := by
    intro z
    calc |a * z.re + b * z.im| ≤ |a * z.re| + |b * z.im| := abs_add_le _ _
      _ = |a| * |z.re| + |b| * |z.im| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * ‖z‖ + |b| * ‖z‖ := by
          gcongr
          · exact abs_re_le_norm z
          · exact abs_im_le_norm z
      _ = _ := by ring
  have hw' : ‖w - μ‖ ≤ r / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
  have hab : 0 ≤ |a| + |b| := by positivity
  have key : ∀ q v : ℂ, ‖q - (μ + v)‖ ≤ r / 4 → f w < f q →
      0 < a * v.re + b * v.im + (|a| + |b|) * (3 * r / 4) := by
    intro q v hqv hlt
    have e : f q - f w = (a * v.re + b * v.im)
        + (a * (q - (μ + v)).re + b * (q - (μ + v)).im) - (a * (w - μ).re + b * (w - μ).im) := by
      rw [re_im_functional f q, re_im_functional f w]
      simp only [sub_re, add_re, sub_im, add_im]
      ring
    have b1 := (le_abs_self _).trans (hbd (q - (μ + v)))
    have b2 := (neg_le_abs _).trans (hbd (w - μ))
    have c1 := mul_le_mul_of_nonneg_left hqv hab
    have c2 := mul_le_mul_of_nonneg_left hw' hab
    nlinarith
  have k1 := key q₁ _ h₁ (hq q₁ (by simp))
  have k2 := key q₂ _ h₂ (hq q₂ (by simp))
  have k3 := key q₃ _ h₃ (hq q₃ (by simp))
  have k4 := key q₄ _ h₄ (hq q₄ (by simp))
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    zero_add, add_zero] at k1 k2 k3 k4
  have ha : 2 * r * |a| < (|a| + |b|) * (3 * r / 4) := by
    rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have hb : 2 * r * |b| < (|a| + |b|) * (3 * r / 4) := by
    rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  nlinarith [mul_nonneg hab hr]

theorem closedBall_subset_of_square {K : Set ℂ} (hK : Convex ℝ K) {μ q₁ q₂ q₃ q₄ : ℂ} {r : ℝ}
    (hq₁ : q₁ ∈ K) (hq₂ : q₂ ∈ K) (hq₃ : q₃ ∈ K) (hq₄ : q₄ ∈ K)
    (h₁ : ‖q₁ - (μ + (2 * r : ℝ))‖ ≤ r / 4) (h₂ : ‖q₂ - (μ + (-(2 * r) : ℝ))‖ ≤ r / 4)
    (h₃ : ‖q₃ - (μ + ((2 * r : ℝ) : ℂ) * I)‖ ≤ r / 4)
    (h₄ : ‖q₄ - (μ + ((-(2 * r) : ℝ) : ℂ) * I)‖ ≤ r / 4) :
    closedBall μ (r / 2) ⊆ K := by
  refine (closedBall_subset_convexHull_of_square h₁ h₂ h₃ h₄).trans (convexHull_min ?_ hK)
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> assumption

/-! ### Supporting lines and interior discs -/

/-- A nonzero real-linear functional `φ` with `φ (z - μ) ≤ 0` on `S` yields a supporting line
of `S` at `μ`. -/
theorem supportsAt_of_linear {S : Set ℂ} {μ : ℂ} (φ : ℂ →ₗ[ℝ] ℝ) (hφ : φ ≠ 0)
    (h : ∀ z ∈ S, φ (z - μ) ≤ 0) : ∃ θ : ℝ, SupportsAt S μ θ := by
  set w : ℂ := ⟨φ 1, φ I⟩ with hwdef
  have hφw : ∀ u : ℂ, φ u = (starRingEnd ℂ w * u).re := by
    intro u
    have hu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [w, Complex.mul_re]
    ring
  have hw : w ≠ 0 := by
    intro hw0
    apply hφ
    ext u
    rw [hφw, hw0]
    simp
  have hnw : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have h1 : starRingEnd ℂ w = (‖w‖ : ℂ) * exp (-(arg w : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have hpol : exp (-(arg w : ℂ) * I) = starRingEnd ℂ w / (‖w‖ : ℂ) := by
    rw [h1]; field_simp
  refine ⟨arg w, fun z hz => ?_⟩
  rw [hpol, div_mul_eq_mul_div, Complex.div_ofReal_re]
  have := h z hz
  rw [hφw] at this
  exact div_nonpos_of_nonpos_of_nonneg this (norm_nonneg _)

/-- A convex subset of `ℂ` with no supporting line through `μ` contains a closed disc
around `μ`. -/
theorem exists_closedBall_subset_of_forall_not_supportsAt {S : Set ℂ} (hS : Convex ℝ S)
    {μ : ℂ} (h : ∀ θ : ℝ, ¬ SupportsAt S μ θ) : ∃ r > 0, closedBall μ r ⊆ S := by
  have hint : μ ∈ interior S := by
    by_contra hμ
    by_cases hne : (interior S).Nonempty
    · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior hμ
      have hf0 : (f : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
        intro h0
        obtain ⟨a, ha⟩ := hne
        have h1 := hf a ha
        have e1 : f a = 0 := by
          simpa using LinearMap.congr_fun h0 a
        have e2 : f μ = 0 := by
          simpa using LinearMap.congr_fun h0 μ
        linarith
      obtain ⟨θ, hθ⟩ := supportsAt_of_linear (f : ℂ →ₗ[ℝ] ℝ) hf0 (fun z hz => by
        have hzcl : z ∈ closure (interior S) := by
          rw [hS.closure_interior_eq_closure_of_nonempty_interior hne]
          exact subset_closure hz
        have hle : f z ≤ f μ :=
          (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr
            (fun a ha => (hf a ha).le) hzcl
        simp only [ContinuousLinearMap.coe_coe, map_sub]
        linarith)
      exact h θ hθ
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hspan : affineSpan ℝ S ≠ ⊤ := by
        intro htop
        rw [← hS.interior_nonempty_iff_affineSpan_eq_top, hne] at htop
        exact Set.not_nonempty_empty htop
      obtain ⟨z0, hz0⟩ : S.Nonempty := by
        by_contra hS0
        rw [Set.not_nonempty_iff_eq_empty] at hS0
        exact h 0 (by simp [SupportsAt, hS0])
      have hdir : (affineSpan ℝ S).direction ≠ ⊤ := by
        intro htop
        apply hspan
        exact (AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨z0, subset_affineSpan ℝ S hz0⟩).mp htop
      obtain ⟨φ, hφ0, hφmap⟩ :=
        Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hdir) inferInstance
      have hconst : ∀ z ∈ S, φ z = φ z0 := by
        intro z hz
        have hmem : z -ᵥ z0 ∈ (affineSpan ℝ S).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hz)
            (subset_affineSpan ℝ S hz0)
        have h0 : φ (z -ᵥ z0) = 0 := by
          have hm : φ (z -ᵥ z0) ∈ (affineSpan ℝ S).direction.map φ :=
            Submodule.mem_map_of_mem hmem
          rw [hφmap] at hm
          simpa using hm
        rw [vsub_eq_sub, map_sub, sub_eq_zero] at h0
        exact h0
      by_cases hs : φ (z0 - μ) ≤ 0
      · obtain ⟨θ, hθ⟩ := supportsAt_of_linear φ hφ0 (fun z hz => by
          rw [map_sub, hconst z hz, ← map_sub]; exact hs)
        exact h θ hθ
      · obtain ⟨θ, hθ⟩ := supportsAt_of_linear (-φ) (neg_ne_zero.mpr hφ0) (fun z hz => by
          rw [LinearMap.neg_apply, map_sub, hconst z hz, ← map_sub]; linarith)
        exact h θ hθ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior μ hint
  exact ⟨ε / 2, by positivity,
    (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)⟩

/-- If `T - μ` is nilpotent and nonzero, `μ` lies on no supporting line of `V(T)`. -/
theorem not_supportsAt_of_isNilpotent {T : E →L[ℂ] E} {μ : ℂ}
    (hN : IsNilpotent (T - μ • (1 : E →L[ℂ] E))) (hne : T - μ • (1 : E →L[ℂ] E) ≠ 0)
    (θ : ℝ) : ¬ SupportsAt (algebraNumericalRange T) μ θ := by
  intro hs
  have hker := boundary_numericalRange_no_jordan_chain hs
  set N := T - μ • (1 : E →L[ℂ] E) with hNdef
  have key : ∀ j : ℕ, ∀ x : E, (N ^ (j + 1)) x = 0 → N x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have h2 : N (N x) = 0 := by
        apply ih (N x)
        rw [pow_succ, mul_apply_eq_comp] at hx
        exact hx
      have hx2 : x ∈ LinearMap.ker ((N ^ 2 : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pow_two,
          mul_apply_eq_comp, h2]
      rw [hker] at hx2
      exact hx2
  obtain ⟨m, hm⟩ := hN
  apply hne
  ext x
  rcases m with _ | k
  · have : x = 0 := by
      have h1 : (1 : E →L[ℂ] E) = 0 := by simpa using hm
      simpa using congrArg (fun Z : E →L[ℂ] E => Z x) h1
    simp [this]
  · exact key k x (by rw [hm]; rfl)

/-- If `T - μ` is nilpotent and nonzero, `V(T)` contains a closed disc around `μ`. -/
theorem exists_closedBall_subset_algebraNumericalRange {T : E →L[ℂ] E} {μ : ℂ}
    (hN : IsNilpotent (T - μ • (1 : E →L[ℂ] E))) (hne : T - μ • (1 : E →L[ℂ] E) ≠ 0) :
    ∃ r > 0, closedBall μ r ⊆ algebraNumericalRange T :=
  exists_closedBall_subset_of_forall_not_supportsAt (convex_algebraNumericalRange T)
    (not_supportsAt_of_isNilpotent hN hne)

/-! ### Cauchy estimate for a nilpotent perturbation of a scalar -/

theorem iteratedDeriv_eval_eq (f : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z => f.eval z) = fun z => (derivative^[j] f).eval z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Function.iterate_succ_apply', Polynomial.deriv]

/-- Cauchy estimate for Taylor coefficients: `|f| ≤ M` on `|z - μ| = r` gives
`|(taylor μ f)_j| ≤ M / r^j`. -/
theorem norm_taylor_coeff_le {f : ℂ[X]} {μ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere μ r, ‖f.eval z‖ ≤ M) (j : ℕ) :
    ‖(taylor μ f).coeff j‖ ≤ M / r ^ j := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (Polynomial.differentiable f).diffContOnCl hM
  rw [iteratedDeriv_eval_eq, ← factorial_smul_hasseDeriv, LinearMap.smul_apply] at hc
  simp only [nsmul_eq_mul, eval_mul, eval_natCast, norm_mul, Complex.norm_natCast] at hc
  rw [taylor_coeff]
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [mul_div_assoc] at hc
  exact le_of_mul_le_mul_left hc hfac

/-- If `(T - μ)^m = 0` and `|f| ≤ M` on `|z - μ| = r`, then
`‖f(T)‖ ≤ (∑_{j<m} ‖(T - μ)^j‖ / r^j) M`. -/
theorem norm_aeval_le_of_pow_eq_zero {T : E →L[ℂ] E} {μ : ℂ} {m : ℕ}
    (hm : (T - μ • (1 : E →L[ℂ] E)) ^ m = 0) {r M : ℝ} (hr : 0 < r) (f : ℂ[X])
    (hM : ∀ z ∈ sphere μ r, ‖f.eval z‖ ≤ M) :
    ‖aeval T f‖ ≤ (∑ j ∈ Finset.range m, ‖(T - μ • (1 : E →L[ℂ] E)) ^ j‖ / r ^ j) * M := by
  set N := T - μ • (1 : E →L[ℂ] E) with hNdef
  set g := taylor μ f with hgdef
  have hM0 : 0 ≤ M := by
    have hz : μ + (r : ℂ) ∈ sphere μ r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (norm_nonneg _).trans (hM _ hz)
  have hfg : f = g.comp (X - C μ) := by
    apply Polynomial.funext
    intro z
    rw [eval_comp, hgdef, taylor_eval]
    simp
  have haeval : aeval T f = aeval N g := by
    conv_lhs => rw [hfg]
    rw [aeval_comp]
    congr 1
    simp [hNdef, Algebra.algebraMap_eq_smul_one]
  rw [haeval, aeval_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (g.natDegree + 1),
      ‖g.coeff i • N ^ i‖ ≤ if i < m then ‖N ^ i‖ / r ^ i * M else 0 := by
    intro i _
    split_ifs with hi
    · rw [norm_smul]
      calc ‖g.coeff i‖ * ‖N ^ i‖ ≤ (M / r ^ i) * ‖N ^ i‖ := by
            gcongr; exact norm_taylor_coeff_le hr hM i
        _ = ‖N ^ i‖ / r ^ i * M := by ring
    · have : N ^ i = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
        rw [pow_add, hm, zero_mul]
      simp [this]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
  intro i hi
  simp only [Finset.mem_filter] at hi
  exact Finset.mem_range.mpr hi.2

/-- For an operator with a single eigenvalue `μ` (`T - μ` nilpotent) on a nontrivial space,
the ratio `‖f(T)‖ / sup_{V(T)} |f|` is bounded over all polynomials `f`. The bound depends
on `T`; no uniformity is claimed. -/
theorem exists_bound_of_isNilpotent [Nontrivial E] {T : E →L[ℂ] E} {μ : ℂ}
    (hN : IsNilpotent (T - μ • (1 : E →L[ℂ] E))) :
    ∃ C : ℝ, ∀ (f : ℂ[X]) (M : ℝ), (∀ z ∈ algebraNumericalRange T, ‖f.eval z‖ ≤ M) →
      ‖aeval T f‖ ≤ C * M := by
  by_cases hne : T - μ • (1 : E →L[ℂ] E) = 0
  · have hT : T = μ • (1 : E →L[ℂ] E) := sub_eq_zero.mp hne
    have hμ : μ ∈ algebraNumericalRange T := by
      obtain ⟨g, hg1, hg⟩ := exists_dual_vector ℂ (1 : E →L[ℂ] E) (by simp)
      refine ⟨g, hg1.le, ?_, ?_⟩
      · rw [hg]; simp
      · rw [hT, map_smul, hg]; simp
    refine ⟨1, fun f M hM => ?_⟩
    rw [hT, ← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply_eq_algebraMap_eval,
      norm_algebraMap', one_mul]
    exact hM μ hμ
  · obtain ⟨r, hr, hball⟩ := exists_closedBall_subset_algebraNumericalRange hN hne
    obtain ⟨m, hm⟩ := hN
    exact ⟨_, fun f M hM => norm_aeval_le_of_pow_eq_zero hm hr f
      (fun z hz => hM z (hball (sphere_subset_closedBall hz)))⟩

end OperatorTheoryNotes.SmoothBanachAlgebraRangeFiniteness
