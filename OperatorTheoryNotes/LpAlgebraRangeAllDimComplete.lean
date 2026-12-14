import Mathlib
import OperatorTheoryNotes.SmoothBanachAlgebraRangeFiniteness

/-!
# Finiteness of the algebra-numerical-range constant on `ℓ_p^n` for every `n`

Let `V(T) = {Φ T : Φ ∈ (E →L[ℂ] E)^*, ‖Φ‖ ≤ 1, Φ 1 = 1}` be the algebra numerical range
(`algebraNumericalRange`). For `E = ℓ_p^n` with `1 < p < ∞` and every `n` we prove that there
is `C > 0` with `‖f(T)‖ ≤ C · sup_{z ∈ V(T)} |f(z)|` for all `T ∈ L(E)` and all polynomials
`f` (`crouzeix_algebraRange_lp_finite_all_dim`). This is the finiteness of the constant
`C^V_{n,p}` considered by V. Müller and Y. Tomilov (arXiv:2606.22693, §4.6). The constant is
obtained by compactness and is not explicit; its growth in `n` is not addressed.
Finiteness of this constant (for arbitrary unital submultiplicative norms on matrix algebras)
was proved earlier by T. Kania (arXiv:2609.18963, Theorem A and Corollary 3.14) by a different
method; this file gives an independent formal proof.

The proof works for every finite-dimensional complex normed space with a continuous map
`Φ : E → E^*` such that `Φ x` is a norming functional of each unit vector `x`
(`IsNormingSelection`, `exists_bound_of_normingSelection`); for `ℓ_p^n` the duality map
`Φ_x(y) = ∑_j y_j \bar x_j |x_j|^{p-2}` is such a selection (`isNormingSelection_lpDualSel`).

## Architecture

* Data. A pair `(P, S)` with `P² = P`, `‖P‖ ≤ κ`, `S P = S`, `P S = S` (`IsConfig`) encodes an
  operator on the subspace `range P`. Its selected numerical range is
  `selRange Φ P S = {Φ_y (S y) : P y = y, ‖y‖ = 1}`, a subset of the spatial numerical range;
  for `P = 1` its convex hull lies in `V(S)` (`convexHull_selRange_subset`).
* Bounded projections. In finite dimension every subspace is the range of an idempotent of
  norm at most a fixed `κ` (orthogonal projections after a linear identification with a
  Euclidean space, `exists_projection_bound`), so no Grassmannian is needed.
* Induction statement `CoreBound Φ κ d`: a uniform bound `‖f(S) y‖ ≤ C ‖y‖` for `y ∈ range P`
  whenever `|f| ≤ 1` on `conv (selRange Φ P S)` and `∏_{i<d} (S - λ_i)` vanishes on `range P`.
  It is proved for all `d` by strong induction (`coreBound`), each step by contradiction:
  - normalisation (`exists_normalized`): affine change `S ↦ (S - a)P / s` with
    `a ∈ selRange`, `‖S‖ = 1`; roots `λ_i` that are not eigenvalues on `range P` are removed
    using the bound for degree `d - 1`, so `|λ_i| ≤ 1`;
  - compactness of `{(P, S, λ, y)}` gives a convergent subsequence;
  - all limit roots equal `μ` (`false_of_tendsto_single`): if `S₀ = μ` on `range P₀` the
    normalisation is violated; otherwise boundary semisimplicity on the subspace
    (`sub_apply_eq_zero_of_supportsAt`) puts a disc around `μ` into the limit range, lower
    semicontinuity (`exists_tendsto_selRange`, `exists_tendsto_convexHull`) and the inscribed
    square (`closedBall_subset_of_square`) put a fixed disc into the ranges along the
    sequence, and Taylor coefficients with `‖A^j‖ ≤ L^d (r/2)^j`
    (`norm_aeval_le_of_coeff_le`) bound `f(S)` uniformly;
  - two distinct limit roots (`false_of_tendsto_split`): a coprime factorisation `g = g₁ g₂`
    and a Bezout identity split `y = y₁ + y₂`, the bounds for smaller degrees apply on the
    invariant subspaces `range P ∩ ker g_i(S)` (`norm_aeval_apply_le_of_restrict`), and a
    second compactness argument (coprimality of the limit factors, `eq_zero_of_isCoprime`)
    shows that `‖y₁‖` stays bounded.
* Assembly (`exists_bound_of_normingSelection`): Cayley–Hamilton over `ℂ` provides an
  annihilating product of `dim E` linear factors (`exists_rootPoly_annihilates`).

No contour integrals, Riesz projections or uniform resolvent bounds are used.
-/

open Complex Polynomial Metric Filter Topology

namespace OperatorTheoryNotes.LpAlgebraRangeAllDimComplete

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
open OperatorTheoryNotes.SmoothBanachAlgebraRangeFiniteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Polynomial calculus on invariant subsets -/

theorem pow_apply_eq_of_eqOn {A B : E →L[ℂ] E} {p : E → Prop}
    (hA : ∀ y, p y → p (A y)) (hAB : ∀ y, p y → A y = B y) :
    ∀ (n : ℕ) (y : E), p y → (A ^ n) y = (B ^ n) y ∧ p ((A ^ n) y) := by
  intro n
  induction n with
  | zero => intro y hy; simp [hy]
  | succ n ih =>
    intro y hy
    obtain ⟨h1, h2⟩ := ih y hy
    rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply]
    refine ⟨?_, hA _ h2⟩
    rw [hAB _ h2, h1]

theorem aeval_apply_eq_of_eqOn {A B : E →L[ℂ] E} {p : E → Prop}
    (hA : ∀ y, p y → p (A y)) (hAB : ∀ y, p y → A y = B y)
    (f : ℂ[X]) {y : E} (hy : p y) : aeval A f y = aeval B f y := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, (pow_apply_eq_of_eqOn hA hAB n y hy).1]

theorem aeval_apply_mem {A : E →L[ℂ] E} {p : E → Prop}
    (hadd : ∀ y z, p y → p z → p (y + z)) (hsmul : ∀ (c : ℂ) y, p y → p (c • y))
    (hA : ∀ y, p y → p (A y)) (f : ℂ[X]) {y : E} (hy : p y) : p (aeval A f y) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa using hadd _ _ hf hg
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
    exact hsmul _ _ (pow_apply_eq_of_eqOn (B := A) hA (fun _ _ => rfl) n y hy).2

theorem aeval_smul_add_smul_one (S : E →L[ℂ] E) (s a : ℂ) (f : ℂ[X]) :
    aeval (s • S + a • (1 : E →L[ℂ] E)) f = aeval S (f.comp (C s * X + C a)) := by
  rw [aeval_comp]
  congr 1
  simp [Algebra.algebraMap_eq_smul_one]

theorem aeval_X_sub_C_mul_apply (S : E →L[ℂ] E) (a : ℂ) (g : ℂ[X]) (y : E) :
    aeval S ((X - C a) * g) y = S (aeval S g y) - a • aeval S g y := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem aeval_mul_comm_apply (S : E →L[ℂ] E) (g h : ℂ[X]) (y : E) :
    aeval S (g * h) y = aeval S g (aeval S h y) := by
  rw [map_mul, clm_mul_apply]

/-! ### A power bound and a Taylor estimate for nearly nilpotent operators -/

theorem norm_one_clm_le : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le

theorem norm_pow_le_of_norm_pow_le {A : E →L[ℂ] E} {d : ℕ} (hd : 0 < d) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 1 ≤ L) (hA : ‖A‖ ≤ L * ρ) (hAd : ‖A ^ d‖ ≤ ρ ^ d) :
    ∀ j : ℕ, ‖A ^ j‖ ≤ L ^ d * ρ ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j d with hj | hj
    · have h1 : ‖A ^ j‖ ≤ ‖A‖ ^ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simpa using norm_one_clm_le (E := E)
        · exact norm_pow_le' A h0
      calc ‖A ^ j‖ ≤ ‖A‖ ^ j := h1
        _ ≤ (L * ρ) ^ j := by gcongr
        _ = L ^ j * ρ ^ j := mul_pow _ _ _
        _ ≤ L ^ d * ρ ^ j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hj.le) (by positivity)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hi : i < d + i := by omega
      calc ‖A ^ (d + i)‖ = ‖A ^ d * A ^ i‖ := by rw [pow_add]
        _ ≤ ‖A ^ d‖ * ‖A ^ i‖ := norm_mul_le _ _
        _ ≤ ρ ^ d * (L ^ d * ρ ^ i) := by gcongr; exact ih i hi
        _ = L ^ d * ρ ^ (d + i) := by rw [pow_add]; ring

/-- If `‖A^d‖ ≤ (r/2)^d`, `‖A‖ ≤ L r/2` and the coefficients of `h` satisfy
`|h_j| ≤ r^{-j}`, then `‖h(A)‖ ≤ 2 L^d`. -/
theorem norm_aeval_le_of_coeff_le {A : E →L[ℂ] E} {d : ℕ} (hd : 0 < d) {r L : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L) (hA : ‖A‖ ≤ L * (r / 2)) (hAd : ‖A ^ d‖ ≤ (r / 2) ^ d)
    (h : ℂ[X]) (hh : ∀ j, ‖h.coeff j‖ ≤ 1 / r ^ j) : ‖aeval A h‖ ≤ 2 * L ^ d := by
  have hp := norm_pow_le_of_norm_pow_le hd (by positivity) hL hA hAd
  rw [aeval_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (h.natDegree + 1),
      ‖h.coeff i • A ^ i‖ ≤ L ^ d * (1 / 2) ^ i := by
    intro i _
    rw [norm_smul]
    calc ‖h.coeff i‖ * ‖A ^ i‖ ≤ (1 / r ^ i) * (L ^ d * (r / 2) ^ i) := by
          gcongr
          · exact hh i
          · exact hp i
      _ = L ^ d * (1 / 2) ^ i := by
          rw [div_pow, one_div_pow]
          field_simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le (h.natDegree + 1)
  have hLd : 0 ≤ L ^ d := by positivity
  nlinarith

/-! ### Continuity of `(S, λ) ↦ ∏ (S - λ_i)` -/

/-- The polynomial `∏_{i ∈ s} (X - λ_i)`. -/
noncomputable def rootPoly {ι : Type*} (s : Finset ι) (lam : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (lam i))

theorem continuous_aeval_rootPoly {ι : Type*} (s : Finset ι) :
    Continuous fun q : (E →L[ℂ] E) × (ι → ℂ) => aeval q.1 (rootPoly s q.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootPoly]; exact continuous_const
  | insert a s ha ih =>
    simp only [rootPoly, Finset.prod_insert ha, map_mul, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one] at ih ⊢
    exact (continuous_fst.sub
      (((continuous_apply a).comp continuous_snd).smul continuous_const)).mul ih

theorem tendsto_aeval_rootPoly {ι : Type*} (s : Finset ι) {S : ℕ → E →L[ℂ] E}
    {lam : ℕ → ι → ℂ} {S₀ : E →L[ℂ] E} {lam₀ : ι → ℂ} (hS : Tendsto S atTop (𝓝 S₀))
    (hl : Tendsto lam atTop (𝓝 lam₀)) :
    Tendsto (fun k => aeval (S k) (rootPoly s (lam k))) atTop
      (𝓝 (aeval S₀ (rootPoly s lam₀))) := by
  have hc := (continuous_aeval_rootPoly (E := E) s).tendsto (S₀, lam₀)
  have h2 := hc.comp (hS.prodMk_nhds hl)
  refine h2.congr ?_
  intro k
  simp only [Function.comp_apply]

theorem tendsto_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℕ → F →L[ℂ] G} {x : ℕ → F}
    {f₀ : F →L[ℂ] G} {x₀ : F} (hf : Tendsto f atTop (𝓝 f₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => f k (x k)) atTop (𝓝 (f₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ)).continuous.tendsto (f₀, x₀)).comp (hf.prodMk_nhds hx)

/-! ### Dissipativity on a subspace -/

theorem norm_le_norm_add_of_dissipativeOn {K : Submodule ℂ E} {B : E →L[ℂ] E}
    (hB : ∀ x ∈ K, ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ 1 ∧ φ x = (‖x‖ : ℂ) ∧ (φ (B x)).re ≤ 0)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K) (hBu : B u = 0) : ‖u‖ ≤ ‖u + B v‖ := by
  have diss : ∀ w ∈ K, ∀ η : ℝ, 0 ≤ η → η * ‖w‖ ≤ ‖(η : ℂ) • w - B w‖ := by
    intro w hw η _
    obtain ⟨φ, hφ, hφx, hre⟩ := hB w hw
    have h1 : (φ ((η : ℂ) • w - B w)).re = η * ‖w‖ - (φ (B w)).re := by
      rw [map_sub, map_smul, hφx, smul_eq_mul, sub_re, ← ofReal_mul, ofReal_re]
    have h2 : (φ ((η : ℂ) • w - B w)).re ≤ ‖(η : ℂ) • w - B w‖ :=
      calc _ ≤ ‖φ ((η : ℂ) • w - B w)‖ := Complex.re_le_norm _
        _ ≤ ‖φ‖ * ‖(η : ℂ) • w - B w‖ := φ.le_opNorm _
        _ ≤ 1 * ‖(η : ℂ) • w - B w‖ := by gcongr
        _ = _ := one_mul _
    linarith
  have key : ∀ η : ℝ, 0 < η → ‖u‖ ≤ ‖u + B v‖ + 2 * η * ‖v‖ := by
    intro η hη
    have hl := diss (u - (η : ℂ) • v) (K.sub_mem hu (K.smul_mem _ hv)) η hη.le
    have heq : (η : ℂ) • (u - (η : ℂ) • v) - B (u - (η : ℂ) • v)
        = (η : ℂ) • (u + B v - (η : ℂ) • v) := by
      rw [map_sub, map_smul, hBu]; module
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
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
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

/-! ### Lower semicontinuity of convex hulls along sequences -/

theorem exists_tendsto_convexHull {s : ℕ → Set ℂ} {t : Set ℂ}
    (h : ∀ z ∈ t, ∃ u : ℕ → ℂ, (∀ᶠ k in atTop, u k ∈ s k) ∧ Tendsto u atTop (𝓝 z))
    {z : ℂ} (hz : z ∈ convexHull ℝ t) :
    ∃ u : ℕ → ℂ, (∀ᶠ k in atTop, u k ∈ convexHull ℝ (s k)) ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨ι, _, w, z', hw0, hw1, hz', rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose U hU1 hU2 using fun i => h (z' i) (hz' i)
  refine ⟨fun k => ∑ i, w i • U i k, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hU1] with k hk
    exact (convex_convexHull ℝ (s k)).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ _ (hk i))
  · exact tendsto_finsetSum _ (fun i _ => (hU2 i).const_smul (w i))

/-! ### Uniformly bounded projections onto subspaces of a finite-dimensional space -/

theorem exists_projection_bound [FiniteDimensional ℂ E] :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y := by
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨max 1 (‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ *
    ‖(e : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖), le_max_left _ _, ?_⟩
  intro K
  let K' := K.map (e : E →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))
  let P : E →L[ℂ] E := (e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E).comp
    (K'.starProjection.comp (e : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))))
  have hP : ∀ y, P y = e.symm (K'.starProjection (e y)) := fun y => rfl
  have hmem : ∀ y, P y ∈ K := by
    intro y
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp (K'.starProjection_apply_mem (e y))
    rw [hP, ← hxe]
    simpa using hx
  have hfix : ∀ y ∈ K, P y = y := by
    intro y hy
    have : e y ∈ K' := Submodule.mem_map_of_mem hy
    rw [hP, Submodule.starProjection_eq_self_iff.mpr this]
    simp
  refine ⟨P, ?_, ?_, hmem, hfix⟩
  · ext y
    rw [clm_mul_apply]
    exact hfix _ (hmem y)
  · refine le_trans ?_ (le_max_right _ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖K'.starProjection‖ * _ ≤ 1 * _ := by gcongr; exact K'.starProjection_norm_le
      _ = _ := one_mul _


/-! ### A continuous selection of norming functionals and the selected numerical range -/

/-- A continuous map `Φ : E → E^*` such that `Φ x` is a norming functional of every unit
vector `x`. In `ℓ_p^n`, `1 < p < ∞`, the duality map provides one. -/
structure IsNormingSelection (Φ : E → StrongDual ℂ E) : Prop where
  continuous : Continuous Φ
  norm_le : ∀ x : E, ‖x‖ = 1 → ‖Φ x‖ ≤ 1
  apply_self : ∀ x : E, ‖x‖ = 1 → Φ x x = 1

/-- The selected spatial numerical range of `S` on the range of the idempotent `P`:
`{Φ_y (S y) : P y = y, ‖y‖ = 1}`. -/
def selRange (Φ : E → StrongDual ℂ E) (P S : E →L[ℂ] E) : Set ℂ :=
  {z | ∃ y : E, P y = y ∧ ‖y‖ = 1 ∧ Φ y (S y) = z}

/-- A pair `(P, S)`: `P` an idempotent with `‖P‖ ≤ κ`, and `S` an operator vanishing on
`ker P` and mapping into `range P` (an operator on the subspace `range P`). -/
structure IsConfig (κ : ℝ) (P S : E →L[ℂ] E) : Prop where
  idem : P * P = P
  norm_le : ‖P‖ ≤ κ
  right : S * P = S
  left : P * S = S

section Config

variable {κ : ℝ} {P S : E →L[ℂ] E}

theorem IsConfig.idem_apply (h : IsConfig κ P S) (y : E) : P (P y) = P y := by
  rw [← clm_mul_apply, h.idem]

theorem IsConfig.right_apply (h : IsConfig κ P S) (y : E) : S (P y) = S y := by
  rw [← clm_mul_apply, h.right]

theorem IsConfig.left_apply (h : IsConfig κ P S) (y : E) : P (S y) = S y := by
  rw [← clm_mul_apply, h.left]

theorem IsConfig.aeval_fix (h : IsConfig κ P S) (g : ℂ[X]) {y : E} (hy : P y = y) :
    P (aeval S g y) = aeval S g y :=
  aeval_apply_mem (p := fun v => P v = v) (fun a b ha hb => by rw [map_add, ha, hb])
    (fun c a ha => by rw [map_smul, ha]) (fun v _ => h.left_apply v) g hy

end Config

theorem norm_eq_one_of_normingSelection {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    {x : E} (hx : ‖x‖ = 1) : ‖Φ x‖ = 1 := by
  refine le_antisymm (hΦ.norm_le x hx) ?_
  have h := (Φ x).le_opNorm x
  rw [hΦ.apply_self x hx, hx, mul_one, norm_one] at h
  exact h

theorem selRange_subset_spatialNumericalRange {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) (T : E →L[ℂ] E) :
    selRange Φ 1 T ⊆ spatialNumericalRange T := by
  rintro _ ⟨y, -, hy, rfl⟩
  exact ⟨y, Φ y, hy, norm_eq_one_of_normingSelection hΦ hy, hΦ.apply_self y hy, rfl⟩

theorem convexHull_selRange_subset {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    (T : E →L[ℂ] E) : convexHull ℝ (selRange Φ 1 T) ⊆ algebraNumericalRange T :=
  convexHull_min ((selRange_subset_spatialNumericalRange hΦ T).trans
    (spatialNumericalRange_subset_algebraNumericalRange T)) (convex_algebraNumericalRange T)

/-- **Boundary semisimplicity on a subspace.** If `μ` lies on a supporting line of the selected
numerical range of `S` on `range P`, then `S - μ` has no Jordan chain of length two in
`range P`. -/
theorem sub_apply_eq_zero_of_supportsAt {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ)
    {P S : E →L[ℂ] E} (hPS : P * S = S) {μ : ℂ} {θ : ℝ}
    (hsup : SupportsAt (selRange Φ P S) μ θ) {y : E} (hy : P y = y)
    (h2 : (S - μ • (1 : E →L[ℂ] E)) ((S - μ • (1 : E →L[ℂ] E)) y) = 0) :
    (S - μ • (1 : E →L[ℂ] E)) y = 0 := by
  let K : Submodule ℂ E := LinearMap.ker ((P - 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)
  have hK : ∀ z, z ∈ K ↔ P z = z := by
    intro z; simp [K, sub_eq_zero]
  have hPS' : ∀ z, P (S z) = S z := fun z => by rw [← clm_mul_apply, hPS]
  set ω : ℂ := exp (-(θ : ℂ) * I) with hωdef
  have hω : ω ≠ 0 := exp_ne_zero _
  let B : E →L[ℂ] E := ω • (S - μ • (1 : E →L[ℂ] E))
  have hBapply : ∀ x, B x = ω • (S x - μ • x) := fun x => by simp [B]
  have hdiss : ∀ x ∈ K, ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ 1 ∧ φ x = (‖x‖ : ℂ) ∧ (φ (B x)).re ≤ 0 := by
    intro x hx
    rw [hK] at hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp, by simp [hx0], by simp⟩
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hxc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hxn
    obtain ⟨u, hun, hPu, hxu⟩ : ∃ u : E, ‖u‖ = 1 ∧ P u = u ∧ x = (‖x‖ : ℂ) • u :=
      ⟨((‖x‖ : ℂ)⁻¹) • x,
        by rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hxn],
        by rw [map_smul, hx],
        by rw [smul_smul, mul_inv_cancel₀ hxc, one_smul]⟩
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (‖x‖ : ℂ) := ⟨_, rfl⟩
    rw [← hc] at hxu
    have hmem : Φ u (S u) ∈ selRange Φ P S := ⟨u, hPu, hun, rfl⟩
    refine ⟨Φ u, hΦ.norm_le u hun, ?_, ?_⟩
    · rw [← hc, hxu, map_smul, hΦ.apply_self u hun, smul_eq_mul, mul_one]
    · have hcalc : Φ u (B (c • u)) = c * (ω * (Φ u (S u) - μ)) := by
        rw [hBapply]
        simp only [map_smul, map_sub, smul_eq_mul, hΦ.apply_self u hun]
        ring
      rw [hxu, hcalc, hc, re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) (hsup _ hmem)
  set u0 := (S - μ • (1 : E →L[ℂ] E)) y with hu0
  have hu0K : u0 ∈ K := by
    rw [hK, hu0]
    simp [hPS', hy]
  have hvK : -(ω⁻¹ • y) ∈ K := by
    rw [hK]; simp [hy]
  have hBu0 : B u0 = 0 := by
    show ω • ((S - μ • (1 : E →L[ℂ] E)) u0) = 0
    rw [hu0, h2, smul_zero]
  have hBv : B (-(ω⁻¹ • y)) = -u0 := by
    show ω • ((S - μ • (1 : E →L[ℂ] E)) (-(ω⁻¹ • y))) = -u0
    rw [map_neg, map_smul, smul_neg, smul_smul, mul_inv_cancel₀ hω, one_smul]
  have := norm_le_norm_add_of_dissipativeOn hdiss hu0K hvK hBu0
  rw [hBv, add_neg_cancel, norm_zero] at this
  exact norm_le_zero_iff.mp this

/-- **Lower semicontinuity of the selected numerical range** along convergent sequences of
idempotents and operators (uses only the continuity of `Φ`). -/
theorem exists_tendsto_selRange {Φ : E → StrongDual ℂ E} (hΦ : Continuous Φ)
    {P S : ℕ → E →L[ℂ] E} {P₀ S₀ : E →L[ℂ] E} (hPi : ∀ k, P k * P k = P k)
    (hP : Tendsto P atTop (𝓝 P₀)) (hS : Tendsto S atTop (𝓝 S₀)) {z : ℂ}
    (hz : z ∈ selRange Φ P₀ S₀) :
    ∃ u : ℕ → ℂ, (∀ᶠ k in atTop, u k ∈ selRange Φ (P k) (S k)) ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨y, hPy, hy1, rfl⟩ := hz
  have ha : Tendsto (fun k => P k y) atTop (𝓝 y) := by
    have := tendsto_clm_apply hP (tendsto_const_nhds (x := y))
    rwa [hPy] at this
  have hna : Tendsto (fun k => ‖P k y‖) atTop (𝓝 1) := by
    have := ha.norm
    rwa [hy1] at this
  have hnc : Tendsto (fun k => ((‖P k y‖ : ℂ))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => ((‖P k y‖ : ℂ))) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hna
    have h2 := h1.inv₀ (by simp)
    simpa using h2
  have hb : Tendsto (fun k => ((‖P k y‖ : ℂ))⁻¹ • P k y) atTop (𝓝 y) := by
    have := hnc.smul ha
    simpa using this
  refine ⟨fun k => Φ (((‖P k y‖ : ℂ))⁻¹ • P k y) (S k (((‖P k y‖ : ℂ))⁻¹ • P k y)), ?_, ?_⟩
  · filter_upwards [hna.eventually_ne (one_ne_zero (α := ℝ))] with k hk
    have hk' : ‖P k y‖ ≠ 0 := hk
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [map_smul, ← clm_mul_apply, hPi]
    · rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hk']
  · exact tendsto_clm_apply ((hΦ.tendsto y).comp hb) (tendsto_clm_apply hS hb)


/-! ### The induction statement -/

/-- `CoreBound Φ κ d`: a uniform polynomial bound for all pairs `(P, S)` such that
`∏_{i < d} (S - λ_i)` vanishes on `range P`, in terms of the selected numerical range. -/
def CoreBound (Φ : E → StrongDual ℂ E) (κ : ℝ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P S : E →L[ℂ] E) (lam : Fin d → ℂ), IsConfig κ P S →
    (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
    ∀ f : ℂ[X], (∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1) →
    ∀ y, P y = y → ‖aeval S f y‖ ≤ C * ‖y‖

theorem exists_fin_rootPoly {ι : Type*} (s : Finset ι) (lam : ι → ℂ) {d : ℕ}
    (hs : s.card = d) : ∃ lam' : Fin d → ℂ, rootPoly Finset.univ lam' = rootPoly s lam := by
  let e : Fin d ≃ s := (s.equivFinOfCardEq hs).symm
  refine ⟨fun i => lam (e i), ?_⟩
  simp only [rootPoly]
  rw [Equiv.prod_comp e (fun j : s => X - C (lam j)), Finset.prod_coe_sort s (fun j => X - C (lam j))]

theorem exists_fin_rootPoly_multiset (s : Multiset ℂ) :
    ∀ d, Multiset.card s = d →
      ∃ lam : Fin d → ℂ, rootPoly Finset.univ lam = (s.map fun a => X - C a).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro d hd
    simp only [Multiset.card_zero] at hd
    subst hd
    exact ⟨Fin.elim0, by simp [rootPoly]⟩
  | cons a s ih =>
    intro d hd
    rw [Multiset.card_cons] at hd
    obtain ⟨lam, hlam⟩ := ih (Multiset.card s) rfl
    subst hd
    refine ⟨Fin.cons a lam, ?_⟩
    simp only [rootPoly, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Multiset.map_cons,
      Multiset.prod_cons]
    rw [← hlam, rootPoly]

theorem isCoprime_rootPoly {ι : Type*} (s t : Finset ι) (lam : ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ t, lam i ≠ lam j) : IsCoprime (rootPoly s lam) (rootPoly t lam) :=
  IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj =>
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i hi j hj)))

theorem eq_zero_of_isCoprime {S : E →L[ℂ] E} {g₁ g₂ : ℂ[X]} (h : IsCoprime g₁ g₂) {w : E}
    (h₁ : aeval S g₁ w = 0) (h₂ : aeval S g₂ w = 0) : w = 0 := by
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (fun g => aeval S g w) huv
  simp only [map_add, map_mul, map_one, add_apply, clm_mul_apply, h₁, h₂, map_zero,
    add_zero, one_apply_eq_self] at this
  exact this.symm

/-- Restriction to the invariant subspace `range P ∩ ker g(S)` and use of the bound for
degree `d'`. -/
theorem norm_aeval_apply_le_of_restrict {Φ : E → StrongDual ℂ E} {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d' : ℕ} {C : ℝ}
    (hcore : ∀ (P S : E →L[ℂ] E) (lam : Fin d' → ℂ), IsConfig κ P S →
      (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
      ∀ f : ℂ[X], (∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1) →
      ∀ y, P y = y → ‖aeval S f y‖ ≤ C * ‖y‖)
    {P S : E →L[ℂ] E} (hc : IsConfig κ P S) (lam : Fin d' → ℂ) {f : ℂ[X]}
    (hf : ∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1) {y : E} (hy : P y = y)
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
  have hf1 : ∀ z ∈ convexHull ℝ (selRange Φ P1 S1), ‖f.eval z‖ ≤ 1 :=
    fun z hz => hf z (convexHull_mono hsub hz)
  have hyK : y ∈ K1 := (hK1 y).mpr ⟨hy, hg⟩
  have := hcore P1 S1 lam hc1 hann1 f hf1 y ((hP1K y).mpr hyK)
  rwa [hagree f y hyK] at this

/-! ### Normalisation of a violating configuration -/

theorem exists_normalized {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) {κ : ℝ}
    {m : ℕ} {C0 : ℝ}
    (h0 : ∀ (P S : E →L[ℂ] E) (lam : Fin m → ℂ), IsConfig κ P S →
      (∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0) →
      ∀ f : ℂ[X], (∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1) →
      ∀ y, P y = y → ‖aeval S f y‖ ≤ C0 * ‖y‖)
    {Cst : ℝ} (hC1 : 1 ≤ Cst) (hC0 : C0 ≤ Cst)
    {P S : E →L[ℂ] E} {lam : Fin (m + 1) → ℂ} (hc : IsConfig κ P S)
    (hann : ∀ y, P y = y → aeval S (rootPoly Finset.univ lam) y = 0)
    {f : ℂ[X]} (hf : ∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1)
    {y : E} (hy : P y = y) (hviol : Cst * ‖y‖ < ‖aeval S f y‖) :
    ∃ (S' : E →L[ℂ] E) (lam' : Fin (m + 1) → ℂ) (f' : ℂ[X]) (y' : E),
      IsConfig κ P S' ∧ ‖S'‖ = 1 ∧ (∀ i, ‖lam' i‖ ≤ 1) ∧
      (∀ z, P z = z → aeval S' (rootPoly Finset.univ lam') z = 0) ∧
      (∀ z ∈ convexHull ℝ (selRange Φ P S'), ‖f'.eval z‖ ≤ 1) ∧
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
    have := hf a (subset_convexHull ℝ _ haW)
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
    have hconv : convexHull ℝ (selRange Φ P S') ⊆
        {z | (s : ℂ) * z + a ∈ convexHull ℝ (selRange Φ P S)} := by
      refine convexHull_min (fun z hz => subset_convexHull ℝ _ (hmap z hz)) ?_
      intro z1 hz1 z2 hz2 t1 t2 ht1 ht2 ht
      simp only [Set.mem_ofPred_eq] at hz1 hz2 ⊢
      have hconvx := convex_convexHull ℝ (selRange Φ P S) hz1 hz2 ht1 ht2 ht
      have ht' : (t1 : ℂ) + t2 = 1 := by exact_mod_cast ht
      convert hconvx using 1
      simp only [Complex.real_smul]
      linear_combination (-a) * ht'
    intro z hz
    have := hf _ (hconv hz)
    simpa [eval_comp] using this
  · rw [hS'K y1 hPy1, map_smul, map_sub, map_smul, hΦ.apply_self y1 hy1n, ← ha]
    simp
  · rw [← hcomp f y1 hPy1]
    exact hviol1


/-! ### The limit analysis -/

theorem pow_succ_apply_eq {P S : E →L[ℂ] E} (hPP : ∀ y, P (P y) = P y)
    (hPS : ∀ y, P (S y) = S y) (μ : ℂ) (j : ℕ) (x : E) :
    (((S - μ • (1 : E →L[ℂ] E)) * P) ^ (j + 1)) x
      = ((S - μ • (1 : E →L[ℂ] E)) ^ (j + 1)) (P x) := by
  set A := S - μ • (1 : E →L[ℂ] E) with hA
  have hfix : ∀ x, P (A (P x)) = A (P x) := fun x => by simp [hA, hPS, hPP]
  have hinv : ∀ z, P z = z → P ((A * P) z) = (A * P) z := fun z hz => by
    rw [clm_mul_apply, hz, ← hz, hfix, hz]
  have hagree : ∀ z, P z = z → (A * P) z = A z := fun z hz => by rw [clm_mul_apply, hz]
  rw [pow_succ, clm_mul_apply, clm_mul_apply,
    (pow_apply_eq_of_eqOn hinv hagree j (A (P x)) (hfix x)).1, pow_succ, clm_mul_apply]

/-- Limit case with a single eigenvalue `μ`: contradiction. -/
theorem false_of_tendsto_single {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) {κ : ℝ}
    {d : ℕ} (hd : 0 < d) (P S : ℕ → E →L[ℂ] E) (f : ℕ → ℂ[X]) (y : ℕ → E)
    (hc : ∀ k, IsConfig κ (P k) (S k)) (hS1 : ∀ k, ‖S k‖ = 1)
    (hf : ∀ k, ∀ z ∈ convexHull ℝ (selRange Φ (P k) (S k)), ‖(f k).eval z‖ ≤ 1)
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
  have hnot : ∀ θ : ℝ, ¬ SupportsAt (convexHull ℝ (selRange Φ P₀ S₀)) μ θ := by
    intro θ hsup
    have hsup' : SupportsAt (selRange Φ P₀ S₀) μ θ :=
      fun z hz => hsup z (subset_convexHull ℝ _ hz)
    have hP0S' : P₀ * S₀ = S₀ := by ext x; exact hP0S x
    have key : ∀ j : ℕ, ∀ z, P₀ z = z →
        ((S₀ - μ • (1 : E →L[ℂ] E)) ^ (j + 1)) z = 0 → (S₀ - μ • (1 : E →L[ℂ] E)) z = 0 := by
      intro j
      induction j with
      | zero => intro z _ h; simpa using h
      | succ j ihj =>
        intro z hz h
        have hz' : P₀ ((S₀ - μ • (1 : E →L[ℂ] E)) z) = (S₀ - μ • (1 : E →L[ℂ] E)) z := by
          simp [hP0S, hz]
        have h2 : (S₀ - μ • (1 : E →L[ℂ] E)) ((S₀ - μ • (1 : E →L[ℂ] E)) z) = 0 := by
          apply ihj _ hz'
          rw [← clm_mul_apply, ← pow_succ]
          exact h
        exact sub_apply_eq_zero_of_supportsAt hΦ hP0S' hsup' hz h2
    apply hA1
    ext x
    rw [clm_mul_apply, zero_apply]
    have hd' : d = (d - 1) + 1 := by omega
    apply key (d - 1) (P₀ x) (hP0i x)
    rw [← hd']
    have := congrArg (fun T : E →L[ℂ] E => T x) hpow0
    simpa only [clm_mul_apply, zero_apply] using this
  obtain ⟨r, hr, hball⟩ :=
    exists_closedBall_subset_of_forall_not_supportsAt (convex_convexHull ℝ _) hnot
  set ρ : ℝ := r / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hlsc : ∀ z ∈ convexHull ℝ (selRange Φ P₀ S₀), ∃ u : ℕ → ℂ,
      (∀ᶠ k in atTop, u k ∈ convexHull ℝ (selRange Φ (P k) (S k))) ∧
        Tendsto u atTop (𝓝 z) :=
    fun z hz => exists_tendsto_convexHull
      (fun z hz => exists_tendsto_selRange hΦ.continuous (fun k => (hc k).idem) hP hS hz) hz
  have hv : ∀ v : ℂ, ‖v‖ = 2 * ρ → ∃ u : ℕ → ℂ, ∀ᶠ k in atTop,
      u k ∈ convexHull ℝ (selRange Φ (P k) (S k)) ∧ ‖u k - (μ + v)‖ ≤ ρ / 4 := by
    intro v hv
    have hmem : μ + v ∈ convexHull ℝ (selRange Φ P₀ S₀) := by
      apply hball
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]
      linarith
    obtain ⟨u, hu1, hu2⟩ := hlsc _ hmem
    refine ⟨u, ?_⟩
    filter_upwards [hu1, hu2.eventually (closedBall_mem_nhds _ (by positivity : 0 < ρ / 4))]
      with k hk1 hk2
    exact ⟨hk1, by rw [dist_eq_norm] at hk2; exact hk2⟩
  have hn1 : ‖((2 * ρ : ℝ) : ℂ)‖ = 2 * ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn2 : ‖((-(2 * ρ) : ℝ) : ℂ)‖ = 2 * ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hn3 : ‖((2 * ρ : ℝ) : ℂ) * I‖ = 2 * ρ := by rw [norm_mul, Complex.norm_I, mul_one, hn1]
  have hn4 : ‖((-(2 * ρ) : ℝ) : ℂ) * I‖ = 2 * ρ := by
    rw [norm_mul, Complex.norm_I, mul_one, hn2]
  obtain ⟨u1, hu1⟩ := hv _ hn1
  obtain ⟨u2, hu2⟩ := hv _ hn2
  obtain ⟨u3, hu3⟩ := hv _ hn3
  obtain ⟨u4, hu4⟩ := hv _ hn4
  have hdisc : ∀ᶠ k in atTop, closedBall μ (ρ / 2) ⊆ convexHull ℝ (selRange Φ (P k) (S k)) := by
    filter_upwards [hu1, hu2, hu3, hu4] with k h1 h2 h3 h4
    exact closedBall_subset_of_square (convex_convexHull ℝ _) h1.1 h2.1 h3.1 h4.1
      h1.2 h2.2 h3.2 h4.2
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
        (fun z hz => hf k z (hk1 (sphere_subset_closedBall hz)))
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
theorem false_of_tendsto_split [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E} {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d : ℕ} (ih : ∀ d' < d, CoreBound Φ κ d')
    (P S : ℕ → E →L[ℂ] E) (lam : ℕ → Fin d → ℂ) (f : ℕ → ℂ[X]) (y : ℕ → E)
    (hc : ∀ k, IsConfig κ (P k) (S k))
    (hann : ∀ k z, P k z = z → aeval (S k) (rootPoly Finset.univ (lam k)) z = 0)
    (hf : ∀ k, ∀ z ∈ convexHull ℝ (selRange Φ (P k) (S k)), ‖(f k).eval z‖ ≤ 1)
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
    exact norm_aeval_apply_le_of_restrict hκ hcore1 (hc k) lam1 (hf k) hz (by rw [hlam1]; exact hg)
  have hb2 : ∀ k z, P k z = z → aeval (S k) (rootPoly I2 (lam k)) z = 0 →
      ‖aeval (S k) (f k) z‖ ≤ C2 * ‖z‖ := by
    intro k z hz hg
    obtain ⟨lam2, hlam2⟩ := exists_fin_rootPoly I2 (lam k) rfl
    exact norm_aeval_apply_le_of_restrict hκ hcore2 (hc k) lam2 (hf k) hz (by rw [hlam2]; exact hg)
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

theorem coreBound_of_lt [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y)
    {d : ℕ} (ih : ∀ d' < d, CoreBound Φ κ d') : CoreBound Φ κ d := by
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
      (∀ z ∈ convexHull ℝ (selRange Φ P S), ‖f.eval z‖ ≤ 1) ∧
      P y = y ∧ ‖y‖ = 1 ∧ Φ y (S y) = 0 ∧ (k : ℝ) < ‖aeval S f y‖ := by
    intro k
    have h := hcon
    unfold CoreBound at h
    push Not at h
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨P, S, lam, hc, hann, f, hf, y, hy, hlt⟩ := h ((k : ℝ) + max 1 C0) (by positivity)
    obtain ⟨S', lam', f', y', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_normalized hΦ h0 (Cst := (k : ℝ) + max 1 C0)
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
    exact false_of_tendsto_single hΦ (Nat.succ_pos m) (fun k => P (φ k)) (fun k => S (φ k))
      (fun k => f (φ k)) (fun k => y (φ k)) (fun k => hc (φ k)) (fun k => hS1 (φ k))
      (fun k => hf (φ k)) (fun k => hPy (φ k)) (fun k => hy1 (φ k)) hbig' hP hS
      (fun x => by rw [← clm_mul_apply, hP0i]) (fun x => by rw [← clm_mul_apply, hP0S])
      hS0P hS0n hPy0 hy0n hΦy0 hann0
  · push Not at hall
    obtain ⟨i1, hi1⟩ := hall
    exact false_of_tendsto_split hκ ih (fun k => P (φ k)) (fun k => S (φ k))
      (fun k => lam (φ k)) (fun k => f (φ k)) (fun k => y (φ k)) (fun k => hc (φ k))
      (fun k => hann (φ k)) (fun k => hf (φ k)) (fun k => hPy (φ k)) (fun k => hy1 (φ k))
      hbig' hS hl hy hi1

theorem coreBound [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) {κ : ℝ}
    (hκ : ∀ K : Submodule ℂ E, ∃ P : E →L[ℂ] E,
      P * P = P ∧ ‖P‖ ≤ κ ∧ (∀ y, P y ∈ K) ∧ ∀ y ∈ K, P y = y) (d : ℕ) :
    CoreBound Φ κ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih => exact coreBound_of_lt hΦ hκ ih

/-! ### The main theorem for a smooth finite-dimensional space -/

theorem coe_aeval_clm (T : E →L[ℂ] E) (g : ℂ[X]) (y : E) :
    aeval T g y = aeval (T : E →ₗ[ℂ] E) g y := by
  have hpow : ∀ n : ℕ, (T ^ n) y = ((T : E →ₗ[ℂ] E) ^ n) y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', clm_mul_apply, mul_apply_eq_comp, ih]; rfl
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, LinearMap.smul_apply, hpow]

/-- Every operator on a finite-dimensional complex space is annihilated by a product of
`finrank` linear factors (Cayley–Hamilton over the algebraically closed field `ℂ`). -/
theorem exists_rootPoly_annihilates [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    ∃ lam : Fin (Module.finrank ℂ E) → ℂ, ∀ y, aeval T (rootPoly Finset.univ lam) y = 0 := by
  set p := LinearMap.charpoly (T : E →ₗ[ℂ] E) with hp
  have hcard : Multiset.card p.roots = Module.finrank ℂ E := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits p), hp, LinearMap.charpoly_natDegree]
  obtain ⟨lam, hlam⟩ := exists_fin_rootPoly_multiset p.roots _ hcard
  refine ⟨lam, fun y => ?_⟩
  rw [hlam, prod_multiset_X_sub_C_of_monic_of_roots_card_eq (LinearMap.charpoly_monic _)
    (splits_iff_card_roots.mp (IsAlgClosed.splits p)), coe_aeval_clm,
    LinearMap.aeval_self_charpoly]
  rfl

/-- **Finiteness of the algebra-numerical-range constant for smooth finite-dimensional
spaces.** If a finite-dimensional complex normed space has a continuous selection of
norming functionals on its unit sphere, then there is `C > 0` such that
`‖f(T)‖ ≤ C sup_{V(T)} |f|` for every operator `T` and every polynomial `f`. -/
theorem exists_bound_of_normingSelection [FiniteDimensional ℂ E] {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) :
    ∃ C > 0, ∀ (T : E →L[ℂ] E) (f : ℂ[X]) (M : ℝ), 0 ≤ M →
      (∀ z ∈ algebraNumericalRange T, ‖f.eval z‖ ≤ M) → ‖aeval T f‖ ≤ C * M := by
  obtain ⟨κ, hκ1, hκ⟩ := exists_projection_bound (E := E)
  obtain ⟨Kc, hK0, hK⟩ := coreBound hΦ hκ (Module.finrank ℂ E)
  refine ⟨Kc + 1, by linarith, fun T f M hM hfM => ?_⟩
  obtain ⟨lam, hlam⟩ := exists_rootPoly_annihilates T
  have hc : IsConfig κ 1 T := ⟨one_mul _, norm_one_clm_le.trans hκ1, mul_one _, one_mul _⟩
  have hsub := convexHull_selRange_subset hΦ T
  have key : ∀ M' > 0, (∀ z ∈ algebraNumericalRange T, ‖f.eval z‖ ≤ M') →
      ∀ y, ‖aeval T f y‖ ≤ Kc * M' * ‖y‖ := by
    intro M' hM' hf' y
    have hg : ∀ z ∈ convexHull ℝ (selRange Φ 1 T), ‖(C (M'⁻¹ : ℂ) * f).eval z‖ ≤ 1 := by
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
`‖f(T)‖ ≤ C · sup_{z ∈ V(T)} |f(z)|` (with `sup ∅ = 0`). -/
theorem exists_bound_sSup_of_normingSelection [FiniteDimensional ℂ E]
    {Φ : E → StrongDual ℂ E} (hΦ : IsNormingSelection Φ) :
    ∃ C > 0, ∀ (T : E →L[ℂ] E) (f : ℂ[X]),
      ‖aeval T f‖ ≤ C * sSup ((fun z => ‖f.eval z‖) '' algebraNumericalRange T) := by
  obtain ⟨C, hC, h⟩ := exists_bound_of_normingSelection hΦ
  refine ⟨C, hC, fun T f => ?_⟩
  have hbdd : BddAbove ((fun z => ‖f.eval z‖) '' algebraNumericalRange T) := by
    have hV : algebraNumericalRange T ⊆ closedBall 0 ‖T‖ := by
      rintro _ ⟨Φ', hΦ', -, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (Φ'.le_opNorm T).trans (by nlinarith [norm_nonneg T])
    exact ((isCompact_closedBall (0 : ℂ) ‖T‖).bddAbove_image
      (Polynomial.continuous f).norm.continuousOn).mono (Set.image_mono hV)
  rcases (algebraNumericalRange T).eq_empty_or_nonempty with hV | hV
  · have hsub : Subsingleton E := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨g, hg1, hg⟩ := exists_dual_vector ℂ (1 : E →L[ℂ] E) (by simp)
      have hmem : g T ∈ algebraNumericalRange T := ⟨g, hg1.le, by rw [hg]; simp, rfl⟩
      rw [hV] at hmem
      exact hmem
    have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, hV, Set.image_empty, Real.sSup_empty, mul_zero]
  · obtain ⟨z0, hz0⟩ := hV
    have hM : 0 ≤ sSup ((fun z => ‖f.eval z‖) '' algebraNumericalRange T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨z0, hz0, rfl⟩)
    exact h T f _ hM fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩


/-! ### `ℓ_p^n`, `1 < p < ∞`: the duality map is a continuous norming selection -/

section Lp

open scoped ENNReal

/-- The scalar factor `z ↦ \bar z |z|^{q-2}` of the `ℓ_q` duality map, written as
`\bar z · |z|^{q-1} / |z|` (equal to `0` at `z = 0`). -/
noncomputable def dualCoeff (q : ℝ) (z : ℂ) : ℂ :=
  starRingEnd ℂ z * ((‖z‖ ^ (q - 1) / ‖z‖ : ℝ) : ℂ)

theorem norm_dualCoeff {q : ℝ} (hq : 1 < q) (z : ℂ) : ‖dualCoeff q z‖ = ‖z‖ ^ (q - 1) := by
  by_cases hz : z = 0
  · simp [dualCoeff, hz, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [dualCoeff, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    field_simp

theorem dualCoeff_mul_self {q : ℝ} (hq : 1 < q) (z : ℂ) :
    dualCoeff q z * z = ((‖z‖ ^ q : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [dualCoeff, hz, Real.zero_rpow (by linarith : q ≠ 0)]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [dualCoeff, mul_comm (starRingEnd ℂ z), mul_assoc, Complex.conj_mul',
      Real.rpow_sub_one hn]
    have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp

theorem continuous_dualCoeff {q : ℝ} (hq : 1 < q) : Continuous (dualCoeff q) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : dualCoeff q 0 = 0 := by simp [dualCoeff]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_dualCoeff hq]
    have hc : Continuous (fun w : ℂ => ‖w‖ ^ (q - 1)) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
    have h := hc.tendsto 0
    simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using h
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have h1 : ContinuousAt (fun w : ℂ => ‖w‖ ^ (q - 1) / ‖w‖) z :=
      ((continuous_norm.continuousAt).rpow_const (Or.inl hn)).div
        continuous_norm.continuousAt hn
    have h2 : ContinuousAt (fun w : ℂ => ((‖w‖ ^ (q - 1) / ‖w‖ : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp h1
    exact (Complex.continuous_conj.continuousAt).mul h2

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

/-- The duality map of `ℓ_p^n`: `Φ_x(y) = ∑_j y_j \bar x_j |x_j|^{p-2}`. -/
noncomputable def lpDualSel (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (x : WithLp p (Fin n → ℂ)) :
    StrongDual ℂ (WithLp p (Fin n → ℂ)) :=
  ∑ j : Fin n, dualCoeff p.toReal (x.ofLp j) • PiLp.proj p (𝕜 := ℂ) (fun _ : Fin n => ℂ) j

theorem lpDualSel_apply (x y : WithLp p (Fin n → ℂ)) :
    lpDualSel p n x y = ∑ j, dualCoeff p.toReal (x.ofLp j) * y.ofLp j := by
  simp [lpDualSel, PiLp.proj_apply]

omit [Fact (1 ≤ p)] in
theorem sum_norm_rpow_eq_one (hp : 1 < p.toReal) {x : WithLp p (Fin n → ℂ)} (hx : ‖x‖ = 1) :
    ∑ j, ‖x.ofLp j‖ ^ p.toReal = 1 := by
  have h := PiLp.norm_eq_sum (by linarith : 0 < p.toReal) x
  rw [hx] at h
  have h0 : 0 ≤ ∑ j, ‖x.ofLp j‖ ^ p.toReal := Finset.sum_nonneg fun j _ => by positivity
  have h1 := congrArg (fun t : ℝ => t ^ p.toReal) h
  rw [Real.one_rpow, one_div, Real.rpow_inv_rpow h0 (by linarith)] at h1
  exact h1.symm

theorem norm_lpDualSel_apply_le (hp : 1 < p.toReal) {x : WithLp p (Fin n → ℂ)} (hx : ‖x‖ = 1)
    (y : WithLp p (Fin n → ℂ)) : ‖lpDualSel p n x y‖ ≤ ‖y‖ := by
  set q := p.toReal with hq
  have hpq := Real.HolderConjugate.conjExponent hp
  rw [lpDualSel_apply]
  have hH := Real.inner_le_Lp_mul_Lq Finset.univ (fun j => ‖y.ofLp j‖)
    (fun j => ‖x.ofLp j‖ ^ (q - 1)) hpq
  have hpow : ∀ j, |‖x.ofLp j‖ ^ (q - 1)| ^ q.conjExponent = ‖x.ofLp j‖ ^ q := by
    intro j
    rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _), Real.conjExponent]
    congr 1
    field_simp [show q - 1 ≠ 0 by linarith]
  have hsum1 : ∑ j, ‖x.ofLp j‖ ^ q = 1 := sum_norm_rpow_eq_one hp hx
  simp only [abs_norm, hpow] at hH
  rw [hsum1, Real.one_rpow, mul_one] at hH
  rw [← PiLp.norm_eq_sum (by linarith : 0 < p.toReal) y] at hH
  calc ‖∑ j, dualCoeff q (x.ofLp j) * y.ofLp j‖
      ≤ ∑ j, ‖dualCoeff q (x.ofLp j) * y.ofLp j‖ := norm_sum_le _ _
    _ = ∑ j, ‖y.ofLp j‖ * ‖x.ofLp j‖ ^ (q - 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_dualCoeff hp, mul_comm]
    _ ≤ ‖y‖ := hH

/-- For `1 < p < ∞` the duality map of `ℓ_p^n` is a continuous selection of norming
functionals on the unit sphere. -/
theorem isNormingSelection_lpDualSel (hp : 1 < p.toReal) :
    IsNormingSelection (lpDualSel p n) where
  continuous := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_dualCoeff hp).comp ((continuous_apply j).comp
      (PiLp.continuous_ofLp p (fun _ : Fin n => ℂ)))).smul continuous_const
  norm_le x hx := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_lpDualSel_apply_le hp hx y
  apply_self x hx := by
    rw [lpDualSel_apply]
    simp_rw [dualCoeff_mul_self hp]
    rw [← Complex.ofReal_sum, sum_norm_rpow_eq_one hp hx, Complex.ofReal_one]

/-- **Finiteness of `C^V_{n,p}` for every `n` and every `1 < p < ∞`.** There is `C > 0`
such that for every operator `T` on `ℓ_p^n` and every polynomial `f`,
`‖f(T)‖ ≤ C · sup_{z ∈ V(T)} |f(z)|`, where `V(T)` is the algebra numerical range. -/
theorem crouzeix_algebraRange_lp_finite_all_dim (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    ∃ C > 0, ∀ (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (f : ℂ[X]),
      ‖aeval T f‖ ≤ C * sSup ((fun z => ‖f.eval z‖) '' algebraNumericalRange T) :=
  exists_bound_sSup_of_normingSelection (isNormingSelection_lpDualSel hp)

/-- The same result in the form `|f| ≤ M` on `V(T)` implies `‖f(T)‖ ≤ C M`. -/
theorem crouzeix_algebraRange_lp_finite_all_dim_of_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    ∃ C > 0, ∀ (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (f : ℂ[X]) (M : ℝ),
      0 ≤ M → (∀ z ∈ algebraNumericalRange T, ‖f.eval z‖ ≤ M) → ‖aeval T f‖ ≤ C * M :=
  exists_bound_of_normingSelection (isNormingSelection_lpDualSel hp)

end Lp

end OperatorTheoryNotes.LpAlgebraRangeAllDimComplete
