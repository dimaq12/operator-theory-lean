import Mathlib
import OperatorTheoryNotes.DimensionFreeSmoothNilpotentCrouzeix

/-!
# A dimension-free spatial numerical range bound for nilpotent perturbations of scalars

Let `W(T) = {φ(T x) : ‖x‖ = 1, ‖φ‖ = 1, φ(x) = 1}` be the spatial numerical range. For
`T = λ + N` with `N² = 0` the module `DimensionFreeSmoothNilpotentCrouzeix` proves
`‖f(T)‖ ≤ 33 sup_{W(T)} |f|` on spaces with a line-continuous norming selection. Here the
square-zero hypothesis is replaced by `N^k = 0` for an arbitrary `k`.

## Main result

`norm_aeval_le_of_pow_eq_zero`: let `E` be a complex normed space carrying a norming selection
`Φ` continuous along polynomial curves `ζ ↦ ∑_{m<k} ζ^m b_m`, `|ζ| = 1`
(`IsPolyNormingSelection`). If `(T - λ)^k = 0` and `|f| ≤ M` on `W(T)` then
`‖f(T)‖ ≤ C_k M` with `C_k = ∑_{i<k} (8 (k+1)^{2k-2}/(k+1))^i` (`nilpotentConst`). The constant
depends only on `k`: not on `E`, its dimension, or `p`. (`C_1 = 1`, `C_2 = 25`.)

Instances: `ℓ_p^n` for `1 < p < ∞` and every `n` (`crouzeix_lp_fin_pow_eq_zero`), and
`ℓ_p(ι)` for every index type `ι` (`crouzeix_lp_pow_eq_zero`, `crouzeix_lp_nat_pow_eq_zero`).

The question of V. Müller and Y. Tomilov (arXiv:2606.22693, Question 4.18) on the growth of
the best constant on `ℓ_p^n` for general operators remains OPEN; the result only covers the
class `{λ + N : N^k = 0}` with fixed `k`. The constant `C_k` is far from optimal.

## Proof

* `f(T) = ∑_{i<k} f^{[i]}(λ) N^i` with Hasse derivatives `f^{[i]}`
  (`aeval_smul_one_add_eq_sum_of_pow_eq_zero`).
* Choose `‖v‖ < 1` with `a_1 = ‖N v‖ > ‖N‖/2` and set `a_m = ‖N^m v‖`. A greedy choice of scale
  (`exists_dominant_scale`) yields `R > 0` and `1 ≤ j < k` such that
  `(k+1) a_m R^m ≤ a_j R^j` for all `m < k`, `m ≠ j`, and `(k+1) R a_1 ≤ (k+1)^{2k-2}`.
* For `|ζ| = 1` let `x(ζ) = ∑_{m<k} (ζR)^m N^m v`. Then `(ζR) N x = x - v` (`smul_apply_chain`)
  and the dominant term gives `‖x(ζ)‖ ≥ 2 ‖v‖` (`two_mul_norm_le_norm_chain`). With
  `y = x/‖x‖` and `w = (ζR)⁻¹` one gets `Φ_y(T y) - λ - w = -w Φ_y(v)/‖x‖`, so the closed
  curve `θ ↦ Φ_y(T y)` lies within `ρ/2` of the circle `λ + ρ e^{iθ}`, `ρ = 1/R`.
* The maximum principle `norm_eval_le_of_near_circle` gives `|f| ≤ M` on `|z - λ| ≤ ρ/4`, and
  Cauchy's estimates give `|f^{[i]}(λ)| ‖N^i‖ ≤ M (4R‖N‖)^i ≤ M (8 R a_1)^i`.
-/

open Complex Polynomial Metric Set
open scoped Real

namespace OperatorTheoryNotes.DimensionFreeNilpotentOrderK

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
open OperatorTheoryNotes.LpAlgebraRangeAllDimComplete
open OperatorTheoryNotes.LpSpatialRangeAllDimComplete
open OperatorTheoryNotes.DimensionFreeSmoothNilpotentCrouzeix

/-! ### A greedy choice of a dominant scale -/

/-- **Dominant scale.** Let `a_0 ≤ 1 < ∞`, `a_1 > 0` and `a_m ≥ 0`. For `k ≥ 2` there are
`1 ≤ j < k` and `R > 0` such that the term `a_j R^j` dominates every other term `a_m R^m`,
`m < k`, by the factor `k + 1`, and `R a_1 (k+1) ≤ (k+1)^{2k-2}`. -/
theorem exists_dominant_scale {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (h0 : a 0 ≤ 1) (h1 : 0 < a 1) :
    ∃ j : ℕ, ∃ R : ℝ, 1 ≤ j ∧ j < k ∧ 0 < R ∧ 0 < a j ∧
      R * a 1 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ (2 * k - 2) ∧
      ∀ m < k, m ≠ j → a m * R ^ m * ((k : ℝ) + 1) ≤ a j * R ^ j := by
  set K : ℝ := (k : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hK0 : 0 < K := by linarith
  have key : ∀ d : ℕ, ∀ j : ℕ, ∀ R : ℝ, 1 ≤ j → j < k → k ≤ j + 1 + d → 0 < R → 0 < a j →
      R * a 1 * K ≤ K ^ (2 * j) → (∀ m < j, a m * R ^ m * K ≤ a j * R ^ j) →
      ∃ j : ℕ, ∃ R : ℝ, 1 ≤ j ∧ j < k ∧ 0 < R ∧ 0 < a j ∧
        R * a 1 * K ≤ K ^ (2 * k - 2) ∧ ∀ m < k, m ≠ j → a m * R ^ m * K ≤ a j * R ^ j := by
    intro d
    induction d with
    | zero =>
      intro j R hj1 hjk hkd hR haj hRa hinv
      refine ⟨j, R, hj1, hjk, hR, haj, hRa.trans (pow_le_pow_right₀ hK1 (by omega)), ?_⟩
      intro m hm hmj
      rcases lt_or_gt_of_ne hmj with h | h
      · exact hinv m h
      · omega
    | succ d ih =>
      intro j R hj1 hjk hkd hR haj hRa hinv
      by_cases hdone : ∀ m, j < m → m < k → a m * R ^ m * K ≤ a j * R ^ j
      · refine ⟨j, R, hj1, hjk, hR, haj, hRa.trans (pow_le_pow_right₀ hK1 (by omega)), ?_⟩
        intro m hm hmj
        rcases lt_or_gt_of_ne hmj with h | h
        · exact hinv m h
        · exact hdone m h hm
      push Not at hdone
      obtain ⟨m0, hjm0, hm0k, hm0⟩ := hdone
      have hS : (Finset.Ioo j k).Nonempty := ⟨m0, Finset.mem_Ioo.mpr ⟨hjm0, hm0k⟩⟩
      obtain ⟨j', hj'S, hj'max⟩ := Finset.exists_max_image (Finset.Ioo j k)
        (fun m => a m * R ^ m) hS
      rw [Finset.mem_Ioo] at hj'S
      have hm0le : a m0 * R ^ m0 ≤ a j' * R ^ j' :=
        hj'max m0 (Finset.mem_Ioo.mpr ⟨hjm0, hm0k⟩)
      have hajR : 0 < a j * R ^ j := mul_pos haj (pow_pos hR j)
      -- every lower term is at most `K a_{j'} R^{j'}`
      have hlow : ∀ m < j', a m * R ^ m ≤ K * (a j' * R ^ j') := by
        intro m hm
        have hj'pos : 0 ≤ a j' * R ^ j' := mul_nonneg (ha _) (pow_pos hR _).le
        rcases lt_trichotomy m j with h | h | h
        · have h1 := hinv m h
          have h2 : a m * R ^ m ≤ a m * R ^ m * K :=
            le_mul_of_one_le_right (mul_nonneg (ha m) (pow_pos hR m).le) hK1
          nlinarith
        · subst h; nlinarith
        · have := hj'max m (Finset.mem_Ioo.mpr ⟨h, hm.trans hj'S.2⟩)
          nlinarith
      refine ih j' (R * K ^ 2) (by omega) hj'S.2 (by omega) (by positivity) ?_ ?_ ?_
      · have : 0 < a j' * R ^ j' := by nlinarith
        exact pos_of_mul_pos_left this (pow_pos hR _).le
      · calc R * K ^ 2 * a 1 * K = (R * a 1 * K) * K ^ 2 := by ring
          _ ≤ K ^ (2 * j) * K ^ 2 := by gcongr
          _ = K ^ (2 * (j + 1)) := by rw [← pow_add]; ring_nf
          _ ≤ K ^ (2 * j') := pow_le_pow_right₀ hK1 (by omega)
      · intro m hm
        have h := hlow m hm
        have hpow : K ^ (2 * m + 2) ≤ K ^ (2 * j') := pow_le_pow_right₀ hK1 (by omega)
        have hj'pos : 0 ≤ a j' * R ^ j' := mul_nonneg (ha _) (pow_pos hR _).le
        calc a m * (R * K ^ 2) ^ m * K = (a m * R ^ m) * K ^ (2 * m + 1) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ (K * (a j' * R ^ j')) * K ^ (2 * m + 1) := by gcongr
          _ = (a j' * R ^ j') * K ^ (2 * m + 2) := by ring
          _ ≤ (a j' * R ^ j') * K ^ (2 * j') := by gcongr
          _ = a j' * (R * K ^ 2) ^ j' := by rw [mul_pow, ← pow_mul]; ring
  refine key k 1 (K / a 1) le_rfl (by omega) (by omega) (by positivity) h1 ?_ ?_
  · rw [div_mul_cancel₀ _ h1.ne', pow_two]
  · intro m hm
    have : m = 0 := by omega
    subst this
    have e : a 1 * (K / a 1) = K := by field_simp
    rw [pow_zero, pow_one, mul_one, e]
    nlinarith

/-! ### Taylor expansion of `f(λ + N)` and Cauchy estimates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem aeval_smul_one_add_eq_sum_of_pow_eq_zero {N : E →L[ℂ] E} {k : ℕ} (hN : N ^ k = 0)
    (lam : ℂ) (f : ℂ[X]) :
    aeval (lam • (1 : E →L[ℂ] E) + N) f
      = ∑ i ∈ Finset.range k, (hasseDeriv i f).eval lam • N ^ i := by
  have h1 : aeval (lam • (1 : E →L[ℂ] E) + N) f = aeval N (taylor lam f) := by
    rw [taylor_apply, aeval_comp]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one, add_comm]
  have hdeg : (taylor lam f).natDegree < k + (f.natDegree + 1) := by
    rw [natDegree_taylor]; omega
  rw [h1, aeval_eq_sum_range' hdeg, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range (f.natDegree + 1), (taylor lam f).coeff (k + x) • N ^ (k + x)
      = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pow_add, hN, zero_mul, smul_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_coeff]

theorem iteratedDeriv_eval_eq (f : ℂ[X]) (i : ℕ) :
    iteratedDeriv i (fun z => f.eval z) = fun z => (derivative^[i] f).eval z := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    have : deriv (fun z => f.eval z) = fun z => (derivative f).eval z := by
      funext z; exact Polynomial.deriv f
    rw [this, ih, Function.iterate_succ_apply]

/-- **Cauchy's estimate for Hasse derivatives of polynomials.** -/
theorem norm_hasseDeriv_eval_le {f : ℂ[X]} {lam : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall lam r, ‖f.eval z‖ ≤ M) (i : ℕ) :
    ‖(hasseDeriv i f).eval lam‖ ≤ M / r ^ i := by
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => f.eval z)
    i hr (Polynomial.differentiable f).diffContOnCl
    (fun z hz => hf z (sphere_subset_closedBall hz))
  simp only [iteratedDeriv_eval_eq] at hC
  have he : (derivative^[i] f).eval lam = (i.factorial : ℂ) * (hasseDeriv i f).eval lam := by
    rw [← factorial_smul_hasseDeriv]
    simp [nsmul_eq_mul]
  rw [he, norm_mul, Complex.norm_natCast] at hC
  have hfac : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [mul_div_assoc] at hC
  exact le_of_mul_le_mul_left hC hfac

/-! ### Norming selections continuous along polynomial curves -/

/-- A selection of norming functionals of unit vectors that is continuous along every
polynomial curve `ζ ↦ (∑_{m<k} ζ^m b_m)/‖∑_{m<k} ζ^m b_m‖` on the unit circle, provided the
curve does not vanish there. -/
structure IsPolyNormingSelection (Φ : E → StrongDual ℂ E) : Prop where
  norm_le : ∀ x : E, ‖x‖ = 1 → ‖Φ x‖ ≤ 1
  apply_self : ∀ x : E, ‖x‖ = 1 → Φ x x = 1
  continuousOn_poly : ∀ (k : ℕ) (b : ℕ → E) (y : E),
    (∀ ζ ∈ sphere (0 : ℂ) 1, ∑ m ∈ Finset.range k, ζ ^ m • b m ≠ 0) →
    ContinuousOn (fun ζ : ℂ => Φ (unitVec (∑ m ∈ Finset.range k, ζ ^ m • b m)) y)
      (sphere 0 1)

theorem isPolyNormingSelection_of_isNormingSelection {Φ : E → StrongDual ℂ E}
    (hΦ : IsNormingSelection Φ) : IsPolyNormingSelection Φ where
  norm_le := hΦ.norm_le
  apply_self := hΦ.apply_self
  continuousOn_poly k b y hne := by
    intro ζ hζ
    have hx : Continuous (fun ζ : ℂ => ∑ m ∈ Finset.range k, ζ ^ m • b m) :=
      continuous_finsetSum _ fun m _ => (continuous_pow m).smul continuous_const
    have hn : ((‖∑ m ∈ Finset.range k, ζ ^ m • b m‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (hne ζ hζ)
    have hinv : ContinuousAt
        (fun ζ : ℂ => ((‖∑ m ∈ Finset.range k, ζ ^ m • b m‖ : ℂ))⁻¹) ζ :=
      ((Complex.continuous_ofReal.comp (continuous_norm.comp hx)).continuousAt).inv₀ hn
    have hy : ContinuousAt (fun ζ : ℂ => unitVec (∑ m ∈ Finset.range k, ζ ^ m • b m)) ζ :=
      hinv.smul hx.continuousAt
    exact ((hΦ.continuous.continuousAt.comp hy).clm_apply continuousAt_const).continuousWithinAt

section Selection

variable {Φ : E → StrongDual ℂ E}

theorem IsPolyNormingSelection.norm_eq_one (hΦ : IsPolyNormingSelection Φ) {x : E}
    (hx : ‖x‖ = 1) : ‖Φ x‖ = 1 := by
  refine le_antisymm (hΦ.norm_le x hx) ?_
  have h := (Φ x).le_opNorm x
  rw [hΦ.apply_self x hx, hx, mul_one, norm_one] at h
  exact h

theorem IsPolyNormingSelection.apply_mem (hΦ : IsPolyNormingSelection Φ) (T : E →L[ℂ] E)
    {x : E} (hx : ‖x‖ = 1) : Φ x (T x) ∈ spatialNumericalRange T :=
  ⟨x, Φ x, hx, hΦ.norm_eq_one hx, hΦ.apply_self x hx, rfl⟩

theorem IsPolyNormingSelection.apply_unitVec_self (hΦ : IsPolyNormingSelection Φ) {x : E}
    (hx : x ≠ 0) : Φ (unitVec x) x = ‖x‖ := by
  have hxC : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have e : x = ((‖x‖ : ℝ) : ℂ) • unitVec x := by
    simp only [unitVec, smul_smul, mul_inv_cancel₀ hxC, one_smul]
  calc Φ (unitVec x) x = Φ (unitVec x) (((‖x‖ : ℝ) : ℂ) • unitVec x) := congrArg _ e
    _ = ‖x‖ := by rw [map_smul, hΦ.apply_self _ (norm_unitVec hx), smul_eq_mul, mul_one]

end Selection

/-! ### The chain `x(ζ) = ∑_{m<k} (ζR)^m N^m v` -/

/-- The chain identity `c N x = x - v` for `x = ∑_{m<k} c^m N^m v` when `N^k = 0`. -/
theorem smul_apply_chain {N : E →L[ℂ] E} {k : ℕ} (hN : N ^ k = 0) (v : E) (c : ℂ) :
    c • N (∑ m ∈ Finset.range k, c ^ m • (N ^ m) v)
      = ∑ m ∈ Finset.range k, c ^ m • (N ^ m) v - v := by
  have h1 : c • N (∑ m ∈ Finset.range k, c ^ m • (N ^ m) v)
      = ∑ m ∈ Finset.range k, c ^ (m + 1) • (N ^ (m + 1)) v := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_smul, pow_succ', pow_succ']; rfl
  have h2 := Finset.sum_range_succ' (fun m => c ^ m • (N ^ m) v) k
  have h3 := Finset.sum_range_succ (fun m => c ^ m • (N ^ m) v) k
  beta_reduce at h2 h3
  have hk0 : c ^ k • (N ^ k) v = 0 := by rw [hN]; simp
  have h00 : c ^ 0 • (N ^ 0) v = v := by simp
  have h4 := h2.symm.trans h3
  rw [hk0, h00, add_zero] at h4
  rw [h1, eq_sub_iff_add_eq, h4]

/-- If `a_j R^j` dominates the other terms `a_m R^m = ‖N^m v‖ R^m` by the factor `k + 1`, then
the chain has norm at least `2‖v‖` on the circle `|c| = R`. -/
theorem two_mul_norm_le_norm_chain {N : E →L[ℂ] E} {k j : ℕ} (hjk : j < k) (v : E) {R : ℝ}
    (hR : 0 < R) (hdom : ∀ m < k, m ≠ j → ‖(N ^ m) v‖ * R ^ m * ((k : ℝ) + 1)
      ≤ ‖(N ^ j) v‖ * R ^ j) (hj0 : j ≠ 0) (hpos : 0 < ‖(N ^ j) v‖) {c : ℂ} (hc : ‖c‖ = R) :
    2 * ‖v‖ ≤ ‖∑ m ∈ Finset.range k, c ^ m • (N ^ m) v‖ ∧
      0 < ‖∑ m ∈ Finset.range k, c ^ m • (N ^ m) v‖ := by
  set A := ‖(N ^ j) v‖ * R ^ j with hA
  set K : ℝ := (k : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hApos : 0 < A := mul_pos hpos (pow_pos hR j)
  have hjmem : j ∈ Finset.range k := Finset.mem_range.mpr hjk
  have hsplit := Finset.add_sum_erase (Finset.range k) (fun m => c ^ m • (N ^ m) v) hjmem
  have hterm : ∀ m, ‖c ^ m • (N ^ m) v‖ = ‖(N ^ m) v‖ * R ^ m := fun m => by
    rw [norm_smul, norm_pow, hc, mul_comm]
  have hrest : ‖∑ m ∈ (Finset.range k).erase j, c ^ m • (N ^ m) v‖ ≤ ((k : ℝ) - 1) * (A / K) := by
    calc ‖∑ m ∈ (Finset.range k).erase j, c ^ m • (N ^ m) v‖
        ≤ ∑ m ∈ (Finset.range k).erase j, ‖c ^ m • (N ^ m) v‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (Finset.range k).erase j, A / K := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [hterm, le_div_iff₀ hK0]
          exact hdom m (Finset.mem_range.mp (Finset.mem_of_mem_erase hm))
            (Finset.ne_of_mem_erase hm)
      _ = ((k : ℝ) - 1) * (A / K) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hjmem, Finset.card_range, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hv : ‖v‖ ≤ A / K := by
    have := hdom 0 (by omega) (Ne.symm hj0)
    rw [le_div_iff₀ hK0]; simpa using this
  have hlow : A - ((k : ℝ) - 1) * (A / K) ≤ ‖∑ m ∈ Finset.range k, c ^ m • (N ^ m) v‖ := by
    rw [← hsplit]
    have := norm_sub_norm_le (c ^ j • (N ^ j) v)
      (-(∑ m ∈ (Finset.range k).erase j, c ^ m • (N ^ m) v))
    rw [sub_neg_eq_add, norm_neg, hterm] at this
    linarith
  have he : A - ((k : ℝ) - 1) * (A / K) = 2 * (A / K) := by
    rw [hK]; field_simp; ring
  rw [he] at hlow
  constructor
  · linarith
  · have : 0 < A / K := div_pos hApos hK0
    linarith

/-! ### A loop in `W(λ + N)` around `λ` -/

/-- **A loop in `W(T)` of radius comparable to `‖N‖`.** If `N^k = 0`, `N ≠ 0` and `|f| ≤ M` on
`W(λ + N)`, then there is `R > 0` with `R ‖N‖ < 2 (k+1)^{2k-2}/(k+1)` such that `|f| ≤ M` on the
closed disc around `λ` of radius `1/(4R)`. -/
theorem exists_disc_of_pow_eq_zero {Φ : E → StrongDual ℂ E} (hΦ : IsPolyNormingSelection Φ)
    {N : E →L[ℂ] E} {k : ℕ} (hN : N ^ k = 0) (hN0 : N ≠ 0) (lam : ℂ) (f : ℂ[X]) {M : ℝ}
    (hfM : ∀ z ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N), ‖f.eval z‖ ≤ M) :
    ∃ R : ℝ, 0 < R ∧ R * ‖N‖ * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ (2 * k - 2) ∧
      ∀ z ∈ closedBall lam (R⁻¹ / 4), ‖f.eval z‖ ≤ M := by
  have hNpos : 0 < ‖N‖ := norm_pos_iff.mpr hN0
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exfalso
        rw [pow_zero] at hN
        apply hN0
        ext x
        have := congrArg (fun S : E →L[ℂ] E => S (N x)) hN
        simpa using this
      · exact absurd (by simpa using hN) hN0
    · exact h
  obtain ⟨v, hv1, hvN⟩ := N.exists_lt_apply_of_lt_opNorm (r := ‖N‖ / 2) (by linarith)
  set a : ℕ → ℝ := fun m => ‖(N ^ m) v‖ with ha
  have ha1 : a 1 = ‖N v‖ := by simp [ha]
  have ha0 : a 0 = ‖v‖ := by simp [ha]
  obtain ⟨j, R, hj1, hjk, hR, haj, hRa, hdom⟩ := exists_dominant_scale hk2 (a := a)
    (fun m => norm_nonneg _) (by rw [ha0]; exact hv1.le) (by rw [ha1]; linarith)
  refine ⟨R, hR, ?_, ?_⟩
  · rw [ha1] at hRa
    have : R * ‖N‖ * ((k : ℝ) + 1) ≤ 2 * (R * ‖N v‖ * ((k : ℝ) + 1)) := by
      have hRk : 0 ≤ R * ((k : ℝ) + 1) := by positivity
      have h := mul_le_mul_of_nonneg_left (by linarith : ‖N‖ ≤ 2 * ‖N v‖) hRk
      linarith
    linarith
  -- the loop
  set ζ : ℝ → ℂ := fun θ => exp (-(θ * I)) with hζ
  have hζn : ∀ θ, ‖ζ θ‖ = 1 := fun θ => by
    simp only [hζ]
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hζc : Continuous ζ :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
  set b : ℕ → E := fun m => ((R : ℂ) ^ m) • (N ^ m) v with hb
  set x : ℂ → E := fun z => ∑ m ∈ Finset.range k, z ^ m • b m with hx
  have hxc : ∀ z : ℂ, x z = ∑ m ∈ Finset.range k, (z * R) ^ m • (N ^ m) v := fun z => by
    simp only [hx, hb, smul_smul, mul_pow]
  have hcn : ∀ z ∈ sphere (0 : ℂ) 1, ‖z * R‖ = R := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [norm_mul, hz, Complex.norm_real, Real.norm_of_nonneg hR.le, one_mul]
  have hxlow : ∀ z ∈ sphere (0 : ℂ) 1, 2 * ‖v‖ ≤ ‖x z‖ ∧ 0 < ‖x z‖ := fun z hz => by
    rw [hxc]
    exact two_mul_norm_le_norm_chain hjk v hR hdom (by omega) haj (hcn z hz)
  have hx0 : ∀ z ∈ sphere (0 : ℂ) 1, x z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (hxlow z hz).2
  have hζmem : ∀ θ, ζ θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    rw [mem_sphere_zero_iff_norm]; exact hζn θ
  -- value of the selection along the loop
  have hval : ∀ z ∈ sphere (0 : ℂ) 1,
      Φ (unitVec (x z)) ((lam • (1 : E →L[ℂ] E) + N) (unitVec (x z)))
        = lam + (z * R)⁻¹ - (z * R)⁻¹ * ((‖x z‖ : ℂ))⁻¹ * Φ (unitVec (x z)) v := by
    intro z hz
    have hzR : z * (R : ℂ) ≠ 0 := by
      intro h; have := hcn z hz; rw [h, norm_zero] at this; linarith
    have hchain : N (x z) = (z * R)⁻¹ • (x z - v) := by
      rw [hxc, ← smul_apply_chain hN v (z * R), smul_smul, inv_mul_cancel₀ hzR, one_smul]
    have hxC : ((‖x z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hxlow z hz).2.ne'
    have hY1 : ‖unitVec (x z)‖ = 1 := norm_unitVec (hx0 z hz)
    have hself := hΦ.apply_unitVec_self (hx0 z hz)
    change Φ (unitVec (x z)) (lam • unitVec (x z) + N (unitVec (x z))) = _
    rw [map_add, map_smul, smul_eq_mul, hΦ.apply_self _ hY1, unitVec, map_smul, hchain,
      map_smul, map_smul, map_sub]
    rw [unitVec] at hself
    rw [smul_eq_mul, smul_eq_mul]
    have hself' : Φ (((‖x z‖ : ℂ))⁻¹ • x z) (x z) = ‖x z‖ := hself
    rw [hself']
    field_simp
    ring
  set γ : ℝ → ℂ := fun θ => Φ (unitVec (x (ζ θ)))
    ((lam • (1 : E →L[ℂ] E) + N) (unitVec (x (ζ θ)))) with hγ
  have hγmem : ∀ θ, γ θ ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N) :=
    fun θ => hΦ.apply_mem _ (norm_unitVec (hx0 _ (hζmem θ)))
  have hw : ∀ θ, (ζ θ * R)⁻¹ = ((R⁻¹ : ℝ) : ℂ) * exp (θ * I) := fun θ => by
    simp only [hζ]
    rw [mul_inv, ← Complex.exp_neg, neg_neg]
    push_cast; ring
  have hnear : ∀ θ : ℝ, ‖γ θ - (lam + ((R⁻¹ : ℝ) : ℂ) * exp (θ * I))‖ ≤ R⁻¹ / 2 := by
    intro θ
    simp only [hγ]
    rw [hval _ (hζmem θ), ← hw θ]
    set z := ζ θ
    have hz := hζmem θ
    have hb : ‖Φ (unitVec (x z)) v‖ ≤ ‖v‖ := by
      have := (Φ (unitVec (x z))).le_opNorm v
      rwa [hΦ.norm_eq_one (norm_unitVec (hx0 z hz)), one_mul] at this
    have e : lam + (z * R)⁻¹ - (z * R)⁻¹ * ((‖x z‖ : ℂ))⁻¹ * Φ (unitVec (x z)) v
        - (lam + (z * R)⁻¹) = -((z * R)⁻¹ * ((‖x z‖ : ℂ))⁻¹ * Φ (unitVec (x z)) v) := by ring
    rw [e, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv, hcn z hz, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    obtain ⟨h2, hpos⟩ := hxlow z hz
    have : ‖x z‖⁻¹ * ‖Φ (unitVec (x z)) v‖ ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hpos]; linarith
    calc R⁻¹ * ‖x z‖⁻¹ * ‖Φ (unitVec (x z)) v‖ = R⁻¹ * (‖x z‖⁻¹ * ‖Φ (unitVec (x z)) v‖) := by
          ring
      _ ≤ R⁻¹ * (1 / 2) := by gcongr
      _ = R⁻¹ / 2 := by ring
  have hγc : Continuous γ := by
    have hg := hΦ.continuousOn_poly k b v hx0
    have hgc : Continuous (fun θ => Φ (unitVec (x (ζ θ))) v) := hg.comp_continuous hζc hζmem
    have hxn : Continuous (fun θ => ((‖x (ζ θ)‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.comp
        ((continuous_finsetSum _ fun m _ => (continuous_pow m).smul continuous_const).comp hζc))
    have hxC : ∀ θ, ((‖x (ζ θ)‖ : ℝ) : ℂ) ≠ 0 := fun θ => by
      exact_mod_cast (hxlow _ (hζmem θ)).2.ne'
    have hwc : Continuous (fun θ : ℝ => (ζ θ * R)⁻¹) := by
      have : (fun θ : ℝ => (ζ θ * R)⁻¹) = fun θ : ℝ => ((R⁻¹ : ℝ) : ℂ) * exp (θ * I) :=
        funext hw
      rw [this]
      exact continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hform : γ = fun θ => lam + (ζ θ * R)⁻¹
        - (ζ θ * R)⁻¹ * ((‖x (ζ θ)‖ : ℂ))⁻¹ * Φ (unitVec (x (ζ θ))) v := by
      funext θ
      exact hval _ (hζmem θ)
    rw [hform]
    exact (continuous_const.add hwc).sub ((hwc.mul (hxn.inv₀ hxC)).mul hgc)
  have hper : γ (2 * π) = γ 0 := by
    have : ζ (2 * π) = ζ 0 := by
      simp only [hζ]
      push_cast
      rw [show -(2 * (π : ℂ) * I) = -(2 * π * I) from rfl, Complex.exp_neg, exp_two_pi_mul_I]
      simp
    simp only [hγ, this]
  intro z hz
  exact norm_eval_le_of_near_circle hγc hper (inv_pos.mpr hR) hnear f
    (fun θ => hfM _ (hγmem θ)) hz

/-! ### Main theorem -/

/-- The constant `C_k = ∑_{i<k} (8 (k+1)^{2k-2}/(k+1))^i`. -/
noncomputable def nilpotentConst (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (8 * ((k : ℝ) + 1) ^ (2 * k - 2) / ((k : ℝ) + 1)) ^ i

theorem nilpotentConst_two : nilpotentConst 2 = 25 := by
  norm_num [nilpotentConst, Finset.sum_range_succ]

theorem one_le_nilpotentConst {k : ℕ} (hk : 1 ≤ k) : 1 ≤ nilpotentConst k := by
  unfold nilpotentConst
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ Finset.range k', (8 * (((k' + 1 : ℕ) : ℝ) + 1) ^ (2 * (k' + 1) - 2)
      / (((k' + 1 : ℕ) : ℝ) + 1)) ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- **Dimension-free bound for nilpotent perturbations of scalars.** If `Φ` is a norming
selection continuous along polynomial curves, `(T - λ)^k = 0`, and `|f| ≤ M` on the spatial
numerical range `W(T)`, then `‖f(T)‖ ≤ C_k M`, where `C_k = nilpotentConst k` depends only on
`k`. -/
theorem norm_aeval_le_of_pow_eq_zero {Φ : E → StrongDual ℂ E} (hΦ : IsPolyNormingSelection Φ)
    (T : E →L[ℂ] E) (lam : ℂ) {k : ℕ} (hT : (T - lam • 1) ^ k = 0) (f : ℂ[X]) {M : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ z ∈ spatialNumericalRange T, ‖f.eval z‖ ≤ M) :
    ‖aeval T f‖ ≤ nilpotentConst k * M := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => by positivity) hM
  set N : E →L[ℂ] E := T - lam • 1 with hNdef
  have hTN : T = lam • (1 : E →L[ℂ] E) + N := by rw [hNdef]; abel
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [h, pow_zero] at hT
      obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
      have := congrArg (fun S : E →L[ℂ] E => S x) hT
      have hx0 : x = 0 := by simpa using this
      rw [hx0, norm_zero] at hx
      exact zero_ne_one hx
    · exact h
  have hexp := aeval_smul_one_add_eq_sum_of_pow_eq_zero hT lam f
  rw [← hTN] at hexp
  rw [hTN] at hfM
  rw [hexp]
  have hC1 := one_le_nilpotentConst hk1
  by_cases hN0 : N = 0
  · -- `T = λ`: `λ ∈ W(T)`
    obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector ℂ x (by rw [hx]; norm_num)
    have hmem : lam ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N) := by
      refine ⟨x, φ, hx, hφ, by rw [hφx, hx]; simp, ?_⟩
      change φ (lam • x + N x) = lam
      rw [hN0, show (0 : E →L[ℂ] E) x = 0 from rfl, add_zero, map_smul, hφx, hx, smul_eq_mul]
      simp
    have hf0 := hfM lam hmem
    have hsum : ∑ i ∈ Finset.range k, (hasseDeriv i f).eval lam • N ^ i
        = f.eval lam • (1 : E →L[ℂ] E) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp [hN0, hasseDeriv_zero]
    rw [hsum, norm_smul]
    calc ‖f.eval lam‖ * ‖(1 : E →L[ℂ] E)‖ ≤ M * 1 := by
          gcongr; exact norm_one_clm_le
      _ ≤ nilpotentConst k * M := by nlinarith
  obtain ⟨R, hR, hRN, hdisc⟩ := exists_disc_of_pow_eq_zero hΦ hT hN0 lam f hfM
  have hr : 0 < R⁻¹ / 4 := by positivity
  set B : ℝ := 8 * ((k : ℝ) + 1) ^ (2 * k - 2) / ((k : ℝ) + 1) with hB
  have h4R : 4 * R * ‖N‖ ≤ B := by
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hB, le_div_iff₀ hk0]
    nlinarith
  calc ‖∑ i ∈ Finset.range k, (hasseDeriv i f).eval lam • N ^ i‖
      ≤ ∑ i ∈ Finset.range k, ‖(hasseDeriv i f).eval lam • N ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range k, M * B ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hc := norm_hasseDeriv_eval_le hr hdisc i
        have hNi : ‖N ^ i‖ ≤ ‖N‖ ^ i := norm_pow_le N i
        calc ‖(hasseDeriv i f).eval lam‖ * ‖N ^ i‖ ≤ M / (R⁻¹ / 4) ^ i * ‖N‖ ^ i := by
              gcongr
          _ = M * (4 * R * ‖N‖) ^ i := by
              rw [div_eq_mul_inv, ← inv_pow, inv_div, div_inv_eq_mul, mul_pow, mul_pow]
              ring
          _ ≤ M * B ^ i := by gcongr
    _ = nilpotentConst k * M := by
        rw [nilpotentConst, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [hB]; ring

/-- The bound in the form `‖f(T)‖ ≤ C_k · sup_{z ∈ W(T)} |f(z)|` (with `sup ∅ = 0`). -/
theorem norm_aeval_le_sSup_of_pow_eq_zero {Φ : E → StrongDual ℂ E}
    (hΦ : IsPolyNormingSelection Φ) (T : E →L[ℂ] E) (lam : ℂ) {k : ℕ}
    (hT : (T - lam • 1) ^ k = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ nilpotentConst k * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) := by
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
      have hmem := hΦ.apply_mem T hx
      rw [hV] at hmem
      exact hmem
    have h0 : aeval T f = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, hV, Set.image_empty, Real.sSup_empty, mul_zero]
  · obtain ⟨z0, hz0⟩ := hV
    have hM : 0 ≤ sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨z0, hz0, rfl⟩)
    exact norm_aeval_le_of_pow_eq_zero hΦ T lam hT f hM fun z hz =>
      le_csSup hbdd ⟨z, hz, rfl⟩

/-! ### `ℓ_p^n` and `ℓ_p(ι)` -/

section Lp

open scoped ENNReal

/-- **Nilpotent perturbations of scalars on `ℓ_p^n`.** For `1 < p < ∞`, every `n`, every `T`
on `ℓ_p^n` with `(T - λ)^k = 0` and every polynomial `f`,
`‖f(T)‖ ≤ C_k · sup_{z ∈ W(T)} |f(z)|`. The constant depends only on `k`. -/
theorem crouzeix_lp_fin_pow_eq_zero (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) (lam : ℂ) {k : ℕ}
    (hT : (T - lam • 1) ^ k = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ nilpotentConst k * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  norm_aeval_le_sSup_of_pow_eq_zero
    (isPolyNormingSelection_of_isNormingSelection (isNormingSelection_lpDualSel hp)) T lam hT f

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem continuousOn_tsum_dualCoeff_poly (hp : 1 < p.toReal) (k : ℕ)
    (b : ℕ → lp (fun _ : ι => ℂ) p) (y : lp (fun _ : ι => ℂ) p) :
    ContinuousOn (fun ζ : ℂ => ∑' j, dualCoeff p.toReal (∑ m ∈ Finset.range k, ζ ^ m * b m j)
      * y j) (sphere 0 1) := by
  set q := p.toReal
  have hq : 1 ≤ q := hp.le
  refine continuousOn_tsum
    (u := fun j => (k : ℝ) ^ (q - 1) * ∑ m ∈ Finset.range k, ‖b m j‖ ^ q + ‖y j‖ ^ q)
    (fun j => ?_) ?_ (fun j ζ hζ => ?_)
  · exact (((continuous_dualCoeff hp).comp (continuous_finsetSum _ fun m _ =>
      (continuous_pow m).mul continuous_const)).mul continuous_const).continuousOn
  · exact ((summable_sum fun m _ => summable_norm_rpow hp (b m)).mul_left _).add
      (summable_norm_rpow hp y)
  · have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    have h1 : ‖∑ m ∈ Finset.range k, ζ ^ m * b m j‖ ≤ ∑ m ∈ Finset.range k, ‖b m j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_pow, hζ1, one_pow, one_mul]
    rw [norm_mul, norm_dualCoeff hp]
    refine (rpow_sub_one_mul_le hp.le (norm_nonneg _) (norm_nonneg _)).trans ?_
    have h2 : ‖∑ m ∈ Finset.range k, ζ ^ m * b m j‖ ^ q
        ≤ (∑ m ∈ Finset.range k, ‖b m j‖) ^ q := by gcongr
    have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.range k)
      (f := fun m => ‖b m j‖) hq (fun m _ => norm_nonneg _)
    rw [Finset.card_range] at h3
    linarith

/-- For `1 < p < ∞` the duality map of `ℓ_p(ι)` is a norming selection continuous along
polynomial curves, for every index type `ι`. -/
theorem isPolyNormingSelection_lpDual (hp : 1 < p.toReal) :
    IsPolyNormingSelection (lpDual (ι := ι) hp) where
  norm_le _ hx := norm_lpDual_le hp hx
  apply_self _ hx := lpDual_apply_self hp hx
  continuousOn_poly k b y hne := by
    have hcoe : ∀ ζ : ℂ, ∀ j : ι, (∑ m ∈ Finset.range k, ζ ^ m • b m) j
        = ∑ m ∈ Finset.range k, ζ ^ m * b m j := fun ζ j => by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    have hform : EqOn (fun ζ : ℂ => lpDual hp (unitVec (∑ m ∈ Finset.range k, ζ ^ m • b m)) y)
        (fun ζ : ℂ => (((‖∑ m ∈ Finset.range k, ζ ^ m • b m‖⁻¹) ^ (p.toReal - 1) : ℝ) : ℂ)
          * ∑' j, dualCoeff p.toReal (∑ m ∈ Finset.range k, ζ ^ m * b m j) * y j)
        (sphere 0 1) := by
      intro ζ hζ
      show lpDual hp (unitVec (∑ m ∈ Finset.range k, ζ ^ m • b m)) y = _
      rw [lpDual_unitVec_apply hp (hne ζ hζ)]
      simp only [hcoe]
    have hcn : Continuous (fun ζ : ℂ => ‖∑ m ∈ Finset.range k, ζ ^ m • b m‖) :=
      continuous_norm.comp (continuous_finsetSum _ fun m _ =>
        (continuous_pow m).smul continuous_const)
    have hinv : ContinuousOn (fun ζ : ℂ => ‖∑ m ∈ Finset.range k, ζ ^ m • b m‖⁻¹)
        (sphere 0 1) :=
      hcn.continuousOn.inv₀ (fun ζ hζ => norm_ne_zero_iff.mpr (hne ζ hζ))
    have hpow : ContinuousOn
        (fun ζ : ℂ => (‖∑ m ∈ Finset.range k, ζ ^ m • b m‖⁻¹) ^ (p.toReal - 1)) (sphere 0 1) :=
      hinv.rpow_const (fun _ _ => Or.inr (by linarith))
    exact ((Complex.continuous_ofReal.comp_continuousOn hpow).mul
      (continuousOn_tsum_dualCoeff_poly hp k b y)).congr hform

/-- **Nilpotent perturbations of scalars on `ℓ_p(ι)`, any index type.** For `1 < p < ∞`, any
type `ι`, every `T` on `ℓ_p(ι)` with `(T - λ)^k = 0` and every polynomial `f`,
`‖f(T)‖ ≤ C_k · sup_{z ∈ W(T)} |f(z)|`. -/
theorem crouzeix_lp_pow_eq_zero (hp : 1 < p.toReal)
    (T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p) (lam : ℂ) {k : ℕ}
    (hT : (T - lam • 1) ^ k = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ nilpotentConst k * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  norm_aeval_le_sSup_of_pow_eq_zero (isPolyNormingSelection_lpDual hp) T lam hT f

/-- The case `ι = ℕ`: infinite-dimensional `ℓ_p`. -/
theorem crouzeix_lp_nat_pow_eq_zero (hp : 1 < p.toReal)
    (T : lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p) (lam : ℂ) {k : ℕ}
    (hT : (T - lam • 1) ^ k = 0) (f : ℂ[X]) :
    ‖aeval T f‖ ≤ nilpotentConst k * sSup ((fun z => ‖f.eval z‖) '' spatialNumericalRange T) :=
  crouzeix_lp_pow_eq_zero hp T lam hT f

end Lp

end OperatorTheoryNotes.DimensionFreeNilpotentOrderK
