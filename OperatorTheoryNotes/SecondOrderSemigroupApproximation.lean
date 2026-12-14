import Mathlib

/-!
# Second-order approximation of contraction semigroups

`ContractionSemigroupGenerator E` records a `C₀` contraction semigroup `S(t)` on a real Banach
space `E`, the graph `IsGen f g` (`f ∈ D(L)`, `L f = g`) of its generator, the integral identity
`S(t) f - f = ∫₀ᵗ S(s) L f ds` on `D(L)`, invariance of `D(L)` under `S(t)`, and a backward-Euler
step `J_τ`, a contraction with `J_τ (p - τ L p) = p` on `D(L)` (for a genuine `C₀` contraction
semigroup, `J_τ = (I - τ L)⁻¹`, by Hille–Yosida). Following Gomilko–Kosowicz–Tomilov
(arXiv:1801.06749v2, Theorem 1.2 and Corollary 4.10, (4.31), for `g(z) = 1/(1+z)`; J. Math. Pures
Appl. (9) 127 (2019) 216–267, journal numbering not checked) we prove, with explicit constants
(an explicit recomputation; the general constant there is `C₁ = 23` in (4.31)):

* `step_taylor3`: `J_τ f = f + τ L f + τ² L² f + τ³ J_τ L³ f` on `D(L³)`;
* `op_taylor2`, `op_taylor3`: `‖S(τ)f - f - τLf‖ ≤ τ²/2 ‖L²f‖` and
  `‖S(τ)f - f - τLf - τ²/2 L²f‖ ≤ τ³/6 ‖L³f‖`;
* `step_defect_second_order`: `‖J_τ f - S(τ)f - τ²/2 L²f‖ ≤ 7/6 τ³ ‖L³f‖`;
* `step_pow_sub_le`: the first-order rate `‖J_τⁿ f - S(nτ) f‖ ≤ 3/2 n τ² ‖L²f‖`;
* `step_pow_expansion`, `euler_expansion_global`: the corrected second-order formula
  `‖J_{t/n}ⁿ f - S(t) f - t²/(2n) S(t) L² f‖ ≤ 5/3 t³/n² ‖L³f‖ + 3/4 t⁴/n² ‖L⁴f‖`
  on `D(L⁴)`;
* `richardsonEuler_norm_le`, `richardsonEuler_rate`: the Richardson extrapolation
  `R_{t,n} = 2 J_{t/(2n)}^{2n} - J_{t/n}ⁿ` satisfies `‖R_{t,n}‖ ≤ 3` and
  `‖R_{t,n} f - S(t) f‖ ≤ 5/2 t³/n² ‖L³f‖ + 9/8 t⁴/n² ‖L⁴f‖` on `D(L⁴)`:
  an `O(t³/n²)` approximation of `S(t)` by uniformly bounded operators.

The structure `ContractionSemigroupGenerator` takes the integral identity, the invariance of
`D(L)` and the backward-Euler step as hypothesis fields; a general instance from FracLap's
`C₀`-semigroup API is not constructed. The only instance built here is `diagonalGenerator`.

Concrete instance (`diagonalGenerator`): on `ℓ²(ℕ; ℝ)` the diagonal semigroup
`(S(t)x)ₖ = e^{-kt} xₖ` with unbounded generator `(Lx)ₖ = -k xₖ` on its maximal domain and
`(J_τ x)ₖ = xₖ/(1 + τk)`; all structure fields are proved (strong continuity by dominated
convergence of the coordinate series).

Remarks on the hypotheses.
* A step `∑ cᵢ (1 - aᵢ s)⁻¹` (`cᵢ ≥ 0`, `∑ cᵢ = 1`), a convex combination of backward-Euler steps,
  is contractive on every Banach space but has Taylor coefficients `1, ∑ cᵢaᵢ, ∑ cᵢaᵢ², …`;
  second-order agreement with `eˢ` would need `∑ cᵢaᵢ = 1`, `∑ cᵢaᵢ² = 1/2`, which is impossible
  (`convex_resolvent_not_second_order`). The second-order scheme above is therefore an
  extrapolation of contractive products, bounded by `3`, rather than a power of a contraction.
* The `O(t³/n²)` estimate uses `D(L⁴)`, as in arXiv:1801.06749; on `D(L³)` that paper gives
  `O(t³ n^{-3/2})` for the corrected formula and shows optimality of that exponent for the
  shift semigroup on `C₀(ℝ)`. An `O(t³/n²)` bound on `D(L³)` is not proved here.
-/

open scoped NNReal

namespace OperatorTheoryNotes.SecondOrderSemigroupApproximation

/-- A `C₀` contraction semigroup with the graph of its generator and a backward-Euler step. -/
structure ContractionSemigroupGenerator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The semigroup `S(t)`. -/
  op : ℝ≥0 → E →L[ℝ] E
  op_zero : ∀ x, op 0 x = x
  op_add : ∀ s t x, op (s + t) x = op s (op t x)
  norm_op_le : ∀ t x, ‖op t x‖ ≤ ‖x‖
  continuous_orbit : ∀ x, Continuous fun s : ℝ => op (Real.toNNReal s) x
  /-- The graph of the generator: `IsGen f g` means `f ∈ D(L)` and `L f = g`. -/
  IsGen : E → E → Prop
  isGen_op : ∀ {f g : E} (t : ℝ≥0), IsGen f g → IsGen (op t f) (op t g)
  op_sub_eq_integral : ∀ {f g : E}, IsGen f g → ∀ t : ℝ≥0,
    op t f - f = ∫ s in (0 : ℝ)..(t : ℝ), op (Real.toNNReal s) g
  /-- The backward-Euler step `J_τ = (I - τ L)⁻¹`. -/
  step : ℝ≥0 → E →L[ℝ] E
  norm_step_le : ∀ τ x, ‖step τ x‖ ≤ ‖x‖
  step_sub_self : ∀ (τ : ℝ≥0) {p q : E}, IsGen p q → step τ p - p = (τ : ℝ) • step τ q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace ContractionSemigroupGenerator

variable (G : ContractionSemigroupGenerator E)

theorem step_pow_apply_norm_le (τ : ℝ≥0) (m : ℕ) (x : E) :
    ‖((G.step τ) ^ m) x‖ ≤ ‖x‖ := by
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply]
    exact le_trans (ih _) (G.norm_step_le τ x)

/-- **Third-order resolvent expansion** on `D(L³)`:
`J_τ f = f + τ L f + τ² L² f + τ³ J_τ L³ f`. -/
theorem step_taylor3 (τ : ℝ≥0) {f g h k : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) :
    G.step τ f = f + (τ : ℝ) • g + ((τ : ℝ) ^ 2) • h + ((τ : ℝ) ^ 3) • G.step τ k := by
  have e1 := G.step_sub_self τ hfg
  have e2 := G.step_sub_self τ hgh
  have e3 := G.step_sub_self τ hhk
  rw [sub_eq_iff_eq_add] at e1 e2 e3
  rw [e1, e2, e3]
  simp only [smul_add, smul_smul]
  module

/-- `‖S(τ) f - f‖ ≤ τ ‖L f‖`. -/
theorem op_sub_norm_le (τ : ℝ≥0) {f g : E} (hfg : G.IsGen f g) :
    ‖G.op τ f - f‖ ≤ (τ : ℝ) * ‖g‖ := by
  rw [G.op_sub_eq_integral hfg τ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (τ : ℝ))
    (C := ‖g‖) (f := fun s : ℝ => G.op (Real.toNNReal s) g) (fun _ _ => G.norm_op_le _ g)
  rw [sub_zero, abs_of_nonneg τ.coe_nonneg] at h
  linarith

/-- Second-order Taylor bound: `‖S(τ) f - f - τ L f‖ ≤ τ²/2 ‖L² f‖`. -/
theorem op_taylor2 (τ : ℝ≥0) {f g h : E} (hfg : G.IsGen f g) (hgh : G.IsGen g h) :
    ‖G.op τ f - f - (τ : ℝ) • g‖ ≤ (τ : ℝ) ^ 2 / 2 * ‖h‖ := by
  have hII_S : IntervalIntegrable (fun s => G.op (Real.toNNReal s) g)
      MeasureTheory.volume 0 (τ : ℝ) :=
    (G.continuous_orbit g).intervalIntegrable _ _
  have hII_c : IntervalIntegrable (fun _ : ℝ => g) MeasureTheory.volume 0 (τ : ℝ) :=
    intervalIntegrable_const
  have hint2 : ∫ _s in (0 : ℝ)..(τ : ℝ), (g : E) = (τ : ℝ) • g := by
    rw [intervalIntegral.integral_const, sub_zero]
  have hrw : G.op τ f - f - (τ : ℝ) • g
      = ∫ s in (0 : ℝ)..(τ : ℝ), (G.op (Real.toNNReal s) g - g) := by
    rw [intervalIntegral.integral_sub hII_S hII_c, ← G.op_sub_eq_integral hfg τ, hint2]
  rw [hrw]
  have hbound_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (τ : ℝ),
      ‖G.op (Real.toNNReal s) g - g‖ ≤ ‖h‖ * s := by
    intro s hs
    have := G.op_sub_norm_le (Real.toNNReal s) hgh
    rw [Real.coe_toNNReal s hs.1.le] at this
    linarith
  have hbound_int : IntervalIntegrable (fun s => ‖h‖ * s) MeasureTheory.volume 0 (τ : ℝ) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s => G.op (Real.toNNReal s) g - g) (g := fun s => ‖h‖ * s)
    (a := 0) (b := (τ : ℝ)) (by positivity)
    (Filter.Eventually.of_forall hbound_pt) hbound_int
  have hcalc : ∫ s in (0 : ℝ)..(τ : ℝ), ‖h‖ * s = (τ : ℝ) ^ 2 / 2 * ‖h‖ := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hcalc] at hnorm_le
  exact hnorm_le

/-- Third-order Taylor bound: `‖S(τ) f - f - τ L f - τ²/2 L² f‖ ≤ τ³/6 ‖L³ f‖`. -/
theorem op_taylor3 (τ : ℝ≥0) {f g h k : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) :
    ‖G.op τ f - f - (τ : ℝ) • g - ((τ : ℝ) ^ 2 / 2) • h‖ ≤ (τ : ℝ) ^ 3 / 6 * ‖k‖ := by
  have hII_S : IntervalIntegrable (fun s => G.op (Real.toNNReal s) g)
      MeasureTheory.volume 0 (τ : ℝ) :=
    (G.continuous_orbit g).intervalIntegrable _ _
  have hII_c : IntervalIntegrable (fun _ : ℝ => g) MeasureTheory.volume 0 (τ : ℝ) :=
    intervalIntegrable_const
  have hII_l : IntervalIntegrable (fun s : ℝ => s • h) MeasureTheory.volume 0 (τ : ℝ) :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  have hint2 : ∫ _s in (0 : ℝ)..(τ : ℝ), (g : E) = (τ : ℝ) • g := by
    rw [intervalIntegral.integral_const, sub_zero]
  have hint3 : ∫ s in (0 : ℝ)..(τ : ℝ), s • h = ((τ : ℝ) ^ 2 / 2) • h := by
    rw [intervalIntegral.integral_smul_const, integral_id]; norm_num
  have hrw : G.op τ f - f - (τ : ℝ) • g - ((τ : ℝ) ^ 2 / 2) • h
      = ∫ s in (0 : ℝ)..(τ : ℝ), (G.op (Real.toNNReal s) g - g - s • h) := by
    rw [intervalIntegral.integral_sub (hII_S.sub hII_c) hII_l,
      intervalIntegral.integral_sub hII_S hII_c, ← G.op_sub_eq_integral hfg τ, hint2, hint3]
  rw [hrw]
  have hbound_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (τ : ℝ),
      ‖G.op (Real.toNNReal s) g - g - s • h‖ ≤ ‖k‖ / 2 * s ^ 2 := by
    intro s hs
    have := G.op_taylor2 (Real.toNNReal s) hgh hhk
    rw [Real.coe_toNNReal s hs.1.le] at this
    linarith
  have hbound_int : IntervalIntegrable (fun s : ℝ => ‖k‖ / 2 * s ^ 2)
      MeasureTheory.volume 0 (τ : ℝ) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s => G.op (Real.toNNReal s) g - g - s • h) (g := fun s => ‖k‖ / 2 * s ^ 2)
    (a := 0) (b := (τ : ℝ)) (by positivity)
    (Filter.Eventually.of_forall hbound_pt) hbound_int
  have hcalc : ∫ s in (0 : ℝ)..(τ : ℝ), ‖k‖ / 2 * s ^ 2 = (τ : ℝ) ^ 3 / 6 * ‖k‖ := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  rw [hcalc] at hnorm_le
  exact hnorm_le

/-- First-order single-step defect: `‖J_τ f - S(τ) f‖ ≤ 3/2 τ² ‖L² f‖`. -/
theorem step_defect (τ : ℝ≥0) {f g h : E} (hfg : G.IsGen f g) (hgh : G.IsGen g h) :
    ‖G.step τ f - G.op τ f‖ ≤ 3 / 2 * (τ : ℝ) ^ 2 * ‖h‖ := by
  have e1 := G.step_sub_self τ hfg
  have e2 := G.step_sub_self τ hgh
  have hb : G.step τ f - f - (τ : ℝ) • g = ((τ : ℝ) ^ 2) • G.step τ h := by
    rw [e1, ← smul_sub, e2, smul_smul, ← pow_two]
  have hbnorm : ‖G.step τ f - f - (τ : ℝ) • g‖ ≤ (τ : ℝ) ^ 2 * ‖h‖ := by
    rw [hb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (G.norm_step_le τ h) (by positivity)
  have ha := G.op_taylor2 τ hfg hgh
  have hsplit : G.step τ f - G.op τ f
      = (G.step τ f - f - (τ : ℝ) • g) - (G.op τ f - f - (τ : ℝ) • g) := by abel
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  linarith

/-- **Second-order single-step defect** on `D(L³)`:
`‖J_τ f - S(τ) f - τ²/2 L² f‖ ≤ 7/6 τ³ ‖L³ f‖`. -/
theorem step_defect_second_order (τ : ℝ≥0) {f g h k : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) :
    ‖G.step τ f - G.op τ f - ((τ : ℝ) ^ 2 / 2) • h‖ ≤ 7 / 6 * (τ : ℝ) ^ 3 * ‖k‖ := by
  have hJ := G.step_taylor3 τ hfg hgh hhk
  have hS := G.op_taylor3 τ hfg hgh hhk
  have hsplit : G.step τ f - G.op τ f - ((τ : ℝ) ^ 2 / 2) • h
      = ((τ : ℝ) ^ 3) • G.step τ k - (G.op τ f - f - (τ : ℝ) • g - ((τ : ℝ) ^ 2 / 2) • h) := by
    rw [hJ]; module
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  have h1 : ‖((τ : ℝ) ^ 3) • G.step τ k‖ ≤ (τ : ℝ) ^ 3 * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_left (G.norm_step_le τ k) (by positivity)
  linarith

/-- Telescoping identity: `Jⁿ f - S(nτ) f = ∑_{k<n} J^{n-1-k} (J - S(τ)) S(kτ) f`. -/
theorem pow_sub_op_eq_sum (J : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (f : E) :
    (J ^ n) f - G.op (n • τ) f
      = ∑ k ∈ Finset.range n,
          (J ^ (n - 1 - k)) (J (G.op (k • τ) f) - G.op τ (G.op (k • τ) f)) := by
  set F : ℕ → E := fun k => (J ^ (n - k)) (G.op (k • τ) f) with hF
  have hF0 : F 0 = (J ^ n) f := by
    simp only [hF, Nat.sub_zero, zero_nsmul, G.op_zero]
  have hFn : F n = G.op (n • τ) f := by
    simp only [hF, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
  rw [← hF0, ← hFn, ← Finset.sum_range_sub' F n]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hnk : n - k = (n - 1 - k) + 1 := by omega
  have hnk1 : n - (k + 1) = n - 1 - k := by omega
  simp only [hF]
  rw [hnk, hnk1, pow_succ, ContinuousLinearMap.mul_apply, succ_nsmul', G.op_add, map_sub]

/-- **First-order rate**: `‖J_τⁿ f - S(nτ) f‖ ≤ 3/2 n τ² ‖L² f‖` on `D(L²)`. -/
theorem step_pow_sub_le (τ : ℝ≥0) (n : ℕ) {f g h : E} (hfg : G.IsGen f g) (hgh : G.IsGen g h) :
    ‖((G.step τ) ^ n) f - G.op (n • τ) f‖ ≤ 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖h‖ := by
  rw [pow_sub_op_eq_sum]
  refine le_trans (norm_sum_le _ _) ?_
  have key : ∀ k ∈ Finset.range n,
      ‖((G.step τ) ^ (n - 1 - k)) (G.step τ (G.op (k • τ) f) - G.op τ (G.op (k • τ) f))‖
        ≤ 3 / 2 * (τ : ℝ) ^ 2 * ‖h‖ := by
    intro k _
    refine le_trans (G.step_pow_apply_norm_le τ _ _) ?_
    refine le_trans (G.step_defect τ (G.isGen_op _ hfg) (G.isGen_op _ hgh)) ?_
    exact mul_le_mul_of_nonneg_left (G.norm_op_le (k • τ) h) (by positivity)
  refine le_trans (Finset.sum_le_sum key) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **Corrected second-order expansion of backward-Euler products** on `D(L⁴)`:
`‖J_τⁿ f - S(nτ) f - (n τ²/2) S(nτ) L² f‖ ≤ 5/3 n τ³ ‖L³ f‖ + 3/4 n² τ⁴ ‖L⁴ f‖`. -/
theorem step_pow_expansion (τ : ℝ≥0) (n : ℕ) {f g h k l : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) (hkl : G.IsGen k l) :
    ‖((G.step τ) ^ n) f - G.op (n • τ) f - ((n : ℝ) * (τ : ℝ) ^ 2 / 2) • G.op (n • τ) h‖
      ≤ 5 / 3 * (n : ℝ) * (τ : ℝ) ^ 3 * ‖k‖ + 3 / 4 * (n : ℝ) ^ 2 * (τ : ℝ) ^ 4 * ‖l‖ := by
  set J := G.step τ with hJ
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := τ.coe_nonneg
  have hsum : ((n : ℝ) * (τ : ℝ) ^ 2 / 2) • G.op (n • τ) h
      = ∑ _k ∈ Finset.range n, ((τ : ℝ) ^ 2 / 2) • G.op (n • τ) h := by
    rw [Finset.sum_const, Finset.card_range]
    conv_rhs => rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; ring
  rw [pow_sub_op_eq_sum, hsum, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have key : ∀ j ∈ Finset.range n,
      ‖(J ^ (n - 1 - j)) (J (G.op (j • τ) f) - G.op τ (G.op (j • τ) f))
          - ((τ : ℝ) ^ 2 / 2) • G.op (n • τ) h‖
        ≤ 5 / 3 * (τ : ℝ) ^ 3 * ‖k‖ + 3 / 4 * (n : ℝ) * (τ : ℝ) ^ 4 * ‖l‖ := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    set m := n - 1 - j with hm
    have t1 : ‖(J ^ m) (J (G.op (j • τ) f) - G.op τ (G.op (j • τ) f)
        - ((τ : ℝ) ^ 2 / 2) • G.op (j • τ) h)‖ ≤ 7 / 6 * (τ : ℝ) ^ 3 * ‖k‖ := by
      refine le_trans (G.step_pow_apply_norm_le τ _ _) ?_
      refine le_trans (G.step_defect_second_order τ (G.isGen_op _ hfg) (G.isGen_op _ hgh)
        (G.isGen_op _ hhk)) ?_
      exact mul_le_mul_of_nonneg_left (G.norm_op_le _ k) (by positivity)
    have t2 : ‖(J ^ m) (G.op (j • τ) h) - G.op (m • τ) (G.op (j • τ) h)‖
        ≤ 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖l‖ := by
      refine le_trans (G.step_pow_sub_le τ m (G.isGen_op _ hhk) (G.isGen_op _ hkl)) ?_
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      have := G.norm_op_le (j • τ) l
      have hτ2 : 0 ≤ (τ : ℝ) ^ 2 := by positivity
      calc 3 / 2 * (m : ℝ) * (τ : ℝ) ^ 2 * ‖G.op (j • τ) l‖
          ≤ 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖G.op (j • τ) l‖ := by gcongr
        _ ≤ 3 / 2 * (n : ℝ) * (τ : ℝ) ^ 2 * ‖l‖ := by gcongr
    have hshift : G.op (m • τ) (G.op (j • τ) h) - G.op (n • τ) h
        = G.op ((m + j) • τ) (h - G.op τ h) := by
      have hn' : n = (m + j) + 1 := by omega
      rw [map_sub, ← G.op_add, ← add_nsmul, hn', succ_nsmul, G.op_add]
    have t3 : ‖G.op (m • τ) (G.op (j • τ) h) - G.op (n • τ) h‖ ≤ (τ : ℝ) * ‖k‖ := by
      rw [hshift]
      refine le_trans (G.norm_op_le _ _) ?_
      rw [norm_sub_rev]
      exact G.op_sub_norm_le τ hhk
    have hsplit : (J ^ m) (J (G.op (j • τ) f) - G.op τ (G.op (j • τ) f))
          - ((τ : ℝ) ^ 2 / 2) • G.op (n • τ) h
        = (J ^ m) (J (G.op (j • τ) f) - G.op τ (G.op (j • τ) f)
            - ((τ : ℝ) ^ 2 / 2) • G.op (j • τ) h)
          + ((τ : ℝ) ^ 2 / 2) • ((J ^ m) (G.op (j • τ) h) - G.op (m • τ) (G.op (j • τ) h))
          + ((τ : ℝ) ^ 2 / 2) • (G.op (m • τ) (G.op (j • τ) h) - G.op (n • τ) h) := by
      rw [map_sub (J ^ m) _ (((τ : ℝ) ^ 2 / 2) • G.op (j • τ) h), map_smul]
      module
    rw [hsplit]
    have hc : ‖(τ : ℝ) ^ 2 / 2‖ = (τ : ℝ) ^ 2 / 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine le_trans (norm_add₃_le) ?_
    rw [norm_smul, norm_smul, hc]
    have hτ2 : 0 ≤ (τ : ℝ) ^ 2 / 2 := by positivity
    have e2 := mul_le_mul_of_nonneg_left t2 hτ2
    have e3 := mul_le_mul_of_nonneg_left t3 hτ2
    nlinarith [e2, e3, t1]
  refine le_trans (Finset.sum_le_sum key) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith

/-- **Global corrected Euler formula** (`τ = t/n`) on `D(L⁴)`:
`‖J_{t/n}ⁿ f - S(t) f - t²/(2n) S(t) L² f‖ ≤ 5/3 t³/n² ‖L³ f‖ + 3/4 t⁴/n² ‖L⁴ f‖`. -/
theorem euler_expansion_global (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {f g h k l : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) (hkl : G.IsGen k l) :
    ‖((G.step (t / (n : ℝ≥0))) ^ n) f - G.op t f - ((t : ℝ) ^ 2 / (2 * n)) • G.op t h‖
      ≤ 5 / 3 * (t : ℝ) ^ 3 / (n : ℝ) ^ 2 * ‖k‖ + 3 / 4 * (t : ℝ) ^ 4 / (n : ℝ) ^ 2 * ‖l‖ := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : n • (t / (n : ℝ≥0)) = t := by
    rw [nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ t hn0
  have H := G.step_pow_expansion (t / (n : ℝ≥0)) n hfg hgh hhk hkl
  rw [hnt] at H
  have hc : (n : ℝ) * ((t / (n : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 / 2 = (t : ℝ) ^ 2 / (2 * n) := by
    rw [NNReal.coe_div, NNReal.coe_natCast]; field_simp
  rw [hc] at H
  refine le_trans H (le_of_eq ?_)
  rw [NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-- **Richardson-extrapolated Euler approximant** `R_{t,n} = 2 J_{t/(2n)}^{2n} - J_{t/n}ⁿ`. -/
noncomputable def richardsonEuler (t : ℝ≥0) (n : ℕ) : E →L[ℝ] E :=
  (2 : ℝ) • (G.step (t / ((2 * n : ℕ) : ℝ≥0))) ^ (2 * n) - (G.step (t / (n : ℝ≥0))) ^ n

/-- `‖R_{t,n} x‖ ≤ 3 ‖x‖`: the Richardson approximants are uniformly bounded. -/
theorem richardsonEuler_norm_le (t : ℝ≥0) (n : ℕ) (x : E) :
    ‖G.richardsonEuler t n x‖ ≤ 3 * ‖x‖ := by
  rw [richardsonEuler, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_smul]
  have h1 := G.step_pow_apply_norm_le (t / ((2 * n : ℕ) : ℝ≥0)) (2 * n) x
  have h2 := G.step_pow_apply_norm_le (t / (n : ℝ≥0)) n x
  have e : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [e]
  linarith

/-- **Second-order `O(t³/n²)` rate of the Richardson-extrapolated Euler formula** on
`D(L⁴)`: `‖R_{t,n} f - S(t) f‖ ≤ 5/2 t³/n² ‖L³ f‖ + 9/8 t⁴/n² ‖L⁴ f‖`. -/
theorem richardsonEuler_rate (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {f g h k l : E}
    (hfg : G.IsGen f g) (hgh : G.IsGen g h) (hhk : G.IsGen h k) (hkl : G.IsGen k l) :
    ‖G.richardsonEuler t n f - G.op t f‖
      ≤ 5 / 2 * (t : ℝ) ^ 3 / (n : ℝ) ^ 2 * ‖k‖ + 9 / 8 * (t : ℝ) ^ 4 / (n : ℝ) ^ 2 * ‖l‖ := by
  have hn2 : 0 < 2 * n := by omega
  have H2 := G.euler_expansion_global t hn2 hfg hgh hhk hkl
  have H1 := G.euler_expansion_global t hn hfg hgh hhk hkl
  set A := ((G.step (t / ((2 * n : ℕ) : ℝ≥0))) ^ (2 * n)) f
  set B := ((G.step (t / (n : ℝ≥0))) ^ n) f
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (t : ℝ) ^ 2 / (2 * ((2 * n : ℕ) : ℝ)) * 2 = (t : ℝ) ^ 2 / (2 * n) := by
    push_cast; field_simp
  have hR : G.richardsonEuler t n f - G.op t f
      = (2 : ℝ) • (A - G.op t f - ((t : ℝ) ^ 2 / (2 * ((2 * n : ℕ) : ℝ))) • G.op t h)
        - (B - G.op t f - ((t : ℝ) ^ 2 / (2 * n)) • G.op t h) := by
    rw [richardsonEuler, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    rw [smul_sub, smul_sub, smul_smul, mul_comm (2 : ℝ), hc]
    module
  rw [hR]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_smul]
  have h2n : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [h2n] at H2 ⊢
  have e : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [e]
  have q1 : (2 : ℝ) * (5 / 3 * (t : ℝ) ^ 3 / (2 * (n : ℝ)) ^ 2 * ‖k‖
      + 3 / 4 * (t : ℝ) ^ 4 / (2 * (n : ℝ)) ^ 2 * ‖l‖)
      + (5 / 3 * (t : ℝ) ^ 3 / (n : ℝ) ^ 2 * ‖k‖ + 3 / 4 * (t : ℝ) ^ 4 / (n : ℝ) ^ 2 * ‖l‖)
      = 5 / 2 * (t : ℝ) ^ 3 / (n : ℝ) ^ 2 * ‖k‖ + 9 / 8 * (t : ℝ) ^ 4 / (n : ℝ) ^ 2 * ‖l‖ := by
    field_simp; ring
  rw [← q1]
  have := mul_le_mul_of_nonneg_left H2 (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end ContractionSemigroupGenerator

/-! ### Scalar obstruction for contractive convex-resolvent steps -/

/-- If `cᵢ ≥ 0`, `∑ cᵢ = 1` and `∑ cᵢ aᵢ = 1`, then `∑ cᵢ aᵢ² ≥ 1`. -/
theorem convex_second_moment_ge {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (h1 : ∑ i ∈ s, c i = 1) (ha : ∑ i ∈ s, c i * a i = 1) :
    1 ≤ ∑ i ∈ s, c i * a i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, c i * (a i - 1) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, c i * (a i - 1) ^ 2
      = ∑ i ∈ s, c i * a i ^ 2 - 2 * ∑ i ∈ s, c i * a i + ∑ i ∈ s, c i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp, h1, ha] at hnn
  linarith

/-- **No contractive convex-resolvent step of second order.** Since
`∑ cᵢ (1 - aᵢ s)⁻¹ = 1 + (∑ cᵢaᵢ) s + (∑ cᵢaᵢ²) s² + …`, agreement with `eˢ = 1 + s + s²/2 + …`
to second order would need `∑ cᵢaᵢ = 1` and `∑ cᵢaᵢ² = 1/2`; this is impossible for `cᵢ ≥ 0`,
`∑ cᵢ = 1`. -/
theorem convex_resolvent_not_second_order {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (h1 : ∑ i ∈ s, c i = 1) :
    ¬ (∑ i ∈ s, c i * a i = 1 ∧ ∑ i ∈ s, c i * a i ^ 2 = 1 / 2) := by
  rintro ⟨ha, ha2⟩
  have := convex_second_moment_ge s c a hc h1 ha
  linarith

/-! ### The diagonal instance on `ℓ²(ℕ; ℝ)` -/

section Diagonal

open scoped ENNReal

local notation "L2" => lp (fun _ : ℕ => ℝ) 2

lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma two_toReal_eq : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num

lemma memℓp_mul_of_bound (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) (x : L2) :
    Memℓp (fun k => c k * x k) 2 :=
  ((lp.memℓp x).norm.const_smul (1 : ℝ)).mono fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, one_mul, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _)) (by simp)

/-- Multiplication by a sequence bounded by `1`, as a linear map on `ℓ²`. -/
noncomputable def diagLinear (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) : L2 →ₗ[ℝ] L2 where
  toFun x := ⟨fun k => c k * x k, memℓp_mul_of_bound c hc x⟩
  map_add' x y := by
    refine lp.ext (funext fun k => ?_)
    show c k * (x + y : L2) k = c k * x k + c k * y k
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' a x := by
    refine lp.ext (funext fun k => ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    show c k * (a * x k) = a * (c k * x k)
    ring

lemma diagLinear_apply (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) (x : L2) (k : ℕ) :
    diagLinear c hc x k = c k * x k := rfl

lemma norm_diagLinear_le (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) (x : L2) :
    ‖diagLinear c hc x‖ ≤ 1 * ‖x‖ := by
  have hp := two_toReal_pos
  apply lp.norm_le_of_tsum_le hp (mul_nonneg zero_le_one (norm_nonneg _))
  rw [Real.mul_rpow zero_le_one (norm_nonneg _), lp.norm_rpow_eq_tsum hp, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((lp.memℓp _).summable hp)
    (((lp.memℓp x).summable hp).mul_left _)
  rw [diagLinear_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hck : ‖c k‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hc k
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hck hp.le)
    (by positivity)

/-- The bounded diagonal operator `x ↦ (cₖ xₖ)` on `ℓ²`, `|cₖ| ≤ 1`. -/
noncomputable def diag (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) : L2 →L[ℝ] L2 :=
  (diagLinear c hc).mkContinuous 1 (norm_diagLinear_le c hc)

lemma diag_apply (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) (x : L2) (k : ℕ) :
    diag c hc x k = c k * x k := rfl

lemma norm_diag_apply_le (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) (x : L2) :
    ‖diag c hc x‖ ≤ ‖x‖ := by
  rw [diag, LinearMap.mkContinuous_apply]
  simpa using norm_diagLinear_le c hc x

/-- The multipliers `e^{-kt}`. -/
noncomputable def heatMul (t : ℝ≥0) (k : ℕ) : ℝ := Real.exp (-(k : ℝ) * t)

lemma abs_heatMul_le (t : ℝ≥0) (k : ℕ) : |heatMul t k| ≤ 1 := by
  rw [heatMul, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ (k : ℝ) * t := by positivity
  linarith

/-- The resolvent multipliers `1/(1 + τk)`. -/
noncomputable def resMul (τ : ℝ≥0) (k : ℕ) : ℝ := 1 / (1 + (τ : ℝ) * k)

lemma abs_resMul_le (τ : ℝ≥0) (k : ℕ) : |resMul τ k| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (τ : ℝ) * k := by positivity
  rw [resMul, abs_of_pos (by positivity)]
  exact (div_le_one (by linarith)).mpr (by linarith)

lemma lp_ext_iff (x y : L2) : x = y ↔ ∀ k, x k = y k :=
  ⟨fun h k => by rw [h], fun h => lp.ext (funext h)⟩

lemma continuous_diag_orbit (x : L2) :
    Continuous fun s : ℝ => diag (heatMul (Real.toNNReal s)) (abs_heatMul_le _) x := by
  have hp := two_toReal_pos
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set e : ℝ → ℕ → ℝ := fun s k => heatMul (Real.toNNReal s) k with he
  have hecont : ∀ k, Continuous fun s => e s k := by
    intro k
    simp only [he, heatMul]
    fun_prop
  set φ : ℝ → ℝ := fun s => ∑' k, ((e s k - e s₀ k) * x k) ^ 2 with hφ
  have hsq : ∀ s, ‖diag (heatMul (Real.toNNReal s)) (abs_heatMul_le _) x
      - diag (heatMul (Real.toNNReal s₀)) (abs_heatMul_le _) x‖ ^ 2 = φ s := by
    intro s
    have h := lp.norm_rpow_eq_tsum hp (diag (heatMul (Real.toNNReal s)) (abs_heatMul_le _) x
      - diag (heatMul (Real.toNNReal s₀)) (abs_heatMul_le _) x)
    rw [two_toReal_eq] at h
    simp only [Real.rpow_natCast] at h
    rw [h, hφ]
    congr 1; funext k
    rw [lp.coeFn_sub, Pi.sub_apply, diag_apply, diag_apply, Real.norm_eq_abs, sq_abs]
    simp only [he]; ring
  have hsum : Summable fun k => 4 * x k ^ 2 := by
    have := (lp.memℓp x).summable hp
    rw [two_toReal_eq] at this
    simp only [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] at this
    exact this.mul_left 4
  have hφcont : Continuous φ := by
    refine continuous_tsum (fun k => (((hecont k).sub continuous_const).mul
      continuous_const).pow 2) hsum ?_
    intro k s
    have h1 : |e s k| ≤ 1 := abs_heatMul_le _ k
    have h2 : |e s₀ k| ≤ 1 := abs_heatMul_le _ k
    have h3 : |e s k - e s₀ k| ≤ 2 := le_trans (abs_sub _ _) (by linarith)
    have h4 : (e s k - e s₀ k) ^ 2 ≤ 4 := by
      have := sq_abs (e s k - e s₀ k)
      nlinarith [abs_nonneg (e s k - e s₀ k)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    nlinarith [sq_nonneg (x k)]
  have hφ0 : φ s₀ = 0 := by simp [hφ]
  have hT : Filter.Tendsto φ (nhds s₀) (nhds 0) := by
    rw [← hφ0]; exact hφcont.continuousAt
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hT
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun s => ?_
  simp only [Function.comp_apply]
  rw [← hsq s, Real.sqrt_sq (norm_nonneg _)]

/-- **The diagonal instance**: `(S(t)x)ₖ = e^{-kt} xₖ` on `ℓ²(ℕ; ℝ)`, generator `(Lx)ₖ = -k xₖ`
on its maximal domain, backward-Euler step `(J_τ x)ₖ = xₖ/(1 + τk)`. -/
noncomputable def diagonalGenerator : ContractionSemigroupGenerator L2 where
  op t := diag (heatMul t) (abs_heatMul_le t)
  op_zero x := by
    rw [lp_ext_iff]; intro k
    simp [diag_apply, heatMul]
  op_add s t x := by
    rw [lp_ext_iff]; intro k
    simp only [diag_apply, heatMul, NNReal.coe_add]
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  norm_op_le t x := norm_diag_apply_le _ _ x
  continuous_orbit x := continuous_diag_orbit x
  IsGen f g := ∀ k, g k = -(k : ℝ) * f k
  isGen_op t {f g} h k := by
    simp only [diag_apply, h k]; ring
  op_sub_eq_integral {f g} hfg t := by
    rw [lp_ext_iff]; intro k
    have hint : IntervalIntegrable (fun s : ℝ => diag (heatMul (Real.toNNReal s))
        (abs_heatMul_le _) g) MeasureTheory.volume 0 (t : ℝ) :=
      (continuous_diag_orbit g).intervalIntegrable _ _
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k) hint
    have hev : ∀ y : L2, lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k y = y k := fun _ => rfl
    simp only [hev] at hcomm
    rw [← hcomm, lp.coeFn_sub, Pi.sub_apply, diag_apply]
    have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
          diag (heatMul (Real.toNNReal s)) (abs_heatMul_le _) g k
        = ∫ s in (0 : ℝ)..(t : ℝ), -(k : ℝ) * Real.exp (-(k : ℝ) * s) * f k := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      simp only [diag_apply, heatMul, Real.coe_toNNReal s hs.1, hfg k]
      ring
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun s : ℝ => Real.exp (-(k : ℝ) * s) * f k)
          (-(k : ℝ) * Real.exp (-(k : ℝ) * s) * f k) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => -(k : ℝ) * s) (-(k : ℝ) * 1) s :=
        (hasDerivAt_id s).const_mul _
      have h2 := (h1.exp).mul_const (f k)
      convert h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [heatMul]
  step τ := diag (resMul τ) (abs_resMul_le τ)
  norm_step_le τ x := norm_diag_apply_le _ _ x
  step_sub_self τ {p q} hpq := by
    rw [lp_ext_iff]; intro k
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, diag_apply, diag_apply,
      hpq k, smul_eq_mul, resMul]
    have : (0 : ℝ) < 1 + (τ : ℝ) * k := by positivity
    field_simp
    ring

/-- The `O(t³/n²)` Richardson rate on the diagonal instance, for `f` in the domain of `L⁴`
(`∑ k⁸ fₖ² < ∞`), stated through the generator graph. -/
theorem diagonal_richardson_rate (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {f g h k l : L2}
    (hfg : diagonalGenerator.IsGen f g) (hgh : diagonalGenerator.IsGen g h)
    (hhk : diagonalGenerator.IsGen h k) (hkl : diagonalGenerator.IsGen k l) :
    ‖diagonalGenerator.richardsonEuler t n f - diagonalGenerator.op t f‖
      ≤ 5 / 2 * (t : ℝ) ^ 3 / (n : ℝ) ^ 2 * ‖k‖ + 9 / 8 * (t : ℝ) ^ 4 / (n : ℝ) ^ 2 * ‖l‖ :=
  diagonalGenerator.richardsonEuler_rate t hn hfg hgh hhk hkl

end Diagonal

end OperatorTheoryNotes.SecondOrderSemigroupApproximation
