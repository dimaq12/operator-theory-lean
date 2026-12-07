import Mathlib

/-!
# Irrational rotations and hyperinvariant subspaces: machine-checked components

Components of the construction of V. Müller and Y. Tomilov (arXiv:2612.00340, Section 6, which transfers the odometer construction of Sections 3–5 to an irrational rotation),
which analyses and extends an AI-assisted solution of the hyperinvariant subspace problem for
continuous two-sided weighted shifts over an irrational rotation.

Machine-checked (standard axioms only):

* the cocycle `h_t(x) = inf_j (j + t g(R^{−j} x))` for any bijection `R` and `0 ≤ g ≤ 1`:
  bounds, monotonicity and Lipschitz dependence on `t`, the recursion
  `h_t(Rx) = min(t g(Rx), 1 + h_t(x))`, the increment rule, Lipschitz continuity in `x`;
* the steps of `p_n = h_{√n}` and `q_n = √n − h_{√n}`;
* for an irrational rotation: `h_t ≤ J + εt`, `‖h_t‖_∞ / t → 0`, eventual increments;
* Domar-type hypotheses for logarithmic weights `a_n ≥ 4n` and their verification for `a_n = 4n + 5p_n`;
* telescoping bounds for the backward intertwiner and the fibrewise identity `V_x S_x = S_{θx} V_x`;
* the fibre step and the ergodic dichotomy for tail-index sets.

Not formalized (paper-level inputs): Domar's theorem, the measurable fibre decomposition of
`L^∞`-invariant subspaces, and the assembly into an operator statement on `L^p(𝕋, ℓ_q(ℤ))`.
-/

namespace OperatorTheoryNotes.IrrationalRotationHyperinvariant

open Set Filter MeasureTheory

/-! ## 1. The infimum cocycle for an arbitrary bijection -/

section Cocycle

variable {X : Type*}

/-- `F_{j,t}(x) = j + t g(R^{-j} x)`. -/
noncomputable def cocycleTerm (R : X ≃ X) (g : X → ℝ) (t : ℝ) (x : X) (j : ℕ) : ℝ :=
  (j : ℝ) + t * g (R.symm^[j] x)

/-- `h_t(x) = inf_{j ≥ 0} (j + t g(R^{-j} x))`. -/
noncomputable def cocycleH (R : X ≃ X) (g : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ⨅ j : ℕ, cocycleTerm R g t x j

variable (R : X ≃ X) {g : X → ℝ}

theorem cocycleTerm_nonneg (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) (j : ℕ) :
    0 ≤ cocycleTerm R g t x j :=
  add_nonneg (Nat.cast_nonneg j) (mul_nonneg ht (hg0 _))

theorem cocycleTerm_zero (t : ℝ) (x : X) : cocycleTerm R g t x 0 = t * g x := by
  simp [cocycleTerm]

theorem cocycleTerm_succ_apply (t : ℝ) (x : X) (k : ℕ) :
    cocycleTerm R g t (R x) (k + 1) = 1 + cocycleTerm R g t x k := by
  unfold cocycleTerm
  rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
  push_cast; ring

theorem cocycle_bddBelow (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    BddBelow (range (cocycleTerm R g t x)) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; exact cocycleTerm_nonneg R hg0 ht x j⟩

theorem cocycleH_le_term (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) (j : ℕ) :
    cocycleH R g t x ≤ cocycleTerm R g t x j :=
  ciInf_le (cocycle_bddBelow R hg0 ht x) j

theorem cocycleH_nonneg (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ cocycleH R g t x :=
  le_ciInf fun j => cocycleTerm_nonneg R hg0 ht x j

/-- `h_t ≤ t g`. -/
theorem cocycleH_le_mul (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    cocycleH R g t x ≤ t * g x := by
  have := cocycleH_le_term R hg0 ht x 0
  rwa [cocycleTerm_zero] at this

/-- `0 ≤ h_t ≤ t` when `0 ≤ g ≤ 1`. -/
theorem cocycleH_le_self (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (x : X) : cocycleH R g t x ≤ t :=
  (cocycleH_le_mul R hg0 ht x).trans (mul_le_of_le_one_right ht (hg1 x))

/-- Monotonicity in `t`. -/
theorem cocycleH_mono (hg0 : ∀ x, 0 ≤ g x) {t v : ℝ} (ht : 0 ≤ t) (htv : t ≤ v) (x : X) :
    cocycleH R g t x ≤ cocycleH R g v x :=
  le_ciInf fun j => (cocycleH_le_term R hg0 ht x j).trans <| by
    unfold cocycleTerm
    exact add_le_add_right (mul_le_mul_of_nonneg_right htv (hg0 _)) _

/-- `h_v - h_t ≤ v - t` for `t ≤ v` (Lemma 6.1, (6.2)). -/
theorem cocycleH_sub_le (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {t v : ℝ} (ht : 0 ≤ t)
    (htv : t ≤ v) (x : X) : cocycleH R g v x ≤ cocycleH R g t x + (v - t) := by
  have hv : 0 ≤ v := ht.trans htv
  have key : cocycleH R g v x - (v - t) ≤ cocycleH R g t x := le_ciInf fun j => by
    have h1 := cocycleH_le_term R hg0 hv x j
    have h2 : (v - t) * g (R.symm^[j] x) ≤ v - t :=
      mul_le_of_le_one_right (sub_nonneg.2 htv) (hg1 _)
    unfold cocycleTerm at h1 ⊢
    nlinarith
  linarith

/-- The recursion `h_t(Rx) = min(t g(Rx), 1 + h_t(x))` (Lemma 6.1, (6.3)). -/
theorem cocycleH_recursion (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    cocycleH R g t (R x) = min (t * g (R x)) (1 + cocycleH R g t x) := by
  apply le_antisymm
  · apply le_min
    · have := cocycleH_le_term R hg0 ht (R x) 0
      rwa [cocycleTerm_zero] at this
    · have : cocycleH R g t (R x) - 1 ≤ cocycleH R g t x := le_ciInf fun k => by
        have := cocycleH_le_term R hg0 ht (R x) (k + 1)
        rw [cocycleTerm_succ_apply] at this
        linarith
      linarith
  · refine le_ciInf fun j => ?_
    cases j with
    | zero => rw [cocycleTerm_zero]; exact min_le_left _ _
    | succ k =>
      rw [cocycleTerm_succ_apply]
      exact (min_le_right _ _).trans (by linarith [cocycleH_le_term R hg0 ht x k])

/-- Increment rule: if `1 + h_t(x) < t g(Rx)` then `h_t(Rx) = h_t(x) + 1`. -/
theorem cocycleH_increment (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 ≤ t) (x : X)
    (hlt : 1 + cocycleH R g t x < t * g (R x)) :
    cocycleH R g t (R x) = cocycleH R g t x + 1 := by
  rw [cocycleH_recursion R hg0 ht x, min_eq_right hlt.le]; ring

/-- Lipschitz dependence on `x`: if every `g ∘ R^{-j}` is `K`-Lipschitz, then `h_t` is
`tK`-Lipschitz; in particular `h_t` is continuous. -/
theorem cocycleH_lipschitz [PseudoMetricSpace X] (hg0 : ∀ x, 0 ≤ g x) {t K : ℝ}
    (ht : 0 ≤ t)
    (hK : ∀ (j : ℕ) (x y : X), |g (R.symm^[j] x) - g (R.symm^[j] y)| ≤ K * dist x y)
    (x y : X) : |cocycleH R g t x - cocycleH R g t y| ≤ t * K * dist x y := by
  have one : ∀ x y : X, cocycleH R g t x ≤ cocycleH R g t y + t * K * dist x y := by
    intro x y
    have : cocycleH R g t x - t * K * dist x y ≤ cocycleH R g t y := le_ciInf fun j => by
      have h1 := cocycleH_le_term R hg0 ht x j
      have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (hK j x y)).2 ht
      unfold cocycleTerm at h1 ⊢
      nlinarith
    linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [one x y]
  · have := one y x
    rw [dist_comm] at this
    linarith

/-! ### Steps of `p_n = h_{√n}` and `q_n = √n - h_{√n}` -/

theorem sqrt_succ_mono (n : ℕ) : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) :=
  Real.sqrt_le_sqrt (by linarith)

/-- `0 ≤ p_{n+1} - p_n ≤ √(n+1) - √n`. -/
theorem p_step (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (n : ℕ) (x : X) :
    0 ≤ cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x - cocycleH R g (Real.sqrt n) x ∧
      cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x - cocycleH R g (Real.sqrt n) x ≤
        Real.sqrt ((n : ℝ) + 1) - Real.sqrt n := by
  have h0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hm := cocycleH_mono R hg0 h0 (sqrt_succ_mono n) x
  have hs := cocycleH_sub_le R hg0 hg1 h0 (sqrt_succ_mono n) x
  constructor <;> linarith

/-- `0 ≤ q_{n+1} - q_n ≤ √(n+1) - √n` for `q_n = √n - h_{√n}`. -/
theorem q_step (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (n : ℕ) (x : X) :
    0 ≤ (Real.sqrt ((n : ℝ) + 1) - cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x) -
        (Real.sqrt n - cocycleH R g (Real.sqrt n) x) ∧
      (Real.sqrt ((n : ℝ) + 1) - cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x) -
          (Real.sqrt n - cocycleH R g (Real.sqrt n) x) ≤
        Real.sqrt ((n : ℝ) + 1) - Real.sqrt n := by
  obtain ⟨h1, h2⟩ := p_step R hg0 hg1 n x
  constructor <;> linarith

end Cocycle

/-! ## 2. Domar hypotheses for logarithmic weights `a_n ≥ 4n` -/

section Domar

theorem sum_range_four_mul (k : ℕ) :
    ∑ j ∈ Finset.range k, (4 * (j : ℝ)) = 2 * k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `Σ_{j<k} a_j ≥ 2k(k-1)` when `a_j ≥ 4j`. -/
theorem sum_logWeight_ge (a : ℕ → ℝ) (ha : ∀ j : ℕ, 4 * (j : ℝ) ≤ a j) (k : ℕ) :
    2 * (k : ℝ) * (k - 1) ≤ ∑ j ∈ Finset.range k, a j := by
  rw [← sum_range_four_mul]
  exact Finset.sum_le_sum fun j _ => ha j

/-- Domar (i): `log w_k = -Σ_{j<k} a_j` is concave on `k ≥ 0` when `a` is monotone. -/
theorem logWeight_concave (a : ℕ → ℝ) (hmono : Monotone a) (k : ℕ) :
    (-(∑ j ∈ Finset.range (k + 2), a j)) - (-(∑ j ∈ Finset.range (k + 1), a j)) ≤
      (-(∑ j ∈ Finset.range (k + 1), a j)) - (-(∑ j ∈ Finset.range k, a j)) := by
  rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k]
  have := hmono (Nat.le_succ k)
  linarith

/-- Domar (ii): `Σ_k w_k^{1/k} < ∞` for `w_k = exp(-Σ_{j<k} a_j)`, `a_j ≥ 4j`. -/
theorem domar_summable (a : ℕ → ℝ) (ha : ∀ j : ℕ, 4 * (j : ℝ) ≤ a j) :
    Summable (fun k : ℕ =>
      (Real.exp (-(∑ j ∈ Finset.range (k + 1), a j))) ^ (1 / ((k : ℝ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos (-2)).le
      (by rw [Real.exp_lt_one_iff]; norm_num))
  rw [← Real.exp_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hS := sum_logWeight_ge a ha (k + 1)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [mul_one_div, div_le_iff₀ hk]
  push_cast at hS
  nlinarith

theorem log_three_lt_four_thirds : Real.log 3 < 4 / 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (1 / 3 : ℝ)
  have h3 : Real.exp (4 / 3) = Real.exp 1 * Real.exp (1 / 3) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos 1]

/-- Domar (iii), quantitative: `log w_k / k² ≤ -4/3 < -log 3` for every `k ≥ 3`. -/
theorem domar_liminf (a : ℕ → ℝ) (ha : ∀ j : ℕ, 4 * (j : ℝ) ≤ a j) (k : ℕ) (hk : 3 ≤ k) :
    (-(∑ j ∈ Finset.range k, a j)) / (k : ℝ) ^ 2 ≤ -4 / 3 ∧ (-4 / 3 : ℝ) < -Real.log 3 := by
  refine ⟨?_, by linarith [log_three_lt_four_thirds]⟩
  have hS := sum_logWeight_ge a ha k
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The concrete logarithmic weights `a_n(x) = 4n + 5 h_{√n}(x)` satisfy `a_n ≥ 4n` and are
monotone in `n`. -/
theorem rotationLogWeight_props {X : Type*} (R : X ≃ X) {g : X → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (x : X) :
    (∀ n : ℕ, 4 * (n : ℝ) ≤ 4 * n + 5 * cocycleH R g (Real.sqrt n) x) ∧
      Monotone (fun n : ℕ => 4 * (n : ℝ) + 5 * cocycleH R g (Real.sqrt n) x) := by
  refine ⟨fun n => by linarith [cocycleH_nonneg R hg0 (Real.sqrt_nonneg (n : ℝ)) x], ?_⟩
  refine monotone_nat_of_le_succ fun n => ?_
  have := (p_step R hg0 hg1 n x).1
  push_cast
  linarith

end Domar

/-! ## 3. Backward-intertwiner telescoping estimates -/

section Intertwiner

theorem sum_sqrt_telescope (a m : ℕ) :
    ∑ j ∈ Finset.range m, (Real.sqrt ((a : ℝ) + j + 1) - Real.sqrt ((a : ℝ) + j)) =
      Real.sqrt ((a : ℝ) + m) - Real.sqrt a := by
  have := Finset.sum_range_sub (fun j : ℕ => Real.sqrt ((a : ℝ) + j)) m
  simpa [add_assoc] using this

/-- The telescoped logarithmic weight sum is bounded uniformly in `m`:
`Σ_{j<m} (-1 + 5(√(a+j+1) - √(a+j))) ≤ a + 25/4`. -/
theorem telescoped_bound (a m : ℕ) :
    ∑ j ∈ Finset.range m,
        (-1 + 5 * (Real.sqrt ((a : ℝ) + j + 1) - Real.sqrt ((a : ℝ) + j))) ≤ a + 25 / 4 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sqrt_telescope]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ a + m by positivity)
  have h0 := Real.sqrt_nonneg (a : ℝ)
  nlinarith [sq_nonneg (Real.sqrt ((a : ℝ) + m) - 5 / 2)]

variable {X : Type*} (R : X ≃ X) {g : X → ℝ}

/-- Positive side, one step: on the region where the increment rule holds,
`log β_{n}(Rx) - log β_{n+1}(x) = 4 + 5(p_{n+1}(x) - p_n(Rx)) ≤ -1 + 5(√(n+1) - √n)`. -/
theorem positive_step_bound (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (n : ℕ) (x : X)
    (hinc : cocycleH R g (Real.sqrt n) (R x) = cocycleH R g (Real.sqrt n) x + 1) :
    4 + 5 * (cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x - cocycleH R g (Real.sqrt n) (R x)) ≤
      -1 + 5 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have := (p_step R hg0 hg1 n x).2
  rw [hinc]
  linarith

/-- Negative side, one step: with `q_n = √n - h_{√n}`,
`4 + 5(q_{n+1}(Rx) - q_n(x)) ≤ -1 + 5(√(n+1) - √n)` on the increment region. -/
theorem negative_step_bound (hg0 : ∀ x, 0 ≤ g x) (n : ℕ) (x : X)
    (hinc : cocycleH R g (Real.sqrt ((n : ℝ) + 1)) (R x) =
      cocycleH R g (Real.sqrt ((n : ℝ) + 1)) x + 1) :
    4 + 5 * ((Real.sqrt ((n : ℝ) + 1) - cocycleH R g (Real.sqrt ((n : ℝ) + 1)) (R x)) -
        (Real.sqrt n - cocycleH R g (Real.sqrt n) x)) ≤
      -1 + 5 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have := cocycleH_mono R hg0 (Real.sqrt_nonneg (n : ℝ)) (sqrt_succ_mono n) x
  rw [hinc]
  linarith

/-- Fiber shifts on coordinates `f : ℤ → ℝ`: `(S_x f)_k = β_{k-1}(x) f_{k-1}`. -/
def fiberS (β : ℤ → X → ℝ) (x : X) (f : ℤ → ℝ) : ℤ → ℝ := fun k => β (k - 1) x * f (k - 1)

/-- Backward fiber shift: `(V_x f)_k = b_{k+1}(x) f_{k+1}`. -/
def fiberV (b : ℤ → X → ℝ) (x : X) (f : ℤ → ℝ) : ℤ → ℝ := fun k => b (k + 1) x * f (k + 1)

/-- The weight recursion `b_{k+1}(x) β_k(x) = b_k(x) β_{k-1}(θx)` gives the fiberwise
intertwining `V_x S_x = S_{θx} V_x`, i.e. `VS = SV` on `L^p(X; ℓ_q)` for every `p, q`. -/
theorem fiber_intertwining (θ : X → X) (β b : ℤ → X → ℝ)
    (hb : ∀ k x, b (k + 1) x * β k x = b k x * β (k - 1) (θ x)) (x : X) (f : ℤ → ℝ) :
    fiberV b x (fiberS β x f) = fiberS β (θ x) (fiberV b x f) := by
  funext k
  simp only [fiberV, fiberS, add_sub_cancel_right, sub_add_cancel]
  linear_combination (f k) * hb k x

end Intertwiner

/-! ## 4. The irrational rotation on the lift `ℝ` -/

section Rotation

/-- Lift of `g(x) = d(x,1)/π` on `𝕋 = ℝ/ℤ`: `g(y) = 2 |y - round y|`. -/
noncomputable def gRot (y : ℝ) : ℝ := 2 * |y - round y|

theorem gRot_nonneg (y : ℝ) : 0 ≤ gRot y := by unfold gRot; positivity

theorem gRot_le_one (y : ℝ) : gRot y ≤ 1 := by
  unfold gRot; linarith [abs_sub_round y]

theorem abs_sub_round_lip (y z : ℝ) : |y - round y| ≤ |y - z| + |z - round z| := by
  calc |y - round y| ≤ |y - (round z : ℝ)| := round_le y (round z)
    _ = |(y - z) + (z - round z)| := by ring_nf
    _ ≤ |y - z| + |z - round z| := abs_add_le _ _

theorem gRot_lipschitz (y z : ℝ) : |gRot y - gRot z| ≤ 2 * dist y z := by
  unfold gRot
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := abs_sub_round_lip y z
  have h2 := abs_sub_round_lip z y
  rw [abs_sub_comm z y] at h2
  constructor <;> linarith

theorem addRight_symm_iterate (α : ℝ) (j : ℕ) (y : ℝ) :
    (Equiv.addRight α).symm^[j] y = y - j * α := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp; ring

theorem gRot_iterate_lipschitz (α : ℝ) (j : ℕ) (y z : ℝ) :
    |gRot ((Equiv.addRight α).symm^[j] y) - gRot ((Equiv.addRight α).symm^[j] z)| ≤
      2 * dist y z := by
  rw [addRight_symm_iterate, addRight_symm_iterate]
  have := gRot_lipschitz (y - j * α) (z - j * α)
  rwa [Real.dist_eq, show y - j * α - (z - j * α) = y - z by ring, ← Real.dist_eq] at this

/-- Continuity of `h_t` for the rotation: `h_t` is `2t`-Lipschitz. -/
theorem rotation_h_lipschitz (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (y z : ℝ) :
    |cocycleH (Equiv.addRight α) gRot t y - cocycleH (Equiv.addRight α) gRot t z| ≤
      t * 2 * dist y z :=
  cocycleH_lipschitz (Equiv.addRight α) gRot_nonneg ht (gRot_iterate_lipschitz α) y z

theorem floor_div_approx {δ u : ℝ} (hδ : 0 < δ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ u - (⌊u / δ⌋₊ : ℝ) * δ ∧ u - (⌊u / δ⌋₊ : ℝ) * δ < δ ∧
      (⌊u / δ⌋₊ : ℝ) ≤ 1 / δ := by
  have hq : 0 ≤ u / δ := div_nonneg hu0 hδ.le
  have h1 := Nat.floor_le hq
  have h2 := Nat.lt_floor_add_one (u / δ)
  rw [le_div_iff₀ hδ] at h1
  rw [div_lt_iff₀ hδ] at h2
  refine ⟨by linarith, by nlinarith, ?_⟩
  calc (⌊u / δ⌋₊ : ℝ) ≤ u / δ := Nat.floor_le hq
    _ ≤ 1 / δ := div_le_div_of_nonneg_right hu1.le hδ.le

/-- Uniform estimate (Lemma 6.1, (6.5)): for irrational `α` and every `ε > 0` there is
`J` with `h_t(y) ≤ J + ε t` for all `y` and `t ≥ 0`. -/
theorem rotation_uniform {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ,
      cocycleH (Equiv.addRight α) gRot t y ≤ J + ε * t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨p, k, hk0, hkN, hpk⟩ := Real.exists_int_int_abs_mul_sub_le α hNpos
  set d : ℝ := (k : ℝ) * α - p with hd
  have hd0 : d ≠ 0 := by
    have hirr : Irrational ((k : ℝ) * α - p) := (hα.intCast_mul hk0.ne').sub_intCast p
    exact hirr.ne_zero
  set δ := |d| with hδdef
  have hδ : 0 < δ := abs_pos.2 hd0
  have hδε : 2 * δ < ε := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : δ ≤ 1 / ((N : ℝ) + 1) := hpk
    have h2 : 2 / ε < (N : ℝ) + 1 := by linarith
    have h3 : 2 < ε * ((N : ℝ) + 1) := by
      rw [div_lt_iff₀ hε] at h2; linarith [mul_comm ε ((N : ℝ) + 1)]
    rw [le_div_iff₀ hN1] at h1
    nlinarith
  refine ⟨k.toNat * ⌈1 / δ⌉₊, fun t ht y => ?_⟩
  have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg hk0.le]
    exact_mod_cast this
  -- find `l ≤ ⌈1/δ⌉` and an integer `m` with `|y - l k α - m| < δ`
  obtain ⟨l, hlL, m, hm⟩ : ∃ l : ℕ, (l : ℝ) ≤ 1 / δ ∧ ∃ m : ℤ,
      |y - (l : ℝ) * ((k : ℝ) * α) - m| < δ := by
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · obtain ⟨a1, a2, a3⟩ := floor_div_approx hδ (Int.fract_nonneg (-y)) (Int.fract_lt_one (-y))
      refine ⟨⌊Int.fract (-y) / δ⌋₊, a3, -⌊-y⌋ - (⌊Int.fract (-y) / δ⌋₊ : ℤ) * p, ?_⟩
      have hδd : δ = -d := abs_of_neg hneg
      have hfr := Int.floor_add_fract (-y)
      have : y - (⌊Int.fract (-y) / δ⌋₊ : ℝ) * ((k : ℝ) * α) -
          ((-⌊-y⌋ - (⌊Int.fract (-y) / δ⌋₊ : ℤ) * p : ℤ) : ℝ) =
          -(Int.fract (-y) - (⌊Int.fract (-y) / δ⌋₊ : ℝ) * δ) := by
        rw [hδd, hd]; push_cast; linarith
      rw [this, abs_neg, abs_of_nonneg a1]; exact a2
    · obtain ⟨a1, a2, a3⟩ := floor_div_approx hδ (Int.fract_nonneg y) (Int.fract_lt_one y)
      refine ⟨⌊Int.fract y / δ⌋₊, a3, ⌊y⌋ - (⌊Int.fract y / δ⌋₊ : ℤ) * p, ?_⟩
      have hδd : δ = d := abs_of_pos hpos
      have hfr := Int.floor_add_fract y
      have : y - (⌊Int.fract y / δ⌋₊ : ℝ) * ((k : ℝ) * α) -
          ((⌊y⌋ - (⌊Int.fract y / δ⌋₊ : ℤ) * p : ℤ) : ℝ) =
          Int.fract y - (⌊Int.fract y / δ⌋₊ : ℝ) * δ := by
        rw [hδd, hd]; push_cast; linarith
      rw [this, abs_of_nonneg a1]; exact a2
  have hle := cocycleH_le_term (Equiv.addRight α) gRot_nonneg ht y (l * k.toNat)
  unfold cocycleTerm at hle
  rw [addRight_symm_iterate] at hle
  have hg : gRot (y - ((l * k.toNat : ℕ) : ℝ) * α) ≤ ε := by
    unfold gRot
    have hr := round_le (y - ((l * k.toNat : ℕ) : ℝ) * α) m
    have heq : y - ((l * k.toNat : ℕ) : ℝ) * α = y - (l : ℝ) * ((k : ℝ) * α) := by
      push_cast; rw [hkcast]; ring
    rw [heq] at hr ⊢
    linarith
  have hlL' : ((l * k.toNat : ℕ) : ℝ) ≤ ((k.toNat * ⌈1 / δ⌉₊ : ℕ) : ℝ) := by
    have h1 : (l : ℝ) ≤ (⌈1 / δ⌉₊ : ℝ) := hlL.trans (Nat.le_ceil _)
    have h2 : (0 : ℝ) ≤ (k.toNat : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have := mul_le_mul_of_nonneg_left hg ht
  linarith

/-- `‖h_t‖_∞ / t → 0`: for every `ε > 0`, `h_t ≤ ε t` uniformly once `t` is large. -/
theorem rotation_sup_div_tendsto_zero {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y : ℝ, cocycleH (Equiv.addRight α) gRot t y ≤ ε * t := by
  obtain ⟨J, hJ⟩ := rotation_uniform hα (half_pos hε)
  refine ⟨2 * J / ε + 1, fun t ht y => ?_⟩
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hT : 0 ≤ 2 * J / ε := by positivity
  have ht0 : 0 ≤ t := by linarith
  have h1 := hJ t ht0 y
  have h2 : 2 * (J : ℝ) < ε * t := by
    have : 2 * (J : ℝ) / ε < t := by linarith
    rw [div_lt_iff₀ hε] at this; linarith [mul_comm ε t]
  linarith

/-- Eventual increment (Lemma 6.1, (6.4)): on `{y : g(y+α) ≥ c}`, `c > 0`,
`h_t(y + α) = h_t(y) + 1` for all large `t`. -/
theorem rotation_eventual_increment {α : ℝ} (hα : Irrational α) {c : ℝ} (hc : 0 < c) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y : ℝ, c ≤ gRot (y + α) →
      cocycleH (Equiv.addRight α) gRot t (y + α) =
        cocycleH (Equiv.addRight α) gRot t y + 1 := by
  obtain ⟨J, hJ⟩ := rotation_uniform hα (half_pos hc)
  refine ⟨2 * (J + 1) / c + 1, fun t ht y hy => ?_⟩
  have hT : 0 ≤ 2 * ((J : ℝ) + 1) / c := by positivity
  have ht0 : 0 ≤ t := by linarith
  have h1 := hJ t ht0 y
  have h2 : 2 * ((J : ℝ) + 1) < c * t := by
    have : 2 * ((J : ℝ) + 1) / c < t := by linarith
    rw [div_lt_iff₀ hc] at this; linarith [mul_comm c t]
  have h3 : c * t ≤ t * gRot (y + α) := by nlinarith
  have := cocycleH_increment (Equiv.addRight α) gRot_nonneg ht0 y
    (by simp only [Equiv.coe_addRight]; linarith)
  simpa using this

end Rotation

/-! ## 5. Fibers: standard tails, the shift step, and the ergodic dichotomy -/

section Fibers

/-- Standard tail subspace `K_c = {f : f_j = 0 for j < c}` of `ℤ → 𝕜`. -/
def tailSubmodule (𝕜 : Type*) [Field 𝕜] (c : ℤ) : Submodule 𝕜 (ℤ → 𝕜) where
  carrier := {f | ∀ j < c, f j = 0}
  add_mem' := by intro f g hf hg j hj; simp [hf j hj, hg j hj]
  zero_mem' := by intro j _; rfl
  smul_mem' := by intro a f hf j hj; simp [hf j hj]

/-- `e_c ∈ K_{c'} ↔ c' ≤ c`. -/
theorem single_mem_tail_iff (𝕜 : Type*) [Field 𝕜] (c c' : ℤ) :
    (Pi.single c (1 : 𝕜) : ℤ → 𝕜) ∈ tailSubmodule 𝕜 c' ↔ c' ≤ c := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := h c hlt
    simp at this
  · intro h j hj
    have : j ≠ c := by omega
    simp [this]

/-- Monotonicity of the tail-index sets: `e_c ∈ K_{c'} ⇒ e_{c+1} ∈ K_{c'}`. -/
theorem single_mem_tail_succ (𝕜 : Type*) [Field 𝕜] (c c' : ℤ)
    (h : (Pi.single c (1 : 𝕜) : ℤ → 𝕜) ∈ tailSubmodule 𝕜 c') :
    (Pi.single (c + 1) (1 : 𝕜) : ℤ → 𝕜) ∈ tailSubmodule 𝕜 c' := by
  rw [single_mem_tail_iff] at h ⊢; omega

/-- Fiber step: if `V_x M_x ⊆ M_{θx}` and `V_x e_c = b e_{c-1}` with `b ≠ 0`,
then `e_c ∈ M_x ⇒ e_{c-1} ∈ M_{θx}` (no orthogonality is used). -/
theorem fiber_shift_step {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (M N : Submodule 𝕜 W) (V : W →ₗ[𝕜] W) (hV : ∀ v ∈ M, V v ∈ N) (e : ℤ → W) (b : 𝕜)
    (hb : b ≠ 0) (c : ℤ) (hVe : V (e c) = b • e (c - 1)) (hc : e c ∈ M) : e (c - 1) ∈ N := by
  have := hV _ hc
  rw [hVe] at this
  exact (N.smul_mem_iff hb).1 this

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {θ : X → X}

/-- Ergodic dichotomy: if `E_c ⊆ E_{c+1}` and `E_c ⊆ θ⁻¹ E_{c-1}` for all `c ∈ ℤ`, with
`θ` ergodic for a finite measure, then either every `E_c` is null or every `E_c` is
conull. -/
theorem ergodic_tail_dichotomy (hθ : Ergodic θ μ) (E : ℤ → Set X)
    (hE : ∀ c, NullMeasurableSet (E c) μ) (hmono : ∀ c, E c ⊆ E (c + 1))
    (hshift : ∀ c, E c ⊆ θ ⁻¹' E (c - 1)) :
    (∀ c, E c =ᵐ[μ] (∅ : Set X)) ∨ (∀ c, E c =ᵐ[μ] (univ : Set X)) := by
  have hpre : ∀ c, E c ⊆ θ ⁻¹' E c := fun c x hx => by
    have := hmono (c - 1) (hshift c hx)
    simpa using this
  have hdi : ∀ c, E c =ᵐ[μ] (∅ : Set X) ∨ E c =ᵐ[μ] (univ : Set X) := fun c =>
    hθ.ae_empty_or_univ_of_ae_le_preimage (hE c) (Eventually.of_forall fun x (hx : x ∈ E c) => hpre c hx)
  have heq : ∀ c, μ (E c) = μ (E (c - 1)) := fun c => by
    apply le_antisymm
    · calc μ (E c) ≤ μ (θ ⁻¹' E (c - 1)) := measure_mono (hshift c)
        _ = μ (E (c - 1)) := hθ.toMeasurePreserving.measure_preimage (hE _)
    · have := hmono (c - 1)
      simp only [sub_add_cancel] at this
      exact measure_mono this
  have hall : ∀ c, μ (E c) = μ (E 0) := by
    intro c
    induction c using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [heq (n + 1)]; simpa using ih
    | pred n ih => rw [← ih, heq (-n)]
  rcases hdi 0 with h0 | h0
  · left
    intro c
    rw [ae_eq_empty, hall c, ← ae_eq_empty]; exact h0
  · right
    intro c
    rcases hdi c with hc | hc
    · have hz : μ (E c) = 0 := ae_eq_empty.1 hc
      have hu : μ (E 0) = μ univ := measure_congr h0
      rw [ae_eq_univ]
      refine le_antisymm ?_ zero_le
      calc μ (E c)ᶜ ≤ μ univ := measure_mono (subset_univ _)
        _ = 0 := by rw [← hu, ← hall c, hz]
    · exact hc

/-- Conclusion in terms of the fiber family: either `M_x = {0}` a.e.
(`μ(⋃_c E_c) = 0`) or `M_x = ℓ_q` a.e. (`μ((⋂_c E_c)ᶜ) = 0`). -/
theorem hyperinvariant_fiber_dichotomy (hθ : Ergodic θ μ) (E : ℤ → Set X)
    (hE : ∀ c, NullMeasurableSet (E c) μ) (hmono : ∀ c, E c ⊆ E (c + 1))
    (hshift : ∀ c, E c ⊆ θ ⁻¹' E (c - 1)) :
    μ (⋃ c, E c) = 0 ∨ μ (⋂ c, E c)ᶜ = 0 := by
  rcases ergodic_tail_dichotomy hθ E hE hmono hshift with h | h
  · left
    exact measure_iUnion_null fun c => ae_eq_empty.1 (h c)
  · right
    rw [compl_iInter]
    exact measure_iUnion_null fun c => ae_eq_univ.1 (h c)

end Fibers

end OperatorTheoryNotes.IrrationalRotationHyperinvariant
