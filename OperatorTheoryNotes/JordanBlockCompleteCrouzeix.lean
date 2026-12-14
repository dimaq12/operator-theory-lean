import Mathlib
import OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

/-!
# Jordan blocks: numerical radius and the complete Crouzeix bound with constant `2`

Let `J_n` be the `n × n` nilpotent Jordan block (the truncated shift `e_j ↦ e_{j+1}`) on
`ℂⁿ` with the Euclidean norm.

## Part 1. Numerical radius (Haagerup–de la Harpe)

* `two_mul_sum_mul_succ_le`: for real `a_0, …, a_{n-1}`,
  `∑_{j<n-1} a_j a_{j+1} ≤ cos (π / (n + 1)) ∑_{j<n} a_j²`. The proof is the weighted
  sum of squares `∑_j (s_{j+1} a_j - s_j a_{j+1})² / (s_j s_{j+1}) ≥ 0` with
  `s_j = sin ((j + 1) π / (n + 1)) > 0`; the boundary terms vanish because `sin 0 = sin π = 0`,
  and the interior coefficients collapse by `s_{j-1} + s_{j+1} = 2 cos (π / (n + 1)) s_j`.
* `sum_chebSin_mul_succ`: equality for `a_j = s_j`.
* `numRadius_jordanBlock`: `w(J_n) = cos (π / (n + 1))` for every `n ≥ 1`.

## Part 2. The diagonal similarity constant

* `half_le_cos_pow`: `cos (π / (n + 1)) ^ (n - 1) ≥ 1 / 2` for every `n ≥ 1`, with equality for
  `n = 2, 3` (`cos_pi_div_three_pow_one`, `cos_pi_div_four_sq`) and strict inequality for
  `n ≥ 4` (`half_lt_cos_pow`).

With `c = cos (π / (n + 1))` and `D = diag (1, c, …, c^{n-1})` one has `D J_n D⁻¹ = c J_n` and
`‖D‖ ‖D⁻¹‖ = c^{-(n-1)} ≤ 2`.

## Part 3. Complete Crouzeix bound

For a complex inner product space `V` and coefficients `A_0, …, A_{D-1} ∈ L(V)`, put
`F(z) = ∑_m z^m A_m`. Then `F(J_n) = ∑_m A_m ⊗ J_n^m` acts on `V ⊗ ℂⁿ = Vⁿ` by
`(F(J_n) x)_i = ∑_{m + j = i} A_m x_j` (`jordanApply`). Taking `V = ℂ^k` gives every
`k × k` matrix polynomial `F ∈ M_k(ℂ[z])`.

* `sum_norm_sq_jordanApply_le` (matrix von Neumann inequality for `J_n`): if `‖F(z)‖ ≤ M` on
  `|z| = 1`, then `‖F(J_n) x‖ ≤ M ‖x‖`. Proof: discrete Parseval on the `N`-th roots of
  unity, `N > n + D`, applied to `F(z) X(z)` with `X(z) = ∑_j z^j x_j`; no dilation theory.
* `sum_norm_sq_jordanApply_le_of_radius`: rescaled version on `|z| = c`, with the factor
  `c^{n-1}` coming from the diagonal similarity.
* `sum_norm_sq_jordanApply_le_two_mul`: for `n ≥ 2`, if `‖F(z)‖ ≤ M` on `|z| = w(J_n)`, then
  `‖F(J_n) x‖ ≤ 2 M ‖x‖`. This is the complete (all matrix levels `k`) Crouzeix inequality
  with constant `2` for `J_n`.
* `norm_aeval_jordanBlock_le_two_mul`: the scalar case stated for the operator `J_n` itself,
  `‖p(J_n)‖ ≤ 2 sup_{|z| ≤ w(J_n)} |p(z)|`.

Since `W(J_n)` is the closed disc of radius `w(J_n)` (rotation invariance), the last two items
are Crouzeix's inequality for Jordan blocks. These facts are known: the numerical radius is due
to Haagerup and de la Harpe (1992), and more generally, for any operator `T`, the disc
`|z| ≤ w(T)` is a complete `2`-spectral set (Okubo–Ando, 1975, via `w(T) ≤ 1 ⇒` `T` is similar
to a contraction with similarity constant `≤ 2`). The contribution here is a self-contained
formalization with the explicit diagonal similarity.
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes.JordanBlockCompleteCrouzeix

open scoped InnerProductSpace ComplexConjugate Real
open Complex Finset
open OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

/-! ### Part 1: the Chebyshev weights -/

section Chebyshev

/-- The weights `k ↦ sin (k θ)`. -/
noncomputable def chebSin (θ : ℝ) (k : ℕ) : ℝ := Real.sin (k * θ)

theorem chebSin_zero (θ : ℝ) : chebSin θ 0 = 0 := by simp [chebSin]

/-- Three-term recurrence `sin (k θ) + sin ((k + 2) θ) = 2 cos θ sin ((k + 1) θ)`. -/
theorem chebSin_add_chebSin (θ : ℝ) (k : ℕ) :
    chebSin θ k + chebSin θ (k + 2) = 2 * Real.cos θ * chebSin θ (k + 1) := by
  simp only [chebSin, Real.sin_add_sin]
  push_cast
  have h1 : ((k : ℝ) * θ + (k + 2) * θ) / 2 = (k + 1) * θ := by ring
  have h2 : ((k : ℝ) * θ - (k + 2) * θ) / 2 = -θ := by ring
  rw [h1, h2, Real.cos_neg]
  ring

theorem chebSin_pos {m k : ℕ} (hk : k < m + 1) : 0 < chebSin (π / (m + 2)) (k + 1) := by
  unfold chebSin
  have hk' : (k : ℝ) + 1 < m + 2 := by exact_mod_cast (by omega : k + 1 < m + 2)
  apply Real.sin_pos_of_pos_of_lt_pi
  · push_cast; positivity
  · push_cast
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem chebSin_end (m : ℕ) : chebSin (π / (m + 2)) (m + 2) = 0 := by
  unfold chebSin
  have : (((m + 2 : ℕ) : ℝ)) * (π / ((m : ℝ) + 2)) = π := by
    push_cast; field_simp
  rw [this, Real.sin_pi]

/-- **Weighted sum of squares.** For real `a_0, …, a_m`,
`2 ∑_{j<m} a_j a_{j+1} ≤ 2 cos (π / (m + 2)) ∑_{j ≤ m} a_j²`. -/
theorem two_mul_sum_mul_succ_le (m : ℕ) (a : ℕ → ℝ) :
    2 * ∑ j ∈ range m, a j * a (j + 1)
      ≤ 2 * Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 1), a j ^ 2 := by
  set θ := π / ((m : ℝ) + 2) with hθ
  set S := chebSin θ with hSdef
  have hpos : ∀ k, k < m + 1 → 0 < S (k + 1) := fun k hk => chebSin_pos hk
  have hS0 : S 0 = 0 := chebSin_zero θ
  have hend : S (m + 2) = 0 := chebSin_end m
  have hterm : ∀ j ∈ range m, 2 * (a j * a (j + 1))
      ≤ S (j + 2) / S (j + 1) * a j ^ 2 + S (j + 1) / S (j + 2) * a (j + 1) ^ 2 := by
    intro j hj
    have hj' := mem_range.mp hj
    have hp := hpos j (by omega)
    have hq := hpos (j + 1) (by omega)
    have key : S (j + 2) / S (j + 1) * a j ^ 2 + S (j + 1) / S (j + 2) * a (j + 1) ^ 2
        - 2 * (a j * a (j + 1))
        = (S (j + 2) * a j - S (j + 1) * a (j + 1)) ^ 2 / (S (j + 1) * S (j + 2)) := by
      field_simp
      ring
    have : 0 ≤ (S (j + 2) * a j - S (j + 1) * a (j + 1)) ^ 2 / (S (j + 1) * S (j + 2)) := by
      positivity
    linarith
  have h1 : ∑ j ∈ range m, S (j + 2) / S (j + 1) * a j ^ 2
      = ∑ j ∈ range (m + 1), S (j + 2) / S (j + 1) * a j ^ 2 := by
    rw [sum_range_succ, hend, zero_div, zero_mul, add_zero]
  have h2 : ∑ j ∈ range m, S (j + 1) / S (j + 2) * a (j + 1) ^ 2
      = ∑ j ∈ range (m + 1), S j / S (j + 1) * a j ^ 2 := by
    rw [sum_range_succ', hS0, zero_div, zero_mul, add_zero]
  calc 2 * ∑ j ∈ range m, a j * a (j + 1) = ∑ j ∈ range m, 2 * (a j * a (j + 1)) := by
        rw [mul_sum]
    _ ≤ ∑ j ∈ range m, (S (j + 2) / S (j + 1) * a j ^ 2
          + S (j + 1) / S (j + 2) * a (j + 1) ^ 2) := sum_le_sum hterm
    _ = ∑ j ∈ range (m + 1), (S (j + 2) / S (j + 1) * a j ^ 2 + S j / S (j + 1) * a j ^ 2) := by
        rw [sum_add_distrib, h1, h2, ← sum_add_distrib]
    _ = ∑ j ∈ range (m + 1), 2 * Real.cos θ * a j ^ 2 := by
        apply sum_congr rfl
        intro j hj
        have hp := hpos j (mem_range.mp hj)
        have hr := chebSin_add_chebSin θ j
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hp.ne']
        linear_combination (a j ^ 2) * hr
    _ = 2 * Real.cos θ * ∑ j ∈ range (m + 1), a j ^ 2 := by rw [mul_sum]

/-- **Equality case.** `∑_{j<m} s_j s_{j+1} = cos (π / (m + 2)) ∑_{j ≤ m} s_j²` for
`s_j = sin ((j + 1) π / (m + 2))`. -/
theorem sum_chebSin_mul_succ (m : ℕ) :
    ∑ j ∈ range m, chebSin (π / (m + 2)) (j + 1) * chebSin (π / (m + 2)) (j + 2)
      = Real.cos (π / (m + 2)) * ∑ j ∈ range (m + 1), chebSin (π / (m + 2)) (j + 1) ^ 2 := by
  set θ := π / ((m : ℝ) + 2) with hθ
  set S := chebSin θ with hSdef
  have hS0 : S 0 = 0 := chebSin_zero θ
  have hend : S (m + 2) = 0 := chebSin_end m
  have hA : ∑ j ∈ range (m + 1), S (j + 1) * S (j + 2) = ∑ j ∈ range m, S (j + 1) * S (j + 2) := by
    rw [sum_range_succ, hend, mul_zero, add_zero]
  have hB : ∑ j ∈ range (m + 1), S j * S (j + 1) = ∑ j ∈ range m, S (j + 1) * S (j + 2) := by
    rw [sum_range_succ', hS0, zero_mul, add_zero]
  have hC : ∑ j ∈ range (m + 1), (S j * S (j + 1) + S (j + 1) * S (j + 2))
      = ∑ j ∈ range (m + 1), 2 * Real.cos θ * S (j + 1) ^ 2 := by
    apply sum_congr rfl
    intro j _
    have hr := chebSin_add_chebSin θ j
    linear_combination S (j + 1) * hr
  rw [sum_add_distrib, hA, hB, ← mul_sum] at hC
  linarith

end Chebyshev

/-! ### Part 2: `cos (π / (n + 1)) ^ (n - 1) ≥ 1 / 2` -/

section CosPow

theorem one_sub_le_cos_pi_div (m : ℕ) :
    1 - π ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) ≤ Real.cos (π / (m + 2)) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := π / ((m : ℝ) + 2))
  have e : (π / ((m : ℝ) + 2)) ^ 2 / 2 = π ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) := by
    field_simp
  linarith

theorem cos_pi_div_three_pow_one : Real.cos (π / 3) ^ 1 = 1 / 2 := by
  rw [pow_one, Real.cos_pi_div_three]

theorem cos_pi_div_four_sq : Real.cos (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `cos (π / (m + 2)) ^ m > 1 / 2` for `m ≥ 3`, i.e. `cos (π / (n + 1)) ^ (n - 1) > 1 / 2` for
`n ≥ 4`. -/
theorem half_lt_cos_pow {m : ℕ} (hm : 3 ≤ m) : 1 / 2 < Real.cos (π / (m + 2)) ^ m := by
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hπ0 : 0 < π := Real.pi_pos
  have hπ2 : π ^ 2 < 9.93 := by nlinarith
  have hc := one_sub_le_cos_pi_div m
  rcases le_or_gt m 5 with h5 | h6
  · have key : ∀ b : ℝ, 0 ≤ b → b ≤ 1 - π ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) → 1 / 2 < b ^ m →
        1 / 2 < Real.cos (π / (m + 2)) ^ m := fun b hb hb' hbm =>
      hbm.trans_le (pow_le_pow_left₀ hb (hb'.trans hc) m)
    interval_cases m
    · refine key 0.8 (by norm_num) ?_ (by norm_num)
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      push_cast; nlinarith
    · refine key 0.86 (by norm_num) ?_ (by norm_num)
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      push_cast; nlinarith
    · refine key 0.89 (by norm_num) ?_ (by norm_num)
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      push_cast; nlinarith
  · have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast h6
    set t := π ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) with ht
    have hmt : (m : ℝ) * t < 1 / 2 := by
      have e : (m : ℝ) * t = m * π ^ 2 / (2 * ((m : ℝ) + 2) ^ 2) := by rw [ht]; ring
      rw [e, div_lt_iff₀ (by positivity)]
      nlinarith
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_iff₀ (by positivity)]
      nlinarith
    have hb := one_add_mul_le_pow (a := -t) (by linarith) m
    calc (1 : ℝ) / 2 < 1 + m * (-t) := by linarith
      _ ≤ (1 + -t) ^ m := hb
      _ ≤ Real.cos (π / (m + 2)) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m

/-- `cos (π / (m + 2)) ^ m ≥ 1 / 2` for every `m`, i.e. `cos (π / (n + 1)) ^ (n - 1) ≥ 1 / 2` for
every `n ≥ 1`. -/
theorem half_le_cos_pow (m : ℕ) : 1 / 2 ≤ Real.cos (π / (m + 2)) ^ m := by
  rcases le_or_gt 3 m with h3 | h3
  · exact (half_lt_cos_pow h3).le
  · interval_cases m
    · norm_num
    · norm_num [cos_pi_div_three_pow_one]
    · rw [show ((2 : ℕ) : ℝ) + 2 = 4 by norm_num, cos_pi_div_four_sq]

end CosPow

/-! ### Part 3a: matrix von Neumann inequality for the truncated shift -/

section VonNeumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Coordinates of `F(J_n) x` for `F(z) = ∑_{m<D} z^m A_m` and `x = (x_0, …, x_{n-1}) ∈ Vⁿ`:
`(F(J_n) x)_i = ∑_{m + j = i} A_m x_j` (this is `∑_m A_m ⊗ J_n^m`, since
`J_n^m e_j = e_{j+m}` for `j + m < n` and `0` otherwise; only `i < n` is relevant). -/
noncomputable def jordanApply (A : ℕ → V →L[ℂ] V) (D n : ℕ) (x : ℕ → V) (i : ℕ) : V :=
  ∑ m ∈ range D, ∑ j ∈ range n, if m + j = i then A m (x j) else 0

theorem sum_pow_smul_jordanApply (A : ℕ → V →L[ℂ] V) (D n : ℕ) (x : ℕ → V) (z : ℂ) :
    ∑ i ∈ range (D + n), z ^ i • jordanApply A D n x i
      = (∑ m ∈ range D, z ^ m • A m) (∑ j ∈ range n, z ^ j • x j) := by
  have L : ∑ i ∈ range (D + n), z ^ i • jordanApply A D n x i
      = ∑ m ∈ range D, ∑ j ∈ range n, z ^ (m + j) • A m (x j) := by
    unfold jordanApply
    simp only [smul_sum, smul_ite, smul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_ite_eq]
    have : m + j ∈ range (D + n) := by
      rw [mem_range]; have := mem_range.mp hm; have := mem_range.mp hj; omega
    rw [ite_eq_left this]
  rw [L, sum_comm]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
    map_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_smul, pow_add, mul_comm]

/-- **Matrix von Neumann inequality for `J_n`.** If `‖∑_{m<D} z^m A_m‖ ≤ M` on the unit circle,
then `∑_{i<n} ‖(F(J_n) x)_i‖² ≤ M² ∑_{j<n} ‖x_j‖²`. -/
theorem sum_norm_sq_jordanApply_le (A : ℕ → V →L[ℂ] V) {D n : ℕ} {M : ℝ}
    (hF : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ m ∈ range D, z ^ m • A m‖ ≤ M) (x : ℕ → V) :
    ∑ i ∈ range n, ‖jordanApply A D n x i‖ ^ 2 ≤ M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  set N := D + n + 1 with hN
  have hN0 : N ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp N hN0
  set ζ := Complex.exp (2 * Real.pi * I / N)
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0
  have hP1 := sum_norm_sq_sum_pow_smul hζ h1 (D := D + n) (by omega) 1 (jordanApply A D n x)
  have hP2 := sum_norm_sq_sum_pow_smul hζ h1 (D := n) (by omega) 1 x
  simp only [Complex.ofReal_one, one_mul, one_pow] at hP1 hP2
  have hpt : ∀ l ∈ range N, ‖∑ i ∈ range (D + n), (ζ ^ l) ^ i • jordanApply A D n x i‖ ^ 2
      ≤ M ^ 2 * ‖∑ j ∈ range n, (ζ ^ l) ^ j • x j‖ ^ 2 := by
    intro l _
    rw [sum_pow_smul_jordanApply]
    have hz : ‖ζ ^ l‖ = 1 := by rw [norm_pow, h1, one_pow]
    have := ((∑ m ∈ range D, (ζ ^ l) ^ m • A m).le_opNorm (∑ j ∈ range n, (ζ ^ l) ^ j • x j)).trans
      (mul_le_mul_of_nonneg_right (hF _ hz) (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hsum := sum_le_sum hpt
  rw [hP1, ← mul_sum, hP2] at hsum
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hbig : ∑ i ∈ range (D + n), ‖jordanApply A D n x i‖ ^ 2 ≤ M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
    have h2 : (N : ℝ) * ∑ i ∈ range (D + n), ‖jordanApply A D n x i‖ ^ 2
        ≤ N * (M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left h2 hNpos
  refine le_trans ?_ hbig
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; rw [mem_range] at hi ⊢; omega
  · intro i _ _; positivity

/-- **Rescaled von Neumann inequality.** If `0 < c ≤ 1` and `‖∑_{m<D} z^m A_m‖ ≤ M` on `|z| = c`,
then `c^{2(n-1)} ∑_{i<n} ‖(F(J_n) x)_i‖² ≤ M² ∑_{j<n} ‖x_j‖²`. The factor `c^{n-1}` is the
similarity constant of `D = diag (1, c, …, c^{n-1})`, which satisfies `D J_n D⁻¹ = c J_n`. -/
theorem sum_norm_sq_jordanApply_le_of_radius (A : ℕ → V →L[ℂ] V) {D n : ℕ} {c M : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hF : ∀ z : ℂ, ‖z‖ = c → ‖∑ m ∈ range D, z ^ m • A m‖ ≤ M) (x : ℕ → V) :
    c ^ (2 * (n - 1)) * ∑ i ∈ range n, ‖jordanApply A D n x i‖ ^ 2
      ≤ M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  set B : ℕ → V →L[ℂ] V := fun m => ((c : ℂ) ^ m) • A m with hB
  set u : ℕ → V := fun j => ((c : ℂ) ^ j) • x j with hu
  have hFB : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ m ∈ range D, z ^ m • B m‖ ≤ M := by
    intro z hz
    have e : ∑ m ∈ range D, z ^ m • B m = ∑ m ∈ range D, ((c : ℂ) * z) ^ m • A m := by
      refine sum_congr rfl fun m _ => ?_
      simp only [hB, smul_smul, mul_pow, mul_comm]
    rw [e]
    apply hF
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hvN := sum_norm_sq_jordanApply_le B hFB u (n := n)
  have hscale : ∀ i, jordanApply B D n u i = ((c : ℂ) ^ i) • jordanApply A D n x i := by
    intro i
    unfold jordanApply
    simp only [smul_sum, smul_ite, smul_zero]
    refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp only [hB, hu, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
      rw [← h, pow_add, mul_comm]
    · rfl
  have hnc : ∀ k : ℕ, ‖((c : ℂ) ^ k)‖ = c ^ k := by
    intro k; rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hL : c ^ (2 * (n - 1)) * ∑ i ∈ range n, ‖jordanApply A D n x i‖ ^ 2
      ≤ ∑ i ∈ range n, ‖jordanApply B D n u i‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [hscale, norm_smul, hnc, mul_pow, ← pow_mul, mul_comm i 2]
    have hi' : 2 * i ≤ 2 * (n - 1) := by have := mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0.le hc1 hi') (by positivity)
  have hR : ∑ j ∈ range n, ‖u j‖ ^ 2 ≤ ∑ j ∈ range n, ‖x j‖ ^ 2 := by
    apply sum_le_sum
    intro j _
    simp only [hu]
    rw [norm_smul, hnc, mul_pow]
    have : (c ^ j) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hc0.le hc1)
    have h0 : 0 ≤ ‖x j‖ ^ 2 := by positivity
    nlinarith
  calc _ ≤ _ := hL
    _ ≤ _ := hvN
    _ ≤ M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by gcongr

end VonNeumann

/-! ### Part 1b: the Jordan block as an operator on `ℂⁿ` -/

section JordanBlock

open WithLp

/-- Zero extension of `x ∈ ℂⁿ` to a sequence. -/
noncomputable def toSeq {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (k : ℕ) : ℂ :=
  if h : k < n then x ⟨k, h⟩ else 0

theorem toSeq_coe {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) : toSeq x i = x i := by
  simp [toSeq]

theorem toSeq_add {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    toSeq (x + y) k = toSeq x k + toSeq y k := by
  unfold toSeq; split_ifs <;> simp

theorem toSeq_smul {n : ℕ} (a : ℂ) (x : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    toSeq (a • x) k = a * toSeq x k := by
  unfold toSeq; split_ifs <;> simp

/-- The truncated shift `(J x)_i = x_{i-1}` (`(J x)_0 = 0`) as a linear map on `ℂⁿ`. -/
noncomputable def jordanBlockLin (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := toLp 2 fun i => if (i : ℕ) = 0 then 0 else toSeq x (i - 1)
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, toSeq_add]; split_ifs <;> simp
  map_smul' a x := by
    ext i; simp only [PiLp.smul_apply, toSeq_smul, RingHom.id_apply,
      smul_eq_mul]; split_ifs <;> simp

/-- The `n × n` nilpotent Jordan block `J_n` on `ℂⁿ` (Euclidean norm). -/
noncomputable def jordanBlock (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap (jordanBlockLin n)

theorem jordanBlock_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    jordanBlock n x i = if (i : ℕ) = 0 then 0 else toSeq x (i - 1) := rfl

theorem norm_sq_eq_sum_toSeq {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    ‖x‖ ^ 2 = ∑ k ∈ range n, ‖toSeq x k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [← toSeq_coe x]
  exact Fin.sum_univ_eq_sum_range (fun k => ‖toSeq x k‖ ^ 2) n

theorem inner_jordanBlock (m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1))) :
    ⟪x, jordanBlock (m + 1) x⟫_ℂ = ∑ j ∈ range m, toSeq x j * conj (toSeq x (j + 1)) := by
  rw [PiLp.inner_apply]
  simp only [jordanBlock_apply, RCLike.inner_apply]
  simp_rw [← toSeq_coe x]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (if k = 0 then 0 else toSeq x (k - 1)) * conj (toSeq x k)) (m + 1)]
  rw [sum_range_succ']
  simp

theorem norm_inner_jordanBlock_le (m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖⟪x, jordanBlock (m + 1) x⟫_ℂ‖ ≤ Real.cos (π / (m + 2)) * ‖x‖ ^ 2 := by
  rw [inner_jordanBlock, norm_sq_eq_sum_toSeq]
  have h := two_mul_sum_mul_succ_le m (fun k => ‖toSeq x k‖)
  calc ‖∑ j ∈ range m, toSeq x j * conj (toSeq x (j + 1))‖
      ≤ ∑ j ∈ range m, ‖toSeq x j * conj (toSeq x (j + 1))‖ := norm_sum_le _ _
    _ = ∑ j ∈ range m, ‖toSeq x j‖ * ‖toSeq x (j + 1)‖ := by
        refine sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := by linarith

theorem cos_pi_div_nonneg (m : ℕ) : 0 ≤ Real.cos (π / (m + 2)) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have : 0 ≤ π / ((m : ℝ) + 2) := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [Real.pi_pos]

/-- The Chebyshev vector `(sin ((j + 1) π / (m + 2)))_{j ≤ m}`. -/
noncomputable def chebVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 1)) :=
  toLp 2 fun i => (chebSin (π / (m + 2)) (i + 1) : ℂ)

theorem toSeq_chebVec (m : ℕ) {k : ℕ} (hk : k < m + 1) :
    toSeq (chebVec m) k = (chebSin (π / (m + 2)) (k + 1) : ℂ) := by
  simp [toSeq, hk, chebVec]

/-- **Numerical radius of the Jordan block** (Haagerup–de la Harpe):
`w(J_n) = cos (π / (n + 1))` for every `n ≥ 1`. -/
theorem numRadius_jordanBlock {n : ℕ} (hn : 1 ≤ n) :
    numRadius (jordanBlock n) = Real.cos (π / (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  apply le_antisymm
  · apply Real.iSup_le _ (cos_pi_div_nonneg m)
    intro x
    have h := norm_inner_jordanBlock_le m x
    have hx : ‖(x : EuclideanSpace ℂ (Fin (m + 1)))‖ = 1 := by simp
    rw [hx, one_pow, mul_one] at h
    exact h
  · set v := chebVec m
    have hinner : ⟪v, jordanBlock (m + 1) v⟫_ℂ
        = ((Real.cos (π / (m + 2)) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_jordanBlock, norm_sq_eq_sum_toSeq]
      have e1 : ∑ j ∈ range m, toSeq v j * conj (toSeq v (j + 1))
          = ((∑ j ∈ range m, chebSin (π / (m + 2)) (j + 1) * chebSin (π / (m + 2)) (j + 2) : ℝ) : ℂ) := by
        push_cast
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [toSeq_chebVec m (by omega), toSeq_chebVec m (by omega), Complex.conj_ofReal]
      have e2 : ∑ k ∈ range (m + 1), ‖toSeq v k‖ ^ 2
          = ∑ k ∈ range (m + 1), chebSin (π / (m + 2)) (k + 1) ^ 2 := by
        refine sum_congr rfl fun k hk => ?_
        rw [toSeq_chebVec m (mem_range.mp hk), Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e1, e2, sum_chebSin_mul_succ]
    have hle := norm_inner_apply_self_le_numRadius (jordanBlock (m + 1)) v
    rw [hinner, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (cos_pi_div_nonneg m) (by positivity))] at hle
    have hvpos : 0 < ‖v‖ ^ 2 := by
      rw [norm_sq_eq_sum_toSeq, sum_range_succ']
      have h0 : 0 < ‖toSeq v 0‖ ^ 2 := by
        rw [toSeq_chebVec m (by omega), Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact pow_pos (chebSin_pos (m := m) (k := 0) (by omega)) 2
      have : 0 ≤ ∑ k ∈ range m, ‖toSeq v (k + 1)‖ ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_right hle hvpos

end JordanBlock

/-! ### Part 3b: the complete Crouzeix bound with constant `2` -/

section Crouzeix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Complete Crouzeix bound for `J_n`, all matrix levels.** Let `n ≥ 2`,
`F(z) = ∑_{m<D} z^m A_m` with `A_m ∈ L(V)` (for `V = ℂ^k`: any `k × k` matrix polynomial).
If `‖F(z)‖ ≤ M` on the circle `|z| = cos (π / (n + 1)) = w(J_n)`, then
`‖F(J_n) x‖² ≤ (2 M)² ‖x‖²` for every `x ∈ Vⁿ`. -/
theorem sum_norm_sq_jordanApply_le_two_mul (A : ℕ → V →L[ℂ] V) {D n : ℕ} (hn : 2 ≤ n) {M : ℝ}
    (hF : ∀ z : ℂ, ‖z‖ = Real.cos (π / (n + 1)) → ‖∑ m ∈ range D, z ^ m • A m‖ ≤ M)
    (x : ℕ → V) :
    ∑ i ∈ range n, ‖jordanApply A D n x i‖ ^ 2 ≤ (2 * M) ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hF
  set c := Real.cos (π / ((m : ℝ) + 2)) with hc
  have hhalf : 1 / 2 ≤ c ^ m := half_le_cos_pow m
  have hc0 : 0 < c := by
    rcases (cos_pi_div_nonneg m).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : c = 0 := by rw [hc]; exact h.symm
      rw [h0, zero_pow (by omega)] at hhalf
      norm_num at hhalf
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have h := sum_norm_sq_jordanApply_le_of_radius A hc0 hc1 hF x (n := m + 1)
  simp only [Nat.add_sub_cancel] at h
  have hq : 1 / 4 ≤ c ^ (2 * m) := by
    rw [mul_comm, pow_mul]
    nlinarith
  have hS : 0 ≤ ∑ i ∈ range (m + 1), ‖jordanApply A D (m + 1) x i‖ ^ 2 := by positivity
  nlinarith

/-- The same bound under the hypothesis on the closed disc `|z| ≤ w(J_n)`. -/
theorem sum_norm_sq_jordanApply_le_two_mul_of_disc (A : ℕ → V →L[ℂ] V) {D n : ℕ} (hn : 2 ≤ n)
    {M : ℝ}
    (hF : ∀ z : ℂ, ‖z‖ ≤ numRadius (jordanBlock n) → ‖∑ m ∈ range D, z ^ m • A m‖ ≤ M)
    (x : ℕ → V) :
    ∑ i ∈ range n, ‖jordanApply A D n x i‖ ^ 2 ≤ (2 * M) ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  refine sum_norm_sq_jordanApply_le_two_mul A hn (fun z hz => hF z ?_) x
  rw [numRadius_jordanBlock (by omega), hz]

end Crouzeix


/-! ### Part 3c: the scalar case for the operator `J_n` -/

section ScalarJordan

theorem toSeq_jordanBlock {n k : ℕ} (x : EuclideanSpace ℂ (Fin n)) (hk : k < n) :
    toSeq (jordanBlock n x) k = if k = 0 then 0 else toSeq x (k - 1) := by
  show (if h : k < n then (jordanBlock n x) ⟨k, h⟩ else 0) = _
  rw [dite_eq_left hk]
  rfl

/-- Powers of the Jordan block: `(J_n^k x)_i = x_{i-k}` for `k ≤ i` and `0` otherwise. -/
theorem jordanBlock_pow_apply (n k : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (jordanBlock n ^ k) x i = if k ≤ (i : ℕ) then toSeq x (i - k) else 0 := by
  induction k generalizing x with
  | zero => simp [toSeq_coe]
  | succ k ih =>
    rw [pow_succ, show (jordanBlock n ^ k * jordanBlock n) x = (jordanBlock n ^ k) (jordanBlock n x) from rfl, ih]
    have hi := i.isLt
    by_cases h1 : k ≤ (i : ℕ)
    · rw [ite_eq_left h1, toSeq_jordanBlock x (by omega)]
      by_cases h2 : k + 1 ≤ (i : ℕ)
      · rw [ite_eq_right (by omega), ite_eq_left h2, Nat.sub_sub]
      · rw [ite_eq_left (by omega), ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- Coordinates of `p(J_n) x` agree with `jordanApply` for the scalar coefficients of `p`. -/
theorem aeval_jordanBlock_apply {n : ℕ} (p : Polynomial ℂ) (x : EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    Polynomial.aeval (jordanBlock n) p x i
      = jordanApply (fun k => p.coeff k • ContinuousLinearMap.id ℂ ℂ) (p.natDegree + 1) n
          (toSeq x) i := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  unfold jordanApply
  refine sum_congr rfl fun k _ => ?_
  rw [jordanBlock_pow_apply]
  have hi := i.isLt
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  by_cases hk : k ≤ (i : ℕ)
  · rw [ite_eq_left hk, sum_eq_single ((i : ℕ) - k)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · rw [ite_eq_right hk, mul_zero]
    symm
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right (by omega)]

/-- **Crouzeix inequality with constant `2` for the Jordan block** (scalar polynomials):
for `n ≥ 2` and every polynomial `p`, `‖p(J_n)‖ ≤ 2 sup_{|z| ≤ w(J_n)} |p(z)|`. -/
theorem norm_aeval_jordanBlock_le_two_mul {n : ℕ} (hn : 2 ≤ n) (p : Polynomial ℂ) {M : ℝ}
    (hF : ∀ z : ℂ, ‖z‖ ≤ numRadius (jordanBlock n) → ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval (jordanBlock n) p‖ ≤ 2 * M := by
  have hw : numRadius (jordanBlock n) = Real.cos (π / (n + 1)) := numRadius_jordanBlock (by omega)
  have hw0 : 0 ≤ numRadius (jordanBlock n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hw, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
    exact cos_pi_div_nonneg m
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF 0 (by simpa using hw0))
  set A : ℕ → ℂ →L[ℂ] ℂ := fun k => p.coeff k • ContinuousLinearMap.id ℂ ℂ with hA
  have hFA : ∀ z : ℂ, ‖z‖ ≤ numRadius (jordanBlock n) →
      ‖∑ k ∈ range (p.natDegree + 1), z ^ k • A k‖ ≤ M := by
    intro z hz
    have e : ∑ k ∈ range (p.natDegree + 1), z ^ k • A k = p.eval z • ContinuousLinearMap.id ℂ ℂ := by
      rw [Polynomial.eval_eq_sum_range]
      ext
      simp [hA, mul_comm]
    rw [e, norm_smul]
    calc ‖p.eval z‖ * ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ ‖p.eval z‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hF z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have key := sum_norm_sq_jordanApply_le_two_mul_of_disc A hn hFA (toSeq x)
  have hy : ‖Polynomial.aeval (jordanBlock n) p x‖ ^ 2
      = ∑ i ∈ range n, ‖jordanApply A (p.natDegree + 1) n (toSeq x) i‖ ^ 2 := by
    rw [norm_sq_eq_sum_toSeq]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : toSeq (Polynomial.aeval (jordanBlock n) p x) i
        = Polynomial.aeval (jordanBlock n) p x ⟨i, hi'⟩ := by simp [toSeq, hi']
    rw [this, aeval_jordanBlock_apply]
  rw [← hy, ← norm_sq_eq_sum_toSeq, ← mul_pow] at key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

end ScalarJordan

end OperatorTheoryNotes.JordanBlockCompleteCrouzeix
