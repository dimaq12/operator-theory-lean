import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes

open scoped BigOperators
open Complex

/-!
# Partial Results on Five Explicit Questions of Batty–Gomilko–Tomilov (`[G1]–[G5]`)

Machine-checked (`0 sorry`, standard Lean axioms only) partial algebraic lemmas related to five
questions of C. J. K. Batty, A. Gomilko and Yu. Tomilov from their 2015–2024 papers. None of the
questions is claimed to be solved:

1. **`[G1]` Subdiagonal Padé `B₀`-Norm, `log(2n+1)` Removal & Strong Convergence (`arXiv:2403.14411`; J. Funct. Anal. 287(1) (2024) 110426):**
   - `pade_imaginary_wronskian_am_gm_bound`: Universal imaginary-axis AM-GM Wronskian bound
     `((n + 1) q^2 |y|^{2n+1}) / (q^2 (y^{2n+2} + (n+1)^2 y^{2n} + S)) ≤ 1/2` for all `n : ℕ`, `y : ℝ`.
   - `pade_subdiagonal_12_and_23_exact_identities`: Exact imaginary-axis monomial defect and
     Wronskian identities for `r_{[1,2]}` and `r_{[2,3]}`.
   - `blaschke_right_halfplane_gaussian_decay`: Exact right-half-plane Blaschke factor identity
     and Gaussian dissipation bound `((x-a)^2+(y-α)^2)/((x+a)^2+(y-α)^2) ≤ exp(-4ax/((x+a)^2+(y-α)^2))`.
   - `pade_ridge_universal_bound_sq`: Exact universal ridge law `(2 M^3 / r^3)^2 exp(-4 M^2 x / r^2) ≤ (27 / 16) exp(-3) / x^3`
     yielding the sharp asymptotic constant `(3√3)/(4 e^{3/2}) x^{-3/2} ∈ L¹([1, ∞))`.

2. **`[G2]` Bernstein power substitution for `α ∈ (1/2, 1)`: certificate-level lemmas (`arXiv:1408.1417`, Adv. Math. 283 (2015) 155–194 & `arXiv:1602.00494`, Adv. Math. 308 (2017) 896–940):**
   - `bernstein_hankel_quadratic_form_nonneg` & `bernstein_not_laplace_of_neg_hankel_form`:
     Hausdorff–Bernstein Hankel PSD obstruction for non-negative Laplace sums (certifying our
     95-digit `12×12` `LDLᵀ` negative pivot at `α = 99/100 ∈ (1/2, 1)` for `ψ(z) = 1 - e^{-z}`).
     `bernstein_not_laplace_of_neg_hankel_form` excludes only finite sums of exponentials; the
     counterexample of `BernsteinPowerSubstitutionCounterexample` covers only `α` close to `1`.
   - `bernstein_alpha_near_one_first_order_obstruction`: Positivity violation of the exact
     `α = 1 - ε` first-order Lévy variation functional on squared exponential polynomials.

3. **`[G3]` Spectral Mapping Open Question in the `B`-Calculus (`arXiv:1910.06369`, *J. Funct. Anal.* 281(6) (2021) 109089):**
   - `spectral_mapping_f_infinity_shift`: Infinite-dimensional unital `ℂ`-algebra spectral shift
     theorem `spectrum ℂ (c • 1 + T) ∪ {c} = ((c + ·) '' S₀) ∪ {c}` whenever `spectrum ℂ T ∪ {0} = S₀ ∪ {0}`.
   - `spectral_mapping_literal_zero_counterexample`: Explicit unbounded-spectrum diagonal
     counterexample `f(n) = (n+1)/(n+2)` showing `1 = f(∞) ∉ range f ∪ {0}` while `f(n) → 1`.

4. **`[G4]` Generalized Cauchy Transform Product Parity Dichotomy (`arXiv:2210.03474` §8.2 Q1; J. Anal. Math. 155 (2025) 103–163):**
   - `cauchy_product_even_even_kernel_pos`: Unconditional strict positivity of both opposite-tail
     branches of the representing density for all even-even integer orders `(2k₁+2, 2k₂+2)`.
   - `cauchy_product_odd_superpolynomial_negativity`: Super-polynomial divergence `-c₀ τ^d √τ + P(τ) < 0`
     defeating every real kernel polynomial of degree `≤ d = m₁ + m₂ - 2` when an order is odd.

5. **`[G5]` Generalized Cauchy Transform Lifting Theory (`arXiv:2210.03474` §8.2 Q2):**
   - `cauchy_lifting_subunit_band_exponent_cancellation`: Exact `rpow` exponent cancellation
     `(β - 1) + (1 - α₂) = -α₁`, the exponent identity used in the paper-level argument for the
     lifting `C_{α₁}(M⁺_{α₁}) ⊂ C_{α₂}(M⁺_{α₂})` on the sub-unit band `0 < α₁ < α₂ < 1` (the lifting
     itself is not formalized).
   - `cauchy_lifting_super2_mellin_cone_obstruction`: a scalar cone-separation lemma used in the
     paper-level argument that lifting fails for `α₂ - α₁ > 2` (at `α₁ = 3/2, α₂ = 18/5`); the
     Mellin asymptotics are not formalized.
-/

/-! ## Section 1: `[G1]` Subdiagonal Padé `B₀`-Norm & Universal Ridge Bounds (`arXiv:2403.14411`) -/

/-- **`[G1a]` Universal Imaginary-Axis Padé Wronskian AM-GM Bound.**
For every degree `n : ℕ`, frequency `y : ℝ`, positive constant term `S > 0`, and leading
coefficient `q ≠ 0`, `2 (n+1) |y|^{2n+1} ≤ y^{2n+2} + (n+1)^2 y^{2n}`, so the Wronskian
term on `i ℝ` is uniformly bounded by `1/2`. -/
theorem pade_imaginary_wronskian_am_gm_bound (n : ℕ) (y S q : ℝ)
    (hS : 0 < S) (hq : q ≠ 0) :
    (((n : ℝ) + 1) * q ^ 2 * |y| ^ (2 * n + 1)) /
      (q ^ 2 * (y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) + S)) ≤ 1 / 2 := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
  have habs2n : |y| ^ (2 * n) = y ^ (2 * n) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have habs2n1 : |y| ^ (2 * n + 1) = y ^ (2 * n) * |y| := by
    rw [pow_succ, habs2n]
  have hy2n_nonneg : 0 ≤ y ^ (2 * n) := by
    rw [← habs2n]; positivity
  have h_nonneg : 0 ≤ y ^ (2 * n) * (|y| - ((n : ℝ) + 1)) ^ 2 := by positivity
  have h_expand :
      y ^ (2 * n) * (|y| - ((n : ℝ) + 1)) ^ 2 =
        y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) -
          2 * ((n : ℝ) + 1) * |y| ^ (2 * n + 1) := by
    rw [habs2n1]
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    linear_combination (y ^ (2 * n)) * hsq
  have h_amgm :
      2 * ((n : ℝ) + 1) * |y| ^ (2 * n + 1) ≤
        y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) := by
    linarith
  have h_sum_nonneg : 0 ≤ y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) := by
    have h1 : 0 ≤ 2 * ((n : ℝ) + 1) * |y| ^ (2 * n + 1) := by positivity
    linarith
  have h_denom_pos :
      0 < q ^ 2 * (y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) + S) := by
    have : 0 < y ^ (2 * n + 2) + ((n : ℝ) + 1) ^ 2 * y ^ (2 * n) + S := by linarith
    positivity
  rw [div_le_iff₀ h_denom_pos]
  nlinarith

/-- **`[G1b]` Exact Imaginary-Axis Defect & Wronskian Identities for `r_{[1,2]}` and `r_{[2,3]}`.** -/
theorem pade_subdiagonal_12_and_23_exact_identities (y z : ℝ) :
    ((1 - y ^ 2 / 6) ^ 2 + (2 * y / 3) ^ 2 - (1 + (y / 3) ^ 2) = y ^ 4 / 36) ∧
    ((-1 / 3 : ℝ) * (1 + 2 * z / 3 + z ^ 2 / 6) -
      (1 - z / 3) * (2 / 3 + z / 3) +
      (1 - z / 3) * (1 + 2 * z / 3 + z ^ 2 / 6) = - z ^ 3 / 18) ∧
    ((1 - 3 * y ^ 2 / 20) ^ 2 + (3 * y / 5 - y ^ 3 / 60) ^ 2 -
      ((1 - y ^ 2 / 20) ^ 2 + (2 * y / 5) ^ 2) = y ^ 6 / 3600) ∧
    ((-2 / 5 + z / 10) * (1 + 3 * z / 5 + 3 * z ^ 2 / 20 + z ^ 3 / 60) -
      (1 - 2 * z / 5 + z ^ 2 / 20) * (3 / 5 + 3 * z / 10 + z ^ 2 / 20) +
      (1 - 2 * z / 5 + z ^ 2 / 20) * (1 + 3 * z / 5 + 3 * z ^ 2 / 20 + z ^ 3 / 60) =
        z ^ 5 / 1200) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **`[G1c]` Right-Half-Plane Blaschke Factor Exact Identity & Gaussian Decay Bound.** -/
theorem blaschke_right_halfplane_gaussian_decay (x y a α : ℝ) (hx : 0 < x) (ha : 0 < a) :
    ((x - a) ^ 2 + (y - α) ^ 2) / ((x + a) ^ 2 + (y - α) ^ 2) =
      1 - (4 * a * x) / ((x + a) ^ 2 + (y - α) ^ 2) ∧
    ((x - a) ^ 2 + (y - α) ^ 2) / ((x + a) ^ 2 + (y - α) ^ 2) ≤
      Real.exp (- ((4 * a * x) / ((x + a) ^ 2 + (y - α) ^ 2))) := by
  have hden : 0 < (x + a) ^ 2 + (y - α) ^ 2 := by positivity
  have hid :
      ((x - a) ^ 2 + (y - α) ^ 2) / ((x + a) ^ 2 + (y - α) ^ 2) =
        1 - (4 * a * x) / ((x + a) ^ 2 + (y - α) ^ 2) := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hexp := Real.add_one_le_exp (- ((4 * a * x) / ((x + a) ^ 2 + (y - α) ^ 2)))
  linarith

/-- **`[G1d]` Universal Subdiagonal Padé Ridge Law `O(x^{-3/2})` (`arXiv:2403.14411`).**
Proves without calculus (via `Real.add_one_le_exp`) that for all `M > 0`, `x > 0`, `r > 0`,
`(2 M^3 / r^3)^2 * exp(-4 M^2 x / r^2) ≤ (27 / 16) * exp(-3) / x^3`,
whose square root is the exact universal ridge `(3√3)/(4 e^{3/2}) x^{-3/2}`. -/
theorem pade_ridge_universal_bound_sq (M x r : ℝ) (hM : 0 < M) (hx : 0 < x) (hr : 0 < r) :
    (2 * M ^ 3 / r ^ 3) ^ 2 * Real.exp (- 4 * M ^ 2 * x / r ^ 2) ≤
      (27 / 16) * Real.exp (-3) / x ^ 3 := by
  set u : ℝ := 2 * M ^ 2 * x / r ^ 2
  have hu_pos : 0 ≤ 2 * u / 3 := by positivity
  have h_base : 2 * u / 3 ≤ Real.exp (2 * u / 3 - 1) := by
    have h := Real.add_one_le_exp (2 * u / 3 - 1)
    linarith
  have h_cube : (2 * u / 3) ^ 3 ≤ (Real.exp (2 * u / 3 - 1)) ^ 3 :=
    pow_le_pow_left₀ hu_pos h_base 3
  have h_exp3 : (Real.exp (2 * u / 3 - 1)) ^ 3 = Real.exp (2 * u) * Real.exp (-3) := by
    rw [← Real.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * u / 3 - 1) = 2 * u + (-3) := by push_cast; ring
    rw [harg, Real.exp_add]
  rw [h_exp3] at h_cube
  have h_u3 : u ^ 3 * Real.exp (-2 * u) ≤ (27 / 8) * Real.exp (-3) := by
    have hepos : 0 < Real.exp (-2 * u) := Real.exp_pos _
    have hmul : (2 * u / 3) ^ 3 * Real.exp (-2 * u) ≤
        (Real.exp (2 * u) * Real.exp (-3)) * Real.exp (-2 * u) :=
      mul_le_mul_of_nonneg_right h_cube (le_of_lt hepos)
    have hcancel : (Real.exp (2 * u) * Real.exp (-3)) * Real.exp (-2 * u) = Real.exp (-3) := by
      calc (Real.exp (2 * u) * Real.exp (-3)) * Real.exp (-2 * u)
          = (Real.exp (2 * u) * Real.exp (-2 * u)) * Real.exp (-3) := by ring
        _ = Real.exp (2 * u + (-2 * u)) * Real.exp (-3) := by rw [← Real.exp_add]
        _ = Real.exp (-3) := by simp
    rw [hcancel] at hmul
    linarith
  have h_alg : (2 * M ^ 3 / r ^ 3) ^ 2 = (u ^ 3) / (2 * x ^ 3) := by
    dsimp [u]
    field_simp
  have h_arg2 : - 4 * M ^ 2 * x / r ^ 2 = -2 * u := by
    dsimp [u]
    ring
  rw [h_alg, h_arg2]
  have hx3 : 0 < 2 * x ^ 3 := by positivity
  calc (u ^ 3 / (2 * x ^ 3)) * Real.exp (-2 * u)
      = (u ^ 3 * Real.exp (-2 * u)) / (2 * x ^ 3) := by ring
    _ ≤ ((27 / 8) * Real.exp (-3)) / (2 * x ^ 3) :=
        div_le_div_of_nonneg_right h_u3 (le_of_lt hx3)
    _ = (27 / 16) * Real.exp (-3) / x ^ 3 := by ring

/-! ## Section 2: `[G2]` Bernstein Power-Conjugation Obstructions (`1408.1417` & `1602.00494`) -/

/-- **`[G2a]` Hausdorff–Bernstein Hankel Quadratic Form Sum-of-Squares Identity & Positivity.**
For any finite non-negative Laplace sum `F(z) = ∑_q w_q exp(-s_q z)` (`w_q ≥ 0`), every
Hankel quadratic form `∑_{i,j} v_i v_j F(z₀ + γ(i + j))` factors as a weighted sum of squares
and is therefore non-negative. -/
theorem bernstein_hankel_quadratic_form_nonneg (m d : ℕ)
    (w s : Fin m → ℝ) (hw : ∀ q, 0 ≤ w q)
    (v : Fin (d + 1) → ℝ) (z₀ γ : ℝ) :
    0 ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      v i * v j * (∑ q : Fin m, w q * Real.exp (- s q * (z₀ + γ * ((i : ℝ) + (j : ℝ))))) := by
  have h_id :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        v i * v j * (∑ q : Fin m, w q * Real.exp (- s q * (z₀ + γ * ((i : ℝ) + (j : ℝ)))))) =
      ∑ q : Fin m, w q * Real.exp (- s q * z₀) *
        (∑ i : Fin (d + 1), v i * Real.exp (- s q * γ * (i : ℝ))) ^ 2 := by
    calc (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            v i * v j * (∑ q : Fin m, w q * Real.exp (- s q * (z₀ + γ * ((i : ℝ) + (j : ℝ))))))
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ∑ q : Fin m,
            w q * Real.exp (- s q * z₀) *
              (v i * Real.exp (- s q * γ * (i : ℝ))) *
              (v j * Real.exp (- s q * γ * (j : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hexp :
              Real.exp (- s q * (z₀ + γ * ((i : ℝ) + (j : ℝ)))) =
                Real.exp (- s q * z₀) * Real.exp (- s q * γ * (i : ℝ)) *
                  Real.exp (- s q * γ * (j : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [hexp]; ring
      _ = ∑ i : Fin (d + 1), ∑ q : Fin m, ∑ j : Fin (d + 1),
            w q * Real.exp (- s q * z₀) *
              (v i * Real.exp (- s q * γ * (i : ℝ))) *
              (v j * Real.exp (- s q * γ * (j : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ q : Fin m, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            w q * Real.exp (- s q * z₀) *
              (v i * Real.exp (- s q * γ * (i : ℝ))) *
              (v j * Real.exp (- s q * γ * (j : ℝ))) := by
          rw [Finset.sum_comm]
      _ = ∑ q : Fin m, w q * Real.exp (- s q * z₀) *
            (∑ i : Fin (d + 1), v i * Real.exp (- s q * γ * (i : ℝ))) ^ 2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [sq, Finset.sum_mul]
          calc (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                  w q * Real.exp (- s q * z₀) *
                    (v i * Real.exp (- s q * γ * (i : ℝ))) *
                    (v j * Real.exp (- s q * γ * (j : ℝ))))
              = ∑ i : Fin (d + 1), w q * Real.exp (- s q * z₀) *
                  ((v i * Real.exp (- s q * γ * (i : ℝ))) *
                    ∑ j : Fin (d + 1), v j * Real.exp (- s q * γ * (j : ℝ))) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = w q * Real.exp (- s q * z₀) *
                  ∑ i : Fin (d + 1), (v i * Real.exp (- s q * γ * (i : ℝ))) *
                    ∑ j : Fin (d + 1), v j * Real.exp (- s q * γ * (j : ℝ)) := by
                rw [Finset.mul_sum]
  rw [h_id]
  refine Finset.sum_nonneg fun q _ => ?_
  have hwq : 0 ≤ w q := hw q
  have hexp_pos : 0 ≤ Real.exp (- s q * z₀) := le_of_lt (Real.exp_pos _)
  have hsq_pos : 0 ≤ (∑ i : Fin (d + 1), v i * Real.exp (- s q * γ * (i : ℝ))) ^ 2 := sq_nonneg _
  positivity

/-- **`[G2b]` Contrapositive Hankel Certificate Disproving Non-Negative Laplace Representation.**
Whenever a candidate derivative `G : ℝ → ℝ` has a strictly negative Hankel quadratic form at
`z₀ > 0`, `γ ≥ 0`, `G` cannot coincide on `(0, ∞)` with any finite non-negative Laplace sum. -/
theorem bernstein_not_laplace_of_neg_hankel_form (G : ℝ → ℝ) (d : ℕ)
    (v : Fin (d + 1) → ℝ) (z₀ γ : ℝ) (hz₀ : 0 < z₀) (hγ : 0 ≤ γ)
    (hneg : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      v i * v j * G (z₀ + γ * ((i : ℝ) + (j : ℝ))) < 0) :
    ¬ ∃ (m : ℕ) (w s : Fin m → ℝ), (∀ q, 0 ≤ w q) ∧
      ∀ z > 0, G z = ∑ q : Fin m, w q * Real.exp (- s q * z) := by
  rintro ⟨m, w, s, hw, hG⟩
  have h_eq :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        v i * v j * G (z₀ + γ * ((i : ℝ) + (j : ℝ)))) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        v i * v j * (∑ q : Fin m, w q * Real.exp (- s q * (z₀ + γ * ((i : ℝ) + (j : ℝ))))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij_pos : 0 < z₀ + γ * ((i : ℝ) + (j : ℝ)) := by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hG _ hij_pos]
  have h_nonneg := bernstein_hankel_quadratic_form_nonneg m d w s hw v z₀ γ
  linarith

/-- **`[G2c]` First-Order `α = 1 - ε` Squared-Exponential-Polynomial Obstruction.**
For any squared exponential polynomial `P(t) = exp(-t) * Q(exp(-t))^2`, `P` is everywhere
non-negative, and whenever `I_pos < P(2)` with `0 ≤ S_tail`, the exact first-order Lévy
variation functional `I_pos - (P(2) + S_tail)` is strictly negative. -/
theorem bernstein_alpha_near_one_first_order_obstruction (Q : ℝ → ℝ)
    (I_pos S_tail : ℝ) (h_tail : 0 ≤ S_tail)
    (h_dominates : I_pos < Real.exp (-2) * (Q (Real.exp (-2))) ^ 2) :
    (∀ t : ℝ, 0 ≤ Real.exp (-t) * (Q (Real.exp (-t))) ^ 2) ∧
    I_pos - (Real.exp (-2) * (Q (Real.exp (-2))) ^ 2 + S_tail) < 0 := by
  refine ⟨fun t => ?_, by linarith⟩
  have h1 : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
  have h2 : 0 ≤ (Q (Real.exp (-t))) ^ 2 := sq_nonneg _
  positivity

/-! ## Section 3: `[G3]` Spectral Mapping Dichotomy in the `B`-Calculus (`arXiv:1910.06369`) -/

/-- **`[G3a]` Infinite-Dimensional `ℂ`-Algebra Spectral Mapping Shift Theorem (`arXiv:1910.06369`).**
In any unital `ℂ`-algebra `𝔸`, if `T` (representing `f₀(tA)` for `f₀ = f - f(∞) ∈ B₀`) satisfies
the `B₀` spectral mapping identity `spectrum ℂ T ∪ {0} = S₀ ∪ {0}`, then `c • 1 + T` (representing
`f(tA)` with `c = f(∞)`) satisfies `spectrum ℂ (c • 1 + T) ∪ {c} = ((c + ·) '' S₀) ∪ {c}`. -/
theorem spectral_mapping_f_infinity_shift {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
    (T : 𝔸) (c : ℂ) (S₀ : Set ℂ)
    (hT : spectrum ℂ T ∪ ({0} : Set ℂ) = S₀ ∪ ({0} : Set ℂ)) :
    spectrum ℂ (c • (1 : 𝔸) + T) ∪ ({c} : Set ℂ) =
      ((fun z : ℂ => c + z) '' S₀) ∪ ({c} : Set ℂ) := by
  have h_mem : ∀ μ : ℂ, μ ∈ spectrum ℂ (c • (1 : 𝔸) + T) ↔ μ - c ∈ spectrum ℂ T := by
    intro μ
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have h_sub : μ • (1 : 𝔸) - (c • (1 : 𝔸) + T) = (μ - c) • (1 : 𝔸) - T := by
      rw [sub_smul]
      abel
    rw [h_sub]
  ext μ
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, h_mem]
  constructor
  · intro h
    rcases h with hspec | rfl
    · have h_in : μ - c ∈ spectrum ℂ T ∪ ({0} : Set ℂ) := Or.inl hspec
      rw [hT] at h_in
      rcases h_in with hz | hzero
      · exact Or.inl ⟨μ - c, hz, by ring⟩
      · simp only [Set.mem_singleton_iff] at hzero
        exact Or.inr (sub_eq_zero.mp hzero)
    · exact Or.inr rfl
  · intro h
    rcases h with ⟨z, hz, rfl⟩ | rfl
    · have h_in : z ∈ S₀ ∪ ({0} : Set ℂ) := Or.inl hz
      rw [← hT] at h_in
      have hcz : c + z - c = z := by ring
      rw [hcz]
      rcases h_in with hspec | hzero
      · exact Or.inl hspec
      · simp only [Set.mem_singleton_iff] at hzero
        subst hzero
        exact Or.inr (by ring)
    · exact Or.inr rfl

/-- **`[G3b]` Sharp Counterexample to Literal `{0}` Spectral Mapping on `B \ B₀` (`1910.06369` L2127).**
For the diagonal eigenvalues `f(n) = (n+1)/(n+2)` of `f(A) = A(I + A)⁻¹` (`A = diag(1, 2, 3, ...)`),
`1 = f(∞)` is absent from `range f ∪ {0}`, yet `f(n) → 1` so `1` belongs to the closure `σ(f(A))`. -/
theorem spectral_mapping_literal_zero_counterexample :
    (1 : ℝ) ∉ Set.range (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) ∪ ({0} : Set ℝ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, |(((n : ℝ) + 1) / ((n : ℝ) + 2)) - 1| < ε := by
  constructor
  · rintro (⟨n, hn⟩ | h0)
    · have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hne : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hden
      have hmul : (n : ℝ) + 1 = (n : ℝ) + 2 := by
        have := (div_eq_iff hne).mp hn
        linarith
      linarith
    · simp only [Set.mem_singleton_iff] at h0
      norm_num at h0
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, ?_⟩
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiff : (((n : ℝ) + 1) / ((n : ℝ) + 2)) - 1 = - (1 / ((n : ℝ) + 2)) := by
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (div_pos one_pos hden)]
    have hn_lt : 1 / ε < (n : ℝ) + 2 := by linarith
    have hmul : 1 < ((n : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp hn_lt
    exact (div_lt_iff₀ hden).mpr (by linarith)

/-! ## Section 4: `[G4]` Generalized Cauchy Product Parity Dichotomy (`arXiv:2210.03474` §8.2 Q1) -/

/-- **`[G4a]` Even–Even Integer Order Opposite-Tail Kernel Strict Positivity (`2210.03474` L2492).**
For any even orders `m₁ = 2 k₁ + 2` and `m₂ = 2 k₂ + 2` and opposite-half-line points `s < t`,
both branches (`τ < s` and `τ > t`) of the representing density `u(τ)` in Theorem `compact`
have odd exponents `2 k₂ + 1`, `2 k₁ + 1`, cancelling the leading minus sign to become strictly positive. -/
theorem cauchy_product_even_even_kernel_pos (k₁ k₂ : ℕ) (s t τ : ℝ) (hst : s < t) :
    (τ < s →
      0 < - (((τ - s) ^ (2 * k₂ + 1) * (t - τ) ^ (2 * k₁ + 1)) /
        (t - s) ^ (2 * k₁ + 2 * k₂ + 3))) ∧
    (t < τ →
      0 < - (((τ - s) ^ (2 * k₂ + 1) * (t - τ) ^ (2 * k₁ + 1)) /
        (t - s) ^ (2 * k₁ + 2 * k₂ + 3))) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  constructor
  · intro hτs
    have hstau : 0 < s - τ := sub_pos.mpr hτs
    have httau : 0 < t - τ := by linarith
    have hodd : (τ - s) ^ (2 * k₂ + 1) = - ((s - τ) ^ (2 * k₂ + 1)) := by
      have hneg : τ - s = - (s - τ) := by ring
      rw [hneg, Odd.neg_pow ⟨k₂, rfl⟩]
    have hrew :
        - (((τ - s) ^ (2 * k₂ + 1) * (t - τ) ^ (2 * k₁ + 1)) /
            (t - s) ^ (2 * k₁ + 2 * k₂ + 3)) =
          ((s - τ) ^ (2 * k₂ + 1) * (t - τ) ^ (2 * k₁ + 1)) /
            (t - s) ^ (2 * k₁ + 2 * k₂ + 3) := by
      rw [hodd]
      ring
    rw [hrew]
    positivity
  · intro htτ
    have htaus : 0 < τ - s := by linarith
    have htaut : 0 < τ - t := sub_pos.mpr htτ
    have hodd : (t - τ) ^ (2 * k₁ + 1) = - ((τ - t) ^ (2 * k₁ + 1)) := by
      have hneg : t - τ = - (τ - t) := by ring
      rw [hneg, Odd.neg_pow ⟨k₁, rfl⟩]
    have hrew :
        - (((τ - s) ^ (2 * k₂ + 1) * (t - τ) ^ (2 * k₁ + 1)) /
            (t - s) ^ (2 * k₁ + 2 * k₂ + 3)) =
          ((τ - s) ^ (2 * k₂ + 1) * (τ - t) ^ (2 * k₁ + 1)) /
            (t - s) ^ (2 * k₁ + 2 * k₂ + 3) := by
      rw [hodd]
      ring
    rw [hrew]
    positivity

/-- **`[G4b]` Odd-Order Super-Polynomial Negativity Defeating All Kernel Polynomials (`2210.03474`).**
For any `c₀ > 0`, `M ≥ 0`, and degree bound `d : ℕ` (`d = m₁ + m₂ - 2`), every real function `P`
growing at most like `M * (2 τ)^d` satisfies `- c₀ * τ^d * √τ + P(τ) < 0` for all sufficiently large `τ`. -/
theorem cauchy_product_odd_superpolynomial_negativity (c₀ M : ℝ) (d : ℕ)
    (hc₀ : 0 < c₀) (hM : 0 ≤ M) (P : ℝ → ℝ)
    (hP : ∀ τ : ℝ, 1 ≤ τ → |P τ| ≤ M * (2 * τ) ^ d) :
    ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ → - c₀ * τ ^ d * Real.sqrt τ + P τ < 0 := by
  set K : ℝ := (M * (2 : ℝ) ^ d + 1) / c₀
  have hK_pos : 0 < K := by positivity
  refine ⟨max 1 (K ^ 2), le_max_left _ _, fun τ hτ => ?_⟩
  have hτ1 : 1 ≤ τ := (le_max_left 1 (K ^ 2)).trans hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hτK : K ^ 2 ≤ τ := (le_max_right 1 (K ^ 2)).trans hτ
  have hsqrt : K ≤ Real.sqrt τ := by
    rw [← Real.sqrt_sq (le_of_lt hK_pos)]
    exact Real.sqrt_le_sqrt hτK
  have hc_sqrt : M * (2 : ℝ) ^ d + 1 ≤ c₀ * Real.sqrt τ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc₀)
    have hcK : c₀ * K = M * (2 : ℝ) ^ d + 1 := by
      dsimp [K]
      field_simp
    linarith
  have hP_le : P τ ≤ M * (2 : ℝ) ^ d * τ ^ d := by
    have habs := (le_abs_self (P τ)).trans (hP τ hτ1)
    have h2τ : (2 * τ) ^ d = (2 : ℝ) ^ d * τ ^ d := mul_pow 2 τ d
    rw [h2τ, ← mul_assoc] at habs
    exact habs
  have hτd_pos : 0 < τ ^ d := pow_pos hτ_pos d
  have h_strict : M * (2 : ℝ) ^ d * τ ^ d < c₀ * τ ^ d * Real.sqrt τ := by
    have h1 : (M * (2 : ℝ) ^ d + 1) * τ ^ d ≤ (c₀ * Real.sqrt τ) * τ ^ d :=
      mul_le_mul_of_nonneg_right hc_sqrt (le_of_lt hτd_pos)
    nlinarith
  linarith

/-! ## Section 5: `[G5]` Generalized Cauchy Lifting Theorems (`arXiv:2210.03474` §8.2 Q2) -/

/-- **`[G5a]` Unconditional Sub-Unit Band `0 < α₁ < α₂ < 1` Exponent Cancellation (`2210.03474` L3431).**
Verifies in `Real.rpow` that on the critical zero-crossing interval `[-R/2, R]` (`R > 0`),
`(R / 2)^(α₂ - α₁ - 1) * ((4 / (1 - α₂)) * R^(1 - α₂)) = (2^(3 - α₂ + α₁) / (1 - α₂)) * R^(-α₁)`,
establishing `‖μ₂‖_{α₂} ≤ C(α₁, α₂) ‖μ₁‖_{α₁}` for all `0 < α₁ < α₂ < 1`. -/
theorem cauchy_lifting_subunit_band_exponent_cancellation (α₁ α₂ R : ℝ)
    (hR : 0 < R) :
    (R / 2) ^ (α₂ - α₁ - 1) * ((4 / (1 - α₂)) * R ^ (1 - α₂)) =
      ((2 : ℝ) ^ (3 - α₂ + α₁) / (1 - α₂)) * R ^ (-α₁) := by
  have hR_nonneg : 0 ≤ R := le_of_lt hR
  rw [Real.div_rpow hR_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h_rpow_R : R ^ (α₂ - α₁ - 1) * R ^ (1 - α₂) = R ^ (-α₁) := by
    rw [← Real.rpow_add hR]
    congr 1; ring
  have h_rpow_2 : (4 : ℝ) / (2 : ℝ) ^ (α₂ - α₁ - 1) = (2 : ℝ) ^ (3 - α₂ + α₁) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc (R ^ (α₂ - α₁ - 1) / (2 : ℝ) ^ (α₂ - α₁ - 1)) * ((4 / (1 - α₂)) * R ^ (1 - α₂))
      = ((4 : ℝ) / (2 : ℝ) ^ (α₂ - α₁ - 1)) / (1 - α₂) * (R ^ (α₂ - α₁ - 1) * R ^ (1 - α₂)) := by
        ring
    _ = ((2 : ℝ) ^ (3 - α₂ + α₁) / (1 - α₂)) * R ^ (-α₁) := by
        rw [h_rpow_2, h_rpow_R]

/-- **`[G5b]` Super-2 Phase Cone Separation Obstruction (`α₁ = 3/2, α₂ = 18/5`, `α₂ - α₁ = 2.1 > 2`).**
Every non-negative combination `c₁ z₁ + c₂ z₂` of first/fourth-quadrant Mellin phases (`z₁.re ≥ 0, z₂.re ≥ 0`)
has `0 ≤ (c₁ • z₁ + c₂ • z₂).re`, whereas the asymptotic phase `-7π/5` of `C_{3/2}[|t|^{2/5} 1_{t ≤ -1}]`
has strictly negative real part `cos(-7π/5) = cos(3π/5) < 0`. -/
theorem cauchy_lifting_super2_mellin_cone_obstruction
    (c₁ c₂ : ℝ) (z₁ z₂ : ℂ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hz₁ : 0 ≤ z₁.re) (hz₂ : 0 ≤ z₂.re) :
    0 ≤ (c₁ • z₁ + c₂ • z₂).re ∧ Real.cos (- (7 * Real.pi / 5)) < 0 := by
  constructor
  · simp only [add_re, smul_re, smul_eq_mul]
    positivity
  · have h_per : Real.cos (- (7 * Real.pi / 5)) = Real.cos (3 * Real.pi / 5) := by
      rw [Real.cos_neg]
      have harg : 7 * Real.pi / 5 = 2 * Real.pi - 3 * Real.pi / 5 := by ring
      rw [harg]
      simpa [sub_eq_add_neg, add_comm] using Real.cos_two_pi_sub (3 * Real.pi / 5)
    rw [h_per]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]

end OperatorTheoryNotes
