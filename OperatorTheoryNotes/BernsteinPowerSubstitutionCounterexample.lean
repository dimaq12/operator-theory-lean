import Mathlib

/-!
# A first-order obstruction for `[ψ(z^α)]^{1/α}` to be a Bernstein function

Gomilko–Tomilov (Adv. Math. 283 (2015) 155–194; arXiv 1408.1417, Appendix, display "Stat1") and Batty–Gomilko–Tomilov
(Adv. Math. 308 (2017) 896–940; arXiv 1602.00494, paragraph following Proposition 3.3 (before Example 3.4), and Example 3.10;
arXiv v2 numbering) ask whether
`ψ ∈ BF` implies `h_α(z) := [ψ(z^α)]^{1/α} ∈ BF` for `α ∈ (1/2, 1)`
(it is known for `α ∈ (0, 1/2]`). Khor–Li (arXiv:2610.25278, Remark 2.14) confirm that the case
`α ∈ (1/2, 1)` was open as of October 2026. The Lean part of this file is a certified numerical
inequality covering only `α` close to `1`. It is not a machine-checked counterexample.

For `ψ(z) = 1 - e^{-z}` the answer is negative for `α < 1` close to `1`.
Paper-level argument (not formalized here):

* For a Bernstein `h` one has `h' = ∫ e^{-zs} ν(ds)` with `ν ≥ 0`.  For the test weight
  `P(s) = (s-1)^2 Q(s)`, `Q(s) = s^{2m} e^{-ms}`, written as `P(s) = ∑ a_j s^j e^{-ms}`,
  the functional `Φ(h) = ∑ a_j (-1)^j h^{(j+1)}(m) = ∫ P dν` is `≥ 0`.
* `Φ(α) := Φ(h_α)` is differentiable in `α` near `1`, `Φ(1) = P(1) = 0`, and
  `∂_α h_α |_{α=1} = z log z · e^{-z} - ψ log ψ`.  Using
  `ψ log ψ = -e^{-z} + ∑_{k ≥ 2} e^{-kz} / (k(k-1))` and
  `log z = ∫_0^∞ (e^{-t} - e^{-zt}) dt / t`, one obtains
  `Φ'(1) = ∑_{k ≥ 2} (k-1) Q(k) - ∫_1^∞ s Q(s) ds`.
* If `Φ'(1) > 0` then `Φ(α) < 0` for all `α < 1` close to `1`, so `h_α ∉ BF`.

This file machine-checks the two finite ingredients:

* `integral_test_weight_lt` : for `m = 60`, `∫_1^∞ s Q(s) ds < Q(2)`; since every
  atom term `(k-1) Q(k)` is nonnegative this gives `Φ'(1) > 0`;
* `binomCoeff_neg` : the coefficients of `(1-x)^β`, `β ∈ (0,1)`, are negative for
  `k ≥ 1` (the source of the negative atoms: `ψ^{1+β}` itself is not Bernstein).

The identification of `Φ'(1)` with the expression above is a paper argument and is not
formalized.  The question for which `α ∈ (1/2,1)` the property holds (for all `ψ`)
remains OPEN. The moment functional used here detects the failure only for `α` close to `1`
(numerically about `α > 0.996`); a numerical, uncertified Bromwich inversion indicates a negative
Lévy density for `ψ = 1 - e^{-z}` already at `α = 0.97` and `α = 0.99`.
-/

namespace OperatorTheoryNotes.BernsteinPowerSubstitutionCounterexample

set_option maxRecDepth 20000

open Real MeasureTheory Set

/-- The test weight `Q(s) = s^120 e^{-60 s}` (the case `m = 60`). -/
noncomputable def Q (s : ℝ) : ℝ := s ^ 120 * Real.exp (-(60 * s))

lemma Q_nonneg {s : ℝ} (_hs : 0 ≤ s) : 0 ≤ Q s := by
  unfold Q; positivity

lemma integral_Ioi_zero_eq :
    ∫ s in Ioi (0:ℝ), s * Q s = (Nat.factorial 121 : ℝ) / 60 ^ 122 := by
  have hG := integral_rpow_mul_exp_neg_mul_Ioi (a := (122:ℝ)) (r := 60)
    (by norm_num) (by norm_num)
  have hcongr : ∫ s in Ioi (0:ℝ), s * Q s
      = ∫ s in Ioi (0:ℝ), s ^ ((122:ℝ) - 1) * Real.exp (-(60 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    have : (122:ℝ) - 1 = ((121:ℕ):ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    unfold Q; ring
  rw [hcongr, hG]
  have h1 : Real.Gamma 122 = (Nat.factorial 121 : ℝ) := by
    have := Real.Gamma_nat_eq_factorial 121
    norm_num at this ⊢
  have h2 : (1 / 60 : ℝ) ^ (122:ℝ) = (1/60) ^ (122:ℕ) := by
    rw [show (122:ℝ) = ((122:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, h2]
  field_simp

lemma integrableOn_test : IntegrableOn (fun s => s * Q s) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_Ioi_zero_eq]
  positivity

lemma integral_Ioi_one_le :
    ∫ s in Ioi (1:ℝ), s * Q s ≤ (Nat.factorial 121 : ℝ) / 60 ^ 122 := by
  rw [← integral_Ioi_zero_eq]
  refine setIntegral_mono_set integrableOn_test ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro s hs
    exact mul_nonneg (le_of_lt hs) (Q_nonneg (le_of_lt hs))
  · exact Filter.Eventually.of_forall (fun x (hx : x ∈ Ioi (1:ℝ)) =>
      (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num) hx : x ∈ Ioi (0:ℝ)))

lemma factorial_bound :
    (Nat.factorial 121 : ℝ) / 60 ^ 122 < 2 ^ 120 * Real.exp (-120) := by
  have he : Real.exp 1 ^ 120 < (2.7182818286 : ℝ) ^ 120 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by norm_num)
  have hexp : Real.exp (-120) = 1 / Real.exp 1 ^ 120 := by
    rw [Real.exp_one_pow, Real.exp_neg, one_div]; norm_num
  rw [hexp]
  have hpos : 0 < Real.exp 1 ^ 120 := by positivity
  rw [div_lt_iff₀ (by positivity), mul_one_div, mul_comm, ← mul_div_assoc,
    lt_div_iff₀ hpos]
  have hfac : (Nat.factorial 121 : ℝ) * (2.7182818286 : ℝ) ^ 120
      < 60 ^ 122 * 2 ^ 120 := by
    norm_num [Nat.factorial]
  calc (Nat.factorial 121 : ℝ) * Real.exp 1 ^ 120
      < (Nat.factorial 121 : ℝ) * (2.7182818286 : ℝ) ^ 120 :=
        mul_lt_mul_of_pos_left he (by positivity)
    _ < 60 ^ 122 * 2 ^ 120 := hfac

/-- Main certificate (`m = 60`): `∫_1^∞ s Q(s) ds < Q(2)`. -/
theorem integral_test_weight_lt : ∫ s in Ioi (1:ℝ), s * Q s < Q 2 := by
  have hQ2 : Q 2 = 2 ^ 120 * Real.exp (-120) := by
    unfold Q; norm_num
  rw [hQ2]
  exact lt_of_le_of_lt integral_Ioi_one_le factorial_bound

/-- Positivity of the first-order coefficient, given any nonnegative contribution `R`
of the atoms `k ≥ 3`: `Φ'(1) = Q(2) + R - ∫_1^∞ s Q(s) ds > 0`. -/
theorem first_order_coefficient_pos {R : ℝ} (hR : 0 ≤ R) :
    0 < (2 - 1) * Q 2 + R - ∫ s in Ioi (1:ℝ), s * Q s := by
  have := integral_test_weight_lt
  linarith

/-- `(1 - e^{-z}) log (1 - e^{-z}) = -e^{-z} + ∑_{k≥2} e^{-kz}/(k(k-1))`:
coefficient identity `-1/k + 1/(k-1) = 1/(k(k-1))`. -/
theorem entropy_atom_coeff {k : ℝ} (hk : 1 < k) :
    -1 / k + 1 / (k - 1) = 1 / (k * (k - 1)) := by
  have h0 : k ≠ 0 := by linarith
  have h1 : k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Atom weight in `Φ'(1)`: `k · (1/(k(k-1))) · (k-1)^2 = k - 1`. -/
theorem atom_weight {k : ℝ} (hk : 1 < k) :
    k * (1 / (k * (k - 1))) * (k - 1) ^ 2 = k - 1 := by
  have h0 : k ≠ 0 := by linarith
  have h1 : k - 1 ≠ 0 := by linarith
  field_simp

/-- `(-1)^k binom(β,k) = ∏_{j<k} (j - β) / k!`, the coefficient of `x^k` in `(1-x)^β`. -/
noncomputable def binomCoeff (β : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, ((j:ℝ) - β)) / (Nat.factorial k)

@[simp] theorem binomCoeff_zero (β : ℝ) : binomCoeff β 0 = 1 := by
  simp [binomCoeff]

/-- For `β ∈ (0,1)` all coefficients of `(1-x)^β` of order `k ≥ 1` are negative. -/
theorem binomCoeff_neg {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    binomCoeff β k < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  unfold binomCoeff
  rw [Finset.prod_range_succ']
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg
  · apply Finset.prod_pos
    intro j _
    have : (1:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    linarith
  · simp; linarith

end OperatorTheoryNotes.BernsteinPowerSubstitutionCounterexample
