import Mathlib

/-!
# Bernstein-cone phase boundary and the sectorial geometric mean

Algebraic core for the two open questions of A. Gomilko:

* **1408.1417 (Gomilko–Tomilov, Adv. Math. 283 (2015) 155–194), Appendix, question on `[ψ(z^α)]^{1/α}`.** For `ψ = 1 - e^{-z}` the special-Bernstein
  route to `[ψ(z^α)]^{1/α} ∈ BF` for all `α ∈ (0,1)` is unavailable, because
  `ψ ∉ SBF`: `z/ψ(z) = z/(1-e^{-z})` is not a Bernstein function.  Every Bernstein
  function is concave (`h'' ≤ 0`), so its 2nd Taylor coefficient is `≤ 0`; but the
  2nd Taylor coefficient of `z/(1-e^{-z})` is `1/12 > 0`.

* **1602.00494 (Batty–Gomilko–Tomilov, Adv. Math. 308 (2017) 896–940), Remark 4.5(1) (arXiv v2 numbering).** The positive direction of `(fg)^{1/2} ∈ F_X`
  rests on the 1/2-stable (Lévy–Smirnov) subordination kernel being nonnegative,
  the Balakrishnan integrand being nonnegative, and the geometric-mean angle
  halving `|θ₁|,|θ₂| ≤ ω ⇒ |(θ₁+θ₂)/2| ≤ ω`.

Every theorem below is `0 sorry` and uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace OperatorTheoryNotes.BernsteinPhaseAndSectorialMean

open scoped BigOperators

/-! ## Part 1 — the Bernstein-cone phase boundary (SBF obstruction). -/

/-- Taylor coefficients of `(1 - e^{-z})/z = ∑ (-1)^k/(k+1)! · z^k`. -/
def d (k : ℕ) : ℚ := (-1) ^ k / (k + 1).factorial

@[simp] lemma d0 : d 0 = 1 := by norm_num [d]
@[simp] lemma d1 : d 1 = -1 / 2 := by norm_num [d, Nat.factorial]
@[simp] lemma d2 : d 2 = 1 / 6 := by norm_num [d, Nat.factorial]

/-- A necessary condition, on a sequence `c` of Taylor coefficients at `0`, for the function
`h(z) = ∑ c k z^k` (assumed real-analytic at `0`) to be a Bernstein function: `h'` is completely
monotone, hence nonincreasing, so `h'' ≤ 0` and `c 2 = h''(0)/2 ≤ 0`.
Despite its name, `IsBernsteinSeries c` records only this one inequality `c 2 ≤ 0`; it is not
the definition of a Bernstein function.  Every Bernstein function analytic at `0` has Taylor
coefficients satisfying it, so `¬ IsBernsteinSeries c` excludes membership in BF, but
`IsBernsteinSeries c` by itself implies nothing about membership. -/
structure IsBernsteinSeries (c : ℕ → ℚ) : Prop where
  concave_at_zero : c 2 ≤ 0

/-- From the series-inversion recurrence `(d ⋆ b) n = [n = 0]` (which *defines* the
Taylor coefficients `b` of `z/(1-e^{-z}) = 1/((1-e^{-z})/z)`), one gets `b 2 = 1/12`. -/
theorem taylor_b2
    (b : ℕ → ℚ) (h0 : b 0 = 1)
    (h1 : ∑ k ∈ Finset.range 2, d k * b (1 - k) = 0)
    (h2 : ∑ k ∈ Finset.range 3, d k * b (2 - k) = 0) :
    b 2 = 1 / 12 := by
  have e1 : b 1 = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, d0, d1, h0, one_mul, mul_one] at h1
    linarith
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
    d0, d1, d2, h0, e1, one_mul, mul_one] at h2
  linarith

/-- **`1 - e^{-z}` is not a special Bernstein function.** The 2nd Taylor coefficient
`1/12 > 0` of `z/(1-e^{-z})` violates the concavity condition that every Bernstein
function satisfies.  Hence the SBF route of 1408.1417 (Appendix) that would give
`[ψ(z^α)]^{1/α} ∈ BF` for all `α ∈ (0,1)` is unavailable for `ψ = 1 - e^{-z}` — which
is why the question on `[ψ(z^α)]^{1/α}` stays open on `(1/2,1)` for this extremal ray. -/
theorem oneMinusExp_not_special_bernstein
    (b : ℕ → ℚ) (h0 : b 0 = 1)
    (h1 : ∑ k ∈ Finset.range 2, d k * b (1 - k) = 0)
    (h2 : ∑ k ∈ Finset.range 3, d k * b (2 - k) = 0) :
    ¬ IsBernsteinSeries b := by
  intro hb
  have hb2 : b 2 = 1 / 12 := taylor_b2 b h0 h1 h2
  have hc := hb.concave_at_zero
  rw [hb2] at hc
  norm_num at hc

/-! ## Part 2 — the sectorial geometric mean `(fg)^{1/2}` (positive-direction kernels). -/

/-- The 1/2-stable (Lévy–Smirnov) subordination kernel appearing in
`e^{-t√L} = ∫₀^∞ μ_t(s) e^{-sL} ds`. -/
noncomputable def subKernel (t s : ℝ) : ℝ :=
  t / (2 * Real.sqrt Real.pi) * (1 / Real.sqrt (s ^ 3)) * Real.exp (-(t ^ 2) / (4 * s))

/-- The subordination kernel is nonnegative for `t ≥ 0`, `s > 0`:
this is the positivity that carries boundedness/angle through the geometric mean. -/
theorem subKernel_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) : 0 ≤ subKernel t s := by
  unfold subKernel
  have hden : (0 : ℝ) < 2 * Real.sqrt Real.pi := by
    have := Real.sqrt_pos.mpr Real.pi_pos; linarith
  have hA : 0 ≤ t / (2 * Real.sqrt Real.pi) := div_nonneg ht hden.le
  have hB : 0 ≤ 1 / Real.sqrt (s ^ 3) := by positivity
  have hC : 0 ≤ Real.exp (-(t ^ 2) / (4 * s)) := (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg hA hB) hC

/-- The Balakrishnan integrand `s^{-1/2} · x/(s+x)` of
`(BC)^{1/2} = (1/π)∫₀^∞ s^{-1/2} BC (s+BC)^{-1} ds` is nonnegative on the spectrum
(`x ≥ 0`, `s > 0`); hence the square root is a positive superposition. -/
theorem balakrishnan_integrand_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    0 ≤ (1 / Real.sqrt s) * (x / (s + x)) := by
  have hsx : (0 : ℝ) < s + x := by linarith
  have h1 : 0 ≤ 1 / Real.sqrt s := by positivity
  have h2 : 0 ≤ x / (s + x) := div_nonneg hx hsx.le
  exact mul_nonneg h1 h2

/-- **Geometric-mean angle halving.** If `f(A), g(A)` are sectorial of angle `ω`
(eigen-arguments in `[-ω, ω]`), then the geometric mean `(fg)^{1/2}` has
eigen-arguments `(θ₁+θ₂)/2 ∈ [-ω, ω]`, i.e. it is again sectorial of angle `ω`
(equivalently `(fg)(A) ∈ Sect(2ω)`). -/
theorem geom_mean_angle_halving {ω θ₁ θ₂ : ℝ}
    (h₁ : |θ₁| ≤ ω) (h₂ : |θ₂| ≤ ω) : |(θ₁ + θ₂) / 2| ≤ ω := by
  have htri : |θ₁ + θ₂| ≤ |θ₁| + |θ₂| := abs_add_le θ₁ θ₂
  rw [abs_div, show |(2 : ℝ)| = 2 from by norm_num]
  linarith

end OperatorTheoryNotes.BernsteinPhaseAndSectorialMean
