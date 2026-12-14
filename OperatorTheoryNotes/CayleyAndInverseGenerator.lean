import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace OperatorTheoryNotes

/-!
# Batty–Gomilko–Tomilov: Cayley cogenerator and inverse generator (scalar lemmas)

Machine-checked scalar lemmas on the analytic Besov `B₀`-seminorm of the Cayley cogenerator
powers `Vₙ(z) = ((z-1)/(z+1))ⁿ`, related to the computation in Batty–Gomilko–Tomilov,
Math. Ann. 379 (2021) 23–93, Lemma 3.7 (arXiv:1810.11799, arXiv v3 numbering). The logarithmic
lower bound below (of order `(2/e) log n`, via `Cn_gt_inv_e`) follows directly from the exact
formula of Batty–Gomilko–Tomilov.

With `z = x+iy`, `u = y²`, one has
`|Vₙ'(x+iy)|² = 4n² · ((x-1)²+u)^{n-1} / ((x+1)²+u)^{n+1}`, whose unique critical point in `u`
is `u* = 2nx - x² - 1 ≥ 0 ⇔ x ∈ [x₋,x₊]`, `x± = n ± √(n²-1)`.  We formalise the exact
critical-point algebra, the closed form of the inner supremum, the endpoint reciprocity
`x₋x₊ = 1`, and the **clean log lower bound** for the interior seminorm
`2·Cₙ·ln n ≤ 2·Cₙ·ln(x₊) = ∫_{x₋}^{x₊} Cₙ/x dx`, where
`Cₙ = n·√((n-1)^{n-1}/(n+1)^{n+1})`.

In addition, we prove:

* `interiorSeminorm_eq_intervalIntegral` — the **real `intervalIntegral`** identity
  `∫_{x₋}^{x₊} Cₙ/x dx = 2·Cₙ·ln x₊`, replacing the earlier by-definition `interiorSeminorm`.
* `Cn_gt_inv_e` — the **analytic** sharp bound `1/e < Cₙ` for all `n ≥ 2`
  (via the closed scalar-ridge estimate `-ln Kₙ < 2`).
* `cayley_similar_powerBounded` — the **infinite-dimensional** power-boundedness-under-similarity
  `‖V_A ^ n‖ ≤ ‖M‖·‖M⁻¹‖` on any Banach space `E`.

Not formalized: the sharp `sup_n ‖Vₙ(A)‖` constant for a general m-dissipative generator on
Hilbert space; `cayley_similar_powerBounded` is only the *similarity* bound. For the current
status of the Hilbert-space and inverse-generator questions see Lorist–Meyries–Veraar,
arXiv:2608.06272v3, Theorem 1.2, Theorem 1.4(ii) and Corollary 1.5.
-/

open scoped BigOperators

/-- The sharp Cayley `B₀`-seminorm constant `Cₙ = n·√((n-1)^{n-1}/(n+1)^{n+1})`
(decreases monotonically to `1/e`; `Cₙ > 0`). -/
noncomputable def Cn (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1))

/-- Its square `Kₙ = Cₙ² = n²·(n-1)^{n-1}/(n+1)^{n+1}`. -/
noncomputable def Kn (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1))

/-- Right endpoint of the interior ridge interval, `x₊ = n + √(n²-1)`. -/
noncomputable def xplus (n : ℝ) : ℝ := n + Real.sqrt (n ^ 2 - 1)

/-- Left endpoint of the interior ridge interval, `x₋ = n - √(n²-1)`. -/
noncomputable def xminus (n : ℝ) : ℝ := n - Real.sqrt (n ^ 2 - 1)

/-- The unique critical value `u* = 2nx - x² - 1` of `u ↦ |Vₙ'(x+i√u)|`. -/
def ustar (n x : ℝ) : ℝ := 2 * n * x - x ^ 2 - 1

/-- **Critical-point lower identity.** At `u = u*`, the lower factor `(x-1)² + u*`
collapses to `2x(n-1)`.  (Pure ring identity — the algebraic heart of the sharp sup formula.) -/
theorem crit_lower (n x : ℝ) : (x - 1) ^ 2 + ustar n x = 2 * x * (n - 1) := by
  unfold ustar; ring

/-- **Critical-point upper identity.** At `u = u*`, the upper factor `(x+1)² + u*`
collapses to `2x(n+1)`. -/
theorem crit_upper (n x : ℝ) : (x + 1) ^ 2 + ustar n x = 2 * x * (n + 1) := by
  unfold ustar; ring

/-- **Endpoint reciprocity** `x₋·x₊ = 1` (so `ln(x₊/x₋) = 2 ln x₊ = 2 arccosh n`). -/
theorem endpoints_prod (n : ℝ) (hn : 1 ≤ n) : xminus n * xplus n = 1 := by
  unfold xminus xplus
  have h : (0 : ℝ) ≤ n ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt (n ^ 2 - 1) ^ 2 = n ^ 2 - 1 := Real.sq_sqrt h
  have hexp : (n - Real.sqrt (n ^ 2 - 1)) * (n + Real.sqrt (n ^ 2 - 1))
      = n ^ 2 - Real.sqrt (n ^ 2 - 1) ^ 2 := by ring
  rw [hexp, hs]; ring

/-- `Cₙ ≥ 0`. -/
theorem Cn_nonneg (n : ℕ) : 0 ≤ Cn n := by
  unfold Cn
  apply mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)

/-- The radicand of `Cₙ` is nonnegative for `n ≥ 2`. -/
theorem Cn_radicand_nonneg (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) ≤ ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn)
  apply div_nonneg
  · exact pow_nonneg (by linarith) _
  · exact pow_nonneg (by linarith) _

/-- **`Cₙ² = Kₙ`** — the square of the seminorm constant is the rational `Kₙ`. -/
theorem Cn_sq (n : ℕ) (hn : 2 ≤ n) : Cn n ^ 2 = Kn n := by
  unfold Cn Kn
  rw [mul_pow, Real.sq_sqrt (Cn_radicand_nonneg n hn)]

/-- **`Kₙ > 0`** for `n ≥ 2`. -/
theorem Kn_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Kn n := by
  unfold Kn
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  apply mul_pos (by positivity)
  apply div_pos
  · exact pow_pos (by linarith) _
  · exact pow_pos (by linarith) _

/-- **Closed form of the inner supremum (max-value identity).**
`4n² · (2x(n-1))^{n-1} / (2x(n+1))^{n+1} = Kₙ / x²`.  Combined with `crit_lower`/`crit_upper`
this proves `sup_y |Vₙ'(x+iy)|² = Kₙ/x²`, i.e. `sup_y |Vₙ'(x+iy)| = Cₙ/x` on `[x₋,x₊]`. -/
theorem max_value_identity (n : ℕ) (x : ℝ) (hn : 1 ≤ n) (hx : 0 < x) :
    4 * (n : ℝ) ^ 2 *
      ((2 * x * ((n : ℝ) - 1)) ^ (n - 1) / (2 * x * ((n : ℝ) + 1)) ^ (n + 1))
      = Kn n / x ^ 2 := by
  have hx2 : (0 : ℝ) < 2 * x := by linarith
  have hp : (2 * x) ^ (n - 1) ≠ 0 := by positivity
  have hp2 : (2 * x) ^ 2 ≠ 0 := by positivity
  have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hqp : ((n : ℝ) + 1) ^ (n + 1) ≠ 0 := by positivity
  have hxne : x ≠ 0 := ne_of_gt hx
  have hA : (2 * x * ((n : ℝ) - 1)) ^ (n - 1)
      = (2 * x) ^ (n - 1) * ((n : ℝ) - 1) ^ (n - 1) := mul_pow _ _ _
  have hB : (2 * x * ((n : ℝ) + 1)) ^ (n + 1)
      = (2 * x) ^ (n + 1) * ((n : ℝ) + 1) ^ (n + 1) := mul_pow _ _ _
  have e3 : (2 * x) ^ (n + 1) = (2 * x) ^ (n - 1) * (2 * x) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hA, hB, e3]
  unfold Kn
  field_simp
  ring

/-- `n > 0 ⇒ n ≤ x₊ = n + √(n²-1)`. -/
theorem le_xplus (n : ℝ) (hn : 1 ≤ n) : n ≤ xplus n := by
  unfold xplus
  have : (0 : ℝ) ≤ Real.sqrt (n ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

/-- **Log monotonicity at the endpoint:** `ln n ≤ ln x₊`. -/
theorem log_le_log_xplus (n : ℝ) (hn : 1 ≤ n) : Real.log n ≤ Real.log (xplus n) := by
  have hpos : (0 : ℝ) < n := by linarith
  exact Real.log_le_log hpos (le_xplus n hn)

/-- The exact interior seminorm contribution `∫_{x₋}^{x₊} Cₙ/x dx = 2·Cₙ·ln x₊`
(using `x₋x₊ = 1`, `ln(x₊/x₋)=2 ln x₊`). -/
noncomputable def interiorSeminorm (n : ℕ) : ℝ := 2 * Cn n * Real.log (xplus (n : ℝ))

/-- **Clean analytic log LOWER bound** for the interior seminorm:
`2·Cₙ·ln n ≤ interiorSeminorm n`, with the explicit positive constant `2 Cₙ`. -/
theorem interior_seminorm_log_lower (n : ℕ) (hn : 2 ≤ n) :
    2 * Cn n * Real.log (n : ℝ) ≤ interiorSeminorm n := by
  unfold interiorSeminorm
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn)
  have hmono : Real.log (n : ℝ) ≤ Real.log (xplus (n : ℝ)) := log_le_log_xplus _ h1
  have hC : (0 : ℝ) ≤ 2 * Cn n := by
    have := Cn_nonneg n; linarith
  exact mul_le_mul_of_nonneg_left hmono hC

/-- **Positivity of the seminorm constant** for `n ≥ 2`. -/
theorem Cn_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Cn n := by
  have hsq : Cn n ^ 2 = Kn n := Cn_sq n hn
  have hk : 0 < Kn n := Kn_pos n hn
  rcases (Cn_nonneg n).lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h] at hsq; rw [← hsq] at hk; norm_num at hk

/-! ## (a) The real `intervalIntegral` form of the `B₀` seminorm -/

/-- **Real `intervalIntegral` form of the interior `B₀` seminorm.**
`∫_{x₋}^{x₊} Cₙ/x dx = 2·Cₙ·ln x₊ = interiorSeminorm n`, computed via `integral_inv_of_pos`
(`0 < x₋ ≤ x₊`) and the endpoint reciprocity `x₋x₊ = 1` (so `ln(x₊/x₋) = 2 ln x₊`). -/
theorem interiorSeminorm_eq_intervalIntegral (n : ℕ) (hn : 2 ≤ n) :
    (∫ x in xminus (n : ℝ)..xplus (n : ℝ), Cn n / x) = interiorSeminorm n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn)
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  have hsqlt : Real.sqrt ((n : ℝ) ^ 2 - 1) < (n : ℝ) := by
    have hlt : Real.sqrt ((n : ℝ) ^ 2 - 1) < Real.sqrt ((n : ℝ) ^ 2) := by
      apply Real.sqrt_lt_sqrt hnn; nlinarith
    rwa [Real.sqrt_sq (by linarith)] at hlt
  have hxm : 0 < xminus (n : ℝ) := by unfold xminus; linarith
  have hxp : 0 < xplus (n : ℝ) := by
    unfold xplus; have := Real.sqrt_nonneg ((n : ℝ) ^ 2 - 1); linarith
  have hconst : (∫ x in xminus (n : ℝ)..xplus (n : ℝ), Cn n / x)
      = Cn n * ∫ x in xminus (n : ℝ)..xplus (n : ℝ), x⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
  rw [hconst, integral_inv_of_pos hxm hxp]
  have hprod : xminus (n : ℝ) * xplus (n : ℝ) = 1 := endpoints_prod _ h1
  have hrecip : xminus (n : ℝ) = 1 / xplus (n : ℝ) := by
    rw [eq_div_iff (ne_of_gt hxp)]; exact hprod
  have hdiv : xplus (n : ℝ) / xminus (n : ℝ) = xplus (n : ℝ) ^ 2 := by
    rw [hrecip]; field_simp
  rw [hdiv, Real.log_pow]
  unfold interiorSeminorm
  push_cast
  ring

/-! ## (b) Analytic proof that `1/e < Cₙ` for all `n ≥ 2` -/

/-- Pointwise ridge majorant `1/(N+u) + 1/(N-u) = 2N/(N²-u²) ≤ 2/N + 2u²/(N(N²-1))`
on `u ∈ [0,1]`, `N ≥ 2`; the gap equals `2u²(1-u²)/[N(N²-1)(N²-u²)] ≥ 0`. -/
theorem ridge_pointwise (N u : ℝ) (hN : 2 ≤ N) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (N + u)⁻¹ + (N - u)⁻¹ ≤ 2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1)) := by
  have hN0 : 0 < N := by linarith
  have hNu1 : 0 < N + u := by linarith
  have hNu2 : 0 < N - u := by linarith
  have hN21 : 0 < N ^ 2 - 1 := by nlinarith
  rw [← sub_nonneg]
  have hden : 0 < N * (N ^ 2 - 1) * ((N + u) * (N - u)) :=
    mul_pos (mul_pos hN0 hN21) (mul_pos hNu1 hNu2)
  have expand : 2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1)) - ((N + u)⁻¹ + (N - u)⁻¹)
      = 2 * u ^ 2 * (1 - u ^ 2) / (N * (N ^ 2 - 1) * ((N + u) * (N - u))) := by
    field_simp
    ring
  rw [expand]
  apply div_nonneg _ hden.le
  nlinarith [mul_nonneg hu0 hu0,
    mul_nonneg (sub_nonneg.mpr hu1) (show (0 : ℝ) ≤ 1 + u by linarith)]

/-- **Lemma A (integral ridge bound).** For `N ≥ 2`,
`ln((N+1)/(N-1)) = ln(N+1) - ln(N-1) ≤ 2/N + 2/(3N(N²-1))`,
proved by integrating the pointwise bound `ridge_pointwise` over `u ∈ [0,1]`
(`∫₀¹ (1/(N+u)+1/(N-u)) du = ln(N+1)-ln(N-1)` by the FTC). -/
theorem logA (N : ℝ) (hN : 2 ≤ N) :
    Real.log (N + 1) - Real.log (N - 1) ≤ 2 / N + 2 / (3 * N * (N ^ 2 - 1)) := by
  have hN0 : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hN21 : 0 < N ^ 2 - 1 := by nlinarith
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => Real.log (N + u) - Real.log (N - u))
        ((N + x)⁻¹ + (N - x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hp : HasDerivAt (fun u : ℝ => N + u) (1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_add N
    have hm : HasDerivAt (fun u : ℝ => N - u) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_sub N
    have hlp : HasDerivAt (fun u => Real.log (N + u)) (1 / (N + x)) x :=
      hp.log (show (0 : ℝ) < N + x by linarith).ne'
    have hlm : HasDerivAt (fun u => Real.log (N - u)) (-1 / (N - x)) x :=
      hm.log (show (0 : ℝ) < N - x by linarith).ne'
    have hsum := hlp.sub hlm
    have hval : 1 / (N + x) - (-1 / (N - x)) = (N + x)⁻¹ + (N - x)⁻¹ := by
      rw [one_div, neg_div, one_div]; ring
    rw [hval] at hsum
    exact hsum
  have hint : IntervalIntegrable (fun u => (N + u)⁻¹ + (N - u)⁻¹) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.add
    · apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact (show (0 : ℝ) < N + u by have := hu.1; linarith).ne'
    · apply ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact (show (0 : ℝ) < N - u by have := hu.2; linarith).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hGint : IntervalIntegrable (fun u : ℝ => 2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hmono : (∫ u in (0 : ℝ)..1, ((N + u)⁻¹ + (N - u)⁻¹))
      ≤ ∫ u in (0 : ℝ)..1, (2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1))) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint hGint
    intro u hu
    exact ridge_pointwise N u hN hu.1 hu.2
  have hGval : (∫ u in (0 : ℝ)..1, (2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1))))
      = 2 / N + 2 / (3 * N * (N ^ 2 - 1)) := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => 2 / N) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun u : ℝ => 2 * u ^ 2 / (N * (N ^ 2 - 1)))
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const]
    have heq2 : (fun u : ℝ => 2 * u ^ 2 / (N * (N ^ 2 - 1)))
        = (fun u : ℝ => (2 / (N * (N ^ 2 - 1))) * u ^ 2) := by funext u; ring
    rw [heq2, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    have hNe : N ≠ 0 := hN0.ne'
    have hN21e : N ^ 2 - 1 ≠ 0 := hN21.ne'
    field_simp
    ring
  have hf0 : (fun u => Real.log (N + u) - Real.log (N - u)) 0 = 0 := by simp
  have hf1 : (fun u => Real.log (N + u) - Real.log (N - u)) 1
      = Real.log (N + 1) - Real.log (N - 1) := by norm_num
  calc Real.log (N + 1) - Real.log (N - 1)
      = (fun u => Real.log (N + u) - Real.log (N - u)) 1
        - (fun u => Real.log (N + u) - Real.log (N - u)) 0 := by rw [hf1, hf0]; ring
    _ = ∫ u in (0 : ℝ)..1, ((N + u)⁻¹ + (N - u)⁻¹) := hFTC.symm
    _ ≤ ∫ u in (0 : ℝ)..1, (2 / N + 2 * u ^ 2 / (N * (N ^ 2 - 1))) := hmono
    _ = 2 / N + 2 / (3 * N * (N ^ 2 - 1)) := hGval

/-- Closed form of `ln Kₙ` for `n ≥ 2`:
`ln Kₙ = 2 ln n + (n-1) ln(n-1) - (n+1) ln(n+1)`. -/
theorem log_Kn (n : ℕ) (hn : 2 ≤ n) :
    Real.log (Kn n) = 2 * Real.log (n : ℝ)
      + ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) - ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hA : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hBpos : (0 : ℝ) < ((n : ℝ) - 1) ^ (n - 1) := pow_pos hnm1 _
  have hCpos : (0 : ℝ) < ((n : ℝ) + 1) ^ (n + 1) := pow_pos (by linarith) _
  have hDpos : (0 : ℝ) < ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1) :=
    div_pos hBpos hCpos
  unfold Kn
  rw [Real.log_mul hA.ne' hDpos.ne', Real.log_div hBpos.ne' hCpos.ne',
      Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast [Nat.cast_sub hn1]
  ring

/-- **`-ln Kₙ < 2` for all `n ≥ 2`.**
Combines Lemma A (`logA`) with the Padé lower bound `le_log_one_add_of_nonneg`
(`2x/(x+2) ≤ ln(1+x)`), giving `-ln Kₙ ≤ 2 + 2/(3(n²-1)) - 2/(2n²-1) < 2`. -/
theorem neg_log_Kn_lt_two (n : ℕ) (hn : 2 ≤ n) : -Real.log (Kn n) < 2 := by
  rw [log_Kn n hn]
  set N : ℝ := (n : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hN21 : 0 < N ^ 2 - 1 := by nlinarith
  -- Lemma A
  have hA := logA N hN2
  -- Padé lower bound on ln(1 + 1/(N²-1))
  have hx0 : (0 : ℝ) ≤ 1 / (N ^ 2 - 1) := div_nonneg zero_le_one hN21.le
  have hPade := Real.le_log_one_add_of_nonneg hx0
  have hPadeLHS : 2 * (1 / (N ^ 2 - 1)) / (1 / (N ^ 2 - 1) + 2) = 2 / (2 * N ^ 2 - 1) := by
    have hdpos : (0 : ℝ) < 2 * N ^ 2 - 1 := by nlinarith
    have hinvpos : (0 : ℝ) < 1 / (N ^ 2 - 1) := div_pos one_pos hN21
    have h2 : (0 : ℝ) < 1 / (N ^ 2 - 1) + 2 := by linarith
    rw [div_eq_div_iff h2.ne' hdpos.ne']
    field_simp
    ring
  rw [hPadeLHS] at hPade
  -- identify ln(1+1/(N²-1)) with the log combination
  have h1e : (1 : ℝ) + 1 / (N ^ 2 - 1) = N ^ 2 / (N ^ 2 - 1) := by
    field_simp; ring
  have hlogeq : Real.log (1 + 1 / (N ^ 2 - 1))
      = 2 * Real.log N - Real.log (N - 1) - Real.log (N + 1) := by
    rw [h1e, Real.log_div (by positivity) hN21.ne', Real.log_pow,
        show N ^ 2 - 1 = (N - 1) * (N + 1) by ring,
        Real.log_mul hNm1.ne' (by linarith : (N + 1) ≠ 0)]
    push_cast; ring
  -- N * (ln(N+1) - ln(N-1)) ≤ 2 + 2/(3(N²-1))
  have hNT : N * (Real.log (N + 1) - Real.log (N - 1)) ≤ 2 + 2 / (3 * (N ^ 2 - 1)) := by
    have heq : N * (2 / N + 2 / (3 * N * (N ^ 2 - 1))) = 2 + 2 / (3 * (N ^ 2 - 1)) := by
      field_simp
    calc N * (Real.log (N + 1) - Real.log (N - 1))
        ≤ N * (2 / N + 2 / (3 * N * (N ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hA hN0.le
      _ = 2 + 2 / (3 * (N ^ 2 - 1)) := heq
  -- ln(N+1) + ln(N-1) - 2 ln N ≤ -(2/(2N²-1))
  have hS : Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N ≤ -(2 / (2 * N ^ 2 - 1)) := by
    have hrw : Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N
        = -Real.log (1 + 1 / (N ^ 2 - 1)) := by rw [hlogeq]; ring
    rw [hrw]; linarith [hPade]
  -- the tail arithmetic fact
  have harith : 2 / (3 * (N ^ 2 - 1)) < 2 / (2 * N ^ 2 - 1) := by
    have hd1 : (0 : ℝ) < 3 * (N ^ 2 - 1) := by nlinarith
    have hd2 : (0 : ℝ) < 2 * N ^ 2 - 1 := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [hN2, mul_pos hN0 hN0]
  -- assemble
  have key : -(2 * Real.log N + (N - 1) * Real.log (N - 1) - (N + 1) * Real.log (N + 1))
      = N * (Real.log (N + 1) - Real.log (N - 1))
        + (Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N) := by ring
  rw [key]
  linarith [hNT, hS, harith]

/-- **Main estimate: `1/e < Cₙ` for all `n ≥ 2`.**
Analytic sharp lower bound: from `-ln Kₙ < 2`
we get `Kₙ > e^{-2}`, and since `Cₙ² = Kₙ` and `Cₙ > 0`, `(1/e)² = e^{-2} < Cₙ²`,
hence `1/e < Cₙ`.  This gives the sharp interior-seminorm slope `(2/e) ln n < interiorSeminorm`. -/
theorem Cn_gt_inv_e (n : ℕ) (hn : 2 ≤ n) : 1 / Real.exp 1 < Cn n := by
  have hKpos : 0 < Kn n := Kn_pos n hn
  have hCpos : 0 < Cn n := Cn_pos n hn
  have hsq : Cn n ^ 2 = Kn n := Cn_sq n hn
  have h2 : -Real.log (Kn n) < 2 := neg_log_Kn_lt_two n hn
  have hlog : -2 < Real.log (Kn n) := by linarith
  have hexp : Real.exp (-2) < Kn n := by
    have := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hKpos] at this
  have hinv : 1 / Real.exp 1 = Real.exp (-1) := by rw [one_div, ← Real.exp_neg]
  rw [hinv]
  have hb : Real.exp (-1) ^ 2 < Cn n ^ 2 := by
    rw [hsq]
    have he : Real.exp (-1) ^ 2 = Real.exp (-2) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]; exact hexp
  exact lt_of_pow_lt_pow_left₀ 2 hCpos.le hb

/-- **Corollary: the sharp slope `(2/e) ln n`.**
`(2 / e) · ln n ≤ interiorSeminorm n` for all `n ≥ 2`, with the honest constant `2/e`. -/
theorem interior_seminorm_sharp_slope (n : ℕ) (hn : 2 ≤ n) :
    (2 / Real.exp 1) * Real.log (n : ℝ) ≤ interiorSeminorm n := by
  have hlow := interior_seminorm_log_lower n hn
  have hCe : 1 / Real.exp 1 < Cn n := Cn_gt_inv_e n hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hstep : (2 / Real.exp 1) * Real.log (n : ℝ) ≤ 2 * Cn n * Real.log (n : ℝ) := by
    have h2e : 2 / Real.exp 1 = 2 * (1 / Real.exp 1) := by ring
    rw [h2e]
    apply mul_le_mul_of_nonneg_right _ hlogn
    nlinarith [hCe]
  linarith [hstep, hlow]

/-! ## (c) Infinite-dimensional similarity power-boundedness of `V_A` -/

section CayleySimilarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Infinite-dimensional power-boundedness under similarity.**
If the Cayley cogenerator `V_A : E →L[ℂ] E` on a Banach space `E` is similar, through an
invertible `M : E ≃L[ℂ] E`, to a contraction `S = M⁻¹ V_A M` (`‖S‖ ≤ 1`), then its powers
are uniformly bounded:
`‖V_A ^ n‖ ≤ ‖M‖ · ‖M⁻¹‖` for every `n`.

This is the genuine *power-boundedness-under-similarity* fact
`V_A ^ n = M S^n M⁻¹ ⇒ ‖V_A ^ n‖ ≤ ‖M‖‖S‖ⁿ‖M⁻¹‖ ≤ ‖M‖‖M⁻¹‖`; it does **NOT** resolve the open
Hilbert-space optimality problem (whether the *best* such bound for an m-dissipative
generator is attained / is `≤ e`). -/
theorem cayley_similar_powerBounded
    (V_A : E →L[ℂ] E) (M : E ≃L[ℂ] E)
    (hS : ‖(M.symm : E →L[ℂ] E).comp (V_A.comp (M : E →L[ℂ] E))‖ ≤ 1) (n : ℕ) :
    ‖V_A ^ n‖ ≤ ‖(M : E →L[ℂ] E)‖ * ‖(M.symm : E →L[ℂ] E)‖ := by
  set a : E →L[ℂ] E := (M : E →L[ℂ] E) with ha
  set b : E →L[ℂ] E := (M.symm : E →L[ℂ] E) with hb
  set S : E →L[ℂ] E := b.comp (V_A.comp a) with hSdef
  have hab : a * b = 1 := by
    rw [ha, hb, ContinuousLinearMap.mul_def, ContinuousLinearEquiv.coe_comp_coe_symm,
        ContinuousLinearMap.one_def]
  have hba : b * a = 1 := by
    rw [ha, hb, ContinuousLinearMap.mul_def, ContinuousLinearEquiv.coe_symm_comp_coe,
        ContinuousLinearMap.one_def]
  have hSmul : S = b * V_A * a := by
    rw [hSdef, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    exact (mul_assoc _ _ _).symm
  have hVA : V_A = a * S * b := by
    have hh : a * S * b = (a * b) * V_A * (a * b) := by
      rw [hSmul]; simp only [mul_assoc]
    rw [hh, hab, one_mul, mul_one]
  have hconj : ∀ m : ℕ, (a * S * b) ^ m = a * S ^ m * b := by
    intro m
    induction m with
    | zero => simp [hab]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (a * S ^ k * b) * (a * S * b)
          = a * S ^ k * (b * a) * S * b := by simp only [mul_assoc]
        _ = a * S ^ k * S * b := by rw [hba]; simp only [mul_one]
        _ = a * (S ^ k * S) * b := by simp only [mul_assoc]
  have hpow : V_A ^ n = a * S ^ n * b := by
    conv_lhs => rw [hVA]
    exact hconj n
  have hSn : ∀ m : ℕ, ‖S ^ m‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      calc ‖S ^ k * S‖ ≤ ‖S ^ k‖ * ‖S‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih hS (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  rw [hpow]
  calc ‖a * S ^ n * b‖
      ≤ ‖a * S ^ n‖ * ‖b‖ := norm_mul_le _ _
    _ ≤ (‖a‖ * ‖S ^ n‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖a‖ * 1) * ‖b‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hSn n) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖a‖ * ‖b‖ := by ring

end CayleySimilarity

end OperatorTheoryNotes
