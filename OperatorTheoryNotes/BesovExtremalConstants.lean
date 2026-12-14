import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace OperatorTheoryNotes.BesovExtremalConstants

/-!
# Extremal constants for Cayley–Besov estimates

For `Cₙ = n · √((n−1)^{n−1}/(n+1)^{n+1})` we prove

* `Cn_succ_lt`: strict decrease `C_{n+1} < Cₙ` for `n ≥ 2`;
* `Cn_sandwich`: `e⁻¹ < Cₙ < e⁻¹ (1 + 1/(2(n²−1)))`;
* `tendsto_Cn_inv_e`: `Cₙ → e⁻¹`;
* `isGreatest_u_exp_neg_u`, `u_exp_neg_u_eq_iff`: `sup_{u>0} u e^{−u} = e⁻¹`, attained only at `u = 1`;
* `ridge_R1`, `ridge_R2`: the constants `3√3/(4 e^{3/2})` and `2 e^{−2}`.

These constants appear in the work of Gomilko and Tomilov (J. Funct. Anal. 287(1) (2024) 110426; arXiv:2403.14411) and in
related work (Batty–Gomilko–Tomilov, Oper. Theory Adv. Appl. (2023) 27–60, arXiv:2202.03143; arXiv:2607.10507). The optimality of the constants on Hilbert
space is not addressed.
-/

open scoped BigOperators
open Filter Topology

/-- The sharp Cayley `B₀` ridge constant `Cₙ = n·√((n-1)^{n-1}/(n+1)^{n+1})`. -/
noncomputable def Cn (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1))

/-- Its square `Kₙ = Cₙ² = n²·(n-1)^{n-1}/(n+1)^{n+1}`. -/
noncomputable def Kn (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1))

/-! ### Basic positivity / square facts  -/

theorem Cn_nonneg (n : ℕ) : 0 ≤ Cn n := by
  unfold Cn
  exact mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)

theorem Cn_radicand_nonneg (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) ≤ ((n : ℝ) - 1) ^ (n - 1) / ((n : ℝ) + 1) ^ (n + 1) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num) hn)
  exact div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

theorem Cn_sq (n : ℕ) (hn : 2 ≤ n) : Cn n ^ 2 = Kn n := by
  unfold Cn Kn
  rw [mul_pow, Real.sq_sqrt (Cn_radicand_nonneg n hn)]

theorem Kn_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Kn n := by
  unfold Kn
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine mul_pos (by positivity) (div_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))

theorem Cn_pos (n : ℕ) (hn : 2 ≤ n) : 0 < Cn n := by
  have hsq : Cn n ^ 2 = Kn n := Cn_sq n hn
  have hk : 0 < Kn n := Kn_pos n hn
  rcases (Cn_nonneg n).lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h] at hsq; rw [← hsq] at hk; norm_num at hk

/-- `Cₙ = √Kₙ` for `n ≥ 2`. -/
theorem Cn_eq_sqrt_Kn (n : ℕ) (hn : 2 ≤ n) : Cn n = Real.sqrt (Kn n) := by
  rw [← Cn_sq n hn, Real.sqrt_sq (Cn_nonneg n)]

/-! ### Reproduced lower-bound infrastructure (`1/e < Cₙ`) -/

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

theorem neg_log_Kn_lt_two (n : ℕ) (hn : 2 ≤ n) : -Real.log (Kn n) < 2 := by
  rw [log_Kn n hn]
  set N : ℝ := (n : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hN21 : 0 < N ^ 2 - 1 := by nlinarith
  have hA := logA N hN2
  have hx0 : (0 : ℝ) ≤ 1 / (N ^ 2 - 1) := div_nonneg zero_le_one hN21.le
  have hPade := Real.le_log_one_add_of_nonneg hx0
  have hPadeLHS : 2 * (1 / (N ^ 2 - 1)) / (1 / (N ^ 2 - 1) + 2) = 2 / (2 * N ^ 2 - 1) := by
    have hdpos : (0 : ℝ) < 2 * N ^ 2 - 1 := by nlinarith
    have h2 : (0 : ℝ) < 1 / (N ^ 2 - 1) + 2 := by positivity
    rw [div_eq_div_iff h2.ne' hdpos.ne']
    field_simp
    ring
  rw [hPadeLHS] at hPade
  have h1e : (1 : ℝ) + 1 / (N ^ 2 - 1) = N ^ 2 / (N ^ 2 - 1) := by
    field_simp; ring
  have hlogeq : Real.log (1 + 1 / (N ^ 2 - 1))
      = 2 * Real.log N - Real.log (N - 1) - Real.log (N + 1) := by
    rw [h1e, Real.log_div (by positivity) hN21.ne', Real.log_pow,
        show N ^ 2 - 1 = (N - 1) * (N + 1) by ring,
        Real.log_mul hNm1.ne' (by linarith : (N + 1) ≠ 0)]
    push_cast; ring
  have hNT : N * (Real.log (N + 1) - Real.log (N - 1)) ≤ 2 + 2 / (3 * (N ^ 2 - 1)) := by
    have heq : N * (2 / N + 2 / (3 * N * (N ^ 2 - 1))) = 2 + 2 / (3 * (N ^ 2 - 1)) := by
      field_simp
    calc N * (Real.log (N + 1) - Real.log (N - 1))
        ≤ N * (2 / N + 2 / (3 * N * (N ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hA hN0.le
      _ = 2 + 2 / (3 * (N ^ 2 - 1)) := heq
  have hS : Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N ≤ -(2 / (2 * N ^ 2 - 1)) := by
    have hrw : Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N
        = -Real.log (1 + 1 / (N ^ 2 - 1)) := by rw [hlogeq]; ring
    rw [hrw]; linarith [hPade]
  have harith : 2 / (3 * (N ^ 2 - 1)) < 2 / (2 * N ^ 2 - 1) := by
    have hd1 : (0 : ℝ) < 3 * (N ^ 2 - 1) := by nlinarith
    have hd2 : (0 : ℝ) < 2 * N ^ 2 - 1 := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [hN2, mul_pos hN0 hN0]
  have key : -(2 * Real.log N + (N - 1) * Real.log (N - 1) - (N + 1) * Real.log (N + 1))
      = N * (Real.log (N + 1) - Real.log (N - 1))
        + (Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N) := by ring
  rw [key]
  linarith [hNT, hS, harith]

/-- **Lower sandwich: `e⁻¹ < Cₙ` for all `n ≥ 2`.** -/
theorem inv_e_lt_Cn (n : ℕ) (hn : 2 ≤ n) : Real.exp (-1) < Cn n := by
  have hKpos : 0 < Kn n := Kn_pos n hn
  have hCpos : 0 < Cn n := Cn_pos n hn
  have hsq : Cn n ^ 2 = Kn n := Cn_sq n hn
  have h2 : -Real.log (Kn n) < 2 := neg_log_Kn_lt_two n hn
  have hlog : -2 < Real.log (Kn n) := by linarith
  have hexp : Real.exp (-2) < Kn n := by
    have := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hKpos] at this
  have hb : Real.exp (-1) ^ 2 < Cn n ^ 2 := by
    rw [hsq]
    have he : Real.exp (-1) ^ 2 = Real.exp (-2) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]; exact hexp
  exact lt_of_pow_lt_pow_left₀ 2 hCpos.le hb

/-! ### strict monotonicity `C_{n+1} < C_n` -/

/-- Auxiliary `g(t) = log(1+t) - log(1-t) - 2t`, strictly increasing on `[0,1)`, `g 0 = 0`. -/
noncomputable def gAux (t : ℝ) : ℝ := Real.log (1 + t) - Real.log (1 - t) - 2 * t

theorem gAux_hasDerivAt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt gAux (1 / (1 + t) - -1 / (1 - t) - 2 * 1) t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : (0 : ℝ) < 1 - t := by linarith
  have e1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t :=
    ((hasDerivAt_id t).const_add 1).log h1.ne'
  have e2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - t)) t :=
    ((hasDerivAt_id t).const_sub 1).log h2.ne'
  have e3 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) t := (hasDerivAt_id t).const_mul 2
  exact (e1.sub e2).sub e3

/-- `2s < log(1+s) - log(1-s)` for `s ∈ (0,1)` (strict artanh bound). -/
theorem two_mul_lt_log_sub (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * s < Real.log (1 + s) - Real.log (1 - s) := by
  have hmono : StrictMonoOn gAux (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · exact fun t ht => (gAux_hasDerivAt t ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      rw [(gAux_hasDerivAt t ht0.le ht1).deriv]
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have h2 : (0 : ℝ) < 1 - t := by linarith
      have e : 1 / (1 + t) - -1 / (1 - t) - 2 * 1 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp; ring
      rw [e]
      exact div_pos (by positivity) (mul_pos h1 h2)
  have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  have hsmem : s ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hs0, hs1⟩
  have hlt := hmono h0mem hsmem hs0
  have hg0 : gAux 0 = 0 := by unfold gAux; simp
  rw [hg0] at hlt
  unfold gAux at hlt
  linarith

/-- `2/x < log(x+1) - log(x-1)` for `x > 1`. -/
theorem log_ratio_gt (x : ℝ) (hx : 1 < x) :
    2 / x < Real.log (x + 1) - Real.log (x - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have hxp1 : x + 1 ≠ 0 := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hs0 : 0 < 1 / x := by positivity
  have hs1 : 1 / x < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hkey := two_mul_lt_log_sub (1 / x) hs0 hs1
  have ha : (1 : ℝ) + 1 / x = (x + 1) / x := by field_simp
  have hb : (1 : ℝ) - 1 / x = (x - 1) / x := by field_simp
  rw [ha, hb, Real.log_div hxp1 hx0, Real.log_div hxm1 hx0] at hkey
  have h2 : 2 * (1 / x) = 2 / x := by ring
  linarith

/-- The real continuation `Fc x = 2 log x + (x-1)log(x-1) - (x+1)log(x+1)` with `Fc n = log Kₙ`. -/
noncomputable def Fc (x : ℝ) : ℝ :=
  2 * Real.log x + (x - 1) * Real.log (x - 1) - (x + 1) * Real.log (x + 1)

theorem Fc_hasDerivAt (x : ℝ) (hx : 1 < x) :
    HasDerivAt Fc (2 * x⁻¹ + Real.log (x - 1) - Real.log (x + 1)) x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : (0 : ℝ) < x - 1 := by linarith
  have hxp1 : (0 : ℝ) < x + 1 := by linarith
  have fa : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 * x⁻¹) x :=
    (Real.hasDerivAt_log hx0).const_mul 2
  have hu : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hlu : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := hu.log hxm1.ne'
  have fb0 : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1))
      (1 * Real.log (x - 1) + (x - 1) * (1 / (x - 1))) x := hu.mul hlu
  have fb : HasDerivAt (fun y : ℝ => (y - 1) * Real.log (y - 1)) (Real.log (x - 1) + 1) x := by
    have hv : 1 * Real.log (x - 1) + (x - 1) * (1 / (x - 1)) = Real.log (x - 1) + 1 := by
      field_simp
    rwa [hv] at fb0
  have hw : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hlw : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (1 / (x + 1)) x := hw.log hxp1.ne'
  have fc0 : HasDerivAt (fun y : ℝ => (y + 1) * Real.log (y + 1))
      (1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1))) x := hw.mul hlw
  have fc : HasDerivAt (fun y : ℝ => (y + 1) * Real.log (y + 1)) (Real.log (x + 1) + 1) x := by
    have hv : 1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1)) = Real.log (x + 1) + 1 := by
      field_simp
    rwa [hv] at fc0
  have hcomb := (fa.add fb).sub fc
  have hval : 2 * x⁻¹ + (Real.log (x - 1) + 1) - (Real.log (x + 1) + 1)
      = 2 * x⁻¹ + Real.log (x - 1) - Real.log (x + 1) := by ring
  rw [hval] at hcomb
  exact hcomb

theorem Fc_strictAntiOn : StrictAntiOn Fc (Set.Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · exact fun x hx => (Fc_hasDerivAt x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := hx
    rw [(Fc_hasDerivAt x hx1).deriv]
    have hgt := log_ratio_gt x hx1
    have : (2 : ℝ) * x⁻¹ = 2 / x := by rw [div_eq_mul_inv]
    linarith

theorem Fc_eq_log_Kn (n : ℕ) (hn : 2 ≤ n) : Fc (n : ℝ) = Real.log (Kn n) := by
  unfold Fc
  rw [log_Kn n hn]

/-- **strict monotone decrease `C_{n+1} < C_n` for all `n ≥ 2`.** -/
theorem Cn_succ_lt (n : ℕ) (hn : 2 ≤ n) : Cn (n + 1) < Cn n := by
  have hn1 : 2 ≤ n + 1 := by omega
  have hmemn : (n : ℝ) ∈ Set.Ioi (1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [Set.mem_Ioi]; linarith
  have hmemn1 : ((n + 1 : ℕ) : ℝ) ∈ Set.Ioi (1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [Set.mem_Ioi]; push_cast; linarith
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hF : Fc ((n + 1 : ℕ) : ℝ) < Fc (n : ℝ) := Fc_strictAntiOn hmemn hmemn1 hlt
  rw [Fc_eq_log_Kn n hn, Fc_eq_log_Kn (n + 1) hn1] at hF
  -- log Kₙ₊₁ < log Kₙ  ⟹  Kₙ₊₁ < Kₙ
  have hKlt : Kn (n + 1) < Kn n := by
    have := Real.exp_lt_exp.mpr hF
    rwa [Real.exp_log (Kn_pos (n + 1) hn1), Real.exp_log (Kn_pos n hn)] at this
  rw [Cn_eq_sqrt_Kn n hn, Cn_eq_sqrt_Kn (n + 1) hn1]
  exact Real.sqrt_lt_sqrt (Kn_pos (n + 1) hn1).le hKlt

/-! ### upper sandwich bound `Cₙ < e⁻¹(1 + 1/(2(n²-1)))` -/

/-- **upper sandwich `Cₙ < e⁻¹(1 + 1/(2(n²-1)))` for all `n ≥ 2`.**
Uses only the Padé lower bound `Real.le_log_one_add_of_nonneg` and algebra (no integrals). -/
theorem Cn_lt_inv_e_mul (n : ℕ) (hn : 2 ≤ n) :
    Cn n < Real.exp (-1) * (1 + 1 / (2 * ((n : ℝ) ^ 2 - 1))) := by
  set N : ℝ := (n : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hNp1 : 0 < N + 1 := by linarith
  have hm : 0 < N ^ 2 - 1 := by nlinarith
  set m : ℝ := N ^ 2 - 1 with hmdef
  have hmpos : 0 < m := hm
  set δ : ℝ := 1 / (2 * m) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  -- (1)  D := log(N+1) - log(N-1) ≥ 2/N  via Padé
  have hD : 2 / N ≤ Real.log (N + 1) - Real.log (N - 1) := by
    have ht : (0 : ℝ) ≤ 2 / (N - 1) := by positivity
    have hp := Real.le_log_one_add_of_nonneg ht
    have hsimp : 2 * (2 / (N - 1)) / (2 / (N - 1) + 2) = 2 / N := by
      field_simp; ring
    have hlog1 : Real.log (1 + 2 / (N - 1)) = Real.log (N + 1) - Real.log (N - 1) := by
      have harg : (1 : ℝ) + 2 / (N - 1) = (N + 1) / (N - 1) := by field_simp; ring
      rw [harg, Real.log_div hNp1.ne' hNm1.ne']
    rw [hsimp, hlog1] at hp
    exact hp
  -- (2)  S := log(N+1) + log(N-1) - 2 log N = - log(1 + 1/m)
  have hS : Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N = -Real.log (1 + 1 / m) := by
    have harg : (1 : ℝ) + 1 / m = N ^ 2 / m := by field_simp; rw [hmdef]; ring
    rw [harg, Real.log_div (by positivity) hmpos.ne', Real.log_pow,
        hmdef, show N ^ 2 - 1 = (N - 1) * (N + 1) by ring,
        Real.log_mul hNm1.ne' hNp1.ne']
    push_cast; ring
  -- (3)  -log Kₙ = N·D + S
  have hkey : -Real.log (Kn n) =
      N * (Real.log (N + 1) - Real.log (N - 1))
        + (Real.log (N + 1) + Real.log (N - 1) - 2 * Real.log N) := by
    rw [log_Kn n hn, ← hNdef]; ring
  -- (4)  N·D ≥ 2
  have hND : 2 ≤ N * (Real.log (N + 1) - Real.log (N - 1)) := by
    have := mul_le_mul_of_nonneg_left hD hN0.le
    have h2 : N * (2 / N) = 2 := by field_simp
    linarith [this]
  -- (5)  log Kₙ ≤ -2 + log(1 + 1/m)
  have hupper1 : Real.log (Kn n) ≤ -2 + Real.log (1 + 1 / m) := by
    rw [hS] at hkey
    linarith [hkey, hND]
  -- (6)  log(1 + 1/m) < 2 log(1 + δ)
  have hb1 : (0 : ℝ) < 1 + 1 / m := by positivity
  have hb2 : (0 : ℝ) < 1 + δ := by positivity
  have hstrict : Real.log (1 + 1 / m) < 2 * Real.log (1 + δ) := by
    have harg : (1 : ℝ) + 1 / m < (1 + δ) ^ 2 := by
      have hexpand : (1 + δ) ^ 2 - (1 + 1 / m) = 1 / (4 * m ^ 2) := by
        rw [hδdef]; field_simp; ring
      nlinarith [hexpand, (show (0 : ℝ) < 1 / (4 * m ^ 2) by positivity)]
    have := Real.log_lt_log hb1 harg
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  -- (7)  assemble to Cₙ < e⁻¹(1+δ)
  set U : ℝ := Real.exp (-1) * (1 + δ) with hUdef
  have hUpos : 0 < U := by rw [hUdef]; positivity
  have hlogU : 2 * Real.log U = -2 + 2 * Real.log (1 + δ) := by
    rw [hUdef, Real.log_mul (Real.exp_pos _).ne' hb2.ne', Real.log_exp]; ring
  have hfin : Real.log (Kn n) < 2 * Real.log U := by rw [hlogU]; linarith [hupper1, hstrict]
  have hKU : Kn n < U ^ 2 := by
    have hl2 : Real.log (Kn n) < Real.log (U ^ 2) := by
      rw [Real.log_pow]; push_cast; linarith [hfin]
    have := Real.exp_lt_exp.mpr hl2
    rwa [Real.exp_log (Kn_pos n hn), Real.exp_log (by positivity : (0 : ℝ) < U ^ 2)] at this
  calc Cn n = Real.sqrt (Kn n) := Cn_eq_sqrt_Kn n hn
    _ < Real.sqrt (U ^ 2) := Real.sqrt_lt_sqrt (Kn_pos n hn).le hKU
    _ = U := by rw [Real.sqrt_sq hUpos.le]

/-- **the two-sided sandwich `e⁻¹ < Cₙ < e⁻¹(1 + 1/(2(n²-1)))`.** -/
theorem Cn_sandwich (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-1) < Cn n ∧ Cn n < Real.exp (-1) * (1 + 1 / (2 * ((n : ℝ) ^ 2 - 1))) :=
  ⟨inv_e_lt_Cn n hn, Cn_lt_inv_e_mul n hn⟩

/-! ### the exact limit `Tendsto Cn atTop (𝓝 e⁻¹)` (squeeze) -/

/-- **exact limit `Cₙ → e⁻¹`** (pins the `‖Vⁿ‖_{B₀}` leading slope `2/e`). -/
theorem tendsto_Cn_inv_e : Tendsto Cn atTop (𝓝 (Real.exp (-1))) := by
  -- inner reciprocal → 0, by squeeze between 0 and 1/n
  have hcast : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinner : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) ^ 2 - 1))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcast
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden : 0 < 2 * ((k : ℝ) ^ 2 - 1) := by nlinarith
      exact (div_pos one_pos hden).le
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden : 0 < 2 * ((k : ℝ) ^ 2 - 1) := by nlinarith
      rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ (by linarith : (0:ℝ) < (k:ℝ))]
      nlinarith
  -- upper bound sequence → e⁻¹
  have hupper : Tendsto (fun k : ℕ => Real.exp (-1) * (1 + 1 / (2 * ((k : ℝ) ^ 2 - 1))))
      atTop (𝓝 (Real.exp (-1))) := by
    have h1 : Tendsto (fun k : ℕ => 1 + 1 / (2 * ((k : ℝ) ^ 2 - 1))) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).add hinner
      simpa using this
    have := h1.const_mul (Real.exp (-1))
    simpa using this
  -- squeeze
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (inv_e_lt_Cn k hk).le
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (Cn_lt_inv_e_mul k hk).le

/-! ### Nevanlinna–Kalton–Tomilov threshold `sup_{u>0} u e^{-u} = e⁻¹` -/

/-- **`u e^{-u} ≤ e⁻¹` for all `u`** (governing identity `u ≤ e^{u-1}`). -/
theorem u_exp_neg_u_le (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have hgov : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1)
    linarith
  have hsplit : Real.exp (-1) = Real.exp (u - 1) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hgov (Real.exp_pos _).le

/-- **`sup_{u>0} u e^{-u} = e⁻¹`, attained at `u = 1`.** -/
theorem isGreatest_u_exp_neg_u :
    IsGreatest {y : ℝ | ∃ u : ℝ, 0 < u ∧ y = u * Real.exp (-u)} (Real.exp (-1)) := by
  constructor
  · exact ⟨1, by norm_num, by norm_num⟩
  · rintro y ⟨u, _, rfl⟩
    exact u_exp_neg_u_le u

/-- **the maximiser is unique — `u e^{-u} = e⁻¹ ↔ u = 1`** (for `u > 0`). -/
theorem u_exp_neg_u_eq_iff (u : ℝ) (hu : 0 < u) :
    u * Real.exp (-u) = Real.exp (-1) ↔ u = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hne0 : u - 1 ≠ 0 := by intro h; apply hne; linarith
    have hstrict : u < Real.exp (u - 1) := by
      have := Real.add_one_lt_exp hne0
      linarith
    have hsplit : Real.exp (-1) = Real.exp (u - 1) * Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    have : u * Real.exp (-u) < Real.exp (-1) := by
      rw [hsplit]
      exact mul_lt_mul_of_pos_right hstrict (Real.exp_pos _)
    linarith
  · intro h; rw [h]; norm_num

/-! ### exact `L`-stable sub-diagonal Padé ridge constants -/

/-- General ridge law `R_k = 2((k+2)/4)^{(k+2)/2} e^{-(k+2)/2}` (real `rpow`). -/
noncomputable def Ridge (k : ℝ) : ℝ :=
  2 * ((k + 2) / 4) ^ ((k + 2) / 2) * Real.exp (-(k + 2) / 2)

/-- **`R₁ = 3√3/(4 e^{3/2})`.** -/
theorem ridge_R1 : Ridge 1 = 3 * Real.sqrt 3 / (4 * Real.exp (3 / 2)) := by
  unfold Ridge
  have hbase : ((1 : ℝ) + 2) / 4 = 3 / 4 := by norm_num
  have hpow : ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) = (3 / 4) * Real.sqrt (3 / 4) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt ((3 : ℝ) / 4) = Real.sqrt 3 / 2 := by
    rw [show (3 : ℝ) / 4 = (Real.sqrt 3 / 2) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
        Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (-(1 + 2) / 2) = (Real.exp (3 / 2))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [show ((1 : ℝ) + 2) / 2 = (3 : ℝ) / 2 by norm_num, hbase, hpow, hsqrt, hexp]
  field_simp

/-- **`R₂ = 2 e^{-2}`.** -/
theorem ridge_R2 : Ridge 2 = 2 * Real.exp (-2) := by
  unfold Ridge
  rw [show ((2 : ℝ) + 2) / 4 = 1 by norm_num, Real.one_rpow,
      show (-((2 : ℝ) + 2) / 2) = (-2 : ℝ) by norm_num]
  ring

/-! ### Axiom audit (in-file `#print axioms` — expect the propext/choice/Quot trio) -/


end OperatorTheoryNotes.BesovExtremalConstants
