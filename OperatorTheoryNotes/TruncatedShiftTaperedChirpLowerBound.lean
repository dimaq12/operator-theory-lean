import Mathlib
import OperatorTheoryNotes.TruncatedShiftAsymptoticOne

/-!
# The truncated shift on `ℓ_p^n`: the asymptotic constant is exactly one

For the truncated shift `S_N` on `ℓ_p^N` (`1 < p < ∞`) let `C^W(S_N)` be the least constant `K`
with `‖f(S_N)‖_{p→p} ≤ K sup_{W_p(S_N)} |f|` for all polynomials `f` (`truncShiftCW`).  The
module `TruncatedShiftAsymptoticOne` gives `C^W(S_N) ≤ (cos (π/(N+1)))^{-(N-1)} N^{α_p}`,
`α_p = |1/p - 1/2|`.  Here we prove the matching lower bound with constant one and conclude
`N^{-α_p} C^W(S_N) → 1` (`tendsto_truncShift_crouzeix_ratio_one`).

## Reduction to an `ℓ¹` extremal problem

Testing `f(S_N)` at `e_0` (Hölder) and the last row of `f(S_N)` against a unimodular vector
gives, for every admissible `K` and every polynomial `f` with `|f| ≤ M` on the closed unit disc,
`∑_{i<N} |f̂(i)| ≤ K M N^{1/2 - α_p}` (`coeff_sum_le_of_hasWBoundFor`).  This is the reduction
of the lower bound to the extremal problem of Beller and Newman
(*Proc. Amer. Math. Soc.* 29 (1971), 474--481): one needs polynomials of degree `< N` whose
coefficient `ℓ¹` norm is `(1 - o(1)) √N` times their sup norm on the circle.

## A Gaussian-tapered quadratic chirp

We use Littlewood's quadratic phase with a smooth taper of the amplitudes, in the spirit of
Bombieri and Bourgain (*J. Eur. Math. Soc.* 11 (2009), 627--703, §§2--3).  The taper is chosen
to be a sum of Gaussians, so that the Poisson summation formula for complex Gaussians
(`Complex.tsum_exp_neg_quadratic`) computes every term exactly:
`w(k) = √ε ∑_{j<n} exp(-π ε (k-j)²)` (`gaussWindow`), `a_k = w(k) e^{π i k²/n}` (`chirpCoeff`).

* Sup norm (`norm_tsum_chirp_le`).  After Poisson summation in `k` the moduli of all dual terms
  are real Gaussians; summing over `j < n` and over the dual index reassembles one periodised
  Gaussian, which is again bounded by Poisson summation and the bound for `θ(τ) - 1`.  Result:
  `|∑_{k∈ℤ} a_k e^{ikθ}| ≤ √n (1 + n²ε²)^{1/4} Θ(π/ε)`, `Θ(t) = 1 + 2e^{-t}/(1-e^{-t})`.
* Truncation (`chirpPoly`, `norm_chirpPoly_eval_le`): keeping `-L ≤ k < n + L` costs at most
  `n √2 e^{-π ε L²/2} Θ(2π/ε)` (`chirpTail`), both in the sup norm and in the `ℓ¹` norm, while
  the full `ℓ¹` norm is at least `n` (`Real.tsum_exp_neg_mul_int_sq`).
* With `n = r^8`, `L = r^7`, `ε = r^{-10}` all error terms tend to zero (`chirpRatio`).

## Main statements

* `coeff_sum_le_of_hasWBoundFor` — the reduction above.
* `truncShift_crouzeix_lower_chirp` — explicit lower bound for every admissible `K`.
* `truncShift_crouzeix_lower_rate` — `K ≥ N^{α_p} (r^4/√N) chirpRatio r` whenever
  `r^8 + 2r^7 ≤ N`, with `chirpRatio r → 1` (`tendsto_chirpRatio_one`).
* `truncShift_crouzeix_lower_eventually` — for every `δ > 0`, eventually every admissible `K`
  satisfies `K ≥ (1 - δ) N^{α_p}`.
* `tendsto_truncShift_crouzeix_ratio_one` — `N^{-α_p} C^W(S_N) → 1`.
-/

open Real Complex Set Polynomial Filter Topology
open scoped ComplexConjugate

namespace OperatorTheoryNotes.TruncatedShiftTaperedChirpLowerBound

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
open OperatorTheoryNotes.TruncatedShiftAsymptoticOne

noncomputable section

/-! ## Reduction to the coefficient `ℓ¹` norm -/

/-- `c · u(c) = |c|` for the unimodular phase `u(c) = c̄/|c|` (`u(0) = 1`). -/
def phase (c : ℂ) : ℂ := if c = 0 then 1 else conj c / (‖c‖ : ℂ)

theorem norm_phase (c : ℂ) : ‖phase c‖ = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 h)]

theorem mul_phase (c : ℂ) : c * phase c = (‖c‖ : ℂ) := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have hc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [← mul_div_assoc, Complex.mul_conj', div_eq_iff hc]
    push_cast; ring

/-- **Reduction to the Beller–Newman extremal problem.** If `‖f(S_N)‖ ≤ K sup_{W(S_N)} |f|`
holds for all polynomials and `|f| ≤ M` on the closed unit disc, then
`∑_{i<N} |f̂(i)| ≤ K M N^{1/2 - |1/p - 1/2|}`.  For `p ≥ 2` test the last row of `f(S_N)`
against a unimodular vector; for `p ≤ 2` test `f(S_N) e_0` and apply Hölder. -/
theorem coeff_sum_le_of_hasWBoundFor {p : ℝ} (hp : 1 < p) {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : HasWBoundFor p (truncShift N) K) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f.eval z‖ ≤ M) :
    ∑ i : Fin N, ‖f.coeff i‖ ≤ K * M * (N : ℝ) ^ (1 / 2 - |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  have hW : ∀ z ∈ spatialRangeN p (truncShift N), ‖f.eval z‖ ≤ M := fun z hz =>
    hM z (norm_le_one_of_contraction hp _ (truncShift_contraction hp0 N) hz)
  have hB := h f M hM0 hW
  have hKM : 0 ≤ K * M := mul_nonneg hK hM0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg hKM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set s := ∑ i : Fin N, ‖f.coeff i‖ with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_total 2 p with hp2 | hp2
  · -- `p ≥ 2`: last row against the reversed phases
    have hexp : 1 / 2 - |1 / p - 1 / 2| = 1 / p := by
      have h1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hexp]
    set x : Fin N → ℂ := fun j => phase (f.coeff (N - 1 - j)) with hx
    have hxn : ∑ j, ‖x j‖ ^ p = N := by
      simp [hx, norm_phase]
    have hrow : ((Polynomial.aeval (truncShift N) f).mulVec x) ⟨N - 1, by omega⟩ = (s : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, aeval_truncShift_apply]
      have h1 : ∀ j : Fin N, (if (j : ℕ) ≤ N - 1 then f.coeff (N - 1 - j) else 0) * x j
          = ((‖f.coeff (N - 1 - j)‖ : ℝ) : ℂ) := by
        intro j
        rw [if_pos (show (j : ℕ) ≤ N - 1 by omega), hx]
        exact mul_phase _
      rw [Finset.sum_congr rfl fun j _ => h1 j, hs]
      push_cast
      rw [Fin.sum_univ_eq_sum_range (fun j => (‖f.coeff (N - 1 - j)‖ : ℂ)) N,
        Fin.sum_univ_eq_sum_range (fun j => (‖f.coeff j‖ : ℂ)) N]
      exact Finset.sum_range_reflect (fun j => (‖f.coeff j‖ : ℂ)) N
    have hge : s ^ p ≤ ∑ i, ‖((Polynomial.aeval (truncShift N) f).mulVec x) i‖ ^ p := by
      have := Finset.single_le_sum
        (f := fun i => ‖((Polynomial.aeval (truncShift N) f).mulVec x) i‖ ^ p)
        (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ ⟨N - 1, by omega⟩)
      simpa [hrow, Complex.norm_real, Real.norm_of_nonneg hs0, abs_of_nonneg hs0] using this
    have hB0 := hB x
    rw [hxn] at hB0
    have h2 : s ^ p ≤ (K * M) ^ p * N := hge.trans hB0
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hs0 _) h2 (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul hs0, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hKM _) hNpos.le, ← Real.rpow_mul hKM,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h3
  · -- `p ≤ 2`: the column `f(S_N) e₀` and Hölder
    have hexp : 1 / 2 - |1 / p - 1 / 2| = (p - 1) * (1 / p) := by
      have h1 : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp0 hp2
      rw [abs_of_nonneg (by linarith)]
      field_simp
      ring
    rw [hexp]
    set x : Fin N → ℂ := fun j => if (j : ℕ) = 0 then 1 else 0 with hx
    have hxn : ∑ j, ‖x j‖ ^ p = 1 := by
      have := sum_fin_indicator (R := ℝ) (m := 1) (n := N) (by omega)
        (fun i => ‖(if i = 0 then (1 : ℂ) else 0)‖ ^ p) (fun i hi => by simp [show i = 0 by omega])
        (fun i hi _ => by simp [show i ≠ 0 by omega, Real.zero_rpow hp0.ne'])
      rw [Nat.cast_one] at this
      exact this
    have hcol : ∀ i : Fin N, ((Polynomial.aeval (truncShift N) f).mulVec x) i = f.coeff i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, aeval_truncShift_apply, hx, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
        simp [this]
      · simp
    have hB0 := hB x
    rw [hxn, mul_one] at hB0
    simp_rw [hcol] at hB0
    have hH := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := fun i : Fin N => ‖f.coeff i‖) hp.le (fun i _ => norm_nonneg _)
    rw [Finset.card_univ, Fintype.card_fin] at hH
    have h2 : s ^ p ≤ ((N : ℝ) ^ ((p - 1) * (1 / p)) * (K * M)) ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hNpos.le _) hKM, ← Real.rpow_mul hNpos.le,
        mul_assoc, one_div_mul_cancel hp0.ne', mul_one]
      exact hH.trans (mul_le_mul_of_nonneg_left hB0 (Real.rpow_nonneg hNpos.le _))
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hs0 _) h2 (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hs0, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hNpos.le _) hKM),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h3
    linarith [h3]

/-! ## Gaussian series -/

/-- Gaussian series are summable. -/
theorem summable_cexp_quad {α β : ℂ} (hα : α.re < 0) :
    Summable fun n : ℤ => cexp (α * (n : ℂ) ^ 2 + β * n) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him : 0 < (α / (π * I)).im := by
    have : α / (π * I) = -I * α / π := by field_simp; ring_nf; simp [Complex.I_sq]
    rw [this, Complex.div_ofReal_im]
    simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    exact div_pos (by linarith) Real.pi_pos
  have h := (summable_jacobiTheta₂_term_iff (β / (2 * π * I)) (α / (π * I))).2 him
  refine h.congr fun n => ?_
  rw [jacobiTheta₂_term]
  congr 1
  field_simp
  ring

theorem summable_quad {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable fun n : ℤ => cexp (-π * a * (n : ℂ) ^ 2 + 2 * π * b * n) := by
  have h : (-(π : ℂ) * a).re < 0 := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    linarith [mul_pos Real.pi_pos ha]
  exact (summable_cexp_quad (β := 2 * π * b) h).congr fun n => by ring_nf

theorem summable_rexp_quad {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable fun n : ℤ => rexp (-a * ((n : ℝ) - c) ^ 2) := by
  have h := (summable_cexp_quad (α := ((-a : ℝ) : ℂ)) (β := ((2 * a * c : ℝ) : ℂ))
    (by simp [ha])).norm
  have h2 := h.mul_left (rexp (-a * c ^ 2))
  refine h2.congr fun n => ?_
  have hc : ((-a : ℝ) : ℂ) * (n : ℂ) ^ 2 + ((2 * a * c : ℝ) : ℂ) * n
      = ((-a * (n : ℝ) ^ 2 + 2 * a * c * n : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_exp_ofReal, ← Real.exp_add]
  congr 1
  ring

/-- `Θ(t) = 1 + 2 e^{-t}/(1 - e^{-t})`, the bound for `θ(it)` from `norm_jacobiTheta_sub_one_le`. -/
def thetaMajorant (t : ℝ) : ℝ := 1 + 2 / (1 - rexp (-t)) * rexp (-t)

theorem thetaMajorant_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    thetaMajorant t ≤ thetaMajorant s := by
  unfold thetaMajorant
  have hv : rexp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have huv : rexp (-t) ≤ rexp (-s) := Real.exp_le_exp.2 (by linarith)
  have hu0 : 0 ≤ rexp (-t) := (Real.exp_pos _).le
  have h1 : 0 < 1 - rexp (-s) := by linarith
  have h2 : 2 / (1 - rexp (-t)) ≤ 2 / (1 - rexp (-s)) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  have h3 : 0 ≤ 2 / (1 - rexp (-t)) := div_nonneg (by norm_num) (by linarith)
  nlinarith [mul_le_mul h2 huv hu0 (div_nonneg (by norm_num) h1.le)]

theorem one_le_thetaMajorant {t : ℝ} (ht : 0 < t) : 1 ≤ thetaMajorant t := by
  unfold thetaMajorant
  have hv : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ 1 - rexp (-t))
  nlinarith [Real.exp_pos (-t)]

/-- **Periodised Gaussian.** `∑_{x∈ℤ} e^{-A(x-c)²} ≤ √(π/A) Θ(π²/A)` (Poisson summation). -/
theorem tsum_rexp_shift_le {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∑' x : ℤ, rexp (-A * ((x : ℝ) - c) ^ 2) ≤ Real.sqrt (π / A) * thetaMajorant (π ^ 2 / A) := by
  have hπ := Real.pi_pos
  set a : ℂ := ((A / π : ℝ) : ℂ) with ha_def
  set b : ℂ := ((A * c / π : ℝ) : ℂ) with hb_def
  have ha : 0 < a.re := by rw [ha_def, Complex.ofReal_re]; positivity
  have hP := Complex.tsum_exp_neg_quadratic ha b
  set S := ∑' x : ℤ, rexp (-A * ((x : ℝ) - c) ^ 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hL : ((S : ℝ) : ℂ) = cexp ((-(A * c ^ 2) : ℝ)) *
      ∑' x : ℤ, cexp (-π * a * (x : ℂ) ^ 2 + 2 * π * b * x) := by
    rw [hS, Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1
    ext x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [ha_def, hb_def]
    push_cast
    field_simp
    ring
  rw [hP] at hL
  -- the dual terms
  have hdual : ∀ m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖
      = rexp (A * c ^ 2) * rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
    intro m
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have h1 : -(π : ℂ) / a = ((-(π ^ 2 / A) : ℝ) : ℂ) := by
      rw [ha_def]; push_cast; field_simp
    rw [h1, Complex.re_ofReal_mul, hb_def]
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp
    ring
  have hsumG : Summable fun m : ℤ => rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
    have := summable_rexp_quad (by positivity : 0 < π ^ 2 / A) 0
    simpa using this
  have hsumD : Summable fun m : ℤ => ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖ := by
    simp_rw [hdual]; exact hsumG.mul_left _
  have hnorm_a : ‖(1 : ℂ) / a ^ (1 / 2 : ℂ)‖ = Real.sqrt (π / A) := by
    rw [norm_div, norm_one, ha_def,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.ofReal_re,
      ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hA.le, Real.sqrt_div' _ hπ.le]
    field_simp
  -- the theta value
  have hθ : ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) ≤ thetaMajorant (π ^ 2 / A) := by
    set τ : ℂ := I * ((π / A : ℝ) : ℂ) with hτ
    have hτim : τ.im = π / A := by simp [hτ]
    have hτ0 : 0 < τ.im := by rw [hτim]; positivity
    have heq : ((∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) : ℝ) : ℂ) = jacobiTheta τ := by
      rw [jacobiTheta, Complex.ofReal_tsum]
      congr 1
      ext m
      rw [Complex.ofReal_exp]
      congr 1
      rw [hτ, show (π : ℂ) * I * (m : ℂ) ^ 2 * (I * ((π / A : ℝ) : ℂ))
          = (π : ℂ) * (m : ℂ) ^ 2 * ((π / A : ℝ) : ℂ) * (I * I) by ring, Complex.I_mul_I]
      push_cast
      ring
    have hle := norm_jacobiTheta_sub_one_le hτ0
    rw [hτim, show -π * (π / A) = -(π ^ 2 / A) by ring] at hle
    set T := ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2)
    have hT : T ≤ ‖jacobiTheta τ‖ := by
      rw [← heq, Complex.norm_real]; exact Real.le_norm_self T
    have h2 : ‖jacobiTheta τ‖ ≤ ‖jacobiTheta τ - 1‖ + 1 := by
      have := norm_add_le (jacobiTheta τ - 1) 1
      simpa using this
    unfold thetaMajorant
    linarith
  calc S = ‖((S : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    _ = rexp (-(A * c ^ 2)) * (Real.sqrt (π / A)
          * ‖∑' m : ℤ, cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        rw [hL, norm_mul, norm_mul, Complex.norm_exp_ofReal, hnorm_a]
    _ ≤ rexp (-(A * c ^ 2)) * (Real.sqrt (π / A)
          * ∑' m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        gcongr
        exact norm_tsum_le_tsum_norm hsumD
    _ = Real.sqrt (π / A) * ∑' m : ℤ, rexp (-(π ^ 2 / A) * (m : ℝ) ^ 2) := by
        simp_rw [hdual]
        rw [tsum_mul_left, show ∀ x y z w : ℝ, x * (y * (z * w)) = y * w * (x * z) from
          fun x y z w => by ring, ← Real.exp_add]
        simp
    _ ≤ Real.sqrt (π / A) * thetaMajorant (π ^ 2 / A) := by gcongr

/-! ## One Gaussian window -/

/-- Each window term is a complex Gaussian in `k`. -/
theorem window_term_eq (ε : ℝ) (n j : ℕ) (hn : 0 < n) (θ : ℝ) (k : ℤ) :
    cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ)
      = cexp ((-(π * ε * j ^ 2) : ℝ)) *
        cexp (-π * ((ε : ℂ) - I / n) * (k : ℂ) ^ 2
          + 2 * π * (((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ)) * k) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem summable_window_term (ε : ℝ) (hε : 0 < ε) (n j : ℕ) (hn : 0 < n) (θ : ℝ) :
    Summable fun k : ℤ =>
      cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ) := by
  have ha : 0 < ((ε : ℂ) - I / n).re := by
    simp [Complex.div_re]; exact hε
  simp_rw [window_term_eq ε n j hn θ]
  exact (summable_quad ha _).mul_left _

/-- The real part of the dual exponent. -/
theorem dual_exponent_re {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (j : ℕ) (θ : ℝ) (m : ℤ) :
    (-(π : ℂ) / ((ε : ℂ) - I / n) *
        ((m : ℂ) + I * (((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ))) ^ 2).re
      = π * ε * j ^ 2 - (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < 1 + (n : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hπ := Real.pi_pos
  have ha : ((ε : ℂ) - I / n) = (((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I) := by
    push_cast; ring
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  have hX2 : (1 + (n : ℝ) ^ 2 * ε ^ 2) ≠ 0 := hD.ne'
  have hns : Complex.normSq (((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I)
      = (1 + (n : ℝ) ^ 2 * ε ^ 2) / (n : ℝ) ^ 2 := by
    rw [Complex.normSq_add_mul_I]; field_simp; try ring
  rw [ha, div_eq_mul_inv (-(π : ℂ))]
  simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, hns,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.intCast_re,
    Complex.intCast_im, pow_two]
  field_simp
  ring

/-- **One window after Poisson summation.** -/
theorem norm_tsum_window_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) (j : ℕ) (θ : ℝ) :
    ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n
        + I * k * θ)‖
      ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
        ∑' m : ℤ, rexp (-(π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set X := 1 + (n : ℝ) ^ 2 * ε ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hπ := Real.pi_pos
  set a : ℂ := (ε : ℂ) - I / n with ha_def
  set b : ℂ := ((ε * j : ℝ) : ℂ) + I * ((θ / (2 * π) : ℝ) : ℂ) with hb_def
  have ha : 0 < a.re := by simp [ha_def, Complex.div_re]; exact hε
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; exact lt_irrefl _ ha
  simp_rw [window_term_eq ε n j hn θ]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic ha b]
  -- the dual terms
  have hdual : ∀ m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖
      = rexp (π * ε * j ^ 2) * rexp (-(π * ε / X) * ((m : ℝ) * n - j - n * θ / (2 * π)) ^ 2) := by
    intro m
    rw [Complex.norm_exp, ← Real.exp_add, ha_def, hb_def, dual_exponent_re hε hn j θ m]
    congr 1
    rw [hX]
    ring
  have hsumD : Summable fun m : ℤ => ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖ := by
    simp_rw [hdual]
    refine Summable.mul_left _ ?_
    have := summable_rexp_quad (by positivity : 0 < π * ε / X * (n : ℝ) ^ 2)
      ((n * θ / (2 * π) + j) / n)
    refine this.congr fun m => ?_
    congr 1
    field_simp
    ring
  have hnorm_a : ‖(1 : ℂ) / a ^ (1 / 2 : ℂ)‖ = Real.sqrt n * X ^ (-(1 / 4 : ℝ)) := by
    have hna : ‖a‖ = Real.sqrt X / n := by
      have ha' : a = ((ε : ℝ) : ℂ) + ((-1 / n : ℝ) : ℂ) * I := by rw [ha_def]; push_cast; ring
      have hsq : Complex.normSq a = X / (n : ℝ) ^ 2 := by
        rw [ha', Complex.normSq_add_mul_I, hX]
        field_simp
        ring
      rw [Complex.norm_def, hsq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn0.le]
    rw [norm_div, norm_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real, hna, Real.div_rpow (Real.sqrt_nonneg _) hn0.le,
      Real.sqrt_eq_rpow X, ← Real.rpow_mul hX0.le, ← Real.sqrt_eq_rpow (n : ℝ),
      Real.rpow_neg hX0.le]
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    have : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    field_simp
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal, hnorm_a]
  calc rexp (-(π * ε * j ^ 2)) * (Real.sqrt n * X ^ (-(1 / 4 : ℝ)) *
        ‖∑' m : ℤ, cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖)
      ≤ rexp (-(π * ε * j ^ 2)) * (Real.sqrt n * X ^ (-(1 / 4 : ℝ)) *
        ∑' m : ℤ, ‖cexp (-π / a * ((m : ℂ) + I * b) ^ 2)‖) := by
        gcongr
        exact norm_tsum_le_tsum_norm hsumD
    _ = _ := by
        simp_rw [hdual]
        rw [tsum_mul_left, show ∀ x y z w : ℝ, x * (y * (z * w)) = y * w * (x * z) from
          fun x y z w => by ring, ← Real.exp_add]
        simp

/-! ## Reindexing `ℤ ≅ ℤ × Fin n` -/

theorem sum_tsum_mul_add {n : ℕ} (hn : 0 < n) (f : ℤ → ℝ) (hf : Summable f) :
    ∑ j ∈ Finset.range n, ∑' q : ℤ, f (q * n + j) = ∑' x : ℤ, f x := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set e := (Int.divModEquiv n).symm with he
  have hs : Summable fun p : ℤ × Fin n => f (e p) := e.summable_iff.2 hf
  have hs' : Summable fun p : Fin n × ℤ => f (e (p.2, p.1)) :=
    (Equiv.prodComm (Fin n) ℤ).summable_iff.2 hs
  rw [← e.tsum_eq f, ← (Equiv.prodComm (Fin n) ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.swap]
  rw [Summable.tsum_prod' hs' (fun r => ?_), tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun j => ∑' q : ℤ, f (q * n + j)) n]
  · rfl
  · exact hs'.comp_injective (fun q₁ q₂ h => by simpa using h)

/-! ## The tapered chirp -/

/-- The Gaussian taper `w(k) = √ε ∑_{j<n} e^{-π ε (k-j)²}`. -/
def gaussWindow (n : ℕ) (ε : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt ε * ∑ j ∈ Finset.range n, rexp (-(π * ε) * ((k : ℝ) - j) ^ 2)

/-- The tapered chirp coefficients `a_k = w(k) e^{π i k²/n}`. -/
def chirpCoeff (n : ℕ) (ε : ℝ) (k : ℤ) : ℂ :=
  (gaussWindow n ε k : ℂ) * cexp (π * I * (k : ℂ) ^ 2 / n)

/-- The sup-norm bound `√n (1 + n²ε²)^{1/4} Θ(π/ε)`. -/
def chirpSupBound (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (1 / 4 : ℝ) * thetaMajorant (π / ε)

theorem gaussWindow_nonneg (n : ℕ) (ε : ℝ) (k : ℤ) : 0 ≤ gaussWindow n ε k :=
  mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem norm_chirpCoeff_mul (n : ℕ) (ε : ℝ) (k : ℤ) (θ : ℝ) :
    ‖chirpCoeff n ε k * cexp (I * k * θ)‖ = gaussWindow n ε k := by
  have h1 : ‖cexp (π * I * (k : ℂ) ^ 2 / n)‖ = 1 := by
    rw [show (π : ℂ) * I * (k : ℂ) ^ 2 / n = ((π * (k : ℝ) ^ 2 / n : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖cexp (I * k * θ)‖ = 1 := by
    rw [show I * (k : ℂ) * θ = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [chirpCoeff, norm_mul, norm_mul, h1, h2, Complex.norm_real,
    Real.norm_of_nonneg (gaussWindow_nonneg n ε k)]
  ring

theorem summable_gaussWindow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (gaussWindow n ε) := by
  refine Summable.mul_left _ (summable_sum fun j _ => ?_)
  exact summable_rexp_quad (by positivity : 0 < π * ε) j

theorem chirp_term_eq (n : ℕ) (ε : ℝ) (k : ℤ) (θ : ℝ) :
    chirpCoeff n ε k * cexp (I * k * θ) = (Real.sqrt ε : ℂ) * ∑ j ∈ Finset.range n,
      cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n + I * k * θ) := by
  rw [chirpCoeff, gaussWindow]
  push_cast
  simp only [Complex.exp_add, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_tsum_chirp_le_sum {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖ ≤ Real.sqrt ε * ∑ j ∈ Finset.range n,
      ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2 + π * I * (k : ℂ) ^ 2 / n
        + I * k * θ)‖ := by
  simp_rw [chirp_term_eq]
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
  · intro j _
    exact summable_window_term ε hε n j hn θ

theorem sum_norm_window_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ∑ j ∈ Finset.range n, ‖∑' k : ℤ, cexp (-((π * ε : ℝ) : ℂ) * ((k : ℂ) - j) ^ 2
        + π * I * (k : ℂ) ^ 2 / n + I * k * θ)‖
      ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
        ∑' x : ℤ, rexp (-(π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) *
          ((x : ℝ) - -(n * θ / (2 * π))) ^ 2) := by
  have hA : 0 < π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2) := by positivity
  have hfs := summable_rexp_quad hA (-(n * θ / (2 * π)))
  rw [← sum_tsum_mul_add hn _ hfs, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (norm_tsum_window_le hε hn j θ).trans (le_of_eq ?_)
  refine congrArg (fun S => Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) * S) ?_
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun q => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

/-- **Sup norm of the full tapered chirp.**
`|∑_{k∈ℤ} a_k e^{ikθ}| ≤ √n (1 + n²ε²)^{1/4} Θ(π/ε)`. -/
theorem norm_tsum_chirp_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖ ≤ chirpSupBound n ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hX0 : 0 < 1 + (n : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hA0 : 0 < π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2) := by positivity
  have h1 := norm_tsum_chirp_le_sum hn hε θ
  have h2 := sum_norm_window_le hn hε θ
  have h3 := tsum_rexp_shift_le hA0 (-(n * θ / (2 * π)))
  have hθ : thetaMajorant (π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) ≤ thetaMajorant (π / ε) := by
    refine thetaMajorant_anti (by positivity) ?_
    rw [show π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) = π / ε * (1 + (n : ℝ) ^ 2 * ε ^ 2) by
      field_simp; try ring]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ((n : ℝ) * ε)])
  have hsq : Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)))
      = Real.sqrt (1 + (n : ℝ) ^ 2 * ε ^ 2) / Real.sqrt ε := by
    rw [show π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2)) = (1 + (n : ℝ) ^ 2 * ε ^ 2) / ε by
      field_simp, Real.sqrt_div' _ hε.le]
  have hpow : Real.sqrt (1 + (n : ℝ) ^ 2 * ε ^ 2) * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ))
      = (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]; norm_num
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hT0 : 0 ≤ Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hX0.le _)
  calc ‖∑' k : ℤ, chirpCoeff n ε k * cexp (I * k * θ)‖
      ≤ Real.sqrt ε * (Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) *
            thetaMajorant (π ^ 2 / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))))) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hT0))
          hse.le)
    _ ≤ Real.sqrt ε * (Real.sqrt n * (1 + (n : ℝ) ^ 2 * ε ^ 2) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (π / (π * ε / (1 + (n : ℝ) ^ 2 * ε ^ 2))) * thetaMajorant (π / ε))) := by
        gcongr
    _ = chirpSupBound n ε := by
        have hse' : Real.sqrt ε ≠ 0 := hse.ne'
        rw [hsq, chirpSupBound, ← hpow]
        field_simp
        try ring

/-! ## Truncation -/

/-- `∑_{i < n + 2L} g(i - L) = ∑_{-L ≤ k < n + L} g(k)`. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] (n L : ℕ) (g : ℤ → M) :
    ∑ i ∈ Finset.range (n + 2 * L), g ((i : ℤ) - L)
      = ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), g k := by
  refine Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - L) (fun k : ℤ => (k + L).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico,
      Set.mem_Ico, Finset.mem_coe] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Ico, Finset.coe_range, Set.mem_Iio, Finset.coe_Ico,
      Set.mem_Ico, Finset.mem_coe] at hk ⊢
    omega
  · intro i _
    simp
  · intro k hk
    simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at hk
    omega
  · intro i _
    rfl

/-- The truncated tapered chirp `∑_{i < n+2L} a_{i-L} z^i`. -/
def chirpPoly (n L : ℕ) (ε : ℝ) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 2 * L), Polynomial.C (chirpCoeff n ε ((i : ℤ) - L)) * Polynomial.X ^ i

theorem chirpPoly_coeff (n L : ℕ) (ε : ℝ) (i : ℕ) :
    (chirpPoly n L ε).coeff i = if i < n + 2 * L then chirpCoeff n ε ((i : ℤ) - L) else 0 := by
  rw [chirpPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem chirpPoly_eval_circle (n L : ℕ) (ε θ : ℝ) :
    (chirpPoly n L ε).eval (cexp (I * θ)) = cexp (I * L * θ) *
      ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), chirpCoeff n ε k * cexp (I * k * θ) := by
  rw [chirpPoly, Polynomial.eval_finsetSum, ← sum_range_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : cexp (I * θ) ^ i = cexp (I * (i : ℂ) * θ) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have e2 : cexp (I * L * θ) * cexp (I * (((i : ℤ) - L : ℤ) : ℂ) * θ) = cexp (I * (i : ℂ) * θ) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e1, ← e2]
  ring

/-- The truncation error `n √2 e^{-π ε L²/2} Θ(2π/ε)`. -/
def chirpTail (n L : ℕ) (ε : ℝ) : ℝ :=
  n * Real.sqrt 2 * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * thetaMajorant (2 * π / ε)

/-- Gaussian tail: `∑_{|d| > L} e^{-π ε d²} ≤ e^{-π ε L²/2} √(2/ε) Θ(2π/ε)`. -/
theorem gauss_tail_le {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)
        - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
      ≤ rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)) := by
  have hπ := Real.pi_pos
  set g : ℤ → ℝ := fun x => rexp (-(π * ε) * (x : ℝ) ^ 2) with hg
  have hgs : Summable g := by simpa [hg] using summable_rexp_quad (by positivity : 0 < π * ε) 0
  have hsplit := hgs.sum_add_tsum_compl (s := Finset.Icc (-(L : ℤ)) L)
  have hcomp : ∑' x : ℤ, g x - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, g d
      = ∑' x : ℤ, ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ).indicator g x := by
    rw [← tsum_subtype]; linarith
  change ∑' x : ℤ, g x - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, g d ≤ _
  rw [hcomp]
  have hmaj : Summable fun x : ℤ =>
      rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) :=
    (summable_rexp_quad (by positivity) 0).mul_left _
  calc ∑' x : ℤ, ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ).indicator g x
      ≤ ∑' x : ℤ, rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) := by
        refine Summable.tsum_le_tsum (fun x => ?_) (hgs.indicator _) hmaj
        by_cases hx : x ∈ ((↑(Finset.Icc (-(L : ℤ)) L) : Set ℤ)ᶜ)
        · rw [Set.indicator_of_mem hx, hg, ← Real.exp_add]
          apply Real.exp_le_exp.2
          simp only [Set.mem_compl_iff, Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hx
          have hxL : (L : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by
            rcases hx with hx | hx
            · have : (x : ℝ) ≤ -(L : ℝ) - 1 := by exact_mod_cast (by omega : x ≤ -(L : ℤ) - 1)
              nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
            · have : (L : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (by omega : (L : ℤ) + 1 ≤ x)
              nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
          nlinarith [mul_le_mul_of_nonneg_left hxL (le_of_lt (mul_pos hπ hε))]
        · rw [Set.indicator_of_notMem hx]; positivity
    _ = rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * ∑' x : ℤ, rexp (-(π * ε / 2) * ((x : ℝ) - 0) ^ 2) :=
        tsum_mul_left
    _ ≤ rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)) := by
        gcongr
        have := tsum_rexp_shift_le (by positivity : 0 < π * ε / 2) 0
        rwa [show π / (π * ε / 2) = 2 / ε by field_simp,
          show π ^ 2 / (π * ε / 2) = 2 * π / ε by field_simp; try ring] at this

/-- `√ε ∑_{x∈ℤ} e^{-π ε x²} ≥ 1`. -/
theorem one_le_sqrt_mul_tsum_gauss {ε : ℝ} (hε : 0 < ε) :
    1 ≤ Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq hε
  have hs : Summable fun n : ℤ => rexp (-π / ε * (n : ℝ) ^ 2) := by
    have := summable_rexp_quad (by positivity : 0 < π / ε) 0
    refine this.congr fun n => ?_
    congr 1; ring
  have h1 : 1 ≤ ∑' n : ℤ, rexp (-π / ε * (n : ℝ) ^ 2) := by
    have := hs.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    simpa using this
  have hE : ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) = ∑' n : ℤ, rexp (-π * ε * (n : ℝ) ^ 2) := by
    congr 1; ext n; congr 1; ring
  rw [hE, h, ← Real.sqrt_eq_rpow, ← mul_assoc, mul_one_div_cancel (Real.sqrt_pos.2 hε).ne',
    one_mul]
  exact h1

/-- The full and the truncated `ℓ¹` mass of the taper. -/
theorem tsum_gaussWindow_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : ℤ, gaussWindow n ε k = n * (Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)) := by
  unfold gaussWindow
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · have : ∀ j ∈ Finset.range n, ∑' k : ℤ, rexp (-(π * ε) * ((k : ℝ) - j) ^ 2)
        = ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2) := by
      intro j _
      have := (Equiv.subRight (j : ℤ)).tsum_eq (fun x : ℤ => rexp (-(π * ε) * (x : ℝ) ^ 2))
      simp only [Equiv.subRight_apply, Int.cast_sub, Int.cast_natCast] at this
      exact this
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro j _
    exact summable_rexp_quad (by positivity : 0 < π * ε) (j : ℝ)

theorem sum_Ico_gaussWindow_ge (n L : ℕ) {ε : ℝ} :
    n * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k := by
  unfold gaussWindow
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range n, ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), rexp (-(π * ε) * ((k : ℝ) - j) ^ 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have himg : ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)
        = ∑ k ∈ (Finset.Icc (-(L : ℤ)) L).image (· + (j : ℤ)),
            rexp (-(π * ε) * ((k : ℝ) - j) ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring_nf
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
    intro k hk
    simp only [Finset.mem_image, Finset.mem_Icc] at hk
    obtain ⟨d, ⟨hd1, hd2⟩, rfl⟩ := hk
    simp only [Finset.mem_Ico]
    omega
  have h := Finset.sum_le_sum hj
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  calc (n : ℝ) * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      = Real.sqrt ε * (n * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem tail_gaussWindow_le (n L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : ℤ, gaussWindow n ε k - ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k
      ≤ chirpTail n L ε := by
  rw [tsum_gaussWindow_eq n hε]
  have h1 := sum_Ico_gaussWindow_ge n L (ε := ε)
  have h2 := gauss_tail_le hε L
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have h3 : Real.sqrt ε * (rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
      (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)))
      = Real.sqrt 2 * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) * thetaMajorant (2 * π / ε) := by
    have : Real.sqrt ε * Real.sqrt (2 / ε) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul hε.le]; congr 1; field_simp
    calc _ = (Real.sqrt ε * Real.sqrt (2 / ε)) * rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
          thetaMajorant (2 * π / ε) := by ring
      _ = _ := by rw [this]
  have h4 : n * (Real.sqrt ε * ∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2))
      - n * (Real.sqrt ε * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2))
      ≤ chirpTail n L ε := by
    rw [← mul_sub, ← mul_sub, chirpTail]
    calc (n : ℝ) * (Real.sqrt ε * (∑' x : ℤ, rexp (-(π * ε) * (x : ℝ) ^ 2)
          - ∑ d ∈ Finset.Icc (-(L : ℤ)) L, rexp (-(π * ε) * (d : ℝ) ^ 2)))
        ≤ n * (Real.sqrt ε * (rexp (-(π * ε * (L : ℝ) ^ 2 / 2)) *
          (Real.sqrt (2 / ε) * thetaMajorant (2 * π / ε)))) := by gcongr
      _ = _ := by rw [h3]; ring
  linarith

/-- **The truncated chirp on the closed disc.** -/
theorem norm_chirpPoly_eval_le {n : ℕ} (hn : 0 < n) (L : ℕ) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖(chirpPoly n L ε).eval z‖ ≤ chirpSupBound n ε + chirpTail n L ε := by
  refine OperatorTheoryNotes.WeightedShiftSharpGrowth.norm_eval_le_of_norm_le zero_le_one
    (fun w hw => ?_) hz
  rw [mem_sphere_zero_iff_norm] at hw
  have hwθ : w = cexp (I * (arg w : ℝ)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [hw, Complex.ofReal_one, one_mul, mul_comm]
  rw [hwθ, chirpPoly_eval_circle]
  set θ := arg w
  set S := Finset.Ico (-(L : ℤ)) (n + L)
  set h : ℤ → ℂ := fun k => chirpCoeff n ε k * cexp (I * k * θ) with hh
  have hnorm : ∀ k, ‖h k‖ = gaussWindow n ε k := fun k => norm_chirpCoeff_mul n ε k θ
  have hsn : Summable fun k => ‖h k‖ := by
    simp_rw [hnorm]; exact summable_gaussWindow n hε
  have hs : Summable h := hsn.of_norm
  have hsplit := hs.sum_add_tsum_compl (s := S)
  have hsplitw := (summable_gaussWindow n hε).sum_add_tsum_compl (s := S)
  have hL1 : ‖cexp (I * L * θ)‖ = 1 := by
    rw [show I * (L : ℂ) * θ = (((L : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hL1, one_mul]
  have heq : ∑ k ∈ S, h k = ∑' k, h k - ∑' k : ↑((S : Set ℤ)ᶜ), h k := by
    rw [← hsplit]; ring
  change ‖∑ k ∈ S, h k‖ ≤ _
  rw [heq]
  have hcomp : ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ ≤ chirpTail n L ε := by
    calc ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ ≤ ∑' k : ↑((S : Set ℤ)ᶜ), ‖h k‖ :=
          norm_tsum_le_tsum_norm (hsn.subtype _)
      _ = ∑' k : ↑((S : Set ℤ)ᶜ), gaussWindow n ε k := by simp_rw [hnorm]
      _ = ∑' k : ℤ, gaussWindow n ε k - ∑ k ∈ S, gaussWindow n ε k := by
          rw [← hsplitw]; ring
      _ ≤ chirpTail n L ε := tail_gaussWindow_le n L hε
  calc ‖∑' k, h k - ∑' k : ↑((S : Set ℤ)ᶜ), h k‖
      ≤ ‖∑' k, h k‖ + ‖∑' k : ↑((S : Set ℤ)ᶜ), h k‖ := norm_sub_le _ _
    _ ≤ chirpSupBound n ε + chirpTail n L ε := add_le_add (norm_tsum_chirp_le hn hε θ) hcomp

/-- **`ℓ¹` mass of the truncated chirp.** For `N ≥ n + 2L`,
`∑_{i<N} |a_{i-L}| ≥ n - chirpTail n L ε`. -/
theorem coeff_sum_chirpPoly_ge (n L : ℕ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : n + 2 * L ≤ N) :
    (n : ℝ) - chirpTail n L ε ≤ ∑ i : Fin N, ‖(chirpPoly n L ε).coeff i‖ := by
  have hsum : ∑ i : Fin N, ‖(chirpPoly n L ε).coeff i‖
      = ∑ k ∈ Finset.Ico (-(L : ℤ)) (n + L), gaussWindow n ε k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖(chirpPoly n L ε).coeff i‖) N, ← sum_range_shift]
    rw [← Finset.sum_subset (f := fun i => ‖(chirpPoly n L ε).coeff i‖)
      (Finset.range_subset_range.2 hN) (fun i _ hi => by
        have hlt : ¬ i < n + 2 * L := by simpa using hi
        simp only [chirpPoly_coeff, if_neg hlt, norm_zero])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n + 2 * L := by simpa using hi
    rw [chirpPoly_coeff, if_pos hlt, chirpCoeff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussWindow_nonneg _ _ _)]
    have : ‖cexp (π * I * (((i : ℤ) - L : ℤ) : ℂ) ^ 2 / n)‖ = 1 := by
      rw [show (π : ℂ) * I * (((i : ℤ) - L : ℤ) : ℂ) ^ 2 / n
          = ((π * (((i : ℤ) - L : ℤ) : ℝ) ^ 2 / n : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
  rw [hsum]
  have h1 := tail_gaussWindow_le n L hε
  have h2 : (n : ℝ) ≤ ∑' k : ℤ, gaussWindow n ε k := by
    rw [tsum_gaussWindow_eq n hε]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_sqrt_mul_tsum_gauss hε)
  linarith

/-! ## The lower bound -/

/-- **Explicit lower bound from the tapered chirp.** For every admissible `K` and all
`n ≥ 1`, `L`, `ε > 0` with `n + 2L ≤ N`:
`n - chirpTail ≤ K (chirpSupBound + chirpTail) N^{1/2 - |1/p - 1/2|}`. -/
theorem truncShift_crouzeix_lower_chirp {p : ℝ} (hp : 1 < p) {N n L : ℕ} (hn : 0 < n)
    (hN : n + 2 * L ≤ N) {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K)
    (h : HasWBoundFor p (truncShift N) K) :
    (n : ℝ) - chirpTail n L ε
      ≤ K * (chirpSupBound n ε + chirpTail n L ε) * (N : ℝ) ^ (1 / 2 - |1 / p - 1 / 2|) := by
  have hM0 : 0 ≤ chirpSupBound n ε + chirpTail n L ε := by
    have := norm_chirpPoly_eval_le hn L hε (z := 0) (by simp)
    exact (norm_nonneg _).trans this
  exact (coeff_sum_chirpPoly_ge n L hε hN).trans
    (coeff_sum_le_of_hasWBoundFor hp hK h _ hM0 fun z hz => norm_chirpPoly_eval_le hn L hε hz)

/-! ## Choice of parameters: `n = r^8`, `L = r^7`, `ε = r^{-10}` -/

/-- The exponentially small error `√2 e^{-π r^4/2} Θ(2π r^{10})`. -/
def chirpErr (r : ℕ) : ℝ :=
  Real.sqrt 2 * rexp (-(π * (r : ℝ) ^ 4 / 2)) * thetaMajorant (2 * π * (r : ℝ) ^ 10)

/-- The ratio `(1 - E_r) / ((1 + r^{-4})^{1/4} Θ(π r^{10}) + r^4 E_r)`. -/
def chirpRatio (r : ℕ) : ℝ :=
  (1 - chirpErr r) /
    ((1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10) + (r : ℝ) ^ 4 * chirpErr r)

theorem chirpTail_param {r : ℕ} (hr : 0 < r) :
    chirpTail (r ^ 8) (r ^ 7) (1 / (r : ℝ) ^ 10) = (r : ℝ) ^ 8 * chirpErr r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [chirpTail, chirpErr, show π * (1 / (r : ℝ) ^ 10) * (((r ^ 7 : ℕ) : ℝ)) ^ 2 / 2
      = π * (r : ℝ) ^ 4 / 2 by push_cast; field_simp; try ring,
    show 2 * π / (1 / (r : ℝ) ^ 10) = 2 * π * (r : ℝ) ^ 10 by field_simp]
  push_cast
  ring

theorem chirpSupBound_param {r : ℕ} (hr : 0 < r) :
    chirpSupBound (r ^ 8) (1 / (r : ℝ) ^ 10)
      = (r : ℝ) ^ 4 * ((1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [chirpSupBound, show π / (1 / (r : ℝ) ^ 10) = π * (r : ℝ) ^ 10 by field_simp,
    show (1 : ℝ) + (((r ^ 8 : ℕ) : ℝ)) ^ 2 * (1 / (r : ℝ) ^ 10) ^ 2 = 1 + 1 / (r : ℝ) ^ 4 by
      push_cast; field_simp; try ring]
  have : Real.sqrt (((r ^ 8 : ℕ) : ℝ)) = (r : ℝ) ^ 4 := by
    rw [show (((r ^ 8 : ℕ) : ℝ)) = ((r : ℝ) ^ 4) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [this]
  ring

theorem chirpErr_nonneg (r : ℕ) : 0 ≤ chirpErr r := by
  unfold chirpErr
  have h : 0 ≤ thetaMajorant (2 * π * (r : ℝ) ^ 10) := by
    unfold thetaMajorant
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have : 0 < 2 * π * (r : ℝ) ^ 10 := by positivity
      have hv : rexp (-(2 * π * (r : ℝ) ^ 10)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤
        1 - rexp (-(2 * π * (r : ℝ) ^ 10)))
      positivity
  positivity

/-- **Quantitative lower bound.** If `r ≥ 1`, `r^8 + 2 r^7 ≤ N` and `K` is admissible for `S_N`
on `ℓ_p^N`, then `K ≥ N^{α_p} (r^4/√N) chirpRatio r`. -/
theorem truncShift_crouzeix_lower_rate {p : ℝ} (hp : 1 < p) {N r : ℕ} (hr : 0 < r)
    (hN : r ^ 8 + 2 * r ^ 7 ≤ N) {K : ℝ} (hK : 0 ≤ K) (h : HasWBoundFor p (truncShift N) K) :
    (N : ℝ) ^ |1 / p - 1 / 2| * ((r : ℝ) ^ 4 / Real.sqrt N) * chirpRatio r ≤ K := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN1 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmain := truncShift_crouzeix_lower_chirp hp (n := r ^ 8) (L := r ^ 7)
    (by positivity) hN (by positivity : (0 : ℝ) < 1 / (r : ℝ) ^ 10) hK h
  rw [chirpTail_param hr, chirpSupBound_param hr] at hmain
  set E := chirpErr r
  set Y := (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) * thetaMajorant (π * (r : ℝ) ^ 10) + (r : ℝ) ^ 4 * E
  have hY : 0 < Y := by
    have h1 : 0 < (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h2 := one_le_thetaMajorant (by positivity : 0 < π * (r : ℝ) ^ 10)
    have h3 := chirpErr_nonneg r
    positivity
  set α := |1 / p - 1 / 2|
  have hsplit : (N : ℝ) ^ (1 / 2 - α) * (N : ℝ) ^ α = Real.sqrt N := by
    rw [← Real.rpow_add hN0, sub_add_cancel, Real.sqrt_eq_rpow]
  have hmain' : (r : ℝ) ^ 8 * (1 - E) ≤ K * ((r : ℝ) ^ 4 * Y) * (N : ℝ) ^ (1 / 2 - α) := by
    have : ((r ^ 8 : ℕ) : ℝ) = (r : ℝ) ^ 8 := by push_cast; ring
    rw [this] at hmain
    calc (r : ℝ) ^ 8 * (1 - E) = (r : ℝ) ^ 8 - (r : ℝ) ^ 8 * E := by ring
      _ ≤ _ := hmain
      _ = K * ((r : ℝ) ^ 4 * Y) * (N : ℝ) ^ (1 / 2 - α) := by simp only [Y]; ring
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hNa : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN0 _
  rw [chirpRatio]
  change (N : ℝ) ^ α * ((r : ℝ) ^ 4 / Real.sqrt N) * ((1 - E) / Y) ≤ K
  have key : (r : ℝ) ^ 4 * (1 - E) ≤ K * Y * (N : ℝ) ^ (1 / 2 - α) := by
    have h4 : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
    have : (r : ℝ) ^ 4 * ((r : ℝ) ^ 4 * (1 - E)) ≤ (r : ℝ) ^ 4 * (K * Y * (N : ℝ) ^ (1 / 2 - α)) := by
      calc _ = (r : ℝ) ^ 8 * (1 - E) := by ring
        _ ≤ _ := hmain'
        _ = _ := by ring
    exact le_of_mul_le_mul_left this h4
  rw [show (N : ℝ) ^ α * ((r : ℝ) ^ 4 / Real.sqrt N) * ((1 - E) / Y)
      = (N : ℝ) ^ α * ((r : ℝ) ^ 4 * (1 - E)) / (Real.sqrt N * Y) by
    have := hsN.ne'; have := hY.ne'; field_simp; try ring, div_le_iff₀ (mul_pos hsN hY)]
  calc (N : ℝ) ^ α * ((r : ℝ) ^ 4 * (1 - E)) ≤ (N : ℝ) ^ α * (K * Y * (N : ℝ) ^ (1 / 2 - α)) :=
        mul_le_mul_of_nonneg_left key hNa.le
    _ = K * (Real.sqrt N * Y) := by rw [← hsplit]; ring

/-! ## Asymptotics -/

theorem tendsto_thetaMajorant_one :
    Tendsto thetaMajorant atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => rexp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hd : Tendsto (fun t : ℝ => 1 - rexp (-t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub he
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div hd (by norm_num)).mul he
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).add h
  rw [show (1 : ℝ) + 2 / (1 - 0) * 0 = 1 by norm_num] at h'
  exact h'

theorem tendsto_natCast_pow_atTop {k : ℕ} (hk : k ≠ 0) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℕ => c * (r : ℝ) ^ k) atTop atTop :=
  (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hc

theorem tendsto_chirpErr_zero : Tendsto chirpErr atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => rexp (-(π * (r : ℝ) ^ 4 / 2))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_pow_atTop (k := 4) (by norm_num) (π / 2) (by positivity))
    refine this.congr fun r => ?_
    simp only [Function.comp]; congr 1; ring
  have h2 := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) (2 * π) (by positivity))
  have := (h1.const_mul (Real.sqrt 2)).mul h2
  rw [mul_zero, zero_mul] at this
  exact this

theorem tendsto_pow_mul_chirpErr_zero :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 4 * chirpErr r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (r : ℝ) ^ 4 * rexp (-(π * (r : ℝ) ^ 4 / 2))) atTop (𝓝 0) := by
    have hy := tendsto_natCast_pow_atTop (k := 4) (by norm_num) (π / 2) (by positivity)
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hy).const_mul (2 / π)
    rw [mul_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp, pow_one]
    rw [show -(π / 2 * (r : ℝ) ^ 4) = -(π * (r : ℝ) ^ 4 / 2) by ring]
    field_simp
  have h2 := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) (2 * π) (by positivity))
  have := (h1.const_mul (Real.sqrt 2)).mul h2
  rw [mul_zero, zero_mul] at this
  refine this.congr fun r => ?_
  simp only [chirpErr, Function.comp]
  ring

/-- `chirpRatio r → 1`. -/
theorem tendsto_chirpRatio_one : Tendsto chirpRatio atTop (𝓝 1) := by
  have hq : Tendsto (fun r : ℕ => 1 / (r : ℝ) ^ 4) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (this.inv_tendsto_atTop).congr fun r => by simp [one_div]
  have hrp : Tendsto (fun r : ℕ => (1 + 1 / (r : ℝ) ^ 4) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
    have := ((hq.const_add 1).rpow_const (p := 1 / 4) (Or.inl (by norm_num)))
    simpa using this
  have hθ := tendsto_thetaMajorant_one.comp
    (tendsto_natCast_pow_atTop (k := 10) (by norm_num) π Real.pi_pos)
  have hden := (hrp.mul hθ).add tendsto_pow_mul_chirpErr_zero
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_chirpErr_zero
  have := hnum.div hden (by norm_num)
  rw [show ((1 : ℝ) - 0) / (1 * 1 + 0) = 1 by norm_num] at this
  exact this

/-- The largest `r` with `r^8 + 2 r^7 ≤ N`. -/
def chirpScale (N : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ 8 + 2 * r ^ 7 ≤ N) N

theorem chirpScale_spec {N : ℕ} (hN : 3 ≤ N) :
    1 ≤ chirpScale N ∧ chirpScale N ^ 8 + 2 * chirpScale N ^ 7 ≤ N ∧
      N < (chirpScale N + 1) ^ 8 + 2 * (chirpScale N + 1) ^ 7 := by
  have h1 : 1 ≤ chirpScale N := Nat.le_findGreatest (by omega) (by norm_num; omega)
  refine ⟨h1, Nat.findGreatest_spec (P := fun r => r ^ 8 + 2 * r ^ 7 ≤ N) (m := 1)
    (by omega) (by norm_num; omega), ?_⟩
  by_contra hc0
  have hc : (chirpScale N + 1) ^ 8 + 2 * (chirpScale N + 1) ^ 7 ≤ N := not_lt.1 hc0
  have hle : chirpScale N + 1 ≤ N := by
    have : chirpScale N + 1 ≤ (chirpScale N + 1) ^ 8 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have := Nat.findGreatest_is_greatest (P := fun r => r ^ 8 + 2 * r ^ 7 ≤ N)
    (Nat.lt_succ_self (chirpScale N)) hle
  exact this hc

theorem tendsto_chirpScale : Tendsto chirpScale atTop atTop := by
  refine tendsto_atTop_atTop.2 fun R => ⟨R ^ 8 + 2 * R ^ 7 + R, fun N hN => ?_⟩
  exact Nat.le_findGreatest (by omega) (by omega)

theorem tendsto_ratio_poly_one :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 8 / (((r : ℝ) + 1) ^ 8 + 2 * ((r : ℝ) + 1) ^ 7))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℕ => (1 : ℝ) / r) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((ht.const_add 1).pow 8).add (((ht.const_add 1).pow 7).mul ht |>.const_mul 2)).inv₀
    (by norm_num)
  simp only [add_zero, one_pow, mul_zero, inv_one] at h
  refine h.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  field_simp
  try ring

/-- The lower envelope `(r^4/√N) chirpRatio r` with `r = chirpScale N`. -/
def chirpLower (N : ℕ) : ℝ := ((chirpScale N : ℝ) ^ 4 / Real.sqrt N) * chirpRatio (chirpScale N)

theorem tendsto_chirpLower_one : Tendsto chirpLower atTop (𝓝 1) := by
  have hsq : Tendsto (fun N : ℕ => (chirpScale N : ℝ) ^ 8 / N) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_ratio_poly_one.comp tendsto_chirpScale) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with N hN
      obtain ⟨h1, h2, h3⟩ := chirpScale_spec hN
      have h3' : (N : ℝ) < ((chirpScale N : ℝ) + 1) ^ 8 + 2 * ((chirpScale N : ℝ) + 1) ^ 7 := by
        exact_mod_cast h3
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      try simp only [Function.comp_apply]
      exact div_le_div_of_nonneg_left (by positivity) hN0 h3'.le
    · filter_upwards [eventually_ge_atTop 3] with N hN
      obtain ⟨h1, h2, h3⟩ := chirpScale_spec hN
      have h2' : (chirpScale N : ℝ) ^ 8 + 2 * (chirpScale N : ℝ) ^ 7 ≤ N := by exact_mod_cast h2
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [div_le_one hN0]
      nlinarith [pow_nonneg (Nat.cast_nonneg (chirpScale N) : (0 : ℝ) ≤ chirpScale N) 7]
  have hroot : Tendsto (fun N : ℕ => (chirpScale N : ℝ) ^ 4 / Real.sqrt N) atTop (𝓝 1) := by
    have := hsq.sqrt
    rw [Real.sqrt_one] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _), show (chirpScale N : ℝ) ^ 8
      = ((chirpScale N : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have := hroot.mul (tendsto_chirpRatio_one.comp tendsto_chirpScale)
  rw [mul_one] at this
  exact this

/-- **Lower bound for admissible constants.** For `N ≥ 3`, every admissible `K` for `S_N` on
`ℓ_p^N` satisfies `K ≥ N^{|1/p-1/2|} chirpLower N`, and `chirpLower N → 1`. -/
theorem truncShift_crouzeix_ge_chirpLower {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 3 ≤ N) {K : ℝ}
    (hK : 0 ≤ K) (h : HasWBoundFor p (truncShift N) K) :
    (N : ℝ) ^ |1 / p - 1 / 2| * chirpLower N ≤ K := by
  obtain ⟨h1, h2, -⟩ := chirpScale_spec hN
  have := truncShift_crouzeix_lower_rate hp (r := chirpScale N) (by omega) h2 hK h
  rw [chirpLower, ← mul_assoc]
  exact this

/-- **Liminf form.** For every `δ > 0`, for all large `N` every admissible constant `K` for the
truncated shift on `ℓ_p^N` satisfies `K ≥ (1 - δ) N^{|1/p-1/2|}`. -/
theorem truncShift_crouzeix_lower_eventually {p : ℝ} (hp : 1 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℝ, 0 ≤ K → HasWBoundFor p (truncShift N) K →
      (1 - δ) * (N : ℝ) ^ |1 / p - 1 / 2| ≤ K := by
  have hev := (tendsto_order.1 tendsto_chirpLower_one).1 (1 - δ) (by linarith)
  filter_upwards [hev, eventually_ge_atTop 3] with N hN hN3 K hK h
  have := truncShift_crouzeix_ge_chirpLower hp hN3 hK h
  have hNa : 0 ≤ (N : ℝ) ^ |1 / p - 1 / 2| := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 := mul_le_mul_of_nonneg_right hN.le hNa
  linarith

/-! ## The constant `C^W(S_N)` -/

/-- `C^W(S_N)` on `ℓ_p^N`: the infimum of the admissible constants. -/
def truncShiftCW (p : ℝ) (N : ℕ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ HasWBoundFor p (truncShift N) K}

theorem truncShiftCW_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 2 ≤ N) :
    truncShiftCW p N
      ≤ ((Real.cos (π / ((N : ℝ) + 1)))⁻¹) ^ (N - 1) * (N : ℝ) ^ |1 / p - 1 / 2| := by
  refine csInf_le ⟨0, fun K hK => hK.1⟩ ⟨?_, truncShift_hasWBoundFor_cos N hN p hp⟩
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 (cos_pi_div_pos hN).le) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem le_truncShiftCW {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) ^ |1 / p - 1 / 2| * chirpLower N ≤ truncShiftCW p N := by
  refine le_csInf ⟨_, ?_, truncShift_hasWBoundFor_cos N (by omega) p hp⟩ fun K hK =>
    truncShift_crouzeix_ge_chirpLower hp hN hK.1 hK.2
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 (cos_pi_div_pos (by omega)).le) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **`n^{-|1/p-1/2|} C^W(S_n) → 1`.** For `1 < p < ∞` the spatial Crouzeix-type constant of the
truncated shift on `ℓ_p^n` satisfies `C^W(S_n) ~ n^{|1/p - 1/2|}`. -/
theorem tendsto_truncShift_crouzeix_ratio_one {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-|1 / p - 1 / 2|) * truncShiftCW p N) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_chirpLower_one
    tendsto_cos_inv_pow_one ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have := le_truncShiftCW hp hN
    rw [Real.rpow_neg hN0.le]
    rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    exact this
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have := truncShiftCW_le hp (by omega : 2 ≤ N)
    rw [Real.rpow_neg hN0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    linarith [this]

end

end OperatorTheoryNotes.TruncatedShiftTaperedChirpLowerBound
