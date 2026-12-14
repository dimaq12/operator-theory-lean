import Mathlib

/-!
# Kolmogorov–Lévy–Sokal: Bernstein phase and Hankel positivity
## Shifted Hausdorff–Sokal–Hankel PSD hierarchy for generalized Stieltjes classes `S_α`,
## and the negative harmonic Lévy comb in the Schoenberg–Kolmogorov–Lévy first variation.

Sources: arXiv 1408.1417 (Adv. Math. 283 (2015) 155–194), 1602.00494 (Adv. Math. 308 (2017) 896–940),
2210.03474 (J. Anal. Math. 155 (2025) 103–163); classes `S_α` (A. D. Sokal, Expo. Math. 28 (2010)
179–185, real-variable characterization of generalized Stieltjes functions).

### Part 1 — Hausdorff–Sokal criterion for `S_α`.
For `f(z) = ∫ (z+t)^{-α} dμ(t)` (`μ ≥ 0`) the normalized Taylor moments
`m_k(α;z₀) = ∫ (z₀+t)^{-α-k} dμ(t) = ∫ u^{α+k} dν(u)` with `u = (z₀+t)^{-1} ∈ (0, z₀^{-1}]`.
For a finitely supported `μ` this is `m_k = ∑_l ω_l · u_l^k` with `ω_l = p_l · u_l^α ≥ 0`
and `0 ≤ u_l ≤ z₀^{-1}`.  We prove the **exact sum-of-squares identity** for the Hankel
quadratic form and derive that all three forms
`∑ v_i v_j m_{i+j}`, `∑ v_i v_j m_{i+j+1}`, `∑ v_i v_j (z₀^{-1} m_{i+j} − m_{i+j+1})`
are `≥ 0` for every `N`, every `α` (via `Real.rpow_nonneg`), every real `v`.

### Part 2 — the negative harmonic comb.
The first variation `∂_α|_{α=1}[ψ(z^α)]^{1/α}` of a single isolated Lévy atom
`ψ = 1 − e^{−t₀z}` is driven by `−(1−x) log(1−x)` (`x = e^{−t₀z}`), whose `x^n` Taylor
coefficient is `comb n = 1/n − 1/(n−1) = −1/(n(n−1)) < 0` for `n ≥ 2`: an uncompensated
negative Dirac comb at `2t₀, 3t₀, …` (dominant weight `−1/2` at `2t₀`).  We prove the
closed form, strict negativity, the telescoping total `∑_{n=2}^{N+1} comb n = 1/(N+1) − 1`
(bounded negative mass `→ −1`), and that `comb` is the successive difference of the
log-series coefficients certified by `Real.hasSum_pow_div_log_of_abs_lt_one`.

Every theorem below is `0 sorry` and uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace OperatorTheoryNotes.KolmogorovLevySokal

open Finset
open scoped BigOperators

/-! ## Part 1 — shifted Hausdorff–Sokal–Hankel PSD for `S_α`. -/

variable {L : ℕ}

/-- Generalized-Stieltjes (Hausdorff) moment of a finitely supported positive measure
`∑_l ω_l δ_{u_l}`:  `mom ω u k = ∑_l ω_l u_l^k`. -/
def mom (ω u : Fin L → ℝ) (k : ℕ) : ℝ := ∑ l, ω l * u l ^ k

/-- **Exact sum-of-squares identity.** The `N×N` Hankel quadratic form of a moment
sequence equals a weighted sum of squares of the Vandermonde evaluations
`S_l = ∑_i v_i u_l^i`:  `∑_{i,j} v_i v_j m_{i+j} = ∑_l ω_l · S_l²`. -/
theorem quad_eq_sos (ω u : Fin L → ℝ) (v : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * mom ω u (i + j)
      = ∑ l, ω l * (∑ i ∈ range N, v i * u l ^ i) ^ 2 := by
  symm
  calc
    ∑ l, ω l * (∑ i ∈ range N, v i * u l ^ i) ^ 2
        = ∑ l, ∑ i ∈ range N, ∑ j ∈ range N,
            ω l * (v i * u l ^ i * (v j * u l ^ j)) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
    _   = ∑ i ∈ range N, ∑ j ∈ range N, ∑ l,
            ω l * (v i * u l ^ i * (v j * u l ^ j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
    _   = ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * mom ω u (i + j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mom, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [pow_add]; ring

/-- **Master PSD lemma.** For a nonnegative weight `ω`, the Hankel quadratic form of the
moment sequence `mom ω u` is nonnegative (positive semidefiniteness of `H_N(m)`). -/
theorem mom_hankel_nonneg (ω u : Fin L → ℝ) (hω : ∀ l, 0 ≤ ω l) (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * mom ω u (i + j) := by
  rw [quad_eq_sos]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (hω l) (sq_nonneg _))

/-- Shift identity `m_{k+1} = ∑_l (ω_l u_l) u_l^k`. -/
theorem mom_succ (ω u : Fin L → ℝ) (k : ℕ) :
    mom ω u (k + 1) = mom (fun l => ω l * u l) u k := by
  unfold mom
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [pow_succ]; ring

/-- Stieltjes-shift combination `b·m_k − m_{k+1} = ∑_l ω_l (b − u_l) u_l^k`. -/
theorem mom_shift_combo (ω u : Fin L → ℝ) (b : ℝ) (k : ℕ) :
    b * mom ω u k - mom ω u (k + 1) = mom (fun l => ω l * (b - u l)) u k := by
  unfold mom
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [pow_succ]; ring

/-- **Theorem (Hausdorff–Sokal, `H_N(m) ⪰ 0`).** The Hankel matrix of the generalized
Stieltjes moments is positive semidefinite. -/
theorem hankel_psd (w u : Fin L → ℝ) (hw : ∀ l, 0 ≤ w l) (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * mom w u (i + j) :=
  mom_hankel_nonneg w u hw v N

/-- **Theorem (shifted Hankel, `H_N(Sm) ⪰ 0`).** The once-shifted Stieltjes–Hankel matrix
is positive semidefinite (needs `u ≥ 0`, i.e. `t ≥ 0`). -/
theorem shifted_hankel_psd (w u : Fin L → ℝ) (hw : ∀ l, 0 ≤ w l) (hu : ∀ l, 0 ≤ u l)
    (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * mom w u (i + j + 1) := by
  have h : ∀ i j : ℕ, mom w u (i + j + 1) = mom (fun l => w l * u l) u (i + j) :=
    fun i j => mom_succ w u (i + j)
  simp_rw [h]
  exact mom_hankel_nonneg _ u (fun l => mul_nonneg (hw l) (hu l)) v N

/-- **Theorem (Hausdorff–Sokal shift criterion, `z₀^{-1} H_N(m) − H_N(Sm) ⪰ 0`).** The key
positivity that pins the moments to the compact interval `(0, z₀^{-1}]`: holds because
`u_l ≤ z₀^{-1} = b` for every atom. -/
theorem stieltjes_shift_psd (w u : Fin L → ℝ) (b : ℝ) (hw : ∀ l, 0 ≤ w l)
    (hub : ∀ l, u l ≤ b) (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          v i * v j * (b * mom w u (i + j) - mom w u (i + j + 1)) := by
  have h : ∀ i j : ℕ,
      b * mom w u (i + j) - mom w u (i + j + 1) = mom (fun l => w l * (b - u l)) u (i + j) :=
    fun i j => mom_shift_combo w u b (i + j)
  simp_rw [h]
  refine mom_hankel_nonneg _ u (fun l => ?_) v N
  exact mul_nonneg (hw l) (by linarith [hub l])

/-- **Corollary (`S_α`, arbitrary order `α`).** With `ω_l = p_l · u_l^α` (`p_l ≥ 0`,
`u_l ≥ 0`), the `S_α` moments `m_k = ∑_l p_l u_l^{α+k}` have a positive-semidefinite
Hankel matrix for *every* real `α` — in particular all `α > 0`. -/
theorem Salpha_hankel_psd (p u : Fin L → ℝ) (α : ℝ) (hp : ∀ l, 0 ≤ p l) (hu : ∀ l, 0 ≤ u l)
    (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          v i * v j * mom (fun l => p l * u l ^ α) u (i + j) :=
  hankel_psd _ u (fun l => mul_nonneg (hp l) (Real.rpow_nonneg (hu l) α)) v N

/-- **Corollary (`S_α` shift form).** The Hausdorff–Sokal shift form is PSD for `S_α` of any
order `α`, when every `u_l ≤ b = z₀^{-1}`. -/
theorem Salpha_shift_psd (p u : Fin L → ℝ) (α b : ℝ) (hp : ∀ l, 0 ≤ p l) (hu : ∀ l, 0 ≤ u l)
    (hub : ∀ l, u l ≤ b) (v : ℕ → ℝ) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          v i * v j * (b * mom (fun l => p l * u l ^ α) u (i + j)
                        - mom (fun l => p l * u l ^ α) u (i + j + 1)) :=
  stieltjes_shift_psd _ u b (fun l => mul_nonneg (hp l) (Real.rpow_nonneg (hu l) α)) hub v N

/-! ## Part 2 — the negative harmonic Lévy comb. -/

/-- Comb coefficient: the `x^n` Taylor coefficient of `−(1−x) log(1−x)` for `n ≥ 2`. -/
noncomputable def comb (n : ℕ) : ℝ := 1 / (n : ℝ) - 1 / ((n : ℝ) - 1)

/-- **Closed form** `comb n = −1/(n(n−1))` for `n ≥ 2`. -/
theorem comb_closed (n : ℕ) (hn : 2 ≤ n) :
    comb n = -(1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold comb
  field_simp
  ring

/-- **Negative harmonic comb.** Every comb coefficient is strictly negative for `n ≥ 2`
(the uncompensated negative Dirac atoms at `2t₀, 3t₀, …`). -/
theorem comb_neg (n : ℕ) (hn : 2 ≤ n) : comb n < 0 := by
  rw [comb_closed n hn]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
  linarith

/-- The dominant obstruction: `comb 2 = −1/2` (the harmonic atom at `2t₀`). -/
theorem comb_two : comb 2 = -(1 / 2) := by norm_num [comb]

/-- Clean form of a comb step: `comb (n+2) = 1/(n+2) − 1/(n+1)`. -/
theorem comb_succ_succ (n : ℕ) :
    comb (n + 2) = 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1) := by
  unfold comb
  push_cast
  rw [show ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 by ring]

/-- **Telescoping total.** `∑_{n=0}^{N-1} comb (n+2) = 1/(N+1) − 1`, so the total negative
mass of the comb is bounded and tends to `−1` (a genuine finite signed measure). -/
theorem comb_telescope (N : ℕ) :
    ∑ n ∈ range N, comb (n + 2) = 1 / ((N : ℝ) + 1) - 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, comb_succ_succ]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring]
    field_simp
    ring

/-- Log-series coefficients `ℓ k = 1/k` (`ℓ 0 = 0`), the Taylor coefficients of
`−log(1−x)` certified by `Real.hasSum_pow_div_log_of_abs_lt_one`. -/
noncomputable def logCoeff (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ)

/-- **Series linkage.** `comb n = ℓ n − ℓ (n−1)`: the comb is the successive difference of
the log-series coefficients, i.e. multiplication of the `−log(1−x)` series by `(1−x)`. -/
theorem comb_eq_logCoeff_diff (n : ℕ) (hn : 2 ≤ n) :
    comb n = logCoeff n - logCoeff (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  unfold comb logCoeff
  rw [if_neg hn0, if_neg hn1, hcast]

/-- The log coefficients `ℓ` are exactly the Taylor coefficients of `−log(1−x)`:
`∑_n ℓ(n+1) x^{n+1} = −log(1−x)` for `|x| < 1` (restated from Mathlib). -/
theorem logCoeff_hasSum {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ => logCoeff (n + 1) * x ^ (n + 1)) (-Real.log (1 - x)) := by
  have hfun : (fun n : ℕ => logCoeff (n + 1) * x ^ (n + 1))
            = (fun n : ℕ => x ^ (n + 1) / (n + 1)) := by
    funext n
    unfold logCoeff
    rw [if_neg (Nat.succ_ne_zero n)]
    push_cast
    ring
  rw [hfun]
  exact Real.hasSum_pow_div_log_of_abs_lt_one h

/-! ## Axiom audit (trio): standard axioms only, 0 sorry, 0 custom axiom. -/
#print axioms Salpha_hankel_psd
#print axioms stieltjes_shift_psd
#print axioms comb_neg

end OperatorTheoryNotes.KolmogorovLevySokal
