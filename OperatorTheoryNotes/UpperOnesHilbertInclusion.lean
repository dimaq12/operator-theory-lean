import Mathlib
import OperatorTheoryNotes.PersymmetricHilbertInclusion

/-!
# `W_2(U_n) ⊆ W_p(U_n)` for the upper triangular all-ones matrix

`U_n` (`upperOnes n`) is the `n × n` matrix with ones strictly above the diagonal and
`W_p(T) = {⟨T y, J y⟩ : ‖y‖_p = 1}` the spatial numerical range on `ℓ_p^n` (`spatialRangeN`).
We prove `W_2(U_n) ⊆ W_p(U_n)` for every `n` and every `1 < p < ∞`.

Main statements (all machine-checked):

* `spectral_identity`, `parseval`: for `θ ∈ ℝ` and `μ_m = e^{i(2θ + 2πm)/n}` the twisted Fourier
  coefficients `c_m(x) = ∑_k x_k conj(μ_m)^k` diagonalise `2 Re(e^{-iθ} U_n)`:
  `∑_m λ_m |c_m(x)|² = n · 2 Re(e^{-iθ} ⟨U_n x, x⟩)` and `∑_m |c_m(x)|² = n |x|²`, with
  `λ_m = e^{-iθ} ∑_{e=1}^{n-1} μ_m^e`; the eigenvectors `(μ_m^k)_k` have constant modulus;
* `sin_mul_re_lam`, `re_lam_le`: `sin(a_m) Re λ_m = sin(θ - a_m)`, `a_m = (θ + πm)/n`, and
  `λ_0` is the largest eigenvalue for `0 < |θ| < π`;
* `re_mul_upperForm_le_flatVal`, `half_le_re_flatVal`: for `θ ∈ [-π, π]` the flat vector with
  phases `(2k - n + 1)θ/n` attains the support value of `W_2(U_n)` in the direction `e^{iθ}`,
  and this value is at least `1/2`; flat values are the same for every `p` (`massPairing_flatM`);
* `re_massPairing_le_two`: palindromic AM–GM domination `Re Φ_p ≤ Re Φ_2` for palindromic masses,
  antipalindromic phases and `cos ≤ 0` on pairs of unequal masses;
* `re_massPairing_phaseA`, `re_massPairing_phaseB_le`: an explicit path from the flat point at
  `θ = π` to its conjugate along which `Re ≤ -1/2` for every `p` (the face `Re z = -1/2` of
  `W_2(U_n)`);
* `mem_spatialRangeN_of_path`: a loop criterion with a moving direction and phases closed modulo
  `2π`; `isClosed_spatialRangeN`: `W_p(T)` is closed;
* `hilbert_subset_upperOnes`: **`W_2(U_n) ⊆ W_p(U_n)`** for all `n` and `1 < p < ∞`;
* `upperOnes_lp_bound`, `upperOnes_hasWBoundFor`: under the Crouzeix–Palencia inequality for
  `U_n` on `ℓ_2` (the named hypothesis `CrouzeixPalenciaBound`, a theorem in the literature that
  is not in Mathlib), `‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(U_n)} |f|`.

What is unconditional: the inclusion and every lemma above. What is conditional: the `ℓ_p`
polynomial bounds, which use `CrouzeixPalenciaBound (upperOnes n)` as a hypothesis.

Open: the inclusion `W_2(T) ⊆ W_p(T)` for general persymmetric (e.g. Toeplitz) matrices; the
argument here uses the explicit spectral structure of `Re(e^{-iθ} U_n)`.
-/

open Real Complex Set

namespace OperatorTheoryNotes.UpperOnesHilbertInclusion

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange
  OperatorTheoryNotes.PersymmetricHilbertInclusion OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

noncomputable section

/-! ## The quadratic form of `U_n` -/

section Form

variable {n : ℕ}

/-- `Q(y) = ∑_{j<k} y_k conj(y_j) = ⟨U_n y, y⟩`. -/
def upperForm (y : Fin n → ℂ) : ℂ :=
  ∑ j, ∑ k, if j < k then y k * starRingEnd ℂ (y j) else 0

theorem pairingN_two_upperOnes (x : Fin n → ℂ) :
    pairingN 2 (upperOnes n) x = upperForm x := by
  rw [pairingN_two]
  unfold upperForm upperOnes ofRealMatrix
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- `|∑ y|² = ∑ |y_k|² + Q(y) + conj Q(y)`. -/
theorem sum_mul_conj_sum (y : Fin n → ℂ) :
    (∑ k, y k) * starRingEnd ℂ (∑ k, y k)
      = ((∑ k, ‖y k‖ ^ 2 : ℝ) : ℂ) + upperForm y + starRingEnd ℂ (upperForm y) := by
  have key : ∀ k j : Fin n, y k * starRingEnd ℂ (y j)
      = (if j < k then y k * starRingEnd ℂ (y j) else 0)
        + (if j = k then ((‖y k‖ ^ 2 : ℝ) : ℂ) else 0)
        + starRingEnd ℂ (if k < j then y j * starRingEnd ℂ (y k) else 0) := by
    intro k j
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_add, add_zero]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp only [h, h.ne', not_lt.mpr h.le, ↓reduceIte, zero_add, map_mul, Complex.conj_conj]
      ring
  rw [map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => key k j]
  simp only [Finset.sum_add_distrib]
  have hA : (∑ k : Fin n, ∑ j : Fin n, if j < k then y k * starRingEnd ℂ (y j) else 0)
      = upperForm y := by
    unfold upperForm; rw [Finset.sum_comm]
  have hB : (∑ k : Fin n, ∑ j : Fin n, if j = k then ((‖y k‖ ^ 2 : ℝ) : ℂ) else 0)
      = ((∑ k, ‖y k‖ ^ 2 : ℝ) : ℂ) := by
    simp
  have hC : (∑ k : Fin n, ∑ j : Fin n,
      starRingEnd ℂ (if k < j then y j * starRingEnd ℂ (y k) else 0))
      = starRingEnd ℂ (upperForm y) := by
    unfold upperForm; simp only [map_sum]
  rw [hA, hB, hC]; ring

theorem norm_sum_sq (y : Fin n → ℂ) :
    ‖∑ k, y k‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 + 2 * (upperForm y).re := by
  have h := congrArg Complex.re (sum_mul_conj_sum y)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at h
  linarith

/-- `Re ⟨U_n x, x⟩ ≥ -|x|²/2`. -/
theorem neg_half_le_re_upperForm (x : Fin n → ℂ) :
    -(∑ k, ‖x k‖ ^ 2) / 2 ≤ (upperForm x).re := by
  have := norm_sum_sq x
  nlinarith [sq_nonneg ‖∑ k, x k‖]

/-- `Re ⟨U_n x, x⟩ ≤ (n - 1)|x|²/2` (Cauchy–Schwarz). -/
theorem re_upperForm_le (x : Fin n → ℂ) :
    (upperForm x).re ≤ ((n : ℝ) - 1) * (∑ k, ‖x k‖ ^ 2) / 2 := by
  have h := norm_sum_sq x
  have h1 : ‖∑ k, x k‖ ≤ ∑ k, ‖x k‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k : Fin n => ‖x k‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ‖∑ k, x k‖ ^ 2 ≤ (∑ k, ‖x k‖) ^ 2 := by
    gcongr
  nlinarith

/-! ### Mass–phase form for `U_n` -/

theorem massPairing_upperOnes_re (p : ℝ) (m φ : Fin n → ℝ) :
    (massPairing p (upperOnes n) m φ).re
      = ∑ j, ∑ k, if j < k then m k ^ (1 / p) * m j ^ (1 - 1 / p) * Real.cos (φ k - φ j)
          else 0 := by
  unfold massPairing upperOnes ofRealMatrix
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply]
  rw [← Complex.ofReal_sub]
  split_ifs
  · rw [Complex.ofReal_one, one_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp

/-- The real part is unchanged when all phases are negated. -/
theorem massPairing_upperOnes_re_neg (p : ℝ) (m φ : Fin n → ℝ) :
    (massPairing p (upperOnes n) m (fun k => -φ k)).re = (massPairing p (upperOnes n) m φ).re := by
  rw [massPairing_upperOnes_re, massPairing_upperOnes_re]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show -φ k - -φ j = -(φ k - φ j) by ring, Real.cos_neg]

end Form

/-! ## Phases -/

section Phase

variable {ι : Type} [Fintype ι]

/-- The pairing only sees the phases of coordinates of positive mass, up to a common rotation. -/
theorem massPairing_congr_phase {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {m : ι → ℝ}
    (φ ψ : ι → ℝ) (c : ℝ) (h : ∀ k, m k = 0 ∨ exp (ψ k * I) = exp (c * I) * exp (φ k * I)) :
    massPairing p T m ψ = massPairing p T m φ := by
  have hp0 : 0 < p := by linarith
  have ha : p⁻¹ ≠ 0 := by positivity
  have hb : 1 - p⁻¹ ≠ 0 := by
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    linarith
  unfold massPairing
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rcases h k with hk | hk
  · simp [hk, Real.zero_rpow ha]
  rcases h j with hj | hj
  · simp [hj, Real.zero_rpow hb]
  congr 1
  rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, hk, hj,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- At a vertex `m = δ_{i₀}` the pairing is the diagonal entry. -/
theorem massPairing_vertex [DecidableEq ι] {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (i₀ : ι)
    (φ : ι → ℝ) : massPairing p T (fun j => if j = i₀ then 1 else 0) φ = T i₀ i₀ := by
  have hp0 : 0 < p := by linarith
  have ha : p⁻¹ ≠ 0 := by positivity
  have hb : 1 - p⁻¹ ≠ 0 := by
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    linarith
  unfold massPairing
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
  · simp
  · intro k _ hk; simp [hk, Real.zero_rpow ha]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hj, Real.zero_rpow hb]
  · simp

end Phase

/-! ## Discrete Fourier analysis of `Re(e^{-iθ} U_n)` -/

section Fourier

variable {n : ℕ}

/-- `∑_{m<n} e^{2πi m d/n} = n` if `n ∣ d` and `0` otherwise. -/
theorem sum_exp_two_pi_int (hn : 0 < n) (d : ℤ) :
    ∑ m ∈ Finset.range n, exp (((2 * π * m * d / n : ℝ) : ℂ) * I)
      = if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  set ζ : ℂ := exp (((2 * π * d / n : ℝ) : ℂ) * I) with hζ
  have hterm : ∀ m : ℕ, exp (((2 * π * m * d / n : ℝ) : ℂ) * I) = ζ ^ m := by
    intro m
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have : ζ = 1 := by
      rw [hζ]
      have : ((2 * π * d / n : ℝ) : ℂ) * I = q * (2 * π * I) := by
        rw [hq]; push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨q, hq⟩ := h
      apply hd
      refine ⟨q, ?_⟩
      have h3 : (2 * π * d / n : ℝ) = q * (2 * π) := by
        have := congrArg Complex.im hq
        simpa using this
      have hπ : (2 * π : ℝ) ≠ 0 := by positivity
      have h4 : (d : ℝ) = n * q := by
        field_simp at h3
        nlinarith [h3]
      exact_mod_cast h4
    have h2 : ζ ^ n = 1 := by
      rw [hζ, ← Complex.exp_nat_mul]
      have : (n : ℂ) * (((2 * π * d / n : ℝ) : ℂ) * I) = d * (2 * π * I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

lemma int_dvd_cases (hn : 0 < n) {d : ℤ} (h : (n : ℤ) ∣ d) (h1 : -(n : ℤ) < d)
    (h2 : d < 2 * n) : d = 0 ∨ d = n := by
  obtain ⟨q, rfl⟩ := h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hq1 : -1 < q := by
    by_contra hc; nlinarith [not_lt.mp hc]
  have hq2 : q < 2 := by
    by_contra hc; nlinarith [not_lt.mp hc]
  have : q = 0 ∨ q = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- The eigenvalue parameters `μ_m = e^{i(2θ + 2πm)/n}`, `μ_m^n = e^{2iθ}`. -/
def mu (n : ℕ) (θ : ℝ) (m : ℕ) : ℂ := exp ((((2 * θ + 2 * π * m) / n : ℝ) : ℂ) * I)

/-- The eigenvalue `λ_m = e^{-iθ} ∑_{e=1}^{n-1} μ_m^e` of `2 Re(e^{-iθ} U_n)` on `(μ_m^k)_k`. -/
def lam (n : ℕ) (θ : ℝ) (m : ℕ) : ℂ :=
  exp (((-θ : ℝ) : ℂ) * I) * ∑ e ∈ Finset.Ico 1 n, mu n θ m ^ e

/-- The twisted Fourier coefficient `c_m(x) = ∑_k x_k conj(μ_m)^k`. -/
def cdft (n : ℕ) (θ : ℝ) (m : ℕ) (x : Fin n → ℂ) : ℂ :=
  ∑ k, x k * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)

lemma mu_pow_mul_conj_pow (θ : ℝ) (m N k : ℕ) :
    mu n θ m ^ N * starRingEnd ℂ (mu n θ m) ^ k
      = exp ((((2 * θ + 2 * π * m) / n * ((N : ℝ) - k) : ℝ) : ℂ) * I) := by
  unfold mu
  rw [conj_exp_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sum_mu_pow_mul_conj_pow (hn : 0 < n) (θ : ℝ) (N k : ℕ) :
    ∑ m ∈ Finset.range n, mu n θ m ^ N * starRingEnd ℂ (mu n θ m) ^ k
      = exp (((2 * θ / n * ((N : ℝ) - k) : ℝ) : ℂ) * I)
        * (if (n : ℤ) ∣ ((N : ℤ) - k) then (n : ℂ) else 0) := by
  rw [← sum_exp_two_pi_int hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mu_pow_mul_conj_pow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The kernel `∑_{e=1}^{n-1} ∑_m μ_m^{e+j} conj(μ_m)^k`. -/
lemma kernel_sum (hn : 0 < n) (θ : ℝ) (j k : Fin n) :
    ∑ e ∈ Finset.Ico 1 n, ∑ m ∈ Finset.range n,
        mu n θ m ^ (e + (j : ℕ)) * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)
      = n * (if j < k then 1 else if k < j then exp (((2 * θ : ℝ) : ℂ) * I) else 0) := by
  simp_rw [sum_mu_pow_mul_conj_pow hn]
  have hj := j.isLt
  have hk := k.isLt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases lt_trichotomy j k with h | h | h
  · have h' : (j : ℕ) < k := h
    rw [if_pos h, Finset.sum_eq_single_of_mem ((k : ℕ) - j) (by simp; omega)]
    · have : (n : ℤ) ∣ (((((k : ℕ) - j + j : ℕ)) : ℤ) - (k : ℕ)) := by
        rw [Nat.sub_add_cancel h'.le, sub_self]; exact dvd_zero _
      rw [if_pos this]
      have : (((((k : ℕ) - j + j : ℕ)) : ℝ) - (k : ℕ)) = 0 := by
        rw [Nat.sub_add_cancel h'.le, sub_self]
      rw [this]; simp
    · intro e he hne
      simp only [Finset.mem_Ico] at he
      rw [if_neg, mul_zero]
      intro hd
      rcases int_dvd_cases hn hd (by push_cast; omega) (by push_cast; omega) with h0 | h0 <;>
        (push_cast at h0; omega)
  · subst h
    simp only [lt_irrefl, if_false, mul_zero]
    refine Finset.sum_eq_zero fun e he => ?_
    simp only [Finset.mem_Ico] at he
    rw [if_neg, mul_zero]
    intro hd
    rcases int_dvd_cases hn hd (by push_cast; omega) (by push_cast; omega) with h0 | h0 <;>
      (push_cast at h0; omega)
  · have h' : (k : ℕ) < j := h
    rw [if_neg (not_lt.mpr h.le), if_pos h,
      Finset.sum_eq_single_of_mem (n + k - j) (by simp; omega)]
    · have he : (((n + k - j + j : ℕ)) : ℤ) - (k : ℕ) = n := by
        have : n + (k : ℕ) - j + j = n + k := by omega
        rw [this]; push_cast; ring
      rw [if_pos (by rw [he])]
      have he' : (((n + (k : ℕ) - j + j : ℕ)) : ℝ) - (k : ℕ) = n := by
        have : n + (k : ℕ) - j + j = n + k := by omega
        rw [this]; push_cast; ring
      rw [he', mul_comm]
      congr 2
      field_simp
    · intro e he hne
      simp only [Finset.mem_Ico] at he
      rw [if_neg, mul_zero]
      intro hd
      rcases int_dvd_cases hn hd (by push_cast; omega) (by push_cast; omega) with h0 | h0 <;>
        (push_cast at h0; omega)

lemma exp_neg_mul_exp_two (θ : ℝ) :
    exp (((-θ : ℝ) : ℂ) * I) * exp (((2 * θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_exp_neg (θ : ℝ) : starRingEnd ℂ (exp (((-θ : ℝ) : ℂ) * I)) = exp ((θ : ℂ) * I) := by
  rw [conj_exp_mul_I]; congr 1; push_cast; ring

/-- **Spectral identity.** `∑_m λ_m |c_m(x)|² = n · 2 Re(e^{-iθ} ⟨U_n x, x⟩)` (as complex numbers,
`w + conj w` with `w = e^{-iθ} Q(x)`). -/
theorem spectral_identity (hn : 0 < n) (θ : ℝ) (x : Fin n → ℂ) :
    ∑ m ∈ Finset.range n, lam n θ m * (cdft n θ m x * starRingEnd ℂ (cdft n θ m x))
      = n * (exp (((-θ : ℝ) : ℂ) * I) * upperForm x
          + starRingEnd ℂ (exp (((-θ : ℝ) : ℂ) * I) * upperForm x)) := by
  set E := exp (((-θ : ℝ) : ℂ) * I) with hE
  have per : ∀ m, lam n θ m * (cdft n θ m x * starRingEnd ℂ (cdft n θ m x))
      = ∑ j : Fin n, ∑ k : Fin n, x k * starRingEnd ℂ (x j) *
          (E * ∑ e ∈ Finset.Ico 1 n,
            mu n θ m ^ (e + (j : ℕ)) * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)) := by
    intro m
    unfold lam cdft
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul, pow_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hQ : E * upperForm x
      = ∑ j : Fin n, ∑ k : Fin n, if j < k then E * (x k * starRingEnd ℂ (x j)) else 0 := by
    unfold upperForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hQc : starRingEnd ℂ (E * upperForm x)
      = ∑ j : Fin n, ∑ k : Fin n,
          if k < j then exp ((θ : ℂ) * I) * (x k * starRingEnd ℂ (x j)) else 0 := by
    rw [hQ, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [map_mul, hE, conj_exp_neg, map_mul, Complex.conj_conj]; ring
    · simp
  calc _ = ∑ m ∈ Finset.range n, ∑ j : Fin n, ∑ k : Fin n, x k * starRingEnd ℂ (x j) *
          (E * ∑ e ∈ Finset.Ico 1 n,
            mu n θ m ^ (e + (j : ℕ)) * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)) :=
        Finset.sum_congr rfl fun m _ => per m
    _ = ∑ j : Fin n, ∑ k : Fin n, x k * starRingEnd ℂ (x j) *
          (E * ∑ e ∈ Finset.Ico 1 n, ∑ m ∈ Finset.range n,
            mu n θ m ^ (e + (j : ℕ)) * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ k : Fin n, x k * starRingEnd ℂ (x j) *
          (E * (n * (if j < k then 1 else if k < j then exp (((2 * θ : ℝ) : ℂ) * I) else 0))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [kernel_sum hn]
    _ = _ := by
        rw [hQc, hQ, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 := exp_neg_mul_exp_two θ
        rw [← hE] at h2
        rcases lt_trichotomy j k with h | h | h
        · simp only [h, not_lt.mpr h.le, if_true, if_false]; ring
        · subst h; simp
        · simp only [h, not_lt.mpr h.le, if_true, if_false]
          rw [← h2]; ring

/-- **Parseval.** `∑_m |c_m(x)|² = n ∑_k |x_k|²`. -/
theorem parseval (hn : 0 < n) (θ : ℝ) (x : Fin n → ℂ) :
    ∑ m ∈ Finset.range n, cdft n θ m x * starRingEnd ℂ (cdft n θ m x)
      = n * ∑ k, x k * starRingEnd ℂ (x k) := by
  have per : ∀ m, cdft n θ m x * starRingEnd ℂ (cdft n θ m x)
      = ∑ j : Fin n, ∑ k : Fin n, x k * starRingEnd ℂ (x j) *
          (mu n θ m ^ (j : ℕ) * starRingEnd ℂ (mu n θ m) ^ (k : ℕ)) := by
    intro m
    unfold cdft
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, Complex.conj_conj]
    ring
  simp_rw [per]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [sum_mu_pow_mul_conj_pow hn]
    simp only [sub_self, dvd_zero, if_true]
    simp; ring
  · intro k _ hk
    rw [sum_mu_pow_mul_conj_pow hn, if_neg, mul_zero, mul_zero]
    intro hd
    have hj := j.isLt
    have hk' := k.isLt
    have hne : (j : ℕ) ≠ k := fun h => hk (Fin.ext h).symm
    rcases int_dvd_cases hn hd (by omega) (by omega) with h0 | h0 <;> omega
  · simp

/-- The flat vector `v_k = μ_0^k` has `c_m(v) = n [m = 0]`. -/
theorem cdft_mu_zero (hn : 0 < n) (θ : ℝ) {m : ℕ} (hm : m < n) :
    cdft n θ m (fun k => mu n θ 0 ^ (k : ℕ)) = if m = 0 then (n : ℂ) else 0 := by
  unfold cdft
  have hterm : ∀ k : ℕ, mu n θ 0 ^ k * starRingEnd ℂ (mu n θ m) ^ k
      = exp (((2 * π * k * ((-(m : ℤ) : ℤ)) / n : ℝ) : ℂ) * I) := by
    intro k
    unfold mu
    rw [conj_exp_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k => mu n θ 0 ^ k * starRingEnd ℂ (mu n θ m) ^ k) n]
  simp_rw [hterm]
  rw [sum_exp_two_pi_int hn]
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [if_neg h0, if_neg]
    rintro ⟨q, hq⟩
    have hm' : (m : ℤ) < n := by exact_mod_cast hm
    have hpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
    · nlinarith
    · subst hq0; omega
    · nlinarith

/-! ### The eigenvalues: closed form and maximality of `λ_0` -/

lemma re_lam (θ : ℝ) (m : ℕ) :
    (lam n θ m).re = ∑ e ∈ Finset.Ico 1 n, Real.cos ((2 * θ + 2 * π * m) / n * e - θ) := by
  unfold lam mu
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have : ((-θ : ℝ) : ℂ) * I + (e : ℂ) * ((((2 * θ + 2 * π * m) / n : ℝ) : ℂ) * I)
      = (((2 * θ + 2 * π * m) / n * e - θ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma two_sin_mul_sum_cos (α θ : ℝ) (N : ℕ) :
    2 * Real.sin α * ∑ e ∈ Finset.Ico 1 (N + 1), Real.cos (2 * α * e - θ)
      = Real.sin ((2 * N + 1) * α - θ) - Real.sin (α - θ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    have h1 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * α - θ = (2 * α * ((N + 1 : ℕ) : ℝ) - θ) + α := by
      push_cast; ring
    have h2 : (2 * (N : ℝ) + 1) * α - θ = (2 * α * ((N + 1 : ℕ) : ℝ) - θ) - α := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- `sin(a_m) Re λ_m = sin(θ - a_m)`, `a_m = (θ + πm)/n`. -/
theorem sin_mul_re_lam (hn : 0 < n) (θ : ℝ) (m : ℕ) :
    Real.sin ((θ + π * m) / n) * (lam n θ m).re = Real.sin (θ - (θ + π * m) / n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set α := (θ + π * m) / ((N + 1 : ℕ) : ℝ) with hα
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [re_lam]
  have hc : ∀ e : ℕ, Real.cos ((2 * θ + 2 * π * m) / ((N + 1 : ℕ) : ℝ) * e - θ)
      = Real.cos (2 * α * e - θ) := by
    intro e; congr 1; rw [hα]; field_simp
  simp_rw [hc]
  have h := two_sin_mul_sum_cos α θ N
  have h3 : (2 * (N : ℝ) + 1) * α - θ = (θ - α) + m * (2 * π) := by
    have : ((N + 1 : ℕ) : ℝ) * α = θ + π * m := by rw [hα]; field_simp
    push_cast at this
    linarith
  rw [h3, Real.sin_add_nat_mul_two_pi, show α - θ = -(θ - α) by ring, Real.sin_neg] at h
  linarith

/-- **`λ_0` is the largest eigenvalue** for `0 < |θ| < π`. -/
theorem re_lam_le (hn : 0 < n) {θ : ℝ} (h1 : -π < θ) (h2 : θ < π) (h0 : θ ≠ 0) {m : ℕ}
    (hm : m < n) : (lam n θ m).re ≤ (lam n θ 0).re := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact le_rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set a := θ / n with ha
  set b := (θ + π * m) / n with hb
  have e0 := sin_mul_re_lam hn θ 0
  have em := sin_mul_re_lam hn θ m
  simp only [Nat.cast_zero, mul_zero, add_zero] at e0
  rw [← ha] at e0
  rw [← hb] at em
  -- positivity of `sin b`
  have hsb : 0 < Real.sin b := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hb]; apply div_pos _ hnR; nlinarith [Real.pi_pos]
    · rw [hb, div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
  -- `sin θ sin a > 0`
  have hsa : 0 < Real.sin θ * Real.sin a := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have ha0 : a < 0 := by rw [ha]; exact div_neg_of_neg_of_pos hneg hnR
      have ha1 : -π < a := by
        rw [ha, lt_div_iff₀ hnR]; nlinarith [Real.pi_pos]
      have := Real.sin_neg_of_neg_of_neg_pi_lt hneg h1
      have := Real.sin_neg_of_neg_of_neg_pi_lt ha0 ha1
      nlinarith
    · have ha0 : 0 < a := by rw [ha]; exact div_pos hpos hnR
      have ha1 : a < π := by
        rw [ha, div_lt_iff₀ hnR]; nlinarith [Real.pi_pos]
      have := Real.sin_pos_of_pos_of_lt_pi hpos h2
      have := Real.sin_pos_of_pos_of_lt_pi ha0 ha1
      nlinarith
  have hsd : 0 ≤ Real.sin (b - a) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · rw [hb, ha, ← sub_div]; apply div_nonneg _ hnR.le; nlinarith [Real.pi_pos]
    · rw [hb, ha, ← sub_div, div_le_iff₀ hnR]; nlinarith [Real.pi_pos]
  have key : Real.sin (θ - a) * Real.sin b - Real.sin (θ - b) * Real.sin a
      = Real.sin θ * Real.sin (b - a) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hfin : ((lam n θ 0).re - (lam n θ m).re) * (Real.sin b * (Real.sin θ * Real.sin a))
      = Real.sin θ ^ 2 * Real.sin (b - a) := by
    have : ((lam n θ 0).re - (lam n θ m).re) * (Real.sin b * (Real.sin θ * Real.sin a))
        = Real.sin θ * (Real.sin (θ - a) * Real.sin b - Real.sin (θ - b) * Real.sin a) := by
      rw [← e0, ← em]; ring
    rw [this, key]; ring
  have hpos : 0 < Real.sin b * (Real.sin θ * Real.sin a) := mul_pos hsb hsa
  have : 0 ≤ ((lam n θ 0).re - (lam n θ m).re) * (Real.sin b * (Real.sin θ * Real.sin a)) := by
    rw [hfin]; positivity
  have := nonneg_of_mul_nonneg_left this hpos
  linarith

end Fourier

/-! ## Flat vectors and the support function of `W_2(U_n)` -/

section Support

variable {n : ℕ}

/-- The uniform mass `m_k = 1/n`. -/
def flatM (n : ℕ) : Fin n → ℝ := fun _ => 1 / n

/-- `c_k = (2k - n + 1)/n ∈ (-1, 1)`. -/
def cpos (n : ℕ) (k : Fin n) : ℝ := (2 * ((k : ℕ) : ℝ) - n + 1) / n

/-- The phases `c_k θ` of the flat top eigenvector of `Re(e^{-iθ} U_n)`. -/
def flatPhase (n : ℕ) (θ : ℝ) : Fin n → ℝ := fun k => cpos n k * θ

/-- The value of the flat vector with phases `c_k θ`; it lies in every `W_p(U_n)`. -/
def flatVal (n : ℕ) (θ : ℝ) : ℂ := massPairing 2 (upperOnes n) (flatM n) (flatPhase n θ)

theorem massPairing_flatM (p : ℝ) (φ : Fin n → ℝ) :
    massPairing p (upperOnes n) (flatM n) φ = massPairing 2 (upperOnes n) (flatM n) φ := by
  have h1 := massPairing_flat p (upperOnes n) φ
  have h2 := massPairing_flat 2 (upperOnes n) φ
  simp only [Fintype.card_fin] at h1 h2
  unfold flatM; rw [h1, h2]

theorem flatVal_eq (hn : 0 < n) (θ : ℝ) :
    flatVal n θ = ((1 / n : ℝ) : ℂ) * upperForm (fun k : Fin n => mu n θ 0 ^ (k : ℕ)) := by
  have h2 := massPairing_flat 2 (upperOnes n) (flatPhase n θ)
  simp only [Fintype.card_fin] at h2
  unfold flatVal flatM; rw [h2]
  congr 1
  unfold upperForm upperOnes ofRealMatrix
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply]
  split_ifs
  · rw [map_pow, mu_pow_mul_conj_pow, Complex.ofReal_one, one_mul, ← Complex.ofReal_sub]
    congr 1
    unfold flatPhase cpos
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · simp

/-- `2 Re Φ_2(m, φ) = (∑ √m_k cos φ_k)² + (∑ √m_k sin φ_k)² - ∑ m_k` for `U_n`. -/
theorem two_re_massPairing_two (m φ : Fin n → ℝ) (hm : ∀ k, 0 ≤ m k) :
    2 * (massPairing 2 (upperOnes n) m φ).re
      = (∑ k, √(m k) * Real.cos (φ k)) ^ 2 + (∑ k, √(m k) * Real.sin (φ k)) ^ 2
        - ∑ k, m k := by
  have hP := pairingN_massVec (by norm_num : (1 : ℝ) < 2) (upperOnes n) hm φ
  rw [pairingN_two_upperOnes] at hP
  have h := norm_sum_sq (massVec 2 m φ)
  rw [hP] at h
  have hnk : ∀ k, ‖massVec 2 m φ k‖ ^ 2 = m k := by
    intro k; rw [norm_massVec hm, ← Real.sqrt_eq_rpow, Real.sq_sqrt (hm k)]
  have hre : (∑ k, massVec 2 m φ k).re = ∑ k, √(m k) * Real.cos (φ k) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [massVec]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.sqrt_eq_rpow]
  have him : (∑ k, massVec 2 m φ k).im = ∑ k, √(m k) * Real.sin (φ k) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [massVec]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sqrt_eq_rpow]
  have hnorm : ‖∑ k, massVec 2 m φ k‖ ^ 2
      = (∑ k, massVec 2 m φ k).re ^ 2 + (∑ k, massVec 2 m φ k).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hnk] at h
  rw [hnorm, hre, him] at h
  linarith

/-- The flat phases `c_k π` are the `n`-th roots of `-1` up to rotation: `∑_k e^{i c_k π} = 0`. -/
theorem sum_exp_cpos (hn : 2 ≤ n) : ∑ k : Fin n, exp (((cpos n k * π : ℝ) : ℂ) * I) = 0 := by
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by positivity
  simp only [cpos]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => exp ((((2 * (k : ℝ) - n + 1) / n * π : ℝ) : ℂ) * I)) n]
  have hterm : ∀ k : ℕ, exp ((((2 * (k : ℝ) - n + 1) / n * π : ℝ) : ℂ) * I)
      = exp (((-(((n : ℝ) - 1) * π / n) : ℝ) : ℂ) * I)
        * exp (((2 * π * k * ((1 : ℤ) : ℝ) / n : ℝ) : ℂ) * I) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_exp_two_pi_int hn0, if_neg, mul_zero]
  intro h
  have := Int.le_of_dvd one_pos h
  omega

theorem sum_cos_cpos (hn : 2 ≤ n) : ∑ k : Fin n, Real.cos (cpos n k * π) = 0 := by
  have h := congrArg Complex.re (sum_exp_cpos hn)
  rw [Complex.re_sum] at h
  simp only [Complex.exp_ofReal_mul_I_re] at h
  exact h

theorem sum_sin_cpos (hn : 2 ≤ n) : ∑ k : Fin n, Real.sin (cpos n k * π) = 0 := by
  have h := congrArg Complex.im (sum_exp_cpos hn)
  rw [Complex.im_sum] at h
  simp only [Complex.exp_ofReal_mul_I_im] at h
  exact h

theorem sum_flatM : ∑ k : Fin n, flatM n k = if n = 0 then 0 else 1 := by
  unfold flatM
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs with h
  · simp [h]
  · field_simp

theorem re_flatVal_pi (hn : 2 ≤ n) : (flatVal n π).re = -1 / 2 := by
  have h := two_re_massPairing_two (flatM n) (flatPhase n π) (fun _ => by unfold flatM; positivity)
  have hc : ∑ k, √(flatM n k) * Real.cos (flatPhase n π k) = 0 := by
    unfold flatM flatPhase; rw [← Finset.mul_sum, sum_cos_cpos hn, mul_zero]
  have hs : ∑ k, √(flatM n k) * Real.sin (flatPhase n π k) = 0 := by
    unfold flatM flatPhase; rw [← Finset.mul_sum, sum_sin_cpos hn, mul_zero]
  rw [hc, hs, sum_flatM, if_neg (by omega)] at h
  unfold flatVal; linarith

theorem re_flatVal_neg_pi (hn : 2 ≤ n) : (flatVal n (-π)).re = -1 / 2 := by
  have : flatPhase n (-π) = fun k => -flatPhase n π k := by
    funext k; unfold flatPhase; ring
  unfold flatVal; rw [this, massPairing_upperOnes_re_neg]
  exact re_flatVal_pi hn

theorem re_flatVal_zero (hn : 0 < n) : (flatVal n 0).re = ((n : ℝ) - 1) / 2 := by
  have h := two_re_massPairing_two (flatM n) (flatPhase n 0) (fun _ => by unfold flatM; positivity)
  have hc : ∑ k, √(flatM n k) * Real.cos (flatPhase n 0 k) = n * √(1 / n) := by
    unfold flatM flatPhase; simp
  have hs : ∑ k, √(flatM n k) * Real.sin (flatPhase n 0 k) = 0 := by
    unfold flatM flatPhase; simp
  rw [hc, hs, sum_flatM, if_neg (by omega), mul_pow, Real.sq_sqrt (by positivity)] at h
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp at h
  unfold flatVal; nlinarith

lemma exp_neg_pi_mul_I : exp (((-π : ℝ) : ℂ) * I) = -1 := by
  push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Spectral bound: `2 Re(e^{-iθ} ⟨U_n x, x⟩) ≤ Re λ_0 · |x|²` for `0 < |θ| < π`. -/
theorem two_re_le_re_lam (hn : 0 < n) {θ : ℝ} (h1 : -π < θ) (h2 : θ < π) (h0 : θ ≠ 0)
    (x : Fin n → ℂ) :
    2 * (exp (((-θ : ℝ) : ℂ) * I) * upperForm x).re ≤ (lam n θ 0).re * ∑ k, ‖x k‖ ^ 2 := by
  have hS := congrArg Complex.re (spectral_identity hn θ x)
  have hP := congrArg Complex.re (parseval hn θ x)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.add_conj,
    Complex.re_mul_ofReal, Complex.ofReal_re] at hS hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Complex.natCast_re] at hS
  rw [← Complex.ofReal_sum, Complex.re_mul_ofReal, Complex.natCast_re] at hP
  have hle : ∑ m ∈ Finset.range n, (lam n θ m).re * ‖cdft n θ m x‖ ^ 2
      ≤ ∑ m ∈ Finset.range n, (lam n θ 0).re * ‖cdft n θ m x‖ ^ 2 :=
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
      (re_lam_le hn h1 h2 h0 (Finset.mem_range.mp hm)) (by positivity)
  rw [← Finset.mul_sum, hP] at hle
  rw [hS] at hle
  nlinarith

/-- `2 Re(e^{-iθ} w(θ)) = Re λ_0` for the flat value `w(θ)`. -/
theorem two_re_flatVal (hn : 0 < n) (θ : ℝ) :
    2 * (exp (((-θ : ℝ) : ℂ) * I) * flatVal n θ).re = (lam n θ 0).re := by
  have hS := spectral_identity hn θ (fun k : Fin n => mu n θ 0 ^ (k : ℕ))
  rw [Finset.sum_eq_single 0] at hS
  · rw [cdft_mu_zero hn θ hn, if_pos rfl, Complex.conj_natCast, Complex.add_conj] at hS
    set r := (exp (((-θ : ℝ) : ℂ) * I) * upperForm (fun k : Fin n => mu n θ 0 ^ (k : ℕ))).re
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show ((n : ℂ) * (n : ℂ)) = (((n : ℝ) * n : ℝ) : ℂ) by push_cast; ring,
      show (n : ℂ) * ((2 * r : ℝ) : ℂ) = (((n : ℝ) * (2 * r) : ℝ) : ℂ) by push_cast; ring] at hS
    have hS' := congrArg Complex.re hS
    rw [Complex.re_mul_ofReal, Complex.ofReal_re] at hS'
    rw [flatVal_eq hn, mul_left_comm, Complex.re_ofReal_mul]
    field_simp
    nlinarith
  · intro m hm hm0
    rw [cdft_mu_zero hn θ (Finset.mem_range.mp hm), if_neg hm0]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

/-- **Support function of `W_2(U_n)`.** For `θ ∈ [-π, π]` and `|x| = 1`,
`Re(e^{-iθ} ⟨U_n x, x⟩) ≤ Re(e^{-iθ} w(θ))`: the flat vector attains the support value. -/
theorem re_mul_upperForm_le_flatVal (hn : 2 ≤ n) {θ : ℝ} (h1 : -π ≤ θ) (h2 : θ ≤ π)
    (x : Fin n → ℂ) (hx : ∑ k, ‖x k‖ ^ 2 = 1) :
    (exp (((-θ : ℝ) : ℂ) * I) * upperForm x).re
      ≤ (exp (((-θ : ℝ) : ℂ) * I) * flatVal n θ).re := by
  have hn0 : 0 < n := by omega
  have hlow := neg_half_le_re_upperForm x
  rw [hx] at hlow
  rcases eq_or_lt_of_le h1 with h | h1'
  · subst h
    have : exp ((((-(-π)) : ℝ) : ℂ) * I) = -1 := by
      rw [neg_neg]; exact Complex.exp_pi_mul_I
    rw [this, neg_one_mul, neg_one_mul, Complex.neg_re, Complex.neg_re, re_flatVal_neg_pi hn]
    linarith
  rcases eq_or_lt_of_le h2 with h | h2'
  · subst h
    rw [exp_neg_pi_mul_I, neg_one_mul, neg_one_mul, Complex.neg_re, Complex.neg_re,
      re_flatVal_pi hn]
    linarith
  by_cases h0 : θ = 0
  · subst h0
    simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [re_flatVal_zero hn0]
    have := re_upperForm_le x
    rw [hx] at this
    linarith
  · have h3 := two_re_le_re_lam hn0 h1' h2' h0 x
    rw [hx, mul_one] at h3
    have h4 := two_re_flatVal hn0 θ
    linarith

lemma upperForm_two_point (i0 i1 : Fin n) (h : i0 < i1) (hmax : ∀ k : Fin n, k ≤ i1) (a b : ℂ) :
    upperForm (fun k => if k = i0 then a else if k = i1 then b else 0)
      = b * starRingEnd ℂ a := by
  have hne : i0 ≠ i1 := h.ne
  unfold upperForm
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single i1]
    · simp [h, hne.symm]
    · intro k _ hk
      split_ifs with hlt
      · simp [hk, hlt.ne']
      · rfl
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hlt
    · by_cases hj1 : j = i1
      · exact absurd (hmax k) (not_le.mpr (hj1 ▸ hlt))
      · simp [hj, hj1]
    · rfl
  · simp

/-- The support value is at least `1/2` in every direction (witness: `(e_0 + e^{iθ} e_{n-1})/√2`). -/
theorem half_le_re_flatVal (hn : 2 ≤ n) {θ : ℝ} (h1 : -π ≤ θ) (h2 : θ ≤ π) :
    1 / 2 ≤ (exp (((-θ : ℝ) : ℂ) * I) * flatVal n θ).re := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨n - 1, by omega⟩
  have hlt : i0 < i1 := by rw [Fin.lt_iff_val_lt_val]; simp [i0, i1]; omega
  have hmax : ∀ k : Fin n, k ≤ i1 := fun k => by
    rw [Fin.le_iff_val_le_val]; simp [i1]; have := k.isLt; omega
  set a : ℂ := ((1 / √2 : ℝ) : ℂ)
  set b : ℂ := ((1 / √2 : ℝ) : ℂ) * exp ((θ : ℂ) * I)
  have hx : ∑ k, ‖(fun k => if k = i0 then a else if k = i1 then b else 0) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hlt.ne]
    · have hf0 : (fun k => if k = i0 then a else if k = i1 then b else 0) i0 = a := by simp
      have hf1 : (fun k => if k = i0 then a else if k = i1 then b else 0) i1 = b := by
        simp [hlt.ne']
      rw [hf0, hf1]
      have ha : ‖a‖ ^ 2 = 1 / 2 := by
        simp only [a]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt (by norm_num)]
      have hb : ‖b‖ = ‖a‖ := by
        simp only [a, b]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hb, ha]; norm_num
    · intro c _ hc
      simp [hc.1, hc.2]
  have h := re_mul_upperForm_le_flatVal hn h1 h2 _ hx
  rw [upperForm_two_point i0 i1 hlt hmax] at h
  have hv : exp (((-θ : ℝ) : ℂ) * I) * (b * starRingEnd ℂ a) = ((1 / 2 : ℝ) : ℂ) := by
    simp only [a, b, Complex.conj_ofReal]
    have he : exp (((-θ : ℝ) : ℂ) * I) * exp ((θ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    have hs : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    calc _ = (exp (((-θ : ℝ) : ℂ) * I) * exp ((θ : ℂ) * I))
          * (((1 / √2 : ℝ) * (1 / √2) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [he, hs, one_mul]
  rw [hv, Complex.ofReal_re] at h
  exact h

end Support

/-! ## Palindromic domination -/

section Domination

variable {n : ℕ}

/-- For palindromic masses and antipalindromic phases, `∑ √m_k sin φ_k = 0`. -/
theorem sum_sqrt_sin_eq_zero (m φ : Fin n → ℝ) (hpal : ∀ k, m (Fin.rev k) = m k)
    (hanti : ∀ k, φ (Fin.rev k) = -φ k) : ∑ k, √(m k) * Real.sin (φ k) = 0 := by
  have h : ∑ k, √(m k) * Real.sin (φ k) = ∑ k, √(m (Fin.rev k)) * Real.sin (φ (Fin.rev k)) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun k => by simp [Fin.rev_rev]
  simp only [hpal, hanti, Real.sin_neg, mul_neg, Finset.sum_neg_distrib] at h
  linarith

lemma sum_upper_rev (H : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then H j k else 0)
      = ∑ j : Fin n, ∑ k : Fin n, if j < k then H (Fin.rev k) (Fin.rev j) else 0 := by
  calc (∑ j : Fin n, ∑ k : Fin n, if j < k then H j k else 0)
      = ∑ j : Fin n, ∑ k : Fin n,
          if Fin.rev j < Fin.rev k then H (Fin.rev j) (Fin.rev k) else 0 := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Equiv.sum_comp Fin.revPerm]
        rfl
    _ = ∑ j : Fin n, ∑ k : Fin n, if k < j then H (Fin.rev j) (Fin.rev k) else 0 := by
        simp only [Fin.rev_lt_rev]
    _ = _ := Finset.sum_comm

/-- **Palindromic AM–GM domination.** If the masses are palindromic, the phases antipalindromic,
and every pair `j < k` of unequal masses has `cos(φ_k - φ_j) ≤ 0`, then
`Re Φ_p(m, φ) ≤ Re Φ_2(m, φ)` for `U_n` and every `1 < p < ∞`. -/
theorem re_massPairing_le_two (p : ℝ) (m φ : Fin n → ℝ) (hm : ∀ k, 0 ≤ m k)
    (hpal : ∀ k, m (Fin.rev k) = m k) (hanti : ∀ k, φ (Fin.rev k) = -φ k)
    (hpair : ∀ j k : Fin n, j < k → m j = m k ∨ Real.cos (φ k - φ j) ≤ 0) :
    (massPairing p (upperOnes n) m φ).re ≤ (massPairing 2 (upperOnes n) m φ).re := by
  have hrev : ∀ q : ℝ, (∑ j : Fin n, ∑ k : Fin n,
      if j < k then m k ^ (1 / q) * m j ^ (1 - 1 / q) * Real.cos (φ k - φ j) else 0)
      = ∑ j : Fin n, ∑ k : Fin n,
      if j < k then m j ^ (1 / q) * m k ^ (1 - 1 / q) * Real.cos (φ k - φ j) else 0 := by
    intro q
    have e := sum_upper_rev (fun j k => m k ^ (1 / q) * m j ^ (1 - 1 / q) * Real.cos (φ k - φ j))
    rw [e]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hpal, hanti, neg_sub_neg]
  rw [massPairing_upperOnes_re, massPairing_upperOnes_re]
  have hp' := hrev p
  have h2' := hrev 2
  suffices h : 2 * (∑ j : Fin n, ∑ k : Fin n,
      if j < k then m k ^ (1 / p) * m j ^ (1 - 1 / p) * Real.cos (φ k - φ j) else 0)
      ≤ 2 * (∑ j : Fin n, ∑ k : Fin n,
      if j < k then m k ^ (1 / 2 : ℝ) * m j ^ (1 - 1 / 2 : ℝ) * Real.cos (φ k - φ j) else 0) by
    linarith
  rw [two_mul, two_mul]
  nth_rewrite 2 [hp']
  nth_rewrite 2 [h2']
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with hjk
  · rcases hpair j k hjk with heq | hcos
    · rw [heq]
      have e : ∀ q : ℝ, m k ^ (1 / q) * m k ^ (1 - 1 / q) = m k := fun q => by
        rw [← Real.rpow_add' (hm k) (by norm_num)]; norm_num
      rw [e p, e 2]
    · have := two_sqrt_le (p := p) (hm j) (hm k)
      have e2 : m k ^ (1 / 2 : ℝ) * m j ^ (1 - 1 / 2 : ℝ) = m j ^ (1 / 2 : ℝ) * m k ^ (1 - 1 / 2 : ℝ) := by
        norm_num; ring
      nlinarith
  · simp

end Domination

/-! ## The closing path along the face `Re z = -1/2`

At `θ = ±π` the support set of `W_2(U_n)` in the direction `-1` is the segment
`Re z = -1/2`. The loop is closed along it: phase A deforms the flat phases (masses `1/n`, values
`p`-independent, `Re = -1/2` exactly); for odd `n` phase B drains the middle coordinate
(`Re ≤ -1/2` for every `p` by `re_massPairing_le_two`); then a rotation by `π` and the reflected
path lead to the conjugate starting point. -/

section Face

variable {n : ℕ}

/-- `σ_k = sign(2k + 1 - n)`. -/
def sgn (n : ℕ) (k : Fin n) : ℝ :=
  if 2 * (k : ℕ) + 1 < n then -1 else if 2 * (k : ℕ) + 1 = n then 0 else 1

/-- The number of middle indices (`1` for odd `n`, `0` for even `n`). -/
def midCount (n : ℕ) : ℕ := (Finset.univ.filter fun k : Fin n => 2 * (k : ℕ) + 1 = n).card

lemma midCount_le_one : midCount n ≤ 1 := by
  unfold midCount
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact Fin.ext (by omega)

lemma midCount_pos_of_mid {k : Fin n} (hk : 2 * (k : ℕ) + 1 = n) : midCount n = 1 := by
  have h1 := midCount_le_one (n := n)
  have h2 : 0 < midCount n := Finset.card_pos.mpr ⟨k, by simp [hk]⟩
  omega

lemma sum_ite_mid (a b : ℝ) :
    ∑ k : Fin n, (if 2 * (k : ℕ) + 1 = n then a else b)
      = midCount n * a + ((n : ℝ) - midCount n) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun k : Fin n => 2 * (k : ℕ) + 1 = n)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold midCount
  have : (((Finset.univ.filter fun k : Fin n => ¬ 2 * (k : ℕ) + 1 = n).card : ℕ) : ℝ)
      = (n : ℝ) - ((Finset.univ.filter fun k : Fin n => 2 * (k : ℕ) + 1 = n).card : ℕ) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h
  rw [this]

lemma sgn_rev (k : Fin n) : sgn n (Fin.rev k) = -sgn n k := by
  unfold sgn; simp only [Fin.val_rev]; have := k.isLt
  split_ifs <;> first | omega | norm_num

lemma mid_rev (k : Fin n) :
    (2 * ((Fin.rev k : Fin n) : ℕ) + 1 = n) ↔ (2 * (k : ℕ) + 1 = n) := by
  simp only [Fin.val_rev]; have := k.isLt; omega

lemma cpos_rev (k : Fin n) : cpos n (Fin.rev k) = -cpos n k := by
  unfold cpos; simp only [Fin.val_rev]; have := k.isLt
  rw [Nat.cast_sub (by omega)]; push_cast; ring

lemma sgn_of_mid {k : Fin n} (hk : 2 * (k : ℕ) + 1 = n) : sgn n k = 0 := by
  unfold sgn; rw [if_neg (by omega), if_pos hk]

lemma cos_sgn_mul {k : Fin n} (hk : ¬ 2 * (k : ℕ) + 1 = n) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    Real.cos (sgn n k * Real.arccos x) = x := by
  unfold sgn; rw [if_neg hk]
  split_ifs
  · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos h1 h2]
  · rw [one_mul, Real.cos_arccos h1 h2]

lemma cpos_of_mid {k : Fin n} (hk : 2 * (k : ℕ) + 1 = n) : cpos n k = 0 := by
  unfold cpos
  have : (2 * ((k : ℕ) : ℝ) + 1 : ℝ) = n := by exact_mod_cast hk
  rw [show 2 * ((k : ℕ) : ℝ) - n + 1 = 0 by linarith, zero_div]

lemma midCount_lt (hn : 2 ≤ n) : (midCount n : ℝ) + 1 ≤ n := by
  have := midCount_le_one (n := n)
  have : (midCount n : ℝ) ≤ 1 := by exact_mod_cast this
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ### Phase A: flat masses -/

/-- Target cosines: `1` at the middle index, `-M/(n - M)` elsewhere. -/
def eA (n : ℕ) (k : Fin n) : ℝ :=
  if 2 * (k : ℕ) + 1 = n then 1 else -(midCount n : ℝ) / (n - midCount n)

/-- Cosines interpolated linearly between `cos(c_k π)` and `eA`. -/
def argA (n : ℕ) (s : ℝ) (k : Fin n) : ℝ := (1 - s) * Real.cos (cpos n k * π) + s * eA n k

/-- Phase A: `φ_k(s) = σ_k arccos((1 - s) cos(c_k π) + s eA_k)`. -/
def phaseA (n : ℕ) (s : ℝ) : Fin n → ℝ := fun k => sgn n k * Real.arccos (argA n s k)

lemma eA_mem (hn : 2 ≤ n) (k : Fin n) : -1 ≤ eA n k ∧ eA n k ≤ 1 := by
  unfold eA
  have h := midCount_lt hn
  have h0 : (0 : ℝ) ≤ midCount n := by positivity
  have h1 : (midCount n : ℝ) ≤ 1 := by exact_mod_cast midCount_le_one
  split_ifs
  · norm_num
  · have hpos : (0 : ℝ) < n - midCount n := by linarith
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; nlinarith

lemma argA_mem (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : Fin n) :
    -1 ≤ argA n s k ∧ argA n s k ≤ 1 := by
  unfold argA
  have := eA_mem hn k
  have := Real.neg_one_le_cos (cpos n k * π)
  have := Real.cos_le_one (cpos n k * π)
  constructor <;> nlinarith

lemma cos_phaseA (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : Fin n) :
    Real.cos (phaseA n s k) = argA n s k := by
  unfold phaseA
  by_cases hk : 2 * (k : ℕ) + 1 = n
  · rw [sgn_of_mid hk, zero_mul, Real.cos_zero]
    unfold argA eA; rw [if_pos hk, cpos_of_mid hk]; simp
  · have := argA_mem hn hs0 hs1 k
    exact cos_sgn_mul hk this.1 this.2

lemma sum_eA (hn : 2 ≤ n) : ∑ k : Fin n, eA n k = 0 := by
  unfold eA
  rw [sum_ite_mid]
  have h := midCount_lt hn
  have hpos : (n : ℝ) - midCount n ≠ 0 := by linarith
  field_simp
  ring

lemma phaseA_rev (s : ℝ) (k : Fin n) : phaseA n s (Fin.rev k) = -phaseA n s k := by
  unfold phaseA argA eA
  rw [sgn_rev, cpos_rev]
  simp only [neg_mul, Real.cos_neg, mid_rev]

/-- Along phase A the value lies on the line `Re z = -1/2`, for every `p`. -/
theorem re_massPairing_phaseA (hn : 2 ≤ n) (p : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (massPairing p (upperOnes n) (flatM n) (phaseA n s)).re = -1 / 2 := by
  rw [massPairing_flatM]
  have h := two_re_massPairing_two (flatM n) (phaseA n s) (fun _ => by unfold flatM; positivity)
  have hc : ∑ k, √(flatM n k) * Real.cos (phaseA n s k) = 0 := by
    unfold flatM
    rw [← Finset.mul_sum]
    simp_rw [cos_phaseA hn hs0 hs1]
    unfold argA
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cos_cpos hn, sum_eA hn]
    ring
  have hs : ∑ k, √(flatM n k) * Real.sin (phaseA n s k) = 0 :=
    sum_sqrt_sin_eq_zero _ _ (fun _ => rfl) (phaseA_rev s)
  rw [hc, hs, sum_flatM, if_neg (by omega)] at h
  linarith

lemma phaseA_zero (hn : 2 ≤ n) : phaseA n 0 = flatPhase n π := by
  funext k
  unfold phaseA argA flatPhase
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  have hk := k.isLt
  have hnR : (0 : ℝ) < n := by positivity
  have hc1 : cpos n k < 1 := by
    unfold cpos; rw [div_lt_one hnR]
    have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith
  have hc2 : -1 < cpos n k := by
    unfold cpos; rw [lt_div_iff₀ hnR]
    have : (0 : ℝ) ≤ (k : ℕ) := by positivity
    linarith
  unfold sgn
  split_ifs with h1 h2
  · have hneg : cpos n k < 0 := by
      unfold cpos; apply div_neg_of_neg_of_pos _ hnR
      have : (2 * ((k : ℕ) : ℝ) + 1 : ℝ) < n := by exact_mod_cast h1
      linarith
    rw [← Real.cos_neg, Real.arccos_cos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    ring
  · rw [cpos_of_mid h2]; ring
  · have hpos : 0 ≤ cpos n k := by
      unfold cpos; apply div_nonneg _ hnR.le
      have : (n : ℝ) ≤ 2 * ((k : ℕ) : ℝ) + 1 := by
        have : n ≤ 2 * (k : ℕ) + 1 := by omega
        exact_mod_cast this
      linarith
    rw [Real.arccos_cos (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    ring

/-! ### Phase B: draining the middle coordinate -/

/-- `x_0 = -M/(n - M)`. -/
def xB0 (n : ℕ) : ℝ := -(midCount n : ℝ) / (n - midCount n)

/-- Outer mass `g(x) = 1/((n - M) + M (n - M)² x²)`. -/
def gB (n : ℕ) (x : ℝ) : ℝ :=
  1 / (((n : ℝ) - midCount n) + midCount n * ((n : ℝ) - midCount n) ^ 2 * x ^ 2)

/-- Middle mass `u(x) = (n - M)² x² g(x)`. -/
def uB (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) - midCount n) ^ 2 * x ^ 2 * gB n x

/-- Phase B masses: `u(x)` at the middle index, `g(x)` elsewhere. -/
def massB (n : ℕ) (x : ℝ) : Fin n → ℝ :=
  fun k => if 2 * (k : ℕ) + 1 = n then uB n x else gB n x

/-- Phase B phases: `σ_k arccos x`. -/
def phaseB (n : ℕ) (x : ℝ) : Fin n → ℝ := fun k => sgn n k * Real.arccos x

lemma gB_pos (hn : 2 ≤ n) (x : ℝ) : 0 < gB n x := by
  unfold gB
  have h := midCount_lt hn
  have : (0 : ℝ) ≤ midCount n := by positivity
  apply div_pos one_pos
  have : 0 ≤ (midCount n : ℝ) * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 := by positivity
  linarith

lemma massB_nonneg (hn : 2 ≤ n) (x : ℝ) (k : Fin n) : 0 ≤ massB n x k := by
  have := gB_pos hn x
  unfold massB uB; split_ifs <;> positivity

lemma sum_massB (hn : 2 ≤ n) (x : ℝ) : ∑ k, massB n x k = 1 := by
  unfold massB
  rw [sum_ite_mid]
  have h := midCount_lt hn
  have : 0 ≤ (midCount n : ℝ) * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 := by positivity
  have hpos : 0 < ((n : ℝ) - midCount n) + midCount n * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 := by
    linarith
  have hg : gB n x * (((n : ℝ) - midCount n) + midCount n * ((n : ℝ) - midCount n) ^ 2 * x ^ 2)
      = 1 := by
    unfold gB; rw [one_div, inv_mul_cancel₀ hpos.ne']
  unfold uB
  linear_combination hg

lemma massB_rev (x : ℝ) (k : Fin n) : massB n x (Fin.rev k) = massB n x k := by
  unfold massB; simp only [mid_rev]

lemma phaseB_rev (x : ℝ) (k : Fin n) : phaseB n x (Fin.rev k) = -phaseB n x k := by
  unfold phaseB; rw [sgn_rev]; ring

lemma xB0_mem (hn : 2 ≤ n) : -1 ≤ xB0 n ∧ xB0 n ≤ 0 := by
  unfold xB0
  have h := midCount_lt hn
  have h0 : (0 : ℝ) ≤ midCount n := by positivity
  have hpos : (0 : ℝ) < n - midCount n := by linarith
  have h1 : (midCount n : ℝ) ≤ 1 := by exact_mod_cast midCount_le_one
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

/-- Along phase B (`x ∈ [x_0, 0]`) the value lies on or to the left of `Re z = -1/2`. -/
theorem re_massPairing_phaseB_le (hn : 2 ≤ n) (p : ℝ) {x : ℝ}
    (hx0 : xB0 n ≤ x) (hx1 : x ≤ 0) :
    (massPairing p (upperOnes n) (massB n x) (phaseB n x)).re ≤ -1 / 2 := by
  have hxm := xB0_mem hn
  have hx1' : -1 ≤ x := by linarith
  have hxle : x ≤ 1 := by linarith
  have hg := gB_pos hn x
  -- the pairwise condition
  have hpair : ∀ j k : Fin n, j < k → massB n x j = massB n x k ∨
      Real.cos (phaseB n x k - phaseB n x j) ≤ 0 := by
    intro j k _
    by_cases hj : 2 * (j : ℕ) + 1 = n <;> by_cases hk : 2 * (k : ℕ) + 1 = n
    · left; unfold massB; rw [if_pos hj, if_pos hk]
    · right; unfold phaseB
      rw [sgn_of_mid hj, zero_mul, sub_zero, cos_sgn_mul hk hx1' hxle]; exact hx1
    · right; unfold phaseB
      rw [sgn_of_mid hk, zero_mul, zero_sub, Real.cos_neg, cos_sgn_mul hj hx1' hxle]; exact hx1
    · left; unfold massB; rw [if_neg hj, if_neg hk]
  have hdom := re_massPairing_le_two p (massB n x) (phaseB n x) (massB_nonneg hn x)
    (massB_rev x) (phaseB_rev x) hpair
  have h := two_re_massPairing_two (massB n x) (phaseB n x) (massB_nonneg hn x)
  have hs : ∑ k, √(massB n x k) * Real.sin (phaseB n x k) = 0 :=
    sum_sqrt_sin_eq_zero _ _ (massB_rev x) (phaseB_rev x)
  have hc : ∑ k, √(massB n x k) * Real.cos (phaseB n x k) = 0 := by
    have e : ∀ k : Fin n, √(massB n x k) * Real.cos (phaseB n x k)
        = if 2 * (k : ℕ) + 1 = n then √(uB n x) else √(gB n x) * x := by
      intro k
      unfold massB phaseB
      split_ifs with hk
      · rw [sgn_of_mid hk, zero_mul, Real.cos_zero, mul_one]
      · rw [cos_sgn_mul hk hx1' hxle]
    simp_rw [e]
    rw [sum_ite_mid]
    have hu : √(uB n x) = ((n : ℝ) - midCount n) * (-x) * √(gB n x) := by
      have h := midCount_lt hn
      unfold uB
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity) (x ^ 2),
        Real.sqrt_sq (by linarith), Real.sqrt_sq_eq_abs, abs_of_nonpos hx1]
    rw [hu]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (midCount_le_one (n := n)) with h0 | h1
    · have : x = 0 := by
        have : xB0 n = 0 := by unfold xB0; rw [h0]; simp
        linarith
      rw [this]; ring
    · rw [h1]; push_cast; ring
  rw [hc, hs, sum_massB hn] at h
  linarith

lemma massB_xB0 (hn : 2 ≤ n) : massB n (xB0 n) = flatM n := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (midCount_le_one (n := n)) with h0 | h1
  · funext k
    unfold massB flatM
    rw [if_neg (fun hk => by have := midCount_pos_of_mid hk; omega)]
    unfold gB; rw [h0]; simp
  · have hx : ((n : ℝ) - 1) ^ 2 * (xB0 n) ^ 2 = 1 := by
      unfold xB0; rw [h1]; push_cast; field_simp
    have hg : gB n (xB0 n) = 1 / n := by
      unfold gB; rw [h1]; push_cast
      rw [one_mul, hx]; congr 1; ring
    funext k
    unfold massB flatM
    split_ifs
    · unfold uB; rw [h1]; push_cast; rw [hx, hg, one_mul]
    · exact hg

lemma phaseA_one : phaseA n 1 = phaseB n (xB0 n) := by
  funext k
  unfold phaseA phaseB argA
  by_cases hk : 2 * (k : ℕ) + 1 = n
  · rw [sgn_of_mid hk]; ring
  · unfold eA xB0; rw [if_neg hk]; simp

lemma uB_zero : uB n 0 = 0 := by unfold uB; simp

/-! ### Rotation and reflection -/

/-- Rotation of the non-middle phases by `tπ` (the middle mass vanishes at `x = 0`). -/
def rotPhase (n : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun k => phaseB n 0 k + t * π * (if 2 * (k : ℕ) + 1 = n then 0 else 1)

/-- The shift `2π` on the upper half, which does not change any value. -/
def dvec (n : ℕ) : Fin n → ℝ := fun k => if n < 2 * (k : ℕ) + 1 then 2 * π else 0

lemma rotPhase_zero : rotPhase n 0 = phaseB n 0 := by
  funext k; unfold rotPhase; ring

lemma rotPhase_one : rotPhase n 1 = fun k => -phaseB n 0 k + dvec n k := by
  funext k
  unfold rotPhase phaseB dvec sgn
  rw [Real.arccos_zero]
  split_ifs <;> first | omega | ring_nf

lemma exp_dvec (k : Fin n) : exp ((dvec n k : ℂ) * I) = 1 := by
  unfold dvec
  split_ifs
  · push_cast; exact Complex.exp_two_pi_mul_I
  · simp

theorem massPairing_rotPhase {p : ℝ} (hp : 1 < p) (t : ℝ) :
    massPairing p (upperOnes n) (massB n 0) (rotPhase n t)
      = massPairing p (upperOnes n) (massB n 0) (phaseB n 0) := by
  refine massPairing_congr_phase hp _ _ _ (t * π) fun k => ?_
  by_cases hk : 2 * (k : ℕ) + 1 = n
  · left; unfold massB; rw [if_pos hk, uB_zero]
  · right; unfold rotPhase; rw [if_neg hk, ← Complex.exp_add]; congr 1; push_cast; ring

theorem re_massPairing_reflect {p : ℝ} (hp : 1 < p) (m φ : Fin n → ℝ) :
    (massPairing p (upperOnes n) m (fun k => -φ k + dvec n k)).re
      = (massPairing p (upperOnes n) m φ).re := by
  rw [massPairing_congr_phase hp _ (fun k => -φ k) _ 0 fun k => Or.inr ?_,
    massPairing_upperOnes_re_neg]
  push_cast
  rw [add_mul, Complex.exp_add, exp_dvec, zero_mul, Complex.exp_zero, mul_one, one_mul]

end Face

/-! ## A loop criterion with a moving direction -/

section LoopCriterion

local notation "𝕀" => unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Loop criterion.** Let `t ↦ (m(t), φ(t), ψ(t))` be a path of masses, phases and directions
whose end has the same masses, the same phase factors `e^{iφ_j}` and the direction `ψ + 2π`. If
`Re(e^{-iψ(t)}(Φ_p(m(t), φ(t)) - z)) > 0` along the path, then `z ∈ W_p(T)`. The loop is coned
off to a vertex of the simplex and `exists_zero_of_winding` is applied after the rotation
`e^{is(2πt - ψ(t))}`. -/
theorem mem_spatialRangeN_of_path {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (z : ℂ)
    {a b : (ι → ℝ) × (ι → ℝ) × ℝ} (γ : Path a b)
    (hm0 : ∀ t j, 0 ≤ (γ t).1 j) (hs : ∀ t, ∑ j, (γ t).1 j = 1)
    (hmab : b.1 = a.1) (hph : ∀ j, exp ((b.2.1 j : ℂ) * I) = exp ((a.2.1 j : ℂ) * I))
    (hψ : b.2.2 = a.2.2 + 2 * π)
    (hpos : ∀ t, 0 < (exp (((-(γ t).2.2 : ℝ) : ℂ) * I)
      * (massPairing p T (γ t).1 (γ t).2.1 - z)).re) :
    z ∈ spatialRangeN p T := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hs 0
    simp at this
  obtain ⟨i₀⟩ := hne
  set δ : ι → ℝ := fun j => if j = i₀ then 1 else 0 with hδ
  set M : 𝕀 × 𝕀 → ι → ℝ := fun x j => (1 - (x.1 : ℝ)) * δ j + (x.1 : ℝ) * (γ x.2).1 j with hM
  set Θ : 𝕀 × 𝕀 → ι → ℝ := fun x => (γ x.2).2.1 with hΘ
  set H : 𝕀 × 𝕀 → ℂ := fun x =>
    exp ((((x.1 : ℝ) * (2 * π * (x.2 : ℝ) - (γ x.2).2.2) : ℝ) : ℂ) * I)
      * (massPairing p T (M x) (Θ x) - z) with hH
  have hγc : Continuous fun t : 𝕀 => γ t := γ.continuous
  have hMc : Continuous M := by
    refine continuous_pi fun j => ?_
    have : Continuous fun x : 𝕀 × 𝕀 => (γ x.2).1 j :=
      (continuous_apply j).comp (continuous_fst.comp (hγc.comp continuous_snd))
    fun_prop
  have hΘc : Continuous Θ := continuous_fst.comp (continuous_snd.comp (hγc.comp continuous_snd))
  have hψc : Continuous fun x : 𝕀 × 𝕀 => (γ x.2).2.2 :=
    continuous_snd.comp (continuous_snd.comp (hγc.comp continuous_snd))
  have hHc : Continuous H := by
    refine Continuous.mul ?_ ((continuous_massPairing hp T hMc hΘc).sub continuous_const)
    refine Complex.continuous_exp.comp
      (Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const)
    fun_prop
  have h0 : ∀ t : 𝕀, H (0, t) = T i₀ i₀ - z := by
    intro t
    have hM0 : M (0, t) = fun j => if j = i₀ then 1 else 0 := by
      funext j; simp [hM, hδ]
    simp only [hH]
    rw [hM0, massPairing_vertex hp]
    simp
  have hside : ∀ s : 𝕀, H (s, 0) = H (s, 1) := by
    intro s
    simp only [hH, hM, hΘ, γ.source, γ.target, Set.Icc.coe_zero, Set.Icc.coe_one]
    rw [hmab, hψ, massPairing_congr_phase hp T a.2.1 b.2.1 0
      (fun j => Or.inr (by rw [hph j]; simp))]
    congr 3
    ring_nf
  have hloop : ∀ t : 𝕀, 0 < (exp (-(2 * Real.pi * (t : ℝ) : ℂ) * I) * H (1, t)).re := by
    intro t
    have hM1 : M (1, t) = (γ t).1 := by funext j; simp [hM]
    have he : exp (-(2 * Real.pi * (t : ℝ) : ℂ) * I)
        * exp (((((1 : 𝕀) : ℝ) * (2 * π * (t : ℝ) - (γ t).2.2) : ℝ) : ℂ) * I)
        = exp (((-(γ t).2.2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [Set.Icc.coe_one]; push_cast; ring
    simp only [hH]
    rw [hM1, ← mul_assoc, he]
    exact hpos t
  obtain ⟨x, hx⟩ := exists_zero_of_winding H hHc (fun t => by rw [h0, h0]) hside hloop
  simp only [hH, mul_eq_zero, Complex.exp_ne_zero, false_or, sub_eq_zero] at hx
  have hx1 := x.1.2.1
  have hx2 := x.1.2.2
  have hM0 : ∀ j, 0 ≤ M x j := fun j => by
    have : 0 ≤ δ j := by simp only [hδ]; split_ifs <;> norm_num
    have := hm0 x.2 j
    simp only [hM]
    nlinarith
  have hMs : ∑ j, M x j = 1 := by
    simp only [hM, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hδ, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have := massPairing_mem hp T hM0 hMs (Θ x)
  rwa [hx] at this

omit [DecidableEq ι] in
/-- `W_p(T)` is closed (a continuous image of a compact set of masses and phases). -/
theorem isClosed_spatialRangeN {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) :
    IsClosed (spatialRangeN p T) := by
  set S : Set (ι → ℝ) := {m | (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1} with hS
  have hSc : IsCompact S := by
    have hcl : IsClosed S := by
      have : S = (⋂ j, {m : ι → ℝ | 0 ≤ m j}) ∩ {m | ∑ j, m j = 1} := by
        ext m; simp [hS]
      rw [this]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
    refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hcl fun m hm j _ => ⟨hm.1 j, ?_⟩
    rw [← hm.2]
    exact Finset.single_le_sum (fun i _ => hm.1 i) (Finset.mem_univ j)
  have hK := hSc.prod (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := -π) (b := π))
  have himage : spatialRangeN p T
      = (fun q : (ι → ℝ) × (ι → ℝ) => massPairing p T q.1 q.2) ''
          (S ×ˢ Set.univ.pi fun _ : ι => Icc (-π) π) := by
    ext w
    constructor
    · intro hw
      obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem hp T hw
      refine ⟨(m, fun j => arg (exp ((θ j : ℂ) * I))), ⟨⟨hm, hs⟩, fun j _ =>
        ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩, ?_⟩
      refine massPairing_congr_phase hp T θ _ 0 fun j => Or.inr ?_
      have h := Complex.norm_mul_exp_arg_mul_I (exp ((θ j : ℂ) * I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
      rw [h]; simp
    · rintro ⟨q, ⟨⟨hm, hs⟩, _⟩, rfl⟩
      exact massPairing_mem hp T hm hs q.2
  rw [himage]
  exact (hK.image (continuous_massPairing hp T continuous_fst continuous_snd)).isClosed

end LoopCriterion

/-! ## The inclusion `W_2(U_n) ⊆ W_p(U_n)` -/

section Main

variable {n : ℕ}

/-- A path from a continuous map on `ℝ`, restricted to `[0, 1]`. -/
def pathOf {X : Type*} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f) :
    Path (f 0) (f 1) where
  toFun t := f t
  continuous_toFun := hf.comp continuous_subtype_val
  source' := by simp
  target' := by simp

lemma forall_trans {X : Type*} [TopologicalSpace X] {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c)
    (P : X → Prop) (h1 : ∀ t, P (γ₁ t)) (h2 : ∀ t, P (γ₂ t)) : ∀ t, P ((γ₁.trans γ₂) t) := by
  intro t
  have : (γ₁.trans γ₂) t ∈ Set.range (γ₁.trans γ₂) := Set.mem_range_self t
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact h1 s
  · rw [← hs]; exact h2 s

lemma face_pos {w z : ℂ} (hw : w.re ≤ -1 / 2) (hz : -1 / 2 < z.re) :
    0 < (exp (((-π : ℝ) : ℂ) * I) * (w - z)).re := by
  rw [exp_neg_pi_mul_I, neg_one_mul, Complex.neg_re, Complex.sub_re]
  linarith

/-- **The loop for `U_n`.** If `z` lies strictly inside every supporting half-plane of the flat
values (`Re(e^{-iθ}(w(θ) - z)) > 0`, `θ ∈ [-π, π]`) and strictly right of the face
`Re = -1/2`, then `z ∈ W_p(U_n)` for every `1 < p < ∞`. -/
theorem mem_spatialRangeN_upperOnes_of_inside (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) (z : ℂ)
    (hA : ∀ θ : ℝ, -π ≤ θ → θ ≤ π → 0 < (exp (((-θ : ℝ) : ℂ) * I) * (flatVal n θ - z)).re)
    (hB : -1 / 2 < z.re) : z ∈ spatialRangeN p (upperOnes n) := by
  have hxm := xB0_mem hn
  -- the six pieces
  set f1 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    fun t => (flatM n, flatPhase n (2 * π * t - π), 2 * π * t - π) with hf1
  set f2 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ := fun t => (flatM n, phaseA n t, π) with hf2
  set f3 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    fun t => (massB n ((1 - t) * xB0 n), phaseB n ((1 - t) * xB0 n), π) with hf3
  set f4 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ := fun t => (massB n 0, rotPhase n t, π) with hf4
  set f5 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    fun t => (massB n (t * xB0 n), fun k => -phaseB n (t * xB0 n) k + dvec n k, π) with hf5
  set f6 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
    fun t => (flatM n, fun k => -phaseA n (1 - t) k + dvec n k, π) with hf6
  have hcg : Continuous (gB n) := by
    have hD : Continuous fun x : ℝ =>
        ((n : ℝ) - midCount n) + midCount n * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 := by fun_prop
    have hD0 : ∀ x : ℝ,
        ((n : ℝ) - midCount n) + midCount n * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 ≠ 0 := by
      intro x
      have h := midCount_lt hn
      have : 0 ≤ (midCount n : ℝ) * ((n : ℝ) - midCount n) ^ 2 * x ^ 2 := by positivity
      exact ne_of_gt (by linarith)
    exact continuous_const.div hD hD0
  have hcB : Continuous fun x : ℝ => massB n x := by
    refine continuous_pi fun k => ?_
    have e : (fun x : ℝ => massB n x k) = fun x =>
        if 2 * (k : ℕ) + 1 = n then ((n : ℝ) - midCount n) ^ 2 * x ^ 2 * gB n x else gB n x := rfl
    rw [e]
    split_ifs
    · exact (by fun_prop : Continuous fun x : ℝ => ((n : ℝ) - midCount n) ^ 2 * x ^ 2).mul hcg
    · exact hcg
  have hcPB : Continuous fun x : ℝ => phaseB n x := by
    refine continuous_pi fun k => ?_
    unfold phaseB
    exact continuous_const.mul Real.continuous_arccos
  have hcPA : Continuous fun s : ℝ => phaseA n s := by
    refine continuous_pi fun k => ?_
    unfold phaseA argA
    exact continuous_const.mul (Real.continuous_arccos.comp (by fun_prop))
  have hc1 : Continuous f1 := by
    refine continuous_const.prodMk (Continuous.prodMk ?_ (by fun_prop))
    refine continuous_pi fun k => ?_
    unfold flatPhase; fun_prop
  have hc2 : Continuous f2 := continuous_const.prodMk (hcPA.prodMk continuous_const)
  have hc3 : Continuous f3 :=
    (hcB.comp (by fun_prop)).prodMk ((hcPB.comp (by fun_prop)).prodMk continuous_const)
  have hc4 : Continuous f4 := by
    refine continuous_const.prodMk (Continuous.prodMk ?_ continuous_const)
    refine continuous_pi fun k => ?_
    unfold rotPhase; fun_prop
  have hc5 : Continuous f5 := by
    refine (hcB.comp (by fun_prop)).prodMk (Continuous.prodMk ?_ continuous_const)
    refine continuous_pi fun k => ?_
    have : Continuous fun t : ℝ => phaseB n (t * xB0 n) k :=
      (continuous_apply k).comp (hcPB.comp (by fun_prop))
    fun_prop
  have hc6 : Continuous f6 := by
    refine continuous_const.prodMk (Continuous.prodMk ?_ continuous_const)
    refine continuous_pi fun k => ?_
    have : Continuous fun t : ℝ => phaseA n (1 - t) k :=
      (continuous_apply k).comp (hcPA.comp (by fun_prop))
    fun_prop
  -- the joints
  have j12 : f1 1 = f2 0 := by
    simp only [hf1, hf2, phaseA_zero hn]
    have : 2 * π * 1 - π = π := by ring
    rw [this]
  have j23 : f2 1 = f3 0 := by
    simp only [hf2, hf3, sub_zero, one_mul, massB_xB0 hn, phaseA_one]
  have j34 : f3 1 = f4 0 := by
    simp only [hf3, hf4, sub_self, zero_mul, rotPhase_zero]
  have j45 : f4 1 = f5 0 := by
    simp only [hf4, hf5, zero_mul, rotPhase_one]
  have j56 : f5 1 = f6 0 := by
    simp only [hf5, hf6, one_mul, sub_zero, massB_xB0 hn, phaseA_one]
  set γ := (pathOf f1 hc1).trans (((pathOf f2 hc2).cast j12 rfl).trans
    (((pathOf f3 hc3).cast j23 rfl).trans (((pathOf f4 hc4).cast j34 rfl).trans
    (((pathOf f5 hc5).cast j45 rfl).trans ((pathOf f6 hc6).cast j56 rfl))))) with hγ
  -- the property along the loop
  set P : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → Prop := fun q =>
    (∀ j, 0 ≤ q.1 j) ∧ ∑ j, q.1 j = 1 ∧
      0 < (exp (((-q.2.2 : ℝ) : ℂ) * I) * (massPairing p (upperOnes n) q.1 q.2.1 - z)).re with hP
  have hflat0 : ∀ j, 0 ≤ flatM n j := fun j => by unfold flatM; positivity
  have hflat1 : ∑ j, flatM n j = 1 := by rw [sum_flatM, if_neg (by omega)]
  have hpiece : ∀ (f : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ) (hf : Continuous f) {x y}
      (hx : x = f 0) (hy : y = f 1), (∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f t)) →
      ∀ t, P (((pathOf f hf).cast hx hy) t) := by
    intro f hf x y hx hy h t
    rw [Path.cast_coe]
    exact h t t.2.1 t.2.2
  have hpiece' : ∀ (f : ℝ → (Fin n → ℝ) × (Fin n → ℝ) × ℝ) (hf : Continuous f),
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f t)) → ∀ t, P ((pathOf f hf) t) :=
    fun f hf h t => h t t.2.1 t.2.2
  have P1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f1 t) := by
    intro t h0 h1
    refine ⟨hflat0, hflat1, ?_⟩
    simp only [hf1]
    rw [massPairing_flatM]
    exact hA _ (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have P2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f2 t) := by
    intro t h0 h1
    exact ⟨hflat0, hflat1, face_pos (re_massPairing_phaseA hn p h0 h1).le hB⟩
  have P3 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f3 t) := by
    intro t h0 h1
    refine ⟨massB_nonneg hn _, sum_massB hn _, face_pos ?_ hB⟩
    exact re_massPairing_phaseB_le hn p (by nlinarith) (by nlinarith)
  have P4 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f4 t) := by
    intro t _ _
    refine ⟨massB_nonneg hn _, sum_massB hn _, face_pos ?_ hB⟩
    simp only [hf4]
    rw [massPairing_rotPhase hp]
    exact re_massPairing_phaseB_le hn p hxm.2 le_rfl
  have P5 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f5 t) := by
    intro t h0 h1
    refine ⟨massB_nonneg hn _, sum_massB hn _, face_pos ?_ hB⟩
    simp only [hf5]
    rw [re_massPairing_reflect hp]
    exact re_massPairing_phaseB_le hn p (by nlinarith) (by nlinarith)
  have P6 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (f6 t) := by
    intro t h0 h1
    refine ⟨hflat0, hflat1, face_pos ?_ hB⟩
    simp only [hf6]
    rw [re_massPairing_reflect hp]
    exact (re_massPairing_phaseA hn p (by linarith) (by linarith)).le
  have hall : ∀ t, P (γ t) := by
    rw [hγ]
    refine forall_trans _ _ P (hpiece' f1 hc1 P1) ?_
    refine forall_trans _ _ P (hpiece f2 hc2 j12 rfl P2) ?_
    refine forall_trans _ _ P (hpiece f3 hc3 j23 rfl P3) ?_
    refine forall_trans _ _ P (hpiece f4 hc4 j34 rfl P4) ?_
    exact forall_trans _ _ P (hpiece f5 hc5 j45 rfl P5) (hpiece f6 hc6 j56 rfl P6)
  refine mem_spatialRangeN_of_path hp (upperOnes n) z γ (fun t => (hall t).1)
    (fun t => (hall t).2.1) (by simp [hf1, hf6]) (fun j => ?_) (by simp only [hf1, hf6]; ring)
    (fun t => (hall t).2.2)
  simp only [hf1, hf6]
  rw [sub_self, phaseA_zero hn]
  push_cast
  rw [add_mul, Complex.exp_add, exp_dvec, mul_one]
  congr 1
  unfold flatPhase
  push_cast
  ring


open Filter Topology in
/-- **`W_2(U_n) ⊆ W_p(U_n)`** for every `n` and every `1 < p < ∞`, where `U_n` is the strictly
upper triangular all-ones matrix. Proof: for `z ∈ W_2(U_n)` and `0 < s ≤ 1` the point `(1 - s) z`
lies strictly inside every supporting half-plane of the flat values `w(θ)`
(`re_mul_upperForm_le_flatVal`, `half_le_re_flatVal`) and strictly right of the face
`Re = -1/2`, hence in `W_p(U_n)` by `mem_spatialRangeN_upperOnes_of_inside`; let `s → 0` and use
that `W_p(U_n)` is closed. -/
theorem hilbert_subset_upperOnes {p : ℝ} (hp : 1 < p) (n : ℕ) :
    spatialRangeN 2 (upperOnes n) ⊆ spatialRangeN p (upperOnes n) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [pairingN_two_upperOnes]
  have hx2 : ∑ k, ‖x k‖ ^ 2 = 1 := by simpa only [Real.rpow_two] using hx
  rcases lt_or_ge n 2 with hn | hn
  · have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hx2
    have h0 : upperForm x = 0 := by
      unfold upperForm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      intro hjk
      have : (j : ℕ) < k := hjk
      have := k.isLt
      omega
    have hv : massPairing p (upperOnes n) (flatM n) 0 = 0 := by
      unfold massPairing upperOnes ofRealMatrix
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp only [Matrix.of_apply]
      rw [if_neg]
      · simp
      · intro hjk
        have : (j : ℕ) < k := hjk
        have := k.isLt
        omega
    have hm := massPairing_mem hp (upperOnes n) (m := flatM n)
      (fun _ => by unfold flatM; positivity) (by rw [sum_flatM, if_neg hn0]) 0
    rw [hv] at hm
    rwa [h0]
  · set z := upperForm x with hzdef
    have hre : -1 / 2 ≤ z.re := by
      have := neg_half_le_re_upperForm x
      rw [hx2] at this
      linarith
    have hmem : ∀ k : ℕ, (((1 - 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) * z
        ∈ spatialRangeN p (upperOnes n) := by
      intro k
      set s : ℝ := 1 / ((k : ℝ) + 1) with hs
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one (by positivity)]
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith
      apply mem_spatialRangeN_upperOnes_of_inside hn hp
      · intro θ h1 h2
        have e : exp (((-θ : ℝ) : ℂ) * I) * (flatVal n θ - ((1 - s : ℝ) : ℂ) * z)
            = exp (((-θ : ℝ) : ℂ) * I) * flatVal n θ
              - ((1 - s : ℝ) : ℂ) * (exp (((-θ : ℝ) : ℂ) * I) * z) := by ring
        rw [e, Complex.sub_re, Complex.re_ofReal_mul]
        have h3 := re_mul_upperForm_le_flatVal hn h1 h2 x hx2
        have h4 := half_le_re_flatVal hn h1 h2
        rw [← hzdef] at h3
        nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h3),
          mul_nonneg hs0.le (sub_nonneg.mpr h4)]
      · rw [Complex.re_ofReal_mul]
        nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (by linarith : (0 : ℝ) ≤ z.re + 1 / 2)]
    have hlim : Tendsto (fun k : ℕ => (((1 - 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const z
      simpa using h2
    exact (isClosed_spatialRangeN hp _).mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- **Question 4.18 growth for `U_n`, modulo Crouzeix–Palencia.** If the Crouzeix–Palencia
inequality holds for `U_n` on `ℓ_2`, then
`‖f(U_n)‖_{p→p} ≤ (1 + √2) n^{|1/p - 1/2|} sup_{W_p(U_n)} |f|` for every polynomial `f`. -/
theorem upperOnes_lp_bound {p : ℝ} (hp : 1 < p) (n : ℕ)
    (hCP : CrouzeixPalenciaBound (upperOnes n)) (f : Polynomial ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ spatialRangeN p (upperOnes n), ‖f.eval z‖ ≤ M) (x : Fin n → ℂ) :
    lpN p ((Polynomial.aeval (upperOnes n) f).mulVec x)
      ≤ (n : ℝ) ^ |1 / p - 1 / 2| * ((1 + √2) * M) * lpN p x := by
  have := lp_bound_of_crouzeixPalencia hp.le (upperOnes n) hCP
    (hilbert_subset_upperOnes hp n) f hM0 hM x
  simpa using this

/-- The same bound in the `p`-th power form `HasWBoundFor`. -/
theorem upperOnes_hasWBoundFor {p : ℝ} (hp : 1 < p) (n : ℕ)
    (hCP : CrouzeixPalenciaBound (upperOnes n)) :
    HasWBoundFor p (upperOnes n) ((1 + √2) * (n : ℝ) ^ |1 / p - 1 / 2|) := by
  have := hasWBoundFor_of_crouzeixPalencia hp (upperOnes n) hCP (hilbert_subset_upperOnes hp n)
  simpa using this

end Main

end


end OperatorTheoryNotes.UpperOnesHilbertInclusion
