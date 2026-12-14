import Mathlib
import OperatorTheoryNotes.CauchyProductEvenLattice

/-!
# Products of generalized Cauchy transforms: all even corners `(2k, 2l)`

Question (Gomilko–Tomilov, J. Anal. Math. 155 (2025) 103–163, arXiv:2210.03474, final remarks): for `μⱼ ∈ M⁺_{αⱼ}(ℝ)`, i.e. positive
Borel measures with `∫ (1+|t|)^{-αⱼ} dμⱼ < ∞`, is there `ν ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[ν]` on `ℂ⁺`, where `C_α[μ](z) = ∫ (z+t)^{-α} μ(dt)`?

`CauchyProductEvenLattice` answers this positively at `(2,2)`.  This file extends the positive
answer to every even corner `(α₁, α₂) = (2k, 2l)`, `k, l ≥ 1`, at measure level
(`exists_cauchyTransform_even_mul_even_eq`).  Internally the exponents are written
`(p+1, q+1)` with `p, q` odd and `N = p+q+2`.

## Kernel identities
* `integral_polynomial_mul_inv_pow_eq_zero`: `∫_ℝ P(τ) (z+τ)^{-N} dτ = 0` for every complex
  polynomial with `deg P ≤ N-2` and `Im z > 0` (absolutely convergent).
* `integral_pow_mul_one_sub_pow`, `betaPrim_one`: the Beta integral and the normalization
  `c_{p,q} = (p+q+1)!/(p! q!)`; `betaPrim` is an explicit primitive of `c y^p (1-y)^q`.
* `hasDerivAt_feynPrim`: an explicit primitive, on the whole real `u`-line, of the Feynman
  integrand `c u^p (1-u)^q (z + us + (1-u)t)^{-N}` (via the substitution `y = u(z+s)/(z+τ_u)`).
* `integral_feynIntegrand`: the Feynman parametrization
  `∫₀¹ c u^p (1-u)^q (z + us + (1-u)t)^{-N} du = (z+s)^{-(p+1)} (z+t)^{-(q+1)}` (all real `s,t`);
  in the variable `τ = us + (1-u)t`, `s < t`, the density on `[s,t]` is
  `c (τ-s)^q (t-τ)^p / (t-s)^{N-1}` (the exponent `q` of the second atom sits on `τ - s`).
* `integral_feynIntegrand_eq_zero` (`s ≠ t`): the same integrand integrates to zero over all of
  `ℝ` (the polynomial continuation of the Feynman density lies in the kernel of `C_N`).
* `ray_right`, `ray_left`, `outer_param`: hence, for `p, q` odd, the outer representation
  `∫₀^∞ c v^p (1+v)^q (z + t + v(t-s))^{-N} dv + ∫₀^∞ c v^q (1+v)^p (z + s + v(s-t))^{-N} dv
   = (z+s)^{-(p+1)} (z+t)^{-(q+1)}` with nonnegative weights; `outer_poly_eq_neg`,
  `outer_poly_nonneg` record the odd-power sign behind it.

## Mass bounds
* `feynman_norm_integral_le`: `≤ 4^N κ^N (1+|s|)^{-(p+1)} (1+|t|)^{-(q+1)}` on the Feynman region.
* `outer_aux_integral`: `∫₀^∞ v^p (P+vR)^{-(p+2)} dv = 1/((p+1) P R^{p+1})`.
* `outer_norm_integral_le`: `≤ c 2^N κ^N (1+|a|)^{-(p+1)} (1+|b|)^{-(q+1)}` for atoms on opposite
  sides of `[-1,1]`.

## Measure level
* `evenHybridMeasure`, `cauchyTransform_mul_evenHybrid`, `evenHybridMeasure_integrable_weight`,
  `exists_cauchyTransform_even_mul_even_eq`.

## Not formalized
Representations off the even lattice (odd exponents, where the parametrized outer identity holds
only with a negative left ray weight) and uniqueness of representing measures modulo polynomial
densities are not treated here.
-/

open Real MeasureTheory Set Filter Topology

namespace OperatorTheoryNotes.CauchyProductAllEvenCorners

open OperatorTheoryNotes.CauchyProductEvenLattice

/-! ## The Beta normalization and the incomplete Beta primitive -/

section Beta

variable (p q : ℕ)

/-- The Beta normalization `c_{p,q} = (p+q+1)!/(p! q!)`, so that `c_{p,q} B(p+1,q+1) = 1`. -/
noncomputable def betaConst : ℝ := ((p + q + 1).factorial : ℝ) / (p.factorial * q.factorial)

theorem betaConst_pos : 0 < betaConst p q := by
  unfold betaConst
  positivity

theorem betaConst_comm : betaConst p q = betaConst q p := by
  unfold betaConst
  rw [add_comm p q, mul_comm]

/-- The Beta integral `∫₀¹ x^p (1-x)^q dx = p! q!/(p+q+1)!`. -/
theorem integral_pow_mul_one_sub_pow :
    ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q =
      (p.factorial * q.factorial : ℝ) / (p + q + 1).factorial := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p + 1 : ℂ)) (t := (q + 1 : ℂ))
    (by simp; positivity) (by simp; positivity)
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (p + 1 : ℂ) + (q + 1) = ((p + q + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at h
  have hB : Complex.betaIntegral (p + 1) (q + 1) =
      ((∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    congr 1
    funext x
    simp only [add_sub_cancel_right]
    rw [Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    ring
  rw [hB] at h
  have h' : (p.factorial * q.factorial : ℝ) =
      (p + q + 1).factorial * ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q := by
    exact_mod_cast h
  have hf : (0 : ℝ) < (p + q + 1).factorial := by positivity
  rw [h', mul_div_cancel_left₀ _ hf.ne']

/-- The (scaled) incomplete Beta polynomial
`Φ(y) = c_{p,q} ∑_{j ≤ q} C(q,j) (-1)^j y^{p+1+j}/(p+1+j)`, a primitive of `c_{p,q} y^p (1-y)^q`. -/
noncomputable def betaPrim (y : ℂ) : ℂ :=
  (betaConst p q : ℂ) * ∑ j ∈ Finset.range (q + 1),
    ((q.choose j : ℂ) * (-1) ^ j / ((p + 1 + j : ℕ) : ℂ)) * y ^ (p + 1 + j)

theorem hasDerivAt_betaPrim (y : ℂ) :
    HasDerivAt (betaPrim p q) ((betaConst p q : ℂ) * (y ^ p * (1 - y) ^ q)) y := by
  have hsum : HasDerivAt (fun y : ℂ => ∑ j ∈ Finset.range (q + 1),
      ((q.choose j : ℂ) * (-1) ^ j / ((p + 1 + j : ℕ) : ℂ)) * y ^ (p + 1 + j))
      (∑ j ∈ Finset.range (q + 1), ((q.choose j : ℂ) * (-1) ^ j / ((p + 1 + j : ℕ) : ℂ)) *
        (((p + 1 + j : ℕ) : ℂ) * y ^ (p + 1 + j - 1))) y :=
    HasDerivAt.fun_sum (u := Finset.range (q + 1)) (fun j _ => (hasDerivAt_pow (p + 1 + j) y).const_mul _)
  have hexp : y ^ p * (1 - y) ^ q = ∑ j ∈ Finset.range (q + 1),
      ((q.choose j : ℂ) * (-1) ^ j / ((p + 1 + j : ℕ) : ℂ)) *
        (((p + 1 + j : ℕ) : ℂ) * y ^ (p + 1 + j - 1)) := by
    have h1 : (1 - y) ^ q = ∑ j ∈ Finset.range (q + 1), (-y) ^ j * 1 ^ (q - j) * (q.choose j : ℂ) := by
      rw [← add_pow, neg_add_eq_sub]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : ((p + 1 + j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : p + 1 + j ≠ 0)
    rw [show p + 1 + j - 1 = p + j by omega, neg_pow, one_pow, mul_one]
    field_simp
    ring
  rw [hexp]
  exact hsum.const_mul (betaConst p q : ℂ)

theorem betaPrim_zero : betaPrim p q 0 = 0 := by
  simp [betaPrim]

theorem betaPrim_one : betaPrim p q 1 = 1 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => betaPrim p q x)
      (((betaConst p q * (x ^ p * (1 - x) ^ q) : ℝ)) : ℂ) x := by
    intro x _
    have := (hasDerivAt_betaPrim p q (x : ℂ)).comp_ofReal
    push_cast
    exact this
  have hi : IntervalIntegrable (fun x : ℝ => (((betaConst p q * (x ^ p * (1 - x) ^ q) : ℝ)) : ℂ))
      volume 0 1 :=
    (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_pow_mul_one_sub_pow] at h
  push_cast at h
  rw [betaPrim_zero, sub_zero] at h
  rw [← h]
  unfold betaConst
  have h1 : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  have h2 : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  have h3 : ((p + q + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

end Beta

/-! ## Polynomial densities of degree `≤ N - 2` lie in the kernel of `C_N` -/

section PolyKernel

variable {z : ℂ}

theorem hasDerivAt_inv_add_pow (hz : 0 < z.im) (j : ℕ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => -(((j : ℂ) + 1)⁻¹) * (z + (τ : ℂ))⁻¹ ^ (j + 1))
      ((z + (τ : ℂ))⁻¹ ^ (j + 2)) τ := by
  have hne := add_ofReal_ne_zero hz τ
  have hg : HasDerivAt (fun w : ℂ => (z + w)⁻¹) (-((z + τ)⁻¹ ^ 2)) (τ : ℂ) := by
    have h2 := (hasDerivAt_inv hne).comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_add z)
    convert h2 using 1
    · rfl
    · simp [inv_pow]
  have := ((hg.pow (j + 1)).const_mul (-(((j : ℂ) + 1)⁻¹))).comp_ofReal
  convert this using 1
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  simp only [Nat.add_sub_cancel]
  push_cast
  generalize (z + (τ : ℂ))⁻¹ = X
  field_simp
  ring

theorem integrable_inv_add_pow (hz : 0 < z.im) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun τ : ℝ => (z + (τ : ℂ))⁻¹ ^ k) :=
  integrable_inv_pow hz hk

/-- `∫_ℝ (z+τ)^{-k} dτ = 0` for `k ≥ 2`, `Im z > 0`. -/
theorem integral_inv_add_pow_eq_zero (hz : 0 < z.im) {k : ℕ} (hk : 2 ≤ k) :
    ∫ τ : ℝ, (z + (τ : ℂ))⁻¹ ^ k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hl : ∀ {l : Filter ℝ}, Tendsto (fun τ : ℝ => (z + (τ : ℂ))⁻¹) l (𝓝 0) →
      Tendsto (fun τ : ℝ => -(((j : ℂ) + 1)⁻¹) * (z + (τ : ℂ))⁻¹ ^ (j + 1)) l (𝓝 0) := by
    intro l h
    have := (h.pow (j + 1)).const_mul (-(((j : ℂ) + 1)⁻¹))
    simpa using this
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_inv_add_pow hz j) (integrable_inv_pow hz hk)
    (hl tendsto_inv_add_ofReal_atBot) (hl tendsto_inv_add_ofReal_atTop), sub_self]

theorem pow_mul_inv_pow_expand (hz : 0 < z.im) {j N : ℕ} (hj : j ≤ N) (τ : ℝ) :
    (τ : ℂ) ^ j * ((z + τ) ^ N)⁻¹ = ∑ i ∈ Finset.range (j + 1),
      (-z) ^ (j - i) * (j.choose i : ℂ) * (z + (τ : ℂ))⁻¹ ^ (N - i) := by
  have hne := add_ofReal_ne_zero hz τ
  have h1 : (τ : ℂ) ^ j = ∑ i ∈ Finset.range (j + 1),
      (z + (τ : ℂ)) ^ i * (-z) ^ (j - i) * (j.choose i : ℂ) := by
    rw [← add_pow]
    ring_nf
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj
  have e : ((z + (τ : ℂ)) ^ N)⁻¹ = (z + (τ : ℂ))⁻¹ ^ (N - i) * (z + (τ : ℂ))⁻¹ ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi', inv_pow]
  rw [e, inv_pow (z + (τ : ℂ)) i]
  field_simp

/-- **Kernel of `C_N` on monomials.**  `∫_ℝ τ^j (z+τ)^{-N} dτ = 0` for `j ≤ N - 2`, `Im z > 0`
(absolutely convergent). -/
theorem integrable_and_integral_pow_mul_inv_pow (hz : 0 < z.im) {j N : ℕ} (hj : j + 2 ≤ N) :
    Integrable (fun τ : ℝ => (τ : ℂ) ^ j * ((z + τ) ^ N)⁻¹) ∧
      ∫ τ : ℝ, (τ : ℂ) ^ j * ((z + τ) ^ N)⁻¹ = 0 := by
  have hfun : (fun τ : ℝ => (τ : ℂ) ^ j * ((z + τ) ^ N)⁻¹) = fun τ : ℝ =>
      ∑ i ∈ Finset.range (j + 1), (-z) ^ (j - i) * (j.choose i : ℂ) *
        (z + (τ : ℂ))⁻¹ ^ (N - i) := by
    funext τ
    exact pow_mul_inv_pow_expand hz (by omega) τ
  have hint : ∀ i ∈ Finset.range (j + 1), Integrable (fun τ : ℝ =>
      (-z) ^ (j - i) * (j.choose i : ℂ) * (z + (τ : ℂ))⁻¹ ^ (N - i)) := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact (integrable_inv_pow hz (by omega)).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [integral_const_mul, integral_inv_add_pow_eq_zero hz (by omega), mul_zero]

/-- **Polynomial densities of degree `≤ N-2` lie in the kernel of `C_N`.**  For every complex
polynomial `P` with `deg P ≤ N - 2` and `Im z > 0`, `∫_ℝ P(τ) (z+τ)^{-N} dτ = 0`, the integral
being absolutely convergent. -/
theorem integral_polynomial_mul_inv_pow_eq_zero (hz : 0 < z.im) (P : Polynomial ℂ) {N : ℕ}
    (hP : P.natDegree + 2 ≤ N) :
    Integrable (fun τ : ℝ => P.eval (τ : ℂ) * ((z + τ) ^ N)⁻¹) ∧
      ∫ τ : ℝ, P.eval (τ : ℂ) * ((z + τ) ^ N)⁻¹ = 0 := by
  have hfun : (fun τ : ℝ => P.eval (τ : ℂ) * ((z + τ) ^ N)⁻¹) = fun τ : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((τ : ℂ) ^ i * ((z + τ) ^ N)⁻¹) := by
    funext τ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ i ∈ Finset.range (P.natDegree + 1), Integrable (fun τ : ℝ =>
      P.coeff i * ((τ : ℂ) ^ i * ((z + τ) ^ N)⁻¹)) := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact (integrable_and_integral_pow_mul_inv_pow hz (by omega)).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [integral_const_mul, (integrable_and_integral_pow_mul_inv_pow hz (by omega)).2, mul_zero]

end PolyKernel

/-! ## A pair of atoms: the Feynman primitive on the whole line -/

section Atoms

variable (p q : ℕ) {z : ℂ} {s t : ℝ}

/-- The Beta density `c_{p,q} u^p (1-u)^q` (a polynomial in `u`, nonnegative on `[0,1]`). -/
noncomputable def betaDensity (u : ℝ) : ℝ := betaConst p q * u ^ p * (1 - u) ^ q

/-- The ray density `c_{p,q} v^p (1+v)^q`. -/
noncomputable def rayDensity (v : ℝ) : ℝ := betaConst p q * v ^ p * (1 + v) ^ q

theorem betaDensity_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ betaDensity p q u := by
  have := hu.1; have := hu.2
  have := betaConst_pos p q
  unfold betaDensity
  have : 0 ≤ 1 - u := by linarith
  positivity

theorem rayDensity_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ rayDensity p q v := by
  have := betaConst_pos p q
  unfold rayDensity
  positivity

/-- **Odd-power sign.**  For `p` odd, the outer polynomial is the negative of the Feynman
polynomial: `(τ-s)^q (τ-t)^p = -((τ-s)^q (t-τ)^p)`. -/
theorem outer_poly_eq_neg (hp : Odd p) (s t τ : ℝ) :
    (τ - s) ^ q * (τ - t) ^ p = -((τ - s) ^ q * (t - τ) ^ p) := by
  rw [show τ - t = -(t - τ) by ring, hp.neg_pow]
  ring

/-- **Odd-power sign, positivity.**  For `p, q` odd and `s ≤ t`, the outer polynomial
`(τ-s)^q (τ-t)^p` is nonnegative off `(s,t)`: both factors have the same sign there. -/
theorem outer_poly_nonneg (hp : Odd p) (hq : Odd q) {s t τ : ℝ} (hst : s ≤ t)
    (hτ : τ ∉ Ioo s t) : 0 ≤ (τ - s) ^ q * (τ - t) ^ p := by
  simp only [mem_Ioo, not_and_or, not_lt] at hτ
  rcases le_total τ s with h | h
  · rw [show τ - s = -(s - τ) by ring, show τ - t = -(t - τ) by ring, hq.neg_pow, hp.neg_pow,
      neg_mul_neg]
    have : 0 ≤ s - τ := by linarith
    have : 0 ≤ t - τ := by linarith
    positivity
  · rcases hτ with h' | h'
    · have : τ = s := le_antisymm h' h
      subst this
      simp [hq.pos.ne']
    · have : 0 ≤ τ - s := by linarith
      have : 0 ≤ τ - t := by linarith
      positivity

/-- The Feynman integrand `c u^p (1-u)^q (z + us + (1-u)t)^{-(p+q+2)}`, `u ∈ ℝ`. -/
noncomputable def feynIntegrand (z : ℂ) (s t u : ℝ) : ℂ :=
  ((betaDensity p q u : ℝ) : ℂ) * ((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ (p + q + 2))⁻¹

/-- Its primitive `(z+s)^{-(p+1)} (z+t)^{-(q+1)} Φ(u (z+s)/(z + us + (1-u)t))`. -/
noncomputable def feynPrim (z : ℂ) (s t u : ℝ) : ℂ :=
  ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ *
    betaPrim p q ((u : ℂ) * (z + s) / (z + ((u * s + (1 - u) * t : ℝ) : ℂ)))

theorem feyn_cast (z : ℂ) (s t u : ℝ) :
    z + ((u * s + (1 - u) * t : ℝ) : ℂ) = (z + t) + (u : ℂ) * ((z + s) - (z + t)) := by
  push_cast
  ring

theorem hasDerivAt_feynPrim {u : ℝ} (hA : z + s ≠ 0) (hB : z + t ≠ 0)
    (hw : z + ((u * s + (1 - u) * t : ℝ) : ℂ) ≠ 0) :
    HasDerivAt (feynPrim p q z s t) (feynIntegrand p q z s t u) u := by
  set A : ℂ := z + s with hA'
  set B : ℂ := z + t with hB'
  have hw' : B + (u : ℂ) * (A - B) ≠ 0 := by rwa [feyn_cast] at hw
  have hy : HasDerivAt (fun x : ℂ => x * A / (B + x * (A - B)))
      ((1 * A * (B + (u : ℂ) * (A - B)) - (u : ℂ) * A * (1 * (A - B))) /
        (B + (u : ℂ) * (A - B)) ^ 2) (u : ℂ) :=
    ((hasDerivAt_id (u : ℂ)).mul_const A).div
      (((hasDerivAt_id (u : ℂ)).mul_const (A - B)).const_add B) hw'
  have hc := ((hasDerivAt_betaPrim p q ((u : ℂ) * A / (B + (u : ℂ) * (A - B)))).comp
    (u : ℂ) hy).const_mul ((A ^ (p + 1))⁻¹ * (B ^ (q + 1))⁻¹)
  have := hc.comp_ofReal
  convert this using 1
  · funext x
    simp only [feynPrim, Function.comp_apply, feyn_cast]
    rfl
  · simp only [feynIntegrand, betaDensity, feyn_cast]
    rw [← hA', ← hB']
    push_cast
    clear_value A B
    clear this hc hy hw hA' hB'
    generalize (u : ℂ) = U at hw' ⊢
    generalize hW : B + U * (A - B) = W at hw' ⊢
    have h1 : 1 - U * A / W = (1 - U) * B / W := by
      field_simp
      rw [← hW]
      ring
    have h2 : (1 * A * W - U * A * (1 * (A - B))) = A * B := by
      rw [← hW]
      ring
    rw [h1, h2]
    rw [div_pow, div_pow, mul_pow, mul_pow]
    field_simp
    ring

theorem feynPrim_zero (z : ℂ) (s t : ℝ) : feynPrim p q z s t 0 = 0 := by
  simp [feynPrim, betaPrim_zero]

theorem feynPrim_one (hA : z + s ≠ 0) :
    feynPrim p q z s t 1 = ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ := by
  simp only [feynPrim]
  have : ((1 : ℝ) : ℂ) * (z + s) / (z + ((1 * s + (1 - 1) * t : ℝ) : ℂ)) = 1 := by
    push_cast
    simp only [one_mul, sub_self, zero_mul, add_zero]
    exact div_self hA
  rw [this, betaPrim_one, mul_one]

/-- **Feynman parametrization at `(p+1, q+1)`.**  If `z + us + (1-u)t ≠ 0` on `[0,1]`, then
`∫₀¹ c_{p,q} u^p (1-u)^q (z + us + (1-u)t)^{-(p+q+2)} du = (z+s)^{-(p+1)} (z+t)^{-(q+1)}`. -/
theorem integral_feynIntegrand_of_ne
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, z + ((u * s + (1 - u) * t : ℝ) : ℂ) ≠ 0) :
    ∫ u in (0 : ℝ)..1, feynIntegrand p q z s t u =
      ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ := by
  have hA : z + s ≠ 0 := by
    have := hw 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  have hB : z + t ≠ 0 := by
    have := hw 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hcont : ContinuousOn (feynIntegrand p q z s t) (Icc 0 1) := by
    unfold feynIntegrand betaDensity
    refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
    refine ContinuousOn.inv₀ ((continuous_const.add (Complex.continuous_ofReal.comp
      (by fun_prop))).pow _).continuousOn (fun u hu => pow_ne_zero _ (hw u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_feynPrim p q hA hB (hw u (by rwa [uIcc_of_le zero_le_one] at hu)))
    (hcont.intervalIntegrable_of_Icc zero_le_one), feynPrim_one p q hA, feynPrim_zero, sub_zero]

theorem integral_feynIntegrand (hz : 0 < z.im) (s t : ℝ) :
    ∫ u in (0 : ℝ)..1, feynIntegrand p q z s t u =
      ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ :=
  integral_feynIntegrand_of_ne p q (fun _ _ => add_ofReal_ne_zero hz _)

theorem continuous_feynIntegrand (hz : 0 < z.im) (s t : ℝ) :
    Continuous (feynIntegrand p q z s t) := by
  unfold feynIntegrand betaDensity
  refine (Complex.continuous_ofReal.comp (by fun_prop)).mul ?_
  exact ((continuous_const.add (Complex.continuous_ofReal.comp (by fun_prop))).pow _).inv₀
    (fun u => pow_ne_zero _ (add_ofReal_ne_zero hz _))

/-- The Feynman integrand decays like `|u|^{-2}`: it is integrable on the whole line when
`s ≠ t`. -/
theorem integrable_feynIntegrand (hz : 0 < z.im) (hst : s ≠ t) :
    Integrable (feynIntegrand p q z s t) := by
  have hd : s - t ≠ 0 := sub_ne_zero.2 hst
  have hd' : 0 < |s - t| := abs_pos.2 hd
  have hk := kappa_pos hz
  set e : ℝ := (1 + |t|) / |s - t| with he
  have he0 : 0 ≤ e := by positivity
  set K : ℝ := (1 + e) * kappa z with hK
  have hg : Integrable (fun u : ℝ => (‖z + ((t + u * (s - t) : ℝ) : ℂ)‖ ^ 2)⁻¹) :=
    ((integrable_inv_norm_sq hz).comp_add_left t).comp_mul_right' hd
  refine Integrable.mono' (hg.const_mul (betaConst p q * K ^ (p + q)))
    (continuous_feynIntegrand p q hz s t).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have hτ : u * s + (1 - u) * t = t + u * (s - t) := by ring
  set τ := t + u * (s - t) with hτdef
  set W := ‖z + (τ : ℂ)‖ with hW
  have hW0 : 0 < W := hz.trans_le (im_le_norm_add_ofReal τ)
  have h1 : 1 + |τ| ≤ kappa z * W := one_add_abs_le hz τ
  have h2 : |u| ≤ e * (1 + |τ|) := by
    have hu : |u| * |s - t| ≤ |τ| + |t| := by
      rw [← abs_mul]
      have : u * (s - t) = τ - t := by rw [hτdef]; ring
      rw [this]
      exact abs_sub _ _
    rw [he, div_mul_eq_mul_div, le_div_iff₀ hd']
    nlinarith [abs_nonneg τ, abs_nonneg t]
  have h3 : 1 + |u| ≤ K * W := by
    rw [hK]
    nlinarith [abs_nonneg τ]
  have hc := betaConst_pos p q
  simp only [feynIntegrand, betaDensity, hτ]
  rw [norm_mul, Complex.norm_real, norm_inv, norm_pow, ← hW, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos hc, abs_pow, abs_pow]
  have h4 : |u| ^ p * |1 - u| ^ q ≤ (K * W) ^ (p + q) := by
    rw [pow_add]
    have hu1 : |1 - u| ≤ 1 + |u| := by
      have := abs_sub (1 : ℝ) u
      rw [abs_one] at this
      exact this
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by linarith) p)
      (pow_le_pow_left₀ (abs_nonneg _) (hu1.trans h3) q) (by positivity) (by positivity)
  calc betaConst p q * |u| ^ p * |1 - u| ^ q * (W ^ (p + q + 2))⁻¹
      ≤ betaConst p q * (K * W) ^ (p + q) * (W ^ (p + q + 2))⁻¹ := by
        rw [mul_assoc (betaConst p q)]
        gcongr
    _ = betaConst p q * K ^ (p + q) * (W ^ 2)⁻¹ := by
        rw [mul_pow, pow_add W (p + q) 2]
        field_simp

theorem tendsto_feynPrim (hz : 0 < z.im) (hst : s ≠ t) {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => (u : ℂ)⁻¹) l (𝓝 0)) (hl0 : ∀ᶠ u in l, u ≠ 0) :
    Tendsto (feynPrim p q z s t) l (𝓝 (((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ *
      betaPrim p q ((z + s) / ((z + s) - (z + t))))) := by
  have hAB : (z + s) - (z + t) ≠ 0 := by
    rw [add_sub_add_left_eq_sub]
    exact_mod_cast sub_ne_zero.2 hst
  have hlim : Tendsto (fun u : ℝ => (z + s) / ((z + t) * (u : ℂ)⁻¹ + ((z + s) - (z + t)))) l
      (𝓝 ((z + s) / ((z + s) - (z + t)))) := by
    have h1 : Tendsto (fun u : ℝ => (z + t) * (u : ℂ)⁻¹ + ((z + s) - (z + t))) l
        (𝓝 ((z + s) - (z + t))) := by
      have := (hl.const_mul (z + t)).add_const ((z + s) - (z + t))
      rwa [mul_zero, zero_add] at this
    simpa only [div_eq_mul_inv] using (tendsto_const_nhds (x := z + s)).mul (h1.inv₀ hAB)
  have h2 := ((hasDerivAt_betaPrim p q _).continuousAt.tendsto.comp hlim).const_mul
    (((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹)
  refine h2.congr' ?_
  filter_upwards [hl0] with u hu
  simp only [Function.comp_apply, feynPrim]
  congr 2
  have hw := add_ofReal_ne_zero hz (u * s + (1 - u) * t)
  rw [feyn_cast] at hw ⊢
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hden : (z + t) * (u : ℂ)⁻¹ + ((z + s) - (z + t)) ≠ 0 := by
    intro h0
    apply hw
    have : (u : ℂ) * ((z + t) * (u : ℂ)⁻¹ + ((z + s) - (z + t))) = (z + t) + u * ((z + s) - (z + t)) := by
      field_simp
    rw [← this, h0, mul_zero]
  field_simp

theorem tendsto_ofReal_inv_atTop : Tendsto (fun u : ℝ => (u : ℂ)⁻¹) atTop (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa [Function.comp_def] using this

theorem tendsto_ofReal_inv_atBot : Tendsto (fun u : ℝ => (u : ℂ)⁻¹) atBot (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atBot_zero
  simpa [Function.comp_def] using this

/-- **Kernel vanishing in Feynman coordinates.**  For `s ≠ t` and `Im z > 0`, the Feynman
integrand integrates to zero over the whole real line. -/
theorem integral_feynIntegrand_eq_zero (hz : 0 < z.im) (hst : s ≠ t) :
    ∫ u, feynIntegrand p q z s t u = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto (fun u => hasDerivAt_feynPrim p q (add_ofReal_ne_zero hz s)
    (add_ofReal_ne_zero hz t) (add_ofReal_ne_zero hz _)) (integrable_feynIntegrand p q hz hst)
    (tendsto_feynPrim p q hz hst tendsto_ofReal_inv_atBot (eventually_lt_atBot 0 |>.mono
      fun u hu => hu.ne))
    (tendsto_feynPrim p q hz hst tendsto_ofReal_inv_atTop (eventually_gt_atTop 0 |>.mono
      fun u hu => hu.ne')), sub_self]

/-- The common limit of `feynPrim` at `±∞`. -/
noncomputable def feynLimit (z : ℂ) (s t : ℝ) : ℂ :=
  ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ * betaPrim p q ((z + s) / ((z + s) - (z + t)))

/-- The right outer ray `τ = t + v(t-s)`, `v > 0`, with weight `c_{p,q} v^p (1+v)^q`
(`p` odd). -/
theorem ray_right (hz : 0 < z.im) (hst : s ≠ t) (hp : Odd p) :
    IntegrableOn (fun v : ℝ => ((rayDensity p q v : ℝ) : ℂ) *
        ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
        ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ = feynLimit p q z s t := by
  have hfun : (fun v : ℝ => ((rayDensity p q v : ℝ) : ℂ) *
      ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) =
      fun v => -feynIntegrand p q z s t (-v) := by
    funext v
    simp only [feynIntegrand, betaDensity, rayDensity]
    have e1 : (-v) * s + (1 - -v) * t = t + v * (t - s) := by ring
    rw [e1, hp.neg_pow, show 1 - -v = 1 + v by ring]
    push_cast
    ring
  have hint : Integrable (fun v => -feynIntegrand p q z s t (-v)) := by
    have := (integrable_feynIntegrand p q hz hst).comp_mul_right' (by norm_num : (-1 : ℝ) ≠ 0)
    simp only [mul_neg_one] at this
    exact this.neg
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun v => feynPrim p q z s t (-v))
      (-feynIntegrand p q z s t (-v)) v := by
    intro v _
    have h := (hasDerivAt_feynPrim p q (u := -v) (add_ofReal_ne_zero hz s)
      (add_ofReal_ne_zero hz t) (add_ofReal_ne_zero hz _)).scomp v (hasDerivAt_neg v)
    convert h using 1
    · rfl
    · rw [Complex.real_smul]
      push_cast
      ring
  have htend : Tendsto (fun v => feynPrim p q z s t (-v)) atTop (𝓝 (feynLimit p q z s t)) :=
    (tendsto_feynPrim p q hz hst tendsto_ofReal_inv_atBot (eventually_lt_atBot 0 |>.mono
      fun u hu => hu.ne)).comp tendsto_neg_atTop_atBot
  rw [hfun]
  refine ⟨hint.integrableOn, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn htend, neg_zero,
    feynPrim_zero, sub_zero]

/-- The left outer ray `τ = s + v(s-t)`, `v > 0`, with weight `c_{q,p} v^q (1+v)^p`
(`q` odd). -/
theorem ray_left (hz : 0 < z.im) (hst : s ≠ t) (hq : Odd q) :
    IntegrableOn (fun v : ℝ => ((rayDensity q p v : ℝ) : ℂ) *
        ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
        ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹ =
      ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ - feynLimit p q z s t := by
  have hfun : (fun v : ℝ => ((rayDensity q p v : ℝ) : ℂ) *
      ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) =
      fun v => -feynIntegrand p q z s t (1 + v) := by
    funext v
    simp only [feynIntegrand, betaDensity, rayDensity]
    have e1 : (1 + v) * s + (1 - (1 + v)) * t = s + v * (s - t) := by ring
    rw [e1, show 1 - (1 + v) = -v by ring, hq.neg_pow, betaConst_comm q p]
    push_cast
    ring
  have hint : Integrable (fun v => -feynIntegrand p q z s t (1 + v)) :=
    ((integrable_feynIntegrand p q hz hst).comp_add_left 1).neg
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun v => -feynPrim p q z s t (1 + v))
      (-feynIntegrand p q z s t (1 + v)) v := by
    intro v _
    have h := (hasDerivAt_feynPrim p q (u := 1 + v) (add_ofReal_ne_zero hz s)
      (add_ofReal_ne_zero hz t) (add_ofReal_ne_zero hz _)).scomp v
      ((hasDerivAt_id v).const_add 1)
    convert h.neg using 1
    · rfl
    · rw [Complex.real_smul]
      push_cast
      ring
  have htend : Tendsto (fun v => -feynPrim p q z s t (1 + v)) atTop
      (𝓝 (-feynLimit p q z s t)) :=
    ((tendsto_feynPrim p q hz hst tendsto_ofReal_inv_atTop (eventually_gt_atTop 0 |>.mono
      fun u hu => hu.ne')).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).neg
  rw [hfun]
  refine ⟨hint.integrableOn, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn htend, add_zero,
    feynPrim_one p q (add_ofReal_ne_zero hz s)]
  ring

/-- **Outer representation of a pair of atoms at an even corner.**  For `p, q` odd (so
`p+1, q+1` even), `s ≠ t` and `Im z > 0`:
`∫₀^∞ c v^p (1+v)^q (z + t + v(t-s))^{-N} dv + ∫₀^∞ c v^q (1+v)^p (z + s + v(s-t))^{-N} dv
  = (z+s)^{-(p+1)} (z+t)^{-(q+1)}`, `N = p+q+2`, with nonnegative weights. -/
theorem outer_param (hz : 0 < z.im) (hst : s ≠ t) (hp : Odd p) (hq : Odd q) :
    (∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) *
        ((z + ((t + v * (t - s) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) +
      (∫ v in Ioi (0 : ℝ), ((rayDensity q p v : ℝ) : ℂ) *
        ((z + ((s + v * (s - t) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹) =
      ((z + s) ^ (p + 1))⁻¹ * ((z + t) ^ (q + 1))⁻¹ := by
  rw [(ray_right p q hz hst hp).2, (ray_left p q hz hst hq).2]
  ring

end Atoms

/-! ## Mass bounds -/

section Bounds

variable (p q : ℕ) {z : ℂ}

/-- The `M_k`-weight `(1+|r|)^{-k}`. -/
noncomputable def weight (k : ℕ) (r : ℝ) : ℝ := ((1 + |r|) ^ k)⁻¹

theorem weight_nonneg (k : ℕ) (r : ℝ) : 0 ≤ weight k r := by
  unfold weight
  positivity

theorem continuous_weight (k : ℕ) : Continuous (weight k) := by
  unfold weight
  exact ((continuous_const.add continuous_abs).pow k).inv₀
    (fun t => (pow_pos (by positivity : (0 : ℝ) < 1 + |t|) k).ne')

/-- Real form of the Feynman parametrization. -/
theorem integral_betaDensity_real {a s t : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + (u * s + (1 - u) * t) ≠ 0) :
    ∫ u in (0 : ℝ)..1, betaDensity p q u * ((a + (u * s + (1 - u) * t)) ^ (p + q + 2))⁻¹ =
      ((a + s) ^ (p + 1))⁻¹ * ((a + t) ^ (q + 1))⁻¹ := by
  have hc := integral_feynIntegrand_of_ne p q (z := (a : ℂ)) (s := s) (t := t)
    (fun u hu => by exact_mod_cast h u hu)
  have key : ((∫ u in (0 : ℝ)..1, betaDensity p q u *
      ((a + (u * s + (1 - u) * t)) ^ (p + q + 2))⁻¹ : ℝ) : ℂ) =
      ((((a + s) ^ (p + 1))⁻¹ * ((a + t) ^ (q + 1))⁻¹ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    calc _ = ∫ u in (0 : ℝ)..1, feynIntegrand p q (a : ℂ) s t u := by
          congr 1
          funext u
          simp only [feynIntegrand]
          push_cast
          ring
      _ = _ := by
          rw [hc]
          push_cast
          ring
  exact_mod_cast key

theorem continuousOn_betaDensity_real {a s t : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + (u * s + (1 - u) * t) ≠ 0) :
    ContinuousOn (fun u : ℝ => betaDensity p q u * ((a + (u * s + (1 - u) * t)) ^ (p + q + 2))⁻¹)
      (Icc 0 1) := by
  have h1 : Continuous (betaDensity p q) := by unfold betaDensity; fun_prop
  have h2 : Continuous (fun u : ℝ => (a + (u * s + (1 - u) * t)) ^ (p + q + 2)) := by fun_prop
  exact h1.continuousOn.mul (h2.continuousOn.inv₀ (fun u hu => pow_ne_zero _ (h u hu)))

/-- Feynman bound with weights on the Feynman region (`p, q` odd):
`∫₀¹ c u^p (1-u)^q |z + τ_u|^{-N} du ≤ 4^N κ^N (1+|s|)^{-(p+1)} (1+|t|)^{-(q+1)}`. -/
theorem feynman_norm_integral_le (hz : 0 < z.im) (hp : Odd p) (hq : Odd q) {s t : ℝ}
    (hst : (s, t) ∈ feynmanRegion) :
    ∫ u in (0 : ℝ)..1, betaDensity p q u * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ (p + q + 2))⁻¹‖
      ≤ 4 ^ (p + q + 2) * kappa z ^ (p + q + 2) * (weight (p + 1) s * weight (q + 1) t) := by
  have hk := kappa_pos hz
  have hN : Even (p + q + 2) := by
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b + 2, by omega⟩
  have hp1 : Even (p + 1) := hp.add_one
  have hq1 : Even (q + 1) := hq.add_one
  obtain ⟨a, ha_ne, ha_abs, ha_s, ha_t⟩ : ∃ a : ℝ, (∀ u ∈ Icc (0 : ℝ) 1,
      a + (u * s + (1 - u) * t) ≠ 0) ∧ (∀ τ : ℝ, |a + τ| ≤ 2 * (1 + |τ|)) ∧
      1 + |s| ≤ 2 * |a + s| ∧ 1 + |t| ≤ 2 * |a + t| := by
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · refine ⟨2, fun u hu => ?_, fun τ => ?_, ?_, ?_⟩
      · have := hu.1; have := hu.2
        have : -1 ≤ u * s + (1 - u) * t := by nlinarith
        linarith
      · have := abs_add_le (2 : ℝ) τ
        rw [abs_two] at this; linarith [abs_nonneg τ]
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + s)]
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + t)]
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
    · refine ⟨-2, fun u hu => ?_, fun τ => ?_, ?_, ?_⟩
      · have := hu.1; have := hu.2
        have : u * s + (1 - u) * t ≤ 1 := by nlinarith
        linarith
      · have := abs_add_le (-2 : ℝ) τ
        rw [abs_neg, abs_two] at this; linarith [abs_nonneg τ]
      · rw [abs_of_nonpos (by linarith : -2 + s ≤ 0)]
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      · rw [abs_of_nonpos (by linarith : -2 + t ≤ 0)]
        rcases le_or_gt 0 t with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
  set N := p + q + 2 with hNdef
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, betaDensity p q u * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ N)⁻¹‖
      ≤ 2 ^ N * kappa z ^ N * (betaDensity p q u * ((a + (u * s + (1 - u) * t)) ^ N)⁻¹) := by
    intro u hu
    set τ := u * s + (1 - u) * t
    have h6 := betaDensity_nonneg p q hu
    have hb := norm_inv_pow_le_kappa hz N τ
    have hat : 0 < |a + τ| := abs_pos.2 (ha_ne u hu)
    have h1 : ((1 + |τ|) ^ N)⁻¹ ≤ 2 ^ N * ((a + τ) ^ N)⁻¹ := by
      rw [← hN.pow_abs (a + τ)]
      have hle : |a + τ| ^ N ≤ 2 ^ N * (1 + |τ|) ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha_abs τ) N
      have hp0 : 0 < 1 + |τ| := by positivity
      calc ((1 + |τ|) ^ N)⁻¹ = 2 ^ N * (2 ^ N * (1 + |τ|) ^ N)⁻¹ := by field_simp
        _ ≤ 2 ^ N * (|a + τ| ^ N)⁻¹ := by gcongr
    calc betaDensity p q u * ‖((z + (τ : ℂ)) ^ N)⁻¹‖
        ≤ betaDensity p q u * (kappa z ^ N * (2 ^ N * ((a + τ) ^ N)⁻¹)) := by
          gcongr
          exact hb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = _ := by ring
  have hcf : Continuous (fun u : ℝ =>
      betaDensity p q u * ‖((z + ((u * s + (1 - u) * t : ℝ) : ℂ)) ^ N)⁻¹‖) := by
    refine (by unfold betaDensity; fun_prop : Continuous (betaDensity p q)).mul (Continuous.norm ?_)
    refine Continuous.inv₀ ((continuous_const.add (Complex.continuous_ofReal.comp
      (by fun_prop))).pow N) (fun u => pow_ne_zero _ (add_ofReal_ne_zero hz _))
  have hcg : ContinuousOn (fun u : ℝ =>
      2 ^ N * kappa z ^ N * (betaDensity p q u * ((a + (u * s + (1 - u) * t)) ^ N)⁻¹))
      (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_betaDensity_real p q ha_ne)
  refine (intervalIntegral.integral_mono_on zero_le_one (hcf.intervalIntegrable _ _)
    (hcg.intervalIntegrable_of_Icc zero_le_one) hpt).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_betaDensity_real p q ha_ne]
  have hw : ∀ (k : ℕ), Even k → ∀ r : ℝ, 1 + |r| ≤ 2 * |a + r| →
      ((a + r) ^ k)⁻¹ ≤ 2 ^ k * weight k r := by
    intro k hk r hr
    unfold weight
    have hpos : 0 < |a + r| := by
      have := abs_nonneg r
      linarith
    rw [← hk.pow_abs]
    have hle : (1 + |r|) ^ k ≤ 2 ^ k * |a + r| ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hr k
    have hp0 : 0 < 1 + |r| := by positivity
    calc (|a + r| ^ k)⁻¹ = 2 ^ k * (2 ^ k * |a + r| ^ k)⁻¹ := by field_simp
      _ ≤ 2 ^ k * ((1 + |r|) ^ k)⁻¹ := by gcongr
  have h1 := hw (p + 1) hp1 s ha_s
  have h2 := hw (q + 1) hq1 t ha_t
  have hsq : 0 ≤ ((a + s) ^ (p + 1))⁻¹ := by rw [← hp1.pow_abs]; positivity
  have hk4 : 0 ≤ 2 ^ N * kappa z ^ N := by positivity
  calc 2 ^ N * kappa z ^ N * (((a + s) ^ (p + 1))⁻¹ * ((a + t) ^ (q + 1))⁻¹)
      ≤ 2 ^ N * kappa z ^ N * ((2 ^ (p + 1) * weight (p + 1) s) * (2 ^ (q + 1) * weight (q + 1) t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by rw [← hq1.pow_abs]; positivity)
          (by have := weight_nonneg (p + 1) s; positivity)) hk4
    _ = _ := by
        rw [hNdef, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring

/-- `∫₀^∞ v^p (P + vR)^{-(p+2)} dv = 1/((p+1) P R^{p+1})` for `P, R > 0`. -/
theorem outer_aux_integral {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    IntegrableOn (fun v : ℝ => v ^ p * ((P + v * R) ^ (p + 2))⁻¹) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), v ^ p * ((P + v * R) ^ (p + 2))⁻¹ = ((p + 1) * P * R ^ (p + 1))⁻¹ := by
  set G : ℝ → ℝ := fun v => (v / (P + v * R)) ^ (p + 1) / ((p + 1) * P) with hG
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt G (v ^ p * ((P + v * R) ^ (p + 2))⁻¹) v := by
    intro v hv
    have hv0 : (0 : ℝ) ≤ v := hv
    have hX : P + v * R ≠ 0 := by positivity
    have h := (((hasDerivAt_id v).div (((hasDerivAt_id v).mul_const R).const_add P) hX).pow
      (p + 1)).div_const ((p + 1) * P)
    convert h using 1
    · rfl
    · simp only [id, Pi.div_apply]
      rw [Nat.add_sub_cancel]
      push_cast
      simp only [div_pow]
      field_simp
      ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v ^ p * ((P + v * R) ^ (p + 2))⁻¹ := by
    intro v hv
    have : (0 : ℝ) < v := hv
    positivity
  have hlim : Tendsto G atTop (𝓝 ((R⁻¹) ^ (p + 1) / ((p + 1) * P))) := by
    have h1 : Tendsto (fun v : ℝ => P / v + R) atTop (𝓝 (0 + R)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add_const R
    rw [zero_add] at h1
    have h2 := ((h1.inv₀ hR.ne').pow (p + 1)).div_const ((p + 1) * P)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv
    simp only [hG]
    congr 2
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp only [hG]
  field_simp
  rw [zero_div, zero_pow (Nat.succ_ne_zero p), sub_zero, one_div, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hR.ne')]

theorem continuous_norm_inv_pow (hz : 0 < z.im) (N : ℕ) (c e : ℝ) :
    Continuous (fun v : ℝ => ‖((z + ((c + v * e : ℝ) : ℂ)) ^ N)⁻¹‖) :=
  (((continuous_const.add (Complex.continuous_ofReal.comp (by fun_prop))).pow N).inv₀
    (fun v => pow_ne_zero _ (add_ofReal_ne_zero hz _))).norm

/-- Outer-ray bound with weights: for atoms on opposite sides of `[-1,1]`,
`∫₀^∞ c v^p (1+v)^q |z + b + v(b-a)|^{-N} dv ≤ c 2^N κ^N (1+|a|)^{-(p+1)} (1+|b|)^{-(q+1)}`. -/
theorem outer_norm_integral_le (hz : 0 < z.im) {a b : ℝ}
    (h : (a < -1 ∧ 1 < b) ∨ (1 < a ∧ b < -1)) :
    IntegrableOn (fun v : ℝ => rayDensity p q v *
        ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹‖) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), rayDensity p q v * ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ (p + q + 2))⁻¹‖
      ≤ betaConst p q * 2 ^ (p + q + 2) * kappa z ^ (p + q + 2) *
        (weight (p + 1) a * weight (q + 1) b) := by
  have hb1 : 1 ≤ |b| ∧ 1 ≤ |a| := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos (by linarith : 0 < b), abs_of_neg (by linarith : a < 0)]
      constructor <;> linarith
    · rw [abs_of_neg (by linarith : b < 0), abs_of_pos (by linarith : 0 < a)]
      constructor <;> linarith
  set P := |b| with hPdef
  set R := |b| + |a| with hRdef
  have hP : 0 < P := by linarith
  have hR : 0 < R := by linarith
  have hk := kappa_pos hz
  have hc := betaConst_pos p q
  set N := p + q + 2 with hN
  obtain ⟨hI, hE⟩ := outer_aux_integral p hP hR
  set C : ℝ := betaConst p q * kappa z ^ N * (P ^ q)⁻¹ with hC
  have hpt : ∀ v ∈ Ioi (0 : ℝ), rayDensity p q v * ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ N)⁻¹‖ ≤
      C * (v ^ p * ((P + v * R) ^ (p + 2))⁻¹) := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have hbd := norm_inv_pow_le_kappa hz N (b + v * (b - a))
    rw [abs_affine_of h hv0.le] at hbd
    set X := |b| + v * (|b| + |a|) with hX
    have hX0 : 0 < X := by positivity
    have h1 : ((1 + X) ^ N)⁻¹ ≤ (X ^ N)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hX0.le (by linarith) N)
    have h2 : (1 + v) ^ q * (X ^ N)⁻¹ ≤ (P ^ q)⁻¹ * (X ^ (p + 2))⁻¹ := by
      have hq : ((1 + v) * P) ^ q ≤ X ^ q :=
        pow_le_pow_left₀ (by positivity) (by rw [hX]; nlinarith [abs_nonneg a]) q
      rw [mul_pow] at hq
      have hq' : (1 + v) ^ q ≤ X ^ q / P ^ q := by
        rw [le_div_iff₀ (by positivity)]
        exact hq
      calc (1 + v) ^ q * (X ^ N)⁻¹ ≤ X ^ q / P ^ q * (X ^ N)⁻¹ := by gcongr
        _ = (P ^ q)⁻¹ * (X ^ (p + 2))⁻¹ := by
          rw [hN, show p + q + 2 = (p + 2) + q by ring, pow_add]
          field_simp
    have hr : rayDensity p q v * ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ N)⁻¹‖ ≤
        rayDensity p q v * (kappa z ^ N * (X ^ N)⁻¹) :=
      mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
        (rayDensity_nonneg p q hv0.le)
    refine hr.trans ?_
    simp only [rayDensity, hC]
    calc betaConst p q * v ^ p * (1 + v) ^ q * (kappa z ^ N * (X ^ N)⁻¹)
        = betaConst p q * kappa z ^ N * v ^ p * ((1 + v) ^ q * (X ^ N)⁻¹) := by ring
      _ ≤ betaConst p q * kappa z ^ N * v ^ p * ((P ^ q)⁻¹ * (X ^ (p + 2))⁻¹) := by gcongr
      _ = _ := by ring
  have hmeas : Continuous (fun v : ℝ => rayDensity p q v *
      ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ N)⁻¹‖) :=
    (by unfold rayDensity; fun_prop : Continuous (rayDensity p q)).mul
      (continuous_norm_inv_pow hz N b (b - a))
  have hInt : IntegrableOn (fun v : ℝ => rayDensity p q v *
      ‖((z + ((b + v * (b - a) : ℝ) : ℂ)) ^ N)⁻¹‖) (Ioi 0) := by
    refine Integrable.mono' (hI.const_mul C) hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_))
    have hv0 : (0 : ℝ) < v := hv
    rw [Real.norm_of_nonneg (mul_nonneg (rayDensity_nonneg p q hv0.le) (norm_nonneg _))]
    exact hpt v hv
  refine ⟨hInt, ?_⟩
  refine (setIntegral_mono_on hInt (hI.const_mul C) measurableSet_Ioi hpt).trans ?_
  rw [integral_const_mul, hE]
  -- arithmetic
  have hwa : ((2 * R) ^ (p + 1))⁻¹ ≤ weight (p + 1) a :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by rw [hRdef]; linarith) _)
  have hwb : ((2 * P) ^ (q + 1))⁻¹ ≤ weight (q + 1) b :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by rw [hPdef]; linarith) _)
  have hfac : ((p + 1) * P * R ^ (p + 1))⁻¹ ≤ (P * R ^ (p + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    have : (1 : ℝ) ≤ p + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [show 0 < P * R ^ (p + 1) by positivity]
  have e : 2 ^ N * (((2 * R) ^ (p + 1))⁻¹ * ((2 * P) ^ (q + 1))⁻¹) =
      (P ^ q)⁻¹ * (P * R ^ (p + 1))⁻¹ := by
    rw [hN, show p + q + 2 = (p + 1) + (q + 1) by ring, pow_add, mul_pow, mul_pow, pow_succ P q]
    field_simp
  calc C * ((p + 1) * P * R ^ (p + 1))⁻¹
      ≤ C * (P * R ^ (p + 1))⁻¹ := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = betaConst p q * kappa z ^ N * (2 ^ N * (((2 * R) ^ (p + 1))⁻¹ * ((2 * P) ^ (q + 1))⁻¹)) := by
        rw [e, hC]; ring
    _ ≤ betaConst p q * kappa z ^ N * (2 ^ N * (weight (p + 1) a * weight (q + 1) b)) := by
        gcongr
        exact weight_nonneg _ _
    _ = _ := by ring

end Bounds

/-! ## Measure level: the hybrid Feynman/outer measure at `(p+1, q+1)` -/

section Hybrid

variable (p q : ℕ) {z : ℂ}

/-- The Beta weight `c_{p,q} u^p (1-u)^q du` on `(0,1]`. -/
noncomputable def betaMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
    (fun u => (((betaDensity p q u).toNNReal : NNReal) : ENNReal))

theorem continuous_betaDensity : Continuous (betaDensity p q) := by
  unfold betaDensity
  fun_prop

theorem continuous_rayDensity : Continuous (rayDensity p q) := by
  unfold rayDensity
  fun_prop

instance : IsFiniteMeasure (betaMeasure p q) := by
  have hi : IntegrableOn (betaDensity p q) (Ioc 0 1) :=
    ((continuous_betaDensity p q).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem measurable_betaDensity_toNNReal : Measurable (fun u => (betaDensity p q u).toNNReal) :=
  (continuous_betaDensity p q).measurable.real_toNNReal

theorem integral_betaMeasure (g : ℝ → ℂ) :
    ∫ u, g u ∂betaMeasure p q = ∫ u in (0 : ℝ)..1, ((betaDensity p q u : ℝ) : ℂ) * g u := by
  rw [betaMeasure, integral_withDensity_eq_integral_smul (measurable_betaDensity_toNNReal p q),
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  have h0 := betaDensity_nonneg p q (Ioc_subset_Icc_self hu)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

theorem integral_betaMeasure_real (g : ℝ → ℝ) :
    ∫ u, g u ∂betaMeasure p q = ∫ u in (0 : ℝ)..1, betaDensity p q u * g u := by
  rw [betaMeasure, integral_withDensity_eq_integral_smul (measurable_betaDensity_toNNReal p q),
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  have h0 := betaDensity_nonneg p q (Ioc_subset_Icc_self hu)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]

/-- The ray weight `c_{p,q} v^p (1+v)^q dv` on `(0,∞)` (an infinite measure). -/
noncomputable def rayMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun v => (((rayDensity p q v).toNNReal : NNReal) : ENNReal))

instance : SFinite (rayMeasure p q) := by
  unfold rayMeasure
  infer_instance

theorem measurable_rayDensity_toNNReal : Measurable (fun v => (rayDensity p q v).toNNReal) :=
  (continuous_rayDensity p q).measurable.real_toNNReal

theorem integral_rayMeasure (g : ℝ → ℂ) :
    ∫ v, g v ∂rayMeasure p q = ∫ v in Ioi (0 : ℝ), ((rayDensity p q v : ℝ) : ℂ) * g v := by
  rw [rayMeasure, integral_withDensity_eq_integral_smul (measurable_rayDensity_toNNReal p q)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have h0 := rayDensity_nonneg p q (le_of_lt hv)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

theorem integral_rayMeasure_real (g : ℝ → ℝ) :
    ∫ v, g v ∂rayMeasure p q = ∫ v in Ioi (0 : ℝ), rayDensity p q v * g v := by
  rw [rayMeasure, integral_withDensity_eq_integral_smul (measurable_rayDensity_toNNReal p q)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have h0 := rayDensity_nonneg p q (le_of_lt hv)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, smul_eq_mul]

theorem integrable_rayMeasure_of {g : ℝ → ℂ}
    (h : IntegrableOn (fun v => ((rayDensity p q v : ℝ) : ℂ) * g v) (Ioi 0)) :
    Integrable g (rayMeasure p q) := by
  rw [rayMeasure, integrable_withDensity_iff_integrable_smul (measurable_rayDensity_toNNReal p q)]
  refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
  have h0 := rayDensity_nonneg p q (le_of_lt hv)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h0, Complex.real_smul]

theorem continuous_inv_pow_add (hz : 0 < z.im) (N : ℕ) :
    Continuous (fun τ : ℝ => ((z + (τ : ℂ)) ^ N)⁻¹) := by
  have := continuous_inv_pow hz N
  simpa [inv_pow] using this

theorem map_prod_piece_pow (hz : 0 < z.im) (N : ℕ) {m : Measure (ℝ × ℝ)} [SFinite m]
    {ρ : Measure ℝ} [SFinite ρ] {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ)
    (hi : ∀ᵐ x ∂m, Integrable (fun v => ((z + (φ (x, v) : ℂ)) ^ N)⁻¹) ρ)
    (hK : Integrable (fun x => ∫ v, ‖((z + (φ (x, v) : ℂ)) ^ N)⁻¹‖ ∂ρ) m) :
    Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ N)⁻¹) ((m.prod ρ).map φ) ∧
    ∫ τ, ((z + (τ : ℂ)) ^ N)⁻¹ ∂((m.prod ρ).map φ) =
      ∫ x, ∫ v, ((z + (φ (x, v) : ℂ)) ^ N)⁻¹ ∂ρ ∂m ∧
    Integrable (fun x => ∫ v, ((z + (φ (x, v) : ℂ)) ^ N)⁻¹ ∂ρ) m := by
  have hcF := continuous_inv_pow_add hz N
  have hF : Integrable (fun x => ((z + (φ x : ℂ)) ^ N)⁻¹) (m.prod ρ) :=
    (integrable_prod_iff (f := fun x => ((z + (φ x : ℂ)) ^ N)⁻¹)
      (hcF.comp hφ).aestronglyMeasurable).2 ⟨hi, hK⟩
  refine ⟨(integrable_map_measure hcF.aestronglyMeasurable hφ.measurable.aemeasurable).2 hF,
    ?_, hF.integral_prod_left⟩
  rw [integral_map hφ.measurable.aemeasurable hcF.aestronglyMeasurable, integral_prod _ hF]

theorem integrable_norm_integral_of_weight (hz : 0 < z.im) (N k l : ℕ) {μ₁ μ₂ : Measure ℝ}
    [SFinite μ₁] [SFinite μ₂] (h₁ : Integrable (weight k) μ₁) (h₂ : Integrable (weight l) μ₂)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {ρ : Measure ℝ} [SFinite ρ]
    {φ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Continuous φ) (C : ℝ)
    (hb : ∀ x ∈ S, ∫ v, ‖((z + (φ (x, v) : ℂ)) ^ N)⁻¹‖ ∂ρ ≤ C * (weight k x.1 * weight l x.2)) :
    Integrable (fun x => ∫ v, ‖((z + (φ (x, v) : ℂ)) ^ N)⁻¹‖ ∂ρ) ((μ₁.prod μ₂).restrict S) := by
  have hm : AEStronglyMeasurable (fun x : (ℝ × ℝ) × ℝ => ‖((z + (φ x : ℂ)) ^ N)⁻¹‖)
      (((μ₁.prod μ₂).restrict S).prod ρ) :=
    ((continuous_inv_pow_add hz N).comp hφ).norm.aestronglyMeasurable
  refine Integrable.mono' (((h₁.mul_prod h₂).const_mul C).restrict (s := S))
    hm.integral_prod_right' ?_
  refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb x hx

/-- **The hybrid representing measure at `(p+1, q+1)`.**  The Feynman measure (Beta weight
`c u^p (1-u)^q du`) of `μ₁ ⊗ μ₂` restricted to the Feynman region, plus the two outer measures
(ray weights `c v^p (1+v)^q dv` along `t + v(t-s)` and `c v^q (1+v)^p dv` along `s + v(s-t)`)
of `μ₁ ⊗ μ₂` restricted to `{s < -1, t > 1} ∪ {s > 1, t < -1}`. -/
noncomputable def evenHybridMeasure (μ₁ μ₂ : Measure ℝ) : Measure ℝ :=
  (((μ₁.prod μ₂).restrict feynmanRegion).prod (betaMeasure p q)).map feynmanMap +
  (((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod (rayMeasure p q)).map outerMapRight +
  (((μ₁.prod μ₂).restrict feynmanRegionᶜ).prod (rayMeasure q p)).map outerMapLeft

theorem integrable_inv_pow_of_weight (hz : 0 < z.im) (k : ℕ) {μ : Measure ℝ}
    (h : Integrable (weight k) μ) : Integrable (fun s : ℝ => ((z + (s : ℂ)) ^ k)⁻¹) μ :=
  Integrable.mono' (h.const_mul (kappa z ^ k)) (continuous_inv_pow_add hz k).aestronglyMeasurable
    (Eventually.of_forall fun s => norm_inv_pow_le_kappa hz k s)

/-- **Product theorem at the even corner `(p+1, q+1)`** (`p, q` odd).  Let `μ₁, μ₂` be positive
s-finite Borel measures on `ℝ` with `∫ (1+|t|)^{-(p+1)} dμ₁ < ∞` and
`∫ (1+|t|)^{-(q+1)} dμ₂ < ∞`.  For `Im z > 0`, `(z+τ)^{-(p+q+2)}` is integrable for the positive
measure `ν = evenHybridMeasure p q μ₁ μ₂`, and `C_{p+1}[μ₁](z) C_{q+1}[μ₂](z) = C_{p+q+2}[ν](z)`. -/
theorem cauchyTransform_mul_evenHybrid (hp : Odd p) (hq : Odd q) (μ₁ μ₂ : Measure ℝ)
    [SFinite μ₁] [SFinite μ₂] (h₁ : Integrable (weight (p + 1)) μ₁)
    (h₂ : Integrable (weight (q + 1)) μ₂) (hz : 0 < z.im) :
    Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ (p + q + 2))⁻¹) (evenHybridMeasure p q μ₁ μ₂) ∧
    cauchyTransform (p + 1) μ₁ z * cauchyTransform (q + 1) μ₂ z =
      cauchyTransform (p + q + 2) (evenHybridMeasure p q μ₁ μ₂) z := by
  have hSc : MeasurableSet feynmanRegionᶜ := measurableSet_feynmanRegion.compl
  -- Feynman piece
  obtain ⟨iF, eF, -⟩ := map_prod_piece_pow hz (p + q + 2)
    (m := (μ₁.prod μ₂).restrict feynmanRegion) (ρ := betaMeasure p q) continuous_feynmanMap
    (Eventually.of_forall fun x => Integrable.of_bound
      ((continuous_inv_pow_add hz _).comp (continuous_feynmanMap.comp
        (by fun_prop : Continuous fun v : ℝ => (x, v)))).aestronglyMeasurable
        (z.im ^ (p + q + 2))⁻¹ (Eventually.of_forall fun v => norm_inv_pow_le hz _ _))
    (integrable_norm_integral_of_weight hz (p + q + 2) (p + 1) (q + 1) h₁ h₂
      measurableSet_feynmanRegion continuous_feynmanMap
      (4 ^ (p + q + 2) * kappa z ^ (p + q + 2)) (fun x hx => by
        rw [integral_betaMeasure_real]
        exact feynman_norm_integral_le p q hz hp hq (s := x.1) (t := x.2) hx))
  -- right outer piece
  obtain ⟨iR, eR, iR'⟩ := map_prod_piece_pow hz (p + q + 2)
    (m := (μ₁.prod μ₂).restrict feynmanRegionᶜ) (ρ := rayMeasure p q) continuous_outerMapRight
    ((ae_restrict_iff' hSc).2 (Eventually.of_forall fun x hx =>
      integrable_rayMeasure_of p q
        (ray_right p q hz (ne_of_mem_compl_feynmanRegion hx) hp).1))
    (integrable_norm_integral_of_weight hz (p + q + 2) (p + 1) (q + 1) h₁ h₂ hSc
      continuous_outerMapRight (betaConst p q * 2 ^ (p + q + 2) * kappa z ^ (p + q + 2))
      (fun x hx => by
        rw [integral_rayMeasure_real]
        exact (outer_norm_integral_le p q hz (a := x.1) (b := x.2)
          (mem_compl_feynmanRegion hx)).2))
  -- left outer piece
  obtain ⟨iL, eL, iL'⟩ := map_prod_piece_pow hz (p + q + 2)
    (m := (μ₁.prod μ₂).restrict feynmanRegionᶜ) (ρ := rayMeasure q p) continuous_outerMapLeft
    ((ae_restrict_iff' hSc).2 (Eventually.of_forall fun x hx =>
      integrable_rayMeasure_of q p
        (ray_left p q hz (ne_of_mem_compl_feynmanRegion hx) hq).1))
    (integrable_norm_integral_of_weight hz (p + q + 2) (p + 1) (q + 1) h₁ h₂ hSc
      continuous_outerMapLeft (betaConst q p * 2 ^ (q + p + 2) * kappa z ^ (q + p + 2))
      (fun x hx => by
        rw [integral_rayMeasure_real]
        have := (outer_norm_integral_le q p hz (a := x.2) (b := x.1)
          (by rcases mem_compl_feynmanRegion hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩)).2
        rw [show q + p + 2 = p + q + 2 by ring, mul_comm (weight (q + 1) x.2)] at this
        rw [show q + p + 2 = p + q + 2 by ring]
        exact this))
  refine ⟨(iF.add_measure iR).add_measure iL, ?_⟩
  have hG := (integrable_inv_pow_of_weight hz (p + 1) h₁).mul_prod
    (integrable_inv_pow_of_weight hz (q + 1) h₂)
  unfold cauchyTransform evenHybridMeasure
  rw [integral_add_measure (iF.add_measure iR) iL, integral_add_measure iF iR, eF, eR, eL,
    add_assoc, ← integral_add iR' iL']
  have hinF : ∀ x : ℝ × ℝ, ∫ v, ((z + (feynmanMap (x, v) : ℂ)) ^ (p + q + 2))⁻¹ ∂betaMeasure p q =
      ((z + (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z + (x.2 : ℂ)) ^ (q + 1))⁻¹ := by
    intro x
    rw [integral_betaMeasure]
    exact integral_feynIntegrand p q hz x.1 x.2
  simp_rw [hinF]
  have hO : ∫ x in feynmanRegionᶜ, ((∫ v, ((z + (outerMapRight (x, v) : ℂ)) ^ (p + q + 2))⁻¹
      ∂rayMeasure p q) + ∫ v, ((z + (outerMapLeft (x, v) : ℂ)) ^ (p + q + 2))⁻¹ ∂rayMeasure q p)
      ∂(μ₁.prod μ₂) =
      ∫ x in feynmanRegionᶜ, ((z + (x.1 : ℂ)) ^ (p + 1))⁻¹ * ((z + (x.2 : ℂ)) ^ (q + 1))⁻¹
        ∂(μ₁.prod μ₂) := by
    refine setIntegral_congr_fun hSc (fun x hx => ?_)
    rw [integral_rayMeasure, integral_rayMeasure]
    simp only [outerMapRight, outerMapLeft]
    exact outer_param p q hz (s := x.1) (t := x.2) (ne_of_mem_compl_feynmanRegion hx) hp hq
  rw [hO, integral_add_compl measurableSet_feynmanRegion hG]
  exact (integral_prod_mul (fun s : ℝ => ((z + (s : ℂ)) ^ (p + 1))⁻¹)
    (fun t : ℝ => ((z + (t : ℂ)) ^ (q + 1))⁻¹)).symm

/-- The hybrid measure lies in `M⁺_{p+q+2}`. -/
theorem evenHybridMeasure_integrable_weight (hp : Odd p) (hq : Odd q) (μ₁ μ₂ : Measure ℝ)
    [SFinite μ₁] [SFinite μ₂] (h₁ : Integrable (weight (p + 1)) μ₁)
    (h₂ : Integrable (weight (q + 1)) μ₂) :
    Integrable (weight (p + q + 2)) (evenHybridMeasure p q μ₁ μ₂) := by
  have hI := (cauchyTransform_mul_evenHybrid p q hp hq μ₁ μ₂ h₁ h₂
    (z := Complex.I) (by simp)).1
  refine Integrable.mono' hI.norm (continuous_weight _).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  have hn : ‖Complex.I + (τ : ℂ)‖ ≤ 1 + |τ| :=
    (norm_add_le _ _).trans (by simp)
  have hpos : 0 < ‖Complex.I + (τ : ℂ)‖ := by
    have := im_le_norm_add_ofReal (z := Complex.I) τ
    simp at this
    linarith
  rw [Real.norm_of_nonneg (weight_nonneg _ _), weight, norm_inv, norm_pow]
  exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hn _)

/-- Measures in `M⁺_k` are locally finite (hence σ-finite). -/
theorem isLocallyFiniteMeasure_of_integrable_weight {k : ℕ} {μ : Measure ℝ}
    (h : Integrable (weight k) μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  have hfin : ∫⁻ y, ENNReal.ofReal (weight k y) ∂μ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (weight_nonneg k))).1 h.2
  set c : ℝ := (2 + |x|) ^ k
  calc μ (Icc (x - 1) (x + 1)) = ∫⁻ _ in Icc (x - 1) (x + 1), 1 ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ y in Icc (x - 1) (x + 1), ENNReal.ofReal c * ENNReal.ofReal (weight k y) ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc (fun y hy => ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.one_le_ofReal.2 ?_
        have hy' : |y| ≤ 1 + |x| := by
          have := hy.1; have := hy.2
          have := le_abs_self x; have := neg_abs_le x
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hp : 0 < (1 + |y|) ^ k := by positivity
        unfold weight
        rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
    _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (weight k y) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (weight k y) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Positive answer at every even corner `(2k, 2l)`, `k, l ≥ 1`.**  For all positive Borel
measures `μ₁, μ₂` on `ℝ` with `∫ (1+|t|)^{-2k} dμ₁ < ∞` and `∫ (1+|t|)^{-2l} dμ₂ < ∞` there is a
positive Borel measure `ν` with `∫ (1+|τ|)^{-(2k+2l)} dν < ∞` such that
`C_{2k}[μ₁](z) C_{2l}[μ₂](z) = C_{2k+2l}[ν](z)` for every `z` with `Im z > 0` (all integrals
absolutely convergent).  One may take `ν = evenHybridMeasure (2k-1) (2l-1) μ₁ μ₂`. -/
theorem exists_cauchyTransform_even_mul_even_eq (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (μ₁ μ₂ : Measure ℝ) (h₁ : Integrable (weight (2 * k)) μ₁)
    (h₂ : Integrable (weight (2 * l)) μ₂) :
    ∃ ν : Measure ℝ, Integrable (weight (2 * k + 2 * l)) ν ∧
      ∀ z : ℂ, 0 < z.im → Integrable (fun τ : ℝ => ((z + (τ : ℂ)) ^ (2 * k + 2 * l))⁻¹) ν ∧
        cauchyTransform (2 * k) μ₁ z * cauchyTransform (2 * l) μ₂ z =
          cauchyTransform (2 * k + 2 * l) ν z := by
  have := isLocallyFiniteMeasure_of_integrable_weight h₁
  have := isLocallyFiniteMeasure_of_integrable_weight h₂
  obtain ⟨p, hp⟩ : ∃ p, 2 * k = p + 1 := ⟨2 * k - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 * l = q + 1 := ⟨2 * l - 1, by omega⟩
  have hpo : Odd p := ⟨k - 1, by omega⟩
  have hqo : Odd q := ⟨l - 1, by omega⟩
  have e : 2 * k + 2 * l = p + q + 2 := by omega
  rw [e, hp, hq]
  rw [hp] at h₁
  rw [hq] at h₂
  exact ⟨evenHybridMeasure p q μ₁ μ₂, evenHybridMeasure_integrable_weight p q hpo hqo μ₁ μ₂ h₁ h₂,
    fun z hz => cauchyTransform_mul_evenHybrid p q hpo hqo μ₁ μ₂ h₁ h₂ hz⟩

end Hybrid

end OperatorTheoryNotes.CauchyProductAllEvenCorners
