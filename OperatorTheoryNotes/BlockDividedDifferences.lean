import Mathlib

/-!
# Upper-triangular block operators: Cayley and inverse-generator divided differences

Algebraic identities behind the `2 × 2` block operator `A_K = [[A₁, K], [0, A₂]]` and its Cayley
transform and inverse. The Hilbert-space questions on power-boundedness of Cayley transforms and
on inverse generators were answered negatively by Lorist, Meyries and Veraar
(arXiv:2608.06272); this module records only exact algebra:

* `cayley_divided_difference_cancel`: `(λ+1)(μ+1)(V(λ) − V(μ)) = 2(λ − μ)`;
* `inv_divided_difference_cancel`, `inverse_schur_scalar_collapse`;
* `geom_telescope`: `(∑ a^{n−1−m} b^m)(a − b) = aⁿ − bⁿ`;
* `UT.npow_a`, `UT.npow_k`, `UT.npow_d`: powers of upper-triangular block matrices over any semiring;
* `cayley_schur_symbol`: the divided-difference symbol of `V(λ)ⁿ`.
-/

namespace OperatorTheoryNotes
namespace BlockDividedDifferences

open Finset

/-! ## Scalar Cayley divided-difference cancellations -/

/-- Cayley transform `V(z) = (z-1)/(z+1)`. -/
noncomputable def cayley {K : Type*} [Field K] (z : K) : K := (z - 1) / (z + 1)

/-- EXACT Cayley divided-difference cancellation:
`(λ+1)(μ+1)(V(λ) − V(μ)) = 2(λ − μ)`.  This is what turns the `V(A_K)ⁿ`
off-diagonal block into a pure divided difference with denominator `λ−μ`. -/
theorem cayley_divided_difference_cancel {K : Type*} [Field K]
    (lam mu : K) (h1 : lam + 1 ≠ 0) (h2 : mu + 1 ≠ 0) :
    (lam + 1) * (mu + 1) * (cayley lam - cayley mu) = 2 * (lam - mu) := by
  unfold cayley
  field_simp
  ring

/-- EXACT inverse divided-difference cancellation: `λμ(1/λ − 1/μ) = −(λ − μ)`. -/
theorem inv_divided_difference_cancel {K : Type*} [Field K]
    (lam mu : K) (h1 : lam ≠ 0) (h2 : mu ≠ 0) :
    lam * mu * (lam⁻¹ - mu⁻¹) = -(lam - mu) := by
  field_simp
  ring

/-- The inverse-generator Schur factor collapses with the OLD denominator `λ−μ`:
the coupling factor `−(λμ)⁻¹` of `A_K⁻¹ = [[A₁⁻¹, −A₁⁻¹KA₂⁻¹],[0,A₂⁻¹]]` exactly
cancels the inner divided-difference denominator `(1/λ − 1/μ)`. -/
theorem inverse_schur_scalar_collapse {K : Type*} [Field K]
    (lam mu : K) (h1 : lam ≠ 0) (h2 : mu ≠ 0) (hlm : lam ≠ mu) :
    (-(lam * mu)⁻¹) * (lam⁻¹ - mu⁻¹)⁻¹ = (lam - mu)⁻¹ := by
  have hsub : lam - mu ≠ 0 := sub_ne_zero.mpr hlm
  have hms : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
  rw [inv_sub_inv h1 h2]
  field_simp
  ring

/-! ## Geometric telescope (mirrors the finite geometric sum in `V(A_K)ⁿ`) -/

/-- `(∑_{m<n} a^{n-1-m} b^m)(a − b) = aⁿ − bⁿ` over any commutative ring. -/
theorem geom_telescope {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (∑ m ∈ Finset.range n, a ^ (n - 1 - m) * b ^ m) * (a - b) = a ^ n - b ^ n := by
  have h := geom_sum₂_mul b a n
  have e1 : (∑ m ∈ Finset.range n, a ^ (n - 1 - m) * b ^ m)
          = (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e1]
  have e2 : (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) * (a - b)
          = -((∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) * (b - a)) := by
    ring
  rw [e2, h]
  ring

/-! ## 2×2 upper-triangular block operators over an arbitrary semiring

`UT R` models `[[a, k], [0, d]]`.  Multiplication is the block product
`[[a,k],[0,d]][[a',k'],[0,d']] = [[a a', a k' + k d'],[0, d d']]`, valid for a
NONCOMMUTATIVE base (so `a = V(A₁)`, `k = K`, `d = V(A₂)` may be operators). -/

@[ext] structure UT (R : Type*) where
  a : R
  k : R
  d : R

namespace UT
variable {R : Type*} [Semiring R]

/-- Block product `[[a,k],[0,d]] · [[a',k',0,d']]`. -/
def mul (x y : UT R) : UT R := ⟨x.a * y.a, x.a * y.k + x.k * y.d, x.d * y.d⟩

/-- Block identity `[[1,0],[0,1]]`. -/
def one : UT R := ⟨1, 0, 1⟩

/-- `n`-th block power by recursion `x^{n+1} = x^n · x`. -/
def npow (x : UT R) : ℕ → UT R
  | 0 => one
  | (n + 1) => mul (npow x n) x

@[simp] lemma mul_a (x y : UT R) : (mul x y).a = x.a * y.a := rfl
@[simp] lemma mul_k (x y : UT R) : (mul x y).k = x.a * y.k + x.k * y.d := rfl
@[simp] lemma mul_d (x y : UT R) : (mul x y).d = x.d * y.d := rfl
@[simp] lemma one_a : (one : UT R).a = 1 := rfl
@[simp] lemma one_k : (one : UT R).k = 0 := rfl
@[simp] lemma one_d : (one : UT R).d = 1 := rfl
@[simp] lemma npow_zero (x : UT R) : npow x 0 = one := rfl
@[simp] lemma npow_succ (x : UT R) (n : ℕ) : npow x (n + 1) = mul (npow x n) x := rfl

/-- Diagonal (1,1)-entry of the block power: `(x^n).a = x.a^n`. -/
theorem npow_a (x : UT R) (n : ℕ) : (npow x n).a = x.a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

/-- Diagonal (2,2)-entry of the block power: `(x^n).d = x.d^n`. -/
theorem npow_d (x : UT R) (n : ℕ) : (npow x n).d = x.d ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

/-- EXACT off-diagonal block of the `n`-th block power:
`(x^n).k = ∑_{m=0}^{n-1} x.a^{n-1-m} · x.k · x.d^m`. -/
theorem npow_k (x : UT R) (n : ℕ) :
    (npow x n).k = ∑ m ∈ Finset.range n, x.a ^ (n - 1 - m) * x.k * x.d ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [npow_succ, mul_k, npow_a, ih, Finset.sum_mul, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        have he : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
        rw [he, mul_assoc, ← pow_succ]
      · simp

end UT

/-! ## Cayley Schur symbol collapse (combining cancellation + telescope) -/

/-- The off-diagonal Schur symbol of `V(A_K)ⁿ` collapses to the pure Cayley
divided difference.  In the scalar spectral model (`A₁ = λ`, `A₂ = μ`) the
off-diagonal block `2(λ+1)⁻¹K(μ+1)⁻¹ ∑_{m<n} V(λ)^{n-1-m}V(μ)^m` equals
`K · (V(λ)ⁿ − V(μ)ⁿ)/(λ−μ)`. -/
theorem cayley_schur_symbol (lam mu : ℂ) (n : ℕ)
    (h1 : lam + 1 ≠ 0) (h2 : mu + 1 ≠ 0) (hlm : lam ≠ mu) :
    2 * (lam + 1)⁻¹ * (mu + 1)⁻¹ *
        (∑ m ∈ Finset.range n, (cayley lam) ^ (n - 1 - m) * (cayley mu) ^ m)
      = ((cayley lam) ^ n - (cayley mu) ^ n) / (lam - mu) := by
  set a := cayley lam with ha
  set b := cayley mu with hb
  have hsub : lam - mu ≠ 0 := sub_ne_zero.mpr hlm
  -- telescope
  have htel : (∑ m ∈ Finset.range n, a ^ (n - 1 - m) * b ^ m) * (a - b) = a ^ n - b ^ n :=
    geom_telescope a b n
  -- cancellation
  have hcancel : (lam + 1) * (mu + 1) * (a - b) = 2 * (lam - mu) := by
    rw [ha, hb]; exact cayley_divided_difference_cancel lam mu h1 h2
  -- a ≠ b
  have hab : a - b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcancel
    have : (2 : ℂ) * (lam - mu) = 0 := hcancel.symm
    rcases mul_eq_zero.mp this with h2' | h2'
    · exact two_ne_zero h2'
    · exact hsub h2'
  -- rewrite the sum as a divided difference
  have hsum : (∑ m ∈ Finset.range n, a ^ (n - 1 - m) * b ^ m) = (a ^ n - b ^ n) / (a - b) :=
    eq_div_of_mul_eq hab htel
  -- key scalar collapse: 2(λ+1)⁻¹(μ+1)⁻¹(a-b)⁻¹ = (λ-μ)⁻¹
  have hkey : 2 * (lam + 1)⁻¹ * (mu + 1)⁻¹ * (a - b)⁻¹ = (lam - mu)⁻¹ := by
    field_simp
    linear_combination -hcancel
  rw [hsum, div_eq_mul_inv, div_eq_mul_inv, ← hkey]
  ring

/-! ## Axiom audit — each theorem depends only on the trio
`[propext, Classical.choice, Quot.sound]`; no custom axioms. -/


end BlockDividedDifferences
end OperatorTheoryNotes
