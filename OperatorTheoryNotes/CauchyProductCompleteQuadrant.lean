import Mathlib
import OperatorTheoryNotes.CauchyProductPositivity

/-!
# Products of generalized Cauchy transforms: the complete quadrant

Continuation of `CauchyProductPositivity`.  Question (Gomilko–Tomilov, J. Anal. Math. 155 (2025) 103–163, arXiv:2210.03474,
final remarks): for `μⱼ ∈ M⁺_{αⱼ}(ℝ)` is there `μ ∈ M⁺_{α₁+α₂}(ℝ)` with
`C_{α₁}[μ₁] C_{α₂}[μ₂] = C_{α₁+α₂}[μ]`?  Write `α = α₁ + α₂` and let `D` be the largest integer
`< α - 1`.  The negative statements below are conditional on the expected uniqueness of real
representing measures modulo polynomial densities of degree `≤ D`, which is open here (not
proved, not formalized).

## Even corners `(2k, 2l)`: positive

The Feynman measure is not a representing measure in general (for `μ₁ = |s|^{1/2} 1_{s ≤ -1}`,
`μ₂ = t^{1/2} 1_{t ≥ 1}` at `(2,2)` its density at `0` is infinite), but it need not be: for
opposite atoms `s = -S < 0 < t = T` the Feynman density minus its polynomial continuation is the
outer density `6 |t-τ||τ-s|/(t-s)³` off `[s,t]` (`outer_density_nonneg`), whose `|τ|^{-4}`-mass
is computed in closed form (`outer_right_integral`) and bounded by `6/(S²T²)`
(`outer_mass_le`, `outer_mass_le_weight`).  Using the outer density for `S, T ≥ 1` and the
Feynman density otherwise gives a positive measure in `M⁺₄` for all admissible `μ₁, μ₂`.  Hence
the claim that `(2,2)` fails is false.  (Fubini and the measure-level statement: paper-level.)

## Open triangles: conditional obstruction

For lacunary atomic measures `μ₁ = Σ εₙ Rₙ^{α₁} δ_{-Rₙ}`, `μ₂ = Σ εₙ Rₙ^{α₂} δ_{Rₙ}` the
Feynman sum diverges and must be renormalized by order-`D` Taylor polynomials; at `τ = x R_m`
the renormalized density is `ε_m² R_m^{α-1} c (H(x) + o(1))` with
`H(x) = g(x) 1_{[-1,1]}(x) - T_D g(x)`, `g(x) = (1-x)^{α₁-1}(1+x)^{α₂-1}`, while polynomials of
degree `≤ D` are `o(R_m^{α-1})` (`tendsto_poly_scaled_div_rpow`).  If `H` takes a negative value
and representing measures are unique modulo such polynomials, no positive representing measure
exists.  Formalized sign facts:

* `edgeTaylor_two_eq_taylor` (with `hasDerivAt_edgeFun`, `hasDerivAt_edgeFunDeriv_zero`):
  `edgeTaylor a b 2` is the second-order Taylor polynomial of `g`;
* `renormalized_profile_neg`: on `{α₁, α₂ ≤ 2, α > 3}` minus the corner `(2,2)`, `H(1) < 0` or
  `H(-1) < 0`; `renormalized_profile_corner_nonneg`: at the corner `H ≥ 0`;
* `edgeTaylor_four_add_neg_pos_left/right`: the analogous edge-sum positivity on the triangles
  `{α₁ ≤ 4, α₂ ≤ 2, α > 5}` and `{α₁ ≤ 2, α₂ ≤ 4, α > 5}` minus their corners (for `D = 4` the
  identification of `edgeTaylor` with the Taylor polynomial is the binomial series, not
  formalized).

Not formalized: the measure-theoretic definition of `C_α`, the convergence of the
renormalized sum in `M_α` and the asymptotics at scale `R_m`.  Open: uniqueness modulo
polynomials, and therefore the exclusion of the pairs off the even lattice with
`α₁ + α₂ ≥ 1`; the remaining triangles are only checked numerically.  The expected diagram
(positive for `α < 1` and on `(2ℕ₊)²`, not always positive for every other pair) is thus a
conjecture beyond the positive cases, not a theorem of this library.
-/

open Real MeasureTheory Set Filter Topology

namespace OperatorTheoryNotes.CauchyProductCompleteQuadrant

/-! ## Generalized binomial coefficients and edge Taylor polynomials -/

/-- Generalized binomial coefficient `x (x-1) ⋯ (x-n+1) / n!`. -/
noncomputable def gbinom (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => gbinom x n * (x - n) / (n + 1)

/-- Taylor coefficient of order `j` at `0` of `(1-x)^a (1+x)^b`. -/
noncomputable def edgeCoeff (a b : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1) ^ i * gbinom a i * gbinom b (j - i)

/-- Taylor polynomial of order `D` at `0` of `(1-x)^a (1+x)^b`. -/
noncomputable def edgeTaylor (a b : ℝ) (D : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (D + 1), edgeCoeff a b j * x ^ j

theorem edgeTaylor_two (a b x : ℝ) :
    edgeTaylor a b 2 x = 1 + (b - a) * x + ((b - a) ^ 2 - a - b) / 2 * x ^ 2 := by
  simp [edgeTaylor, edgeCoeff, Finset.sum_range_succ, gbinom]
  ring

theorem edgeTaylor_two_add_neg (a b : ℝ) :
    edgeTaylor a b 2 1 + edgeTaylor a b 2 (-1) = 2 + (a - b) ^ 2 - a - b := by
  rw [edgeTaylor_two, edgeTaylor_two]; ring

/-- At the even corner `a = b = 1` the quadratic Taylor polynomial is the function itself. -/
theorem edgeTaylor_two_corner (x : ℝ) : edgeTaylor 1 1 2 x = (1 - x) * (1 + x) := by
  rw [edgeTaylor_two]; ring

/-- Edge sum for the triangle `α₁, α₂ ≤ 2`, `α₁ + α₂ > 3`: with `a = α₁ - 1`, `b = α₂ - 1`
it is positive except at the corner `a = b = 1`. -/
theorem edgeTaylor_two_add_neg_pos {a b : ℝ} (hne : a + b < 2) :
    0 < edgeTaylor a b 2 1 + edgeTaylor a b 2 (-1) := by
  rw [edgeTaylor_two_add_neg]; nlinarith [sq_nonneg (a - b)]

theorem edgeTaylor_two_pos_at_edge {a b : ℝ} (hne : a + b < 2) :
    0 < edgeTaylor a b 2 1 ∨ 0 < edgeTaylor a b 2 (-1) := by
  have := edgeTaylor_two_add_neg_pos hne
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  linarith [h.1, h.2]

/-- Edge sum of order four on the triangle `2 < α₁ ≤ 4`, `α₂ ≤ 2`, `α₁ + α₂ > 5`,
written with `a = 3 - u`, `b = 1 - v`. -/
theorem edgeTaylor_four_add_neg_pos_left {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v < 1) (hne : 0 < u + v) :
    0 < edgeTaylor (3 - u) (1 - v) 4 1 + edgeTaylor (3 - u) (1 - v) 4 (-1) := by
  simp [edgeTaylor, edgeCoeff, Finset.sum_range_succ, gbinom]
  ring_nf
  have hu1 : u < 1 := by linarith
  have hv1 : v < 1 := by linarith
  nlinarith [mul_nonneg hu hv, mul_nonneg (mul_nonneg hu hv) hv, mul_nonneg (mul_nonneg hu hu) hv,
    mul_nonneg hu (sub_nonneg.2 hu1.le), mul_nonneg hv (sub_nonneg.2 hv1.le),
    mul_nonneg (mul_nonneg hu hu) (sub_nonneg.2 hu1.le),
    mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 huv.le), sq_nonneg (u - v),
    mul_nonneg (mul_nonneg hv hv) hv, mul_nonneg (mul_nonneg hu hu) hu]

theorem edgeTaylor_four_add_neg_pos_right {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v < 1) (hne : 0 < u + v) :
    0 < edgeTaylor (1 - u) (3 - v) 4 1 + edgeTaylor (1 - u) (3 - v) 4 (-1) := by
  simp [edgeTaylor, edgeCoeff, Finset.sum_range_succ, gbinom]
  ring_nf
  have hu1 : u < 1 := by linarith
  have hv1 : v < 1 := by linarith
  nlinarith [mul_nonneg hu hv, mul_nonneg (mul_nonneg hu hv) hu, mul_nonneg (mul_nonneg hv hv) hu,
    mul_nonneg hu (sub_nonneg.2 hu1.le), mul_nonneg hv (sub_nonneg.2 hv1.le),
    mul_nonneg (mul_nonneg hv hv) (sub_nonneg.2 hv1.le),
    mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 huv.le), sq_nonneg (u - v),
    mul_nonneg (mul_nonneg hv hv) hv, mul_nonneg (mul_nonneg hu hu) hu]


/-! ## The quadratic Taylor polynomial is the genuine Taylor polynomial -/

/-- The edge profile `(1-x)^a (1+x)^b`. -/
noncomputable def edgeFun (a b x : ℝ) : ℝ := (1 - x) ^ a * (1 + x) ^ b

/-- Its derivative on `(-1, 1)`. -/
noncomputable def edgeFunDeriv (a b x : ℝ) : ℝ :=
  -(a * (1 - x) ^ (a - 1) * (1 + x) ^ b) + b * (1 - x) ^ a * (1 + x) ^ (b - 1)

theorem hasDerivAt_edgeFun (a b : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (edgeFun a b) (edgeFunDeriv a b x) x := by
  have h1 : (1 - x) ≠ 0 := by have := (abs_lt.1 hx).2; linarith
  have h2 : (1 + x) ≠ 0 := by have := (abs_lt.1 hx).1; linarith
  have hA : HasDerivAt (fun y : ℝ => (1 - y) ^ a) (-1 * a * (1 - x) ^ (a - 1)) x :=
    ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inl h1)
  have hB : HasDerivAt (fun y : ℝ => (1 + y) ^ b) (1 * b * (1 + x) ^ (b - 1)) x :=
    ((hasDerivAt_id x).const_add 1).rpow_const (Or.inl h2)
  have := hA.mul hB
  unfold edgeFun edgeFunDeriv
  convert this using 1
  ring

theorem hasDerivAt_edgeFunDeriv_zero (a b : ℝ) :
    HasDerivAt (edgeFunDeriv a b) ((a - b) ^ 2 - a - b) 0 := by
  have h1 : (1 - (0 : ℝ)) ≠ 0 := by norm_num
  have h2 : (1 + (0 : ℝ)) ≠ 0 := by norm_num
  have hA : ∀ p : ℝ, HasDerivAt (fun y : ℝ => (1 - y) ^ p) (-1 * p * (1 - 0) ^ (p - 1)) 0 :=
    fun p => ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (Or.inl h1)
  have hB : ∀ p : ℝ, HasDerivAt (fun y : ℝ => (1 + y) ^ p) (1 * p * (1 + 0) ^ (p - 1)) 0 :=
    fun p => ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (Or.inl h2)
  have hT1 := ((hA (a - 1)).mul (hB b)).const_mul a
  have hT2 := ((hA a).mul (hB (b - 1))).const_mul b
  have := hT1.neg.add hT2
  unfold edgeFunDeriv
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring
  · simp; ring

theorem edgeFun_zero (a b : ℝ) : edgeFun a b 0 = 1 := by simp [edgeFun]

theorem edgeFunDeriv_zero (a b : ℝ) : edgeFunDeriv a b 0 = b - a := by
  simp [edgeFunDeriv]; ring

/-- `edgeTaylor a b 2` is the second-order Taylor polynomial of `edgeFun a b` at `0`. -/
theorem edgeTaylor_two_eq_taylor (a b x : ℝ) :
    edgeTaylor a b 2 x = edgeFun a b 0 + edgeFunDeriv a b 0 * x
      + ((a - b) ^ 2 - a - b) / 2 * x ^ 2 := by
  rw [edgeTaylor_two, edgeFun_zero, edgeFunDeriv_zero]; ring

theorem edgeFun_one {a b : ℝ} (ha : 0 < a) : edgeFun a b 1 = 0 := by
  simp [edgeFun, Real.zero_rpow ha.ne']

theorem edgeFun_neg_one {a b : ℝ} (hb : 0 < b) : edgeFun a b (-1) = 0 := by
  simp [edgeFun, Real.zero_rpow hb.ne']

/-- **Sign of the renormalized lacunary profile.**  Let `H(x) = g(x) 1_{[-1,1]}(x) - T₂ g(x)`
with `g = edgeFun a b`.  For `a, b > 0`, `a + b < 2`, the profile is negative at `x = 1` or at
`x = -1`.  With `a = α₁ - 1`, `b = α₂ - 1` this covers the triangle
`{α₁, α₂ ≤ 2, 3 < α₁ + α₂ < 4}` minus nothing but the corner `(2, 2)`. -/
theorem renormalized_profile_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a + b < 2) :
    edgeFun a b 1 - edgeTaylor a b 2 1 < 0 ∨ edgeFun a b (-1) - edgeTaylor a b 2 (-1) < 0 := by
  rw [edgeFun_one ha, edgeFun_neg_one hb]
  rcases edgeTaylor_two_pos_at_edge hne with h | h
  · left; linarith
  · right; linarith

/-- At the corner `a = b = 1` the renormalized profile is `-(1-x)(1+x) ≥ 0` off `[-1,1]`
and vanishes on `[-1,1]`. -/
theorem renormalized_profile_corner_nonneg {x : ℝ} (hx : 1 ≤ |x|) :
    0 ≤ -edgeTaylor 1 1 2 x := by
  rw [edgeTaylor_two_corner]
  have : 1 ≤ x ^ 2 := by
    have := (one_le_sq_iff_one_le_abs x).2 hx; linarith
  nlinarith

/-! ## Polynomials of degree `< γ` are negligible at scale `R → ∞` -/

theorem tendsto_pow_div_rpow_atTop {j : ℕ} {γ : ℝ} (hj : (j : ℝ) < γ) :
    Tendsto (fun R : ℝ => R ^ j / R ^ γ) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (by linarith : 0 < γ - j)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← Real.rpow_natCast, ← Real.rpow_sub hR]
  congr 1; ring

theorem tendsto_poly_scaled_div_rpow {D : ℕ} {γ : ℝ} (hD : (D : ℝ) < γ) (c : ℕ → ℝ) (x : ℝ) :
    Tendsto (fun R : ℝ => (∑ j ∈ Finset.range (D + 1), c j * (R * x) ^ j) / R ^ γ)
      atTop (𝓝 0) := by
  have key : Tendsto (fun R : ℝ => ∑ j ∈ Finset.range (D + 1), c j * x ^ j * (R ^ j / R ^ γ))
      atTop (𝓝 (∑ j ∈ Finset.range (D + 1), c j * x ^ j * 0)) := by
    apply tendsto_finsetSum
    intro j hj
    have hj' : (j : ℝ) < γ := by
      have : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have : (j : ℝ) ≤ D := by exact_mod_cast this
      linarith
    exact (tendsto_pow_div_rpow_atTop hj').const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at key
  refine key.congr' (Eventually.of_forall fun R => ?_)
  show _ = (∑ j ∈ Finset.range (D + 1), c j * (R * x) ^ j) / R ^ γ
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]; ring

/-! ## The `(2,2)` corner: closed-form mass of the outer representation -/

/-- `∫_T^∞ (τ - T)(τ + S) τ^{-4} dτ = (3T + S)/(6T²)` for `T > 0`, `S ≥ 0`. -/
theorem outer_right_integral {S T : ℝ} (hT : 0 < T) (hS : 0 ≤ S) :
    ∫ τ in Ioi T, (τ - T) * (τ + S) / τ ^ 4 = (3 * T + S) / (6 * T ^ 2) := by
  set F : ℝ → ℝ := fun τ => -τ⁻¹ - (S - T) / 2 * τ⁻¹ ^ 2 + S * T / 3 * τ⁻¹ ^ 3 with hF
  have hderiv : ∀ τ ∈ Ici T, HasDerivAt F ((τ - T) * (τ + S) / τ ^ 4) τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := (lt_of_lt_of_le hT hτ).ne'
    have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ0
    have := ((hi.neg.sub ((hi.pow 2).const_mul ((S - T) / 2))).add
      ((hi.pow 3).const_mul (S * T / 3)))
    convert this using 1
    norm_num
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have := ((hi.neg.sub ((hi.pow 2).const_mul ((S - T) / 2))).add
      ((hi.pow 3).const_mul (S * T / 3)))
    simpa [hF, inv_pow] using this
  have hnn : ∀ τ ∈ Ioi T, 0 ≤ (τ - T) * (τ + S) / τ ^ 4 := by
    intro τ hτ
    have hτ' : T < τ := hτ
    apply div_nonneg
    · apply mul_nonneg <;> linarith
    · positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp only [hF]
  field_simp
  ring

/-- **Outer mass bound at `(2,2)`.**  The outer representing density
`6 |t-τ| |τ-s| / (t-s)³` (`s = -S < 0 < t = T`, supported off `[s,t]`) has
`|τ|^{-4}`-mass `(3T+S)/(T²(S+T)³) + (3S+T)/(S²(S+T)³) ≤ 6/(S² T²)`. -/
theorem outer_mass_le {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (3 * T + S) / (T ^ 2 * (S + T) ^ 3) + (3 * S + T) / (S ^ 2 * (S + T) ^ 3)
      ≤ 6 / (S ^ 2 * T ^ 2) := by
  have hd : 0 < S + T := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have key : ((3 * T + S) * (S ^ 2 * (S + T) ^ 3) + T ^ 2 * (S + T) ^ 3 * (3 * S + T)) *
      (S ^ 2 * T ^ 2) ≤ 6 * (T ^ 2 * (S + T) ^ 3 * (S ^ 2 * (S + T) ^ 3)) := by
    have e : 6 * (T ^ 2 * (S + T) ^ 3 * (S ^ 2 * (S + T) ^ 3)) -
        ((3 * T + S) * (S ^ 2 * (S + T) ^ 3) + T ^ 2 * (S + T) ^ 3 * (3 * S + T)) *
          (S ^ 2 * T ^ 2)
        = S ^ 2 * T ^ 2 * (S + T) ^ 3 * (6 * (S + T) ^ 3 - (3 * T + S) * S ^ 2
            - T ^ 2 * (3 * S + T)) := by ring
    have : 0 ≤ 6 * (S + T) ^ 3 - (3 * T + S) * S ^ 2 - T ^ 2 * (3 * S + T) := by
      nlinarith [mul_pos hS hT, mul_pos (mul_pos hS hT) hS, mul_pos (mul_pos hS hT) hT,
        pow_pos hS 3, pow_pos hT 3]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ S ^ 2 * T ^ 2 * (S + T) ^ 3) this]
  linarith

/-- On `S, T ≥ 1` the outer mass is controlled by the `M⁺₂ ⊗ M⁺₂` weight. -/
theorem outer_mass_le_weight {S T : ℝ} (hS : 1 ≤ S) (hT : 1 ≤ T) :
    (3 * T + S) / (T ^ 2 * (S + T) ^ 3) + (3 * S + T) / (S ^ 2 * (S + T) ^ 3)
      ≤ 96 / ((1 + S) ^ 2 * (1 + T) ^ 2) := by
  refine (outer_mass_le (by linarith) (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + S) ^ 2 ≤ 4 * S ^ 2 := by nlinarith
  have h2 : (1 + T) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

/-- Nonnegativity of the outer `(2,2)` density, from the base module. -/
theorem outer_density_nonneg {s t τ : ℝ} (hst : s < t) (hτ : τ < s ∨ t < τ) :
    0 ≤ -((τ - s) ^ 1 * (t - τ) ^ 1) :=
  CauchyProductPositivity.kernel_nonneg_of_even odd_one odd_one hst hτ

end OperatorTheoryNotes.CauchyProductCompleteQuadrant

