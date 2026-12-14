import Mathlib

/-!
# Perturbed `ρ`-dilations and the spectral constant `2`

This file formalizes the operator-theoretic lemma of E. Lorist and F. L. Schwenninger
(*A solution to Crouzeix's conjecture*, arXiv:2608.03841v2 (17 Aug 2026), Lemma 1 and Remark 2),
together with the abstract reduction of their Section 3(iv).

Let `H`, `K` be complex Hilbert spaces, `T ∈ L(H)`, `Q ∈ L(K)` a contraction, `V : H → K` an
isometry and `ρ > 0`. Put
`E_n = ρ V† (Q†)ⁿ V - (T†)ⁿ` for `n ≥ 1`.
If the operators `E_n` are uniformly bounded and commute with `T`, then
`‖T‖ ≤ max ρ (1 + √(ρ / 2))`; for `ρ = 2` this is `‖T‖ ≤ 2`.

## Remarks on the proof

The published argument passes, for infinite-dimensional `H`, to an ultrapower in order to obtain
a unit vector with `T† T x = ‖T‖² x`. Here no ultrapower is used. For an arbitrary unit vector `x`
we keep track of the defect `r = T† T x - ‖T‖² x`, which satisfies
`‖r‖² ≤ ‖T‖² (‖T‖² - ‖T x‖²)`; the telescoping lower bound is uniform in `n` with an additional
error term `M_T² ‖r‖`, and the contradiction is reached along a sequence of almost norming unit
vectors. The whole argument is a statement about one fixed vector (`key_inequality`) followed by
an elementary limiting step.

## Main results

* `telescoping_lower_bound`: the real-sequence telescoping estimate.
* `key_inequality`: the estimate for one unit vector.
* `crouzeix_perturbed_rho_dilation`: `‖T‖ ≤ max ρ (1 + √(ρ / 2))` (Remark 2(ii)).
* `crouzeix_perturbed_two_dilation`: `‖T‖ ≤ 2` for `ρ = 2` (Lemma 1).
* `crouzeix_first_order_bound` and its two corollaries: the first-order estimate of
  Remark 2(i), giving `1 + √2` from `m₁ ≥ -1` and `2` from `m₁ ≥ 0`.
* `abstract_dilation_bound`: the abstract statement of Section 3(iv), starting from a dilation
  `V† π(g) V = (θ(g) + θ(α g)†) / 2`.
* `cb_dilation_one_add_sqrt_two`: the constant `1 + √2` from the identity for `n = 1` alone
  (Section 3(iii)), without commutation.
* `key_inequality_defect`, `perturbed_two_dilation_commutator_defect` and its corollary
  `perturbed_two_dilation_commutator_defect'`: Lemma 1 with the commutation hypothesis replaced by
  a defect `η`, giving `‖T‖ ≤ (3 + √(1 + 4η)) / 2 ≤ 2 + η`.

Lorist and Schwenninger deduce Crouzeix's conjecture (the numerical range is a `2`-spectral set)
from Lemma 1 via the double-layer potential; an independent proof was given by S. Jin
(*The numerical range is a 2-spectral set*, 2026). The existence of the dilation (Arveson
extension and Stinespring's theorem) and the double-layer potential identity are not formalized
here; they are taken from the literature. As Lorist and Schwenninger point out, the completely
bounded version of the conjecture does not follow from these arguments, since the commutation
hypothesis of Lemma 1 is not available after matrix amplification. (The completely bounded
version was later proved by a different method in manuscripts of OpenAI, Sep 2026,
github.com/openai/math, family 325; formalized in Lean, not peer reviewed.)
-/

open scoped InnerProduct ComplexConjugate
open ContinuousLinearMap Filter Topology

namespace OperatorTheoryNotes.CrouzeixPerturbedDilation

/-! ### A telescoping estimate for real sequences -/

/-- If `κ m_n - m_{n+1} ≥ -c` for all `n ≥ 1`, `κ > 1`, and `(m_n)_{n ≥ 1}` is bounded, then
`m_1 ≥ -c / (κ - 1)`. This is the summed form of
`κ m_1 = ∑_{n ≥ 1} κ^{-n+1} (κ m_n - m_{n+1})`. -/
theorem telescoping_lower_bound (m : ℕ → ℝ) {κ c B : ℝ} (hκ : 1 < κ)
    (hB : ∀ n, 1 ≤ n → |m n| ≤ B) (hstep : ∀ n, 1 ≤ n → -c ≤ κ * m n - m (n + 1)) :
    -c / (κ - 1) ≤ m 1 := by
  have hκ1 : 0 < κ - 1 := by linarith
  set d : ℝ := c / (κ - 1) with hd
  have hdκ : κ * d - d = c := by
    rw [hd]; field_simp
  have hrec : ∀ n, 1 ≤ n → m (n + 1) + d ≤ κ * (m n + d) := by
    intro n hn
    have := hstep n hn
    nlinarith
  by_contra hneg
  push Not at hneg
  have hp1 : m 1 + d < 0 := by
    have : -c / (κ - 1) = -d := by rw [hd, neg_div]
    linarith
  have hpow : ∀ N : ℕ, m (N + 1) + d ≤ κ ^ N * (m 1 + d) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      calc m (N + 1 + 1) + d ≤ κ * (m (N + 1) + d) := hrec (N + 1) (by omega)
        _ ≤ κ * (κ ^ N * (m 1 + d)) := by
          exact mul_le_mul_of_nonneg_left ih (by linarith)
        _ = κ ^ (N + 1) * (m 1 + d) := by ring
  have hlow : ∀ N : ℕ, -B - |d| ≤ m (N + 1) + d := by
    intro N
    have h1 := hB (N + 1) (by omega)
    have h2 := neg_abs_le d
    have h3 := neg_abs_le (m (N + 1))
    linarith
  set X : ℝ := B + |d|
  have hpos : 0 < (κ - 1) * (-(m 1 + d)) := mul_pos hκ1 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (X / ((κ - 1) * (-(m 1 + d))))
  have hN' : X < (N : ℝ) * ((κ - 1) * (-(m 1 + d))) := by
    rwa [div_lt_iff₀ hpos] at hN
  have hb : 1 + (N : ℝ) * (κ - 1) ≤ κ ^ N := by
    have := one_add_mul_le_pow (a := κ - 1) (by linarith) N
    simpa using this
  have hmul : κ ^ N * (m 1 + d) ≤ (1 + (N : ℝ) * (κ - 1)) * (m 1 + d) :=
    mul_le_mul_of_nonpos_right hb hp1.le
  have hexp : (1 + (N : ℝ) * (κ - 1)) * (m 1 + d) =
      (m 1 + d) - (N : ℝ) * ((κ - 1) * (-(m 1 + d))) := by ring
  have := hpow N
  have := hlow N
  linarith

/-! ### Operators -/

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The perturbation operators `E_n = ρ V† (Q†)ⁿ V - (T†)ⁿ`. -/
noncomputable def perturbation (ρ : ℝ) (T : H →L[ℂ] H) (Q : K →L[ℂ] K) (V : H →L[ℂ] K)
    (n : ℕ) : H →L[ℂ] H :=
  (ρ : ℂ) • ((V†) ∘L ((Q†) ^ n) ∘L V) - (T†) ^ n

theorem perturbation_apply (ρ : ℝ) (T : H →L[ℂ] H) (Q : K →L[ℂ] K) (V : H →L[ℂ] K) (n : ℕ)
    (x : H) :
    perturbation ρ T Q V n x = (ρ : ℂ) • (V†) (((Q†) ^ n) (V x)) - ((T†) ^ n) x := by
  simp [perturbation]

omit [CompleteSpace H] [CompleteSpace K] in
/-- An isometry has operator norm at most one. -/
theorem norm_le_one_of_isometry (V : H →L[ℂ] K) (hV : ∀ x, ‖V x‖ = ‖x‖) : ‖V‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by rw [hV, one_mul]

theorem norm_adjoint_apply_le (V : H →L[ℂ] K) (hV : ∀ x, ‖V x‖ = ‖x‖) (y : K) :
    ‖(V†) y‖ ≤ ‖y‖ := by
  calc ‖(V†) y‖ ≤ ‖V†‖ * ‖y‖ := le_opNorm _ _
    _ = ‖V‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * ‖y‖ := by gcongr; exact norm_le_one_of_isometry V hV
    _ = ‖y‖ := one_mul _

theorem norm_adjoint_pow_apply_le (Q : K →L[ℂ] K) (hQ : ‖Q‖ ≤ 1) (n : ℕ) (y : K) :
    ‖((Q†) ^ n) y‖ ≤ ‖y‖ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    calc ‖((Q†) ^ n) ((Q†) y)‖ ≤ ‖(Q†) y‖ := ih _
      _ ≤ ‖Q†‖ * ‖y‖ := le_opNorm _ _
      _ = ‖Q‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := one_mul _

/-- Uniform bound on the powers of `T†`: `‖(T†)ⁿ y‖ ≤ (ρ + M) ‖y‖` for `n ≥ 1`. -/
theorem norm_adjoint_pow_le {ρ M : ℝ} (hρ : 0 ≤ ρ) {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hE : ∀ n, 1 ≤ n → ‖perturbation ρ T Q V n‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) (y : H) :
    ‖((T†) ^ n) y‖ ≤ (ρ + M) * ‖y‖ := by
  have hrepr : ((T†) ^ n) y = (ρ : ℂ) • (V†) (((Q†) ^ n) (V y)) - perturbation ρ T Q V n y := by
    rw [perturbation_apply]; abel
  rw [hrepr]
  have h1 : ‖(ρ : ℂ) • (V†) (((Q†) ^ n) (V y))‖ ≤ ρ * ‖y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    gcongr
    calc ‖(V†) (((Q†) ^ n) (V y))‖ ≤ ‖((Q†) ^ n) (V y)‖ := norm_adjoint_apply_le V hV _
      _ ≤ ‖V y‖ := norm_adjoint_pow_apply_le Q hQ n _
      _ = ‖y‖ := hV y
  have h2 : ‖perturbation ρ T Q V n y‖ ≤ M * ‖y‖ :=
    (le_opNorm _ _).trans (by gcongr; exact hE n hn)
  calc _ ≤ ‖(ρ : ℂ) • (V†) (((Q†) ^ n) (V y))‖ + ‖perturbation ρ T Q V n y‖ := norm_sub_le _ _
    _ ≤ ρ * ‖y‖ + M * ‖y‖ := add_le_add h1 h2
    _ = (ρ + M) * ‖y‖ := by ring

/-- The defect of an almost singular vector: `‖T† T x - κ² x‖² ≤ κ² (κ² - ‖T x‖²)` for a unit
vector `x` and `‖T‖ ≤ κ`. -/
theorem norm_defect_sq_le {T : H →L[ℂ] H} {κ : ℝ} (hκT : ‖T‖ ≤ κ) {x : H} (hx : ‖x‖ = 1) :
    ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤ κ ^ 2 * (κ ^ 2 - ‖T x‖ ^ 2) := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκT
  have hin : RCLike.re ⟪(T†) (T x), ((κ ^ 2 : ℝ) : ℂ) • x⟫ = κ ^ 2 * ‖T x‖ ^ 2 := by
    rw [inner_smul_right, adjoint_inner_left]
    have : RCLike.re ⟪T x, T x⟫ = ‖T x‖ ^ 2 := inner_self_eq_norm_sq _
    simp only [RCLike.re_to_complex] at this ⊢
    rw [Complex.re_ofReal_mul, this]
  have hnorm : ‖((κ ^ 2 : ℝ) : ℂ) • x‖ = κ ^ 2 := by
    rw [norm_smul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hTT : ‖(T†) (T x)‖ ≤ κ * ‖T x‖ := by
    calc ‖(T†) (T x)‖ ≤ ‖T†‖ * ‖T x‖ := le_opNorm _ _
      _ = ‖T‖ * ‖T x‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ κ * ‖T x‖ := by gcongr
  rw [@norm_sub_sq ℂ, hin, hnorm]
  have h0 : 0 ≤ ‖(T†) (T x)‖ := norm_nonneg _
  have : ‖(T†) (T x)‖ ^ 2 ≤ (κ * ‖T x‖) ^ 2 := pow_le_pow_left₀ h0 hTT 2
  nlinarith

/-- The first-order identity: `ρ ‖Q† V T x - κ V x‖² ≤ ρ ‖T x‖² + ρ κ² - 2κ (m₁ + ‖T x‖²)` with
`m₁ = Re ⟪E₁ T x, x⟫`. -/
theorem first_order_estimate {ρ : ℝ} (hρ : 0 ≤ ρ) {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖) {κ : ℝ} (hκ : 0 ≤ κ) {x : H}
    (hx : ‖x‖ = 1) :
    ρ * ‖(Q†) (V (T x)) - (κ : ℂ) • V x‖ ^ 2 ≤
      ρ * ‖T x‖ ^ 2 + ρ * κ ^ 2
        - 2 * κ * ((⟪perturbation ρ T Q V 1 (T x), x⟫).re + ‖T x‖ ^ 2) := by
  set w := (Q†) (V (T x)) with hw
  have hm : (⟪perturbation ρ T Q V 1 (T x), x⟫).re = ρ * (⟪w, V x⟫).re - ‖T x‖ ^ 2 := by
    rw [perturbation_apply, pow_one, pow_one, inner_sub_left, inner_smul_left,
      adjoint_inner_left V, adjoint_inner_left T, Complex.sub_re, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    have : RCLike.re ⟪T x, T x⟫ = ‖T x‖ ^ 2 := inner_self_eq_norm_sq _
    simp only [RCLike.re_to_complex] at this
    rw [this]
  have hu : ‖w - (κ : ℂ) • V x‖ ^ 2 = ‖w‖ ^ 2 - 2 * (κ * (⟪w, V x⟫).re) + κ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hV, hx, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hκ]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hw' : ‖w‖ ≤ ‖T x‖ := by
    calc ‖w‖ ≤ ‖Q†‖ * ‖V (T x)‖ := le_opNorm _ _
      _ = ‖Q‖ * ‖T x‖ := by rw [LinearIsometryEquiv.norm_map, hV]
      _ ≤ 1 * ‖T x‖ := by gcongr
      _ = ‖T x‖ := one_mul _
  have hw2 : ‖w‖ ^ 2 ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw' 2
  rw [hu, hm]
  nlinarith

/-- The estimate for a single unit vector. Let `κ > 1` with `ρ / 2 ≤ (κ - 1)²` (no relation
between `κ` and `‖T‖` is needed here; it enters only through the size of the defect).
Then for every unit vector `x`, with `s = ‖T x‖²` and the defect `r = T† T x - κ² x`,
`0 ≤ (κ - 1) (ρ κ² + ρ s - 2 κ s) + 2 κ (ρ + M)² ‖r‖`. -/
theorem key_inequality {ρ M : ℝ} (hρ : 0 < ρ) {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hE : ∀ n, 1 ≤ n → ‖perturbation ρ T Q V n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → perturbation ρ T Q V n * T = T * perturbation ρ T Q V n)
    {κ : ℝ} (hκ : 1 < κ) (hρκ : ρ / 2 ≤ (κ - 1) ^ 2) {x : H} (hx : ‖x‖ = 1) :
    0 ≤ (κ - 1) * (ρ * κ ^ 2 + ρ * ‖T x‖ ^ 2 - 2 * κ * ‖T x‖ ^ 2)
      + 2 * κ * (ρ + M) ^ 2 * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ := by
  set E := perturbation ρ T Q V with hEdef
  set MT := ρ + M with hMT
  set u := (Q†) (V (T x)) - (κ : ℂ) • V x with hu
  set r := (T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x with hr
  set m : ℕ → ℝ := fun n => (⟪E n x, ((T†) ^ n) x⟫).re with hm
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 0 < κ - 1 := by linarith
  have hpow := fun {n : ℕ} (hn : 1 ≤ n) (y : H) =>
    norm_adjoint_pow_le (le_of_lt hρ) hQ hV hE hn y
  -- the sequence `m` is bounded
  have hmB : ∀ n, 1 ≤ n → |m n| ≤ M * MT := by
    intro n hn
    have e1 : ‖E n x‖ ≤ M := by
      have := mul_le_mul_of_nonneg_right (hE n hn) (norm_nonneg x)
      rw [hx, mul_one] at this
      exact (le_opNorm _ _).trans (by rw [hx, mul_one]; exact hE n hn)
    have e2 : ‖((T†) ^ n) x‖ ≤ MT := by simpa [hx] using hpow hn x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hE n hn)
    calc |m n| ≤ ‖⟪E n x, ((T†) ^ n) x⟫‖ := Complex.abs_re_le_norm _
      _ ≤ ‖E n x‖ * ‖((T†) ^ n) x‖ := norm_inner_le_norm _ _
      _ ≤ M * MT := mul_le_mul e1 e2 (norm_nonneg _) hM0
  -- commuting `E (n+1)` past `T`
  have hshift : ∀ n, m (n + 1) = (⟪E (n + 1) (T x), ((T†) ^ n) x⟫).re := by
    intro n
    simp only [hm]
    rw [pow_succ', mul_apply_eq_comp, adjoint_inner_right]
    have := congrArg (fun A : H →L[ℂ] H => A x) (hc (n + 1) (by omega))
    simp only [mul_apply_eq_comp] at this
    rw [this]
  -- the vector identity
  have hvec : ∀ n, (κ : ℂ) • E n x - E (n + 1) (T x) =
      ((κ ^ 2 - κ : ℝ) : ℂ) • ((T†) ^ n) x - (ρ : ℂ) • (V†) (((Q†) ^ n) u)
        + ((T†) ^ n) r := by
    intro n
    have hQ1 : ((Q†) ^ (n + 1)) (V (T x)) = ((Q†) ^ n) (u + (κ : ℂ) • V x) := by
      rw [pow_succ, mul_apply_eq_comp, hu, sub_add_cancel]
    have hT1 : ((T†) ^ (n + 1)) (T x) = ((T†) ^ n) (r + ((κ ^ 2 : ℝ) : ℂ) • x) := by
      rw [pow_succ, mul_apply_eq_comp, hr, sub_add_cancel]
    simp only [hEdef, perturbation_apply, hQ1, hT1, map_add, map_smul]
    push_cast
    module
  -- the one-step lower bound
  set U := ‖u‖ with hUdef
  set R := ‖r‖ with hRdef
  set c := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) + MT ^ 2 * R with hcdef
  have hstep : ∀ n, 1 ≤ n → -c ≤ κ * m n - m (n + 1) := by
    intro n hn
    set a := ((T†) ^ n) x with ha
    set b := (V†) (((Q†) ^ n) u) with hb
    have hid : κ * m n - m (n + 1) =
        (κ ^ 2 - κ) * ‖a‖ ^ 2 - ρ * (⟪b, a⟫).re + (⟪((T†) ^ n) r, a⟫).re := by
      rw [hshift n]
      simp only [hm]
      have h1 : κ * (⟪E n x, a⟫).re - (⟪E (n + 1) (T x), a⟫).re =
          (⟪(κ : ℂ) • E n x - E (n + 1) (T x), a⟫).re := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.re_ofReal_mul]
      rw [h1, hvec n, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have : RCLike.re ⟪a, a⟫ = ‖a‖ ^ 2 := inner_self_eq_norm_sq _
      simp only [RCLike.re_to_complex] at this
      rw [this]
    have hbU : ‖b‖ ≤ U :=
      (norm_adjoint_apply_le V hV _).trans (norm_adjoint_pow_apply_le Q hQ n u)
    have ha_le : ‖a‖ ≤ MT := by simpa [hx] using hpow hn x
    have hba : (⟪b, a⟫).re ≤ U * ‖a‖ := by
      have := re_inner_le_norm (𝕜 := ℂ) b a
      simp only [RCLike.re_to_complex] at this
      exact this.trans (by gcongr)
    have hra : -(MT ^ 2 * R) ≤ (⟪((T†) ^ n) r, a⟫).re := by
      have h1 : |(⟪((T†) ^ n) r, a⟫).re| ≤ ‖((T†) ^ n) r‖ * ‖a‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖((T†) ^ n) r‖ * ‖a‖ ≤ (MT * R) * MT := by
        gcongr
        · exact (norm_nonneg _).trans (hpow hn r)
        · exact hpow hn r
      have h3 := neg_abs_le (⟪((T†) ^ n) r, a⟫).re
      nlinarith
    have hα : 0 < κ * (κ - 1) := mul_pos hκ0 hκ1
    have hsq : ρ * U * ‖a‖ - (κ ^ 2 - κ) * ‖a‖ ^ 2 ≤ ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * (κ * (κ - 1)) * ‖a‖ - ρ * U)]
    have hρba : ρ * (⟪b, a⟫).re ≤ ρ * U * ‖a‖ := by nlinarith
    rw [hid, hcdef]
    linarith
  -- telescoping
  have htel := telescoping_lower_bound m hκ hmB hstep
  -- first-order estimate and `m 1`
  have hm1 : m 1 = (⟪E 1 (T x), x⟫).re := by
    have := hshift 0
    simpa using this
  have hfo := first_order_estimate (le_of_lt hρ) hQ hV hκ0.le hx (T := T)
  rw [← hEdef, ← hu, ← hm1] at hfo
  -- combine
  set s := ‖T x‖ ^ 2 with hs
  have hR0 : 0 ≤ R := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  set cU := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) with hcUdef
  have h2 : -c ≤ (κ - 1) * m 1 := by
    have := htel
    rw [div_le_iff₀ hκ1] at this
    linarith
  have ha : (κ - 1) * (ρ * U ^ 2) ≤ (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m 1 + s)) :=
    mul_le_mul_of_nonneg_left hfo hκ1.le
  have hb : 2 * κ * (-c) ≤ 2 * κ * ((κ - 1) * m 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hexp : (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m 1 + s)) =
      (κ - 1) * (ρ * κ ^ 2 + ρ * s - 2 * κ * s) - 2 * κ * ((κ - 1) * m 1) := by ring
  have hcexp : 2 * κ * (-c) = -(2 * κ * cU) - 2 * κ * MT ^ 2 * R := by
    rw [hcdef]; ring
  have h4 : 2 * κ * cU ≤ (κ - 1) * (ρ * U ^ 2) := by
    have e : 2 * κ * cU = ρ ^ 2 * U ^ 2 / (2 * (κ - 1)) := by
      rw [hcUdef]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have hle := mul_le_mul_of_nonneg_right (show ρ ≤ 2 * (κ - 1) ^ 2 by linarith)
      (show 0 ≤ ρ * U ^ 2 by positivity)
    have e1 : ρ ^ 2 * U ^ 2 = ρ * (ρ * U ^ 2) := by ring
    have e2 : (κ - 1) * (ρ * U ^ 2) * (2 * (κ - 1)) = 2 * (κ - 1) ^ 2 * (ρ * U ^ 2) := by ring
    linarith
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- An almost norming unit vector. -/
theorem exists_unit_lt_norm_apply (T : H →L[ℂ] H) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖T‖) :
    ∃ x : H, ‖x‖ = 1 ∧ r < ‖T x‖ := by
  obtain ⟨y, hy1, hy⟩ := T.exists_lt_apply_of_lt_opNorm hr
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    linarith
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hny.ne']
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    have h1 : 1 ≤ ‖y‖⁻¹ := one_le_inv₀ hny |>.2 hy1.le
    nlinarith [norm_nonneg (T y)]

/-- **Perturbed `ρ`-dilations** (Lorist–Schwenninger, Remark 2(ii)), on arbitrary complex
Hilbert spaces and without ultrapowers. -/
theorem crouzeix_perturbed_rho_dilation {ρ : ℝ} (hρ : 0 < ρ) {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖perturbation ρ T Q V n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → perturbation ρ T Q V n * T = T * perturbation ρ T Q V n) :
    ‖T‖ ≤ max ρ (1 + Real.sqrt (ρ / 2)) := by
  obtain ⟨M, hE⟩ := hbdd
  by_contra hcon
  push Not at hcon
  set κ := ‖T‖ with hκdef
  have hκρ : ρ < κ := lt_of_le_of_lt (le_max_left _ _) hcon
  have hκs : 1 + Real.sqrt (ρ / 2) < κ := lt_of_le_of_lt (le_max_right _ _) hcon
  have hsq0 : 0 ≤ Real.sqrt (ρ / 2) := Real.sqrt_nonneg _
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hρκ : ρ / 2 ≤ (κ - 1) ^ 2 := by
    have h1 : Real.sqrt (ρ / 2) ^ 2 = ρ / 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (ρ / 2) ≤ κ - 1 := by linarith
    nlinarith
  set C := 2 * κ * (ρ + M) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set g : ℝ → ℝ := fun ε => (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ))
    + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) with hg
  have hg0 : g 0 < 0 := by
    simp only [hg, sub_zero, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    have : (κ - 1) * (ρ * κ ^ 2 + κ ^ 2 * (ρ - 2 * κ)) = 2 * (κ - 1) * κ ^ 2 * (ρ - κ) := by ring
    rw [this]
    have : 0 < 2 * (κ - 1) * κ ^ 2 := by positivity
    nlinarith
  have hgc : ContinuousAt g 0 := by
    simp only [hg]
    fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε < 0 ∧ ε < κ) ∧ ε ∈ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < 0 := hgc.eventually (gt_mem_nhds hg0)
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < κ := gt_mem_nhds hκ0
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨ε, ⟨hgε, hεκ⟩, hε0'⟩ := hev.exists
  have hε0 : 0 < ε := hε0'
  obtain ⟨x, hx, hTx⟩ := exists_unit_lt_norm_apply T (r := κ - ε) (by linarith) (by linarith)
  have hkey := key_inequality hρ hQ hV hE hc hκ1 hρκ hx
  set s := ‖T x‖ ^ 2 with hs
  have hTxle : ‖T x‖ ≤ κ := by
    have := T.le_opNorm x
    rw [hx, mul_one] at this
    exact this
  have hs_lo : (κ - ε) ^ 2 ≤ s := pow_le_pow_left₀ (by linarith) hTx.le 2
  have hs_hi : s ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTxle 2
  have hr := norm_defect_sq_le (le_refl κ) hx (T := T)
  have hD0 : 0 ≤ κ ^ 2 - (κ - ε) ^ 2 := by nlinarith
  have hR : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤ κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2) := by
    have hsq : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤
        (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0]
      calc _ ≤ κ ^ 2 * (κ ^ 2 - s) := hr
        _ ≤ κ ^ 2 * (κ ^ 2 - (κ - ε) ^ 2) := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have h1 : (κ - 1) * (ρ * κ ^ 2 + ρ * s - 2 * κ * s) ≤
      (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h2 : C * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤
      C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) := mul_le_mul_of_nonneg_left hR hC0
  have : g ε = (κ - 1) * (ρ * κ ^ 2 + (κ - ε) ^ 2 * (ρ - 2 * κ))
      + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) := rfl
  linarith

/-- **Lorist–Schwenninger, Lemma 1**: if `E_n = 2 V† (Q†)ⁿ V - (T†)ⁿ` are uniformly bounded and
commute with `T`, then `‖T‖ ≤ 2`. -/
theorem crouzeix_perturbed_two_dilation {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖perturbation 2 T Q V n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → perturbation 2 T Q V n * T = T * perturbation 2 T Q V n) :
    ‖T‖ ≤ 2 := by
  have h := crouzeix_perturbed_rho_dilation (by norm_num) hQ hV hbdd hc
  have : Real.sqrt (2 / 2) = 1 := by norm_num
  rw [this] at h
  norm_num at h
  exact h

/-- **First-order estimate** (Lorist–Schwenninger, Remark 2(i)), with `ρ = 2`. If along almost
norming unit vectors `Re ⟪E₁ T x, x⟫ ≥ -c`, then `‖T‖ ≤ 1 + √(1 + c)`. Only the case `n = 1`
of the dilation identity is used, and no commutation hypothesis is needed. -/
theorem crouzeix_first_order_bound {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖) {c : ℝ} (hc0 : 0 ≤ 1 + c)
    (hm : ∀ ε > 0, ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - ε < ‖T x‖ ∧
      -c ≤ (⟪perturbation 2 T Q V 1 (T x), x⟫).re) :
    ‖T‖ ≤ 1 + Real.sqrt (1 + c) := by
  by_contra hcon
  push Not at hcon
  set κ := ‖T‖ with hκdef
  have hsq0 : 0 ≤ Real.sqrt (1 + c) := Real.sqrt_nonneg _
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hquad : 0 < κ ^ 2 - 2 * κ - c := by
    have h1 : Real.sqrt (1 + c) ^ 2 = 1 + c := Real.sq_sqrt hc0
    have h2 : Real.sqrt (1 + c) < κ - 1 := by linarith
    nlinarith
  set g : ℝ → ℝ := fun ε => (κ - ε) ^ 2 * (1 - κ) + κ ^ 2 + κ * c with hg
  have hg0 : g 0 < 0 := by
    simp only [hg, sub_zero]
    nlinarith
  have hgc : ContinuousAt g 0 := by
    simp only [hg]
    fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε < 0 ∧ ε < κ) ∧ ε ∈ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < 0 := hgc.eventually (gt_mem_nhds hg0)
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < κ := gt_mem_nhds hκ0
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨ε, ⟨hgε, hεκ⟩, hε0'⟩ := hev.exists
  have hε0 : 0 < ε := hε0'
  obtain ⟨x, hx, hTx, hmx⟩ := hm ε hε0
  have hfo := first_order_estimate (ρ := 2) (by norm_num) hQ hV hκ0.le hx (T := T)
  set s := ‖T x‖ ^ 2 with hs
  have hs_lo : (κ - ε) ^ 2 ≤ s := pow_le_pow_left₀ (by linarith) hTx.le 2
  have hU := sq_nonneg ‖(Q†) (V (T x)) - (κ : ℂ) • V x‖
  have h1 : 0 ≤ s * (1 - κ) + κ ^ 2 + κ * c := by nlinarith
  have h2 : s * (1 - κ) ≤ (κ - ε) ^ 2 * (1 - κ) := by nlinarith
  have : g ε = (κ - ε) ^ 2 * (1 - κ) + κ ^ 2 + κ * c := rfl
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- Almost norming unit vectors exist for every tolerance as soon as `T ≠ 0`. -/
theorem exists_unit_almost_norming (T : H →L[ℂ] H) (hT : 0 < ‖T‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - ε < ‖T x‖ := by
  obtain ⟨x, hx, hTx⟩ := exists_unit_lt_norm_apply T (r := max (‖T‖ - ε) 0) (le_max_right _ _)
    (max_lt (by linarith) hT)
  exact ⟨x, hx, lt_of_le_of_lt (le_max_left _ _) hTx⟩

/-- Remark 2(i) with `m₁ ≥ -c` for all unit vectors. -/
theorem crouzeix_first_order_bound_of_forall {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖) {c : ℝ} (hc0 : 0 ≤ 1 + c)
    (hm : ∀ x : H, ‖x‖ = 1 → -c ≤ (⟪perturbation 2 T Q V 1 (T x), x⟫).re) :
    ‖T‖ ≤ 1 + Real.sqrt (1 + c) := by
  rcases (norm_nonneg T).eq_or_lt with hT | hT
  · rw [← hT]; positivity
  · exact crouzeix_first_order_bound hQ hV hc0 fun ε hε => by
      obtain ⟨x, hx, hTx⟩ := exists_unit_almost_norming T hT hε
      exact ⟨x, hx, hTx, hm x hx⟩

/-- Remark 2(i) with `m₁ ≥ -1`: the Crouzeix–Palencia constant `1 + √2`. -/
theorem crouzeix_first_order_one_add_sqrt_two {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hm : ∀ x : H, ‖x‖ = 1 → -1 ≤ (⟪perturbation 2 T Q V 1 (T x), x⟫).re) :
    ‖T‖ ≤ 1 + Real.sqrt 2 := by
  have h := crouzeix_first_order_bound_of_forall hQ hV (c := 1) (by norm_num) hm
  norm_num at h
  exact h

/-- Remark 2(i) with `m₁ ≥ 0`: the constant `2` from the first-order identity alone. -/
theorem crouzeix_first_order_two {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hm : ∀ x : H, ‖x‖ = 1 → 0 ≤ (⟪perturbation 2 T Q V 1 (T x), x⟫).re) :
    ‖T‖ ≤ 2 := by
  have h := crouzeix_first_order_bound_of_forall hQ hV (c := 0) (by norm_num)
    (fun x hx => by simpa using hm x hx)
  norm_num at h
  linarith

/-! ### The abstract reduction (Section 3(iv)) -/

/-- The adjoint of a compression `V† X V` is `V† X† V`. -/
theorem adjoint_compression (V : H →L[ℂ] K) (X : K →L[ℂ] K) :
    ((V†) ∘L X ∘L V)† = (V†) ∘L (X†) ∘L V := by
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- **Abstract form** (Lorist–Schwenninger, Section 3(iv)). Let `A` be a commutative normed
ring, `θ : A → L(H)` a bounded multiplicative map, `α : A → A` bounded, and `π : A → L(K)` a
contractive multiplicative map with an isometry `V` such that
`V† π(g) V = (θ(g) + θ(α g)†) / 2` for all `g`. Then `‖θ f‖ ≤ 2` whenever `‖f‖ ≤ 1`.
In the setting of the paper, `V` and `π` are provided by Arveson's extension theorem and
Stinespring's dilation theorem applied to a completely positive `Φ`; these results are not
formalized here. -/
theorem abstract_dilation_bound {A : Type*} [NormedCommRing A]
    (θ : A →* (H →L[ℂ] H)) (π : A →* (K →L[ℂ] K)) (α : A → A) (V : H →L[ℂ] K)
    (hV : ∀ x, ‖V x‖ = ‖x‖) {Cθ Cα : ℝ} (hθ : ∀ g, ‖θ g‖ ≤ Cθ * ‖g‖)
    (hα : ∀ g, ‖α g‖ ≤ Cα * ‖g‖) (hπ : ∀ g, ‖π g‖ ≤ ‖g‖)
    (hΦ : ∀ g, (V†) ∘L π g ∘L V = (1 / 2 : ℂ) • (θ g + (θ (α g))†))
    {f : A} (hf : ‖f‖ ≤ 1) : ‖θ f‖ ≤ 2 := by
  have hE : ∀ n, perturbation 2 (θ f) (π f) V n = θ (α (f ^ n)) := by
    intro n
    have h1 : (π f)† ^ n = (π (f ^ n))† := by
      rw [map_pow, ← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    have h2 : (θ f)† ^ n = (θ (f ^ n))† := by
      rw [map_pow, ← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    have h3 : (V†) ∘L (π (f ^ n))† ∘L V = (1 / 2 : ℂ) • ((θ (f ^ n))† + θ (α (f ^ n))) := by
      rw [← adjoint_compression, hΦ, LinearIsometryEquiv.map_smulₛₗ, map_add, adjoint_adjoint]
      simp [map_ofNat, one_div]
    rw [perturbation, h1, h2, h3, smul_smul]
    norm_num
  have hfn : ∀ n, 1 ≤ n → ‖f ^ n‖ ≤ 1 := fun n hn =>
    (norm_pow_le' f (by omega)).trans (pow_le_one₀ (norm_nonneg _) hf)
  refine crouzeix_perturbed_two_dilation (hπ f |>.trans hf) hV ⟨|Cθ| * (|Cα| * 1), ?_⟩ ?_
  · intro n hn
    rw [hE]
    calc ‖θ (α (f ^ n))‖ ≤ Cθ * ‖α (f ^ n)‖ := hθ _
      _ ≤ |Cθ| * ‖α (f ^ n)‖ := by gcongr; exact le_abs_self _
      _ ≤ |Cθ| * (|Cα| * 1) := by
        gcongr
        calc ‖α (f ^ n)‖ ≤ Cα * ‖f ^ n‖ := hα _
          _ ≤ |Cα| * ‖f ^ n‖ := by gcongr; exact le_abs_self _
          _ ≤ |Cα| * 1 := by gcongr; exact hfn n hn
  · intro n _
    rw [hE, ← map_mul, ← map_mul, mul_comm]

/-- **The constant `1 + √2` from the first identity alone** (Lorist–Schwenninger, Section 3(iii)).
With `E_1 = 2 V† Q† V - T†` one has `T† T T† T = T† T (2 V† Q† V) T - T† T E_1 T`. If
`‖T† T E_1 T‖ ≤ ‖T‖²`, then `‖T‖⁴ ≤ 2‖T‖³ + ‖T‖²`, hence `‖T‖ ≤ 1 + √2`. Neither commutation of
`E_1` with `T` nor an ultrapower is used. -/
theorem cb_dilation_one_add_sqrt_two {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hE : ‖(T†) ∘L T ∘L perturbation 2 T Q V 1 ∘L T‖ ≤ ‖T‖ ^ 2) :
    ‖T‖ ≤ 1 + Real.sqrt 2 := by
  set κ := ‖T‖ with hκ
  set A := (T†) ∘L T with hA
  set D := (V†) ∘L (Q†) ∘L V with hD
  have hid : A ∘L A = ((2 : ℝ) : ℂ) • (A ∘L D ∘L T) - A ∘L perturbation 2 T Q V 1 ∘L T := by
    ext x
    simp [hA, hD, perturbation_apply, map_sub, map_smul]
  have hAA : ‖A ∘L A‖ = κ ^ 4 := by
    have hadj : A† = A := by simp [hA, adjoint_comp]
    have h1 := ContinuousLinearMap.norm_adjoint_comp_self A
    rw [hadj] at h1
    have h2 : ‖A‖ = κ * κ := by rw [hA]; exact ContinuousLinearMap.norm_adjoint_comp_self T
    rw [h1, h2]; ring
  have hDn : ‖D‖ ≤ 1 := by
    calc ‖D‖ ≤ ‖V†‖ * (‖Q†‖ * ‖V‖) := by
          rw [hD]; exact (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (1 * 1) := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          have := norm_le_one_of_isometry V hV
          gcongr
      _ = 1 := by ring
  have hAn : ‖A‖ ≤ κ ^ 2 := by
    rw [hA, ContinuousLinearMap.norm_adjoint_comp_self]; nlinarith
  have hterm : ‖((2 : ℝ) : ℂ) • (A ∘L D ∘L T)‖ ≤ 2 * κ ^ 3 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have : ‖A ∘L D ∘L T‖ ≤ κ ^ 2 * (1 * κ) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hAn ((opNorm_comp_le _ _).trans
        (mul_le_mul hDn le_rfl (norm_nonneg _) zero_le_one)) (norm_nonneg _) (by positivity))
    nlinarith
  have h4 : κ ^ 4 ≤ 2 * κ ^ 3 + κ ^ 2 := by
    rw [← hAA, hid]
    calc _ ≤ ‖((2 : ℝ) : ℂ) • (A ∘L D ∘L T)‖ + ‖A ∘L perturbation 2 T Q V 1 ∘L T‖ :=
          norm_sub_le _ _
      _ ≤ 2 * κ ^ 3 + κ ^ 2 := add_le_add hterm hE
  have hκ0 : 0 ≤ κ := norm_nonneg _
  rcases hκ0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have hq : κ ^ 2 ≤ 2 * κ + 1 := by
      have : κ ^ 2 * (κ ^ 2 - 2 * κ - 1) ≤ 0 := by nlinarith
      have hk2 : 0 < κ ^ 2 := by positivity
      nlinarith
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (κ - 1 - Real.sqrt 2)]

/-- The single-vector estimate of `key_inequality`, with commutation replaced by a defect bound `η`. -/
theorem key_inequality_defect {ρ M : ℝ} (hρ : 0 < ρ) {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hE : ∀ n, 1 ≤ n → ‖perturbation ρ T Q V n‖ ≤ M)
    {η : ℝ} {κ : ℝ} (hκ : 1 < κ) (hρκ : ρ / 2 ≤ (κ - 1) ^ 2) {x : H} (hx : ‖x‖ = 1)
    (hd : ∀ n : ℕ, |(⟪(T * perturbation ρ T Q V (n + 1) - perturbation ρ T Q V (n + 1) * T) x,
      ((T†) ^ n) x⟫).re| ≤ η) :
    0 ≤ (κ - 1) * (ρ * κ ^ 2 + ρ * ‖T x‖ ^ 2 - 2 * κ * ‖T x‖ ^ 2)
      + 2 * κ * (ρ + M) ^ 2 * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ + 2 * κ ^ 2 * η := by
  set E := perturbation ρ T Q V with hEdef
  set MT := ρ + M with hMT
  set u := (Q†) (V (T x)) - (κ : ℂ) • V x with hu
  set r := (T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x with hr
  set m : ℕ → ℝ := fun n => (⟪E n x, ((T†) ^ n) x⟫).re with hm
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 0 < κ - 1 := by linarith
  have hpow := fun {n : ℕ} (hn : 1 ≤ n) (y : H) =>
    norm_adjoint_pow_le (le_of_lt hρ) hQ hV hE hn y
  -- the sequence `m` is bounded
  have hmB : ∀ n, 1 ≤ n → |m n| ≤ M * MT := by
    intro n hn
    have e1 : ‖E n x‖ ≤ M := by
      have := mul_le_mul_of_nonneg_right (hE n hn) (norm_nonneg x)
      rw [hx, mul_one] at this
      exact (le_opNorm _ _).trans (by rw [hx, mul_one]; exact hE n hn)
    have e2 : ‖((T†) ^ n) x‖ ≤ MT := by simpa [hx] using hpow hn x
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hE n hn)
    calc |m n| ≤ ‖⟪E n x, ((T†) ^ n) x⟫‖ := Complex.abs_re_le_norm _
      _ ≤ ‖E n x‖ * ‖((T†) ^ n) x‖ := norm_inner_le_norm _ _
      _ ≤ M * MT := mul_le_mul e1 e2 (norm_nonneg _) hM0
  -- moving `E (n+1)` past `T`, up to the defect
  have hshift : ∀ n, |m (n + 1) - (⟪E (n + 1) (T x), ((T†) ^ n) x⟫).re| ≤ η := by
    intro n
    have e : m (n + 1) - (⟪E (n + 1) (T x), ((T†) ^ n) x⟫).re =
        (⟪(T * E (n + 1) - E (n + 1) * T) x, ((T†) ^ n) x⟫).re := by
      simp only [hm]
      rw [pow_succ', mul_apply_eq_comp, adjoint_inner_right, sub_apply, inner_sub_left,
        Complex.sub_re, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [e]; exact hd n
  -- the vector identity
  have hvec : ∀ n, (κ : ℂ) • E n x - E (n + 1) (T x) =
      ((κ ^ 2 - κ : ℝ) : ℂ) • ((T†) ^ n) x - (ρ : ℂ) • (V†) (((Q†) ^ n) u)
        + ((T†) ^ n) r := by
    intro n
    have hQ1 : ((Q†) ^ (n + 1)) (V (T x)) = ((Q†) ^ n) (u + (κ : ℂ) • V x) := by
      rw [pow_succ, mul_apply_eq_comp, hu, sub_add_cancel]
    have hT1 : ((T†) ^ (n + 1)) (T x) = ((T†) ^ n) (r + ((κ ^ 2 : ℝ) : ℂ) • x) := by
      rw [pow_succ, mul_apply_eq_comp, hr, sub_add_cancel]
    simp only [hEdef, perturbation_apply, hQ1, hT1, map_add, map_smul]
    push_cast
    module
  -- the one-step lower bound
  set U := ‖u‖ with hUdef
  set R := ‖r‖ with hRdef
  set c := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) + MT ^ 2 * R + η with hcdef
  have hstep : ∀ n, 1 ≤ n → -c ≤ κ * m n - m (n + 1) := by
    intro n hn
    set a := ((T†) ^ n) x with ha
    set b := (V†) (((Q†) ^ n) u) with hb
    have hsh := hshift n
    have hid : κ * m n - (⟪E (n + 1) (T x), a⟫).re =
        (κ ^ 2 - κ) * ‖a‖ ^ 2 - ρ * (⟪b, a⟫).re + (⟪((T†) ^ n) r, a⟫).re := by
      simp only [hm]
      have h1 : κ * (⟪E n x, a⟫).re - (⟪E (n + 1) (T x), a⟫).re =
          (⟪(κ : ℂ) • E n x - E (n + 1) (T x), a⟫).re := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
          Complex.re_ofReal_mul]
      rw [h1, hvec n, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have : RCLike.re ⟪a, a⟫ = ‖a‖ ^ 2 := inner_self_eq_norm_sq _
      simp only [RCLike.re_to_complex] at this
      rw [this]
    have hbU : ‖b‖ ≤ U :=
      (norm_adjoint_apply_le V hV _).trans (norm_adjoint_pow_apply_le Q hQ n u)
    have ha_le : ‖a‖ ≤ MT := by simpa [hx] using hpow hn x
    have hba : (⟪b, a⟫).re ≤ U * ‖a‖ := by
      have := re_inner_le_norm (𝕜 := ℂ) b a
      simp only [RCLike.re_to_complex] at this
      exact this.trans (by gcongr)
    have hra : -(MT ^ 2 * R) ≤ (⟪((T†) ^ n) r, a⟫).re := by
      have h1 : |(⟪((T†) ^ n) r, a⟫).re| ≤ ‖((T†) ^ n) r‖ * ‖a‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖((T†) ^ n) r‖ * ‖a‖ ≤ (MT * R) * MT := by
        gcongr
        · exact (norm_nonneg _).trans (hpow hn r)
        · exact hpow hn r
      have h3 := neg_abs_le (⟪((T†) ^ n) r, a⟫).re
      nlinarith
    have hα : 0 < κ * (κ - 1) := mul_pos hκ0 hκ1
    have hsq : ρ * U * ‖a‖ - (κ ^ 2 - κ) * ‖a‖ ^ 2 ≤ ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * (κ * (κ - 1)) * ‖a‖ - ρ * U)]
    have hρba : ρ * (⟪b, a⟫).re ≤ ρ * U * ‖a‖ := by nlinarith
    have hsh' := (abs_le.1 hsh).2
    rw [hcdef]
    linarith
  -- telescoping
  have htel := telescoping_lower_bound m hκ hmB hstep
  -- first-order estimate and `m 1`
  have hm1 : |m 1 - (⟪E 1 (T x), x⟫).re| ≤ η := by
    have := hshift 0
    simpa using this
  have hfo := first_order_estimate (le_of_lt hρ) hQ hV hκ0.le hx (T := T)
  rw [← hEdef, ← hu] at hfo
  set m1' := (⟪E 1 (T x), x⟫).re with hm1'
  have hm1l := (abs_le.1 hm1).2
  -- combine
  set s := ‖T x‖ ^ 2 with hs
  have hR0 : 0 ≤ R := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  set cU := ρ ^ 2 * U ^ 2 / (4 * (κ * (κ - 1))) with hcUdef
  have h2 : -c ≤ (κ - 1) * m 1 := by
    have := htel
    rw [div_le_iff₀ hκ1] at this
    linarith
  have ha : (κ - 1) * (ρ * U ^ 2) ≤ (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m1' + s)) :=
    mul_le_mul_of_nonneg_left hfo hκ1.le
  have hmm : (κ - 1) * m 1 - (κ - 1) * η ≤ (κ - 1) * m1' := by nlinarith
  have hb : 2 * κ * (-c) ≤ 2 * κ * ((κ - 1) * m 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hexp : (κ - 1) * (ρ * s + ρ * κ ^ 2 - 2 * κ * (m1' + s)) =
      (κ - 1) * (ρ * κ ^ 2 + ρ * s - 2 * κ * s) - 2 * κ * ((κ - 1) * m1') := by ring
  have hb' : 2 * κ * ((κ - 1) * m 1 - (κ - 1) * η) ≤ 2 * κ * ((κ - 1) * m1') :=
    mul_le_mul_of_nonneg_left hmm (by linarith)
  have hcexp : 2 * κ * (-c) = -(2 * κ * cU) - 2 * κ * MT ^ 2 * R - 2 * κ * η := by
    rw [hcdef]; ring
  have h4 : 2 * κ * cU ≤ (κ - 1) * (ρ * U ^ 2) := by
    have e : 2 * κ * cU = ρ ^ 2 * U ^ 2 / (2 * (κ - 1)) := by
      rw [hcUdef]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have hle := mul_le_mul_of_nonneg_right (show ρ ≤ 2 * (κ - 1) ^ 2 by linarith)
      (show 0 ≤ ρ * U ^ 2 by positivity)
    have e1 : ρ ^ 2 * U ^ 2 = ρ * (ρ * U ^ 2) := by ring
    have e2 : (κ - 1) * (ρ * U ^ 2) * (2 * (κ - 1)) = 2 * (κ - 1) ^ 2 * (ρ * U ^ 2) := by ring
    linarith
  linarith


/-- **Commutator defect.** Lemma 1 of Lorist–Schwenninger with `ρ = 2`, where the operators
`E_n` need not commute with `T`: it suffices that the defect
`|Re ⟪(T E_{n+1} - E_{n+1} T) y, (T†)ⁿ y⟫| ≤ η ‖y‖²` holds for all `n ≥ 0` and all `y`. Then
`‖T‖ ≤ (3 + √(1 + 4η)) / 2`; for `η = 0` this is `‖T‖ ≤ 2`. -/
theorem perturbed_two_dilation_commutator_defect {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖perturbation 2 T Q V n‖ ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ (n : ℕ) (y : H),
      |(⟪(T * perturbation 2 T Q V (n + 1) - perturbation 2 T Q V (n + 1) * T) y,
        ((T†) ^ n) y⟫).re| ≤ η * ‖y‖ ^ 2) :
    ‖T‖ ≤ (3 + Real.sqrt (1 + 4 * η)) / 2 := by
  obtain ⟨M, hE⟩ := hbdd
  by_contra hcon
  push Not at hcon
  set κ := ‖T‖ with hκdef
  set q := Real.sqrt (1 + 4 * η) with hq
  have hq2 : q ^ 2 = 1 + 4 * η := Real.sq_sqrt (by linarith)
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hκ2 : 2 < κ := by linarith
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hquad : η < (κ - 1) * (κ - 2) := by
    have h1 : 0 < κ - (3 + q) / 2 := by linarith
    have h2 : 0 < κ - (3 - q) / 2 := by linarith
    have := mul_pos h1 h2
    nlinarith
  have hρκ : (2 : ℝ) / 2 ≤ (κ - 1) ^ 2 := by nlinarith
  set C := 2 * κ * ((2 : ℝ) + M) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set g : ℝ → ℝ := fun ε => (κ - 1) * (2 * κ ^ 2 + (κ - ε) ^ 2 * (2 - 2 * κ))
    + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) + 2 * κ ^ 2 * η with hg
  have hg0 : g 0 < 0 := by
    simp only [hg, sub_zero, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    have e : (κ - 1) * (2 * κ ^ 2 + κ ^ 2 * (2 - 2 * κ)) + 2 * κ ^ 2 * η
        = 2 * κ ^ 2 * (η - (κ - 1) * (κ - 2)) := by ring
    rw [e]
    have : 0 < 2 * κ ^ 2 := by positivity
    nlinarith
  have hgc : ContinuousAt g 0 := by
    simp only [hg]
    fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε < 0 ∧ ε < κ) ∧ ε ∈ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < 0 := hgc.eventually (gt_mem_nhds hg0)
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < κ := gt_mem_nhds hκ0
    exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨ε, ⟨hgε, hεκ⟩, hε0'⟩ := hev.exists
  have hε0 : 0 < ε := hε0'
  obtain ⟨x, hx, hTx⟩ := exists_unit_lt_norm_apply T (r := κ - ε) (by linarith) (by linarith)
  have hdx : ∀ n : ℕ, |(⟪(T * perturbation 2 T Q V (n + 1) - perturbation 2 T Q V (n + 1) * T) x,
      ((T†) ^ n) x⟫).re| ≤ η := fun n => by simpa [hx] using hd n x
  have hkey := key_inequality_defect (ρ := 2) (by norm_num) hQ hV hE hκ1 hρκ hx hdx
  set s := ‖T x‖ ^ 2 with hs
  have hTxle : ‖T x‖ ≤ κ := by
    have := T.le_opNorm x
    rw [hx, mul_one] at this
    exact this
  have hs_lo : (κ - ε) ^ 2 ≤ s := pow_le_pow_left₀ (by linarith) hTx.le 2
  have hs_hi : s ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTxle 2
  have hr := norm_defect_sq_le (le_refl κ) hx (T := T)
  have hD0 : 0 ≤ κ ^ 2 - (κ - ε) ^ 2 := by nlinarith
  have hR : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤ κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2) := by
    have hsq : ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤
        (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD0]
      calc _ ≤ κ ^ 2 * (κ ^ 2 - s) := hr
        _ ≤ κ ^ 2 * (κ ^ 2 - (κ - ε) ^ 2) := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have h1 : (κ - 1) * (2 * κ ^ 2 + 2 * s - 2 * κ * s) ≤
      (κ - 1) * (2 * κ ^ 2 + (κ - ε) ^ 2 * (2 - 2 * κ)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h2 : C * ‖(T†) (T x) - ((κ ^ 2 : ℝ) : ℂ) • x‖ ≤
      C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) := mul_le_mul_of_nonneg_left hR hC0
  have : g ε = (κ - 1) * (2 * κ ^ 2 + (κ - ε) ^ 2 * (2 - 2 * κ))
      + C * (κ * Real.sqrt (κ ^ 2 - (κ - ε) ^ 2)) + 2 * κ ^ 2 * η := rfl
  linarith

/-- The defect bound is at most `2 + η`. -/
theorem perturbed_two_dilation_commutator_defect' {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hbdd : ∃ M, ∀ n, 1 ≤ n → ‖perturbation 2 T Q V n‖ ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ (n : ℕ) (y : H),
      |(⟪(T * perturbation 2 T Q V (n + 1) - perturbation 2 T Q V (n + 1) * T) y,
        ((T†) ^ n) y⟫).re| ≤ η * ‖y‖ ^ 2) :
    ‖T‖ ≤ 2 + η := by
  have h := perturbed_two_dilation_commutator_defect hQ hV hbdd hη hd
  have hq2 : Real.sqrt (1 + 4 * η) ^ 2 = 1 + 4 * η := Real.sq_sqrt (by linarith)
  have hle : Real.sqrt (1 + 4 * η) ≤ 1 + 2 * η := by
    nlinarith [Real.sqrt_nonneg (1 + 4 * η), sq_nonneg (Real.sqrt (1 + 4 * η) - 1 - 2 * η)]
  linarith


/-- As the commutator defect `η` tends to `0`, the bound `(3 + √(1 + 4η)) / 2` of
`perturbed_two_dilation_commutator_defect` tends to the Crouzeix constant `2`. -/
theorem defect_bound_tendsto_two :
    Tendsto (fun η : ℝ => (3 + Real.sqrt (1 + 4 * η)) / 2) (𝓝 0) (𝓝 2) := by
  have hcont : ContinuousAt (fun η : ℝ => (3 + Real.sqrt (1 + 4 * η)) / 2) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.add continuousAt_const
    apply Real.continuous_sqrt.continuousAt.comp
    fun_prop
  have h0 : (3 + Real.sqrt (1 + 4 * (0 : ℝ))) / 2 = 2 := by
    rw [mul_zero, add_zero, Real.sqrt_one]; norm_num
  have htend := hcont.tendsto
  rwa [h0] at htend

end OperatorTheoryNotes.CrouzeixPerturbedDilation

#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.telescoping_lower_bound
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.perturbation_apply
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.norm_le_one_of_isometry
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.norm_adjoint_apply_le
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.norm_adjoint_pow_apply_le
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.norm_adjoint_pow_le
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.norm_defect_sq_le
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.first_order_estimate
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.key_inequality
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.exists_unit_lt_norm_apply
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_perturbed_rho_dilation
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_perturbed_two_dilation
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_first_order_bound
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.exists_unit_almost_norming
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_first_order_bound_of_forall
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_first_order_one_add_sqrt_two
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.crouzeix_first_order_two
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.adjoint_compression
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.abstract_dilation_bound
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.cb_dilation_one_add_sqrt_two
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.key_inequality_defect
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.perturbed_two_dilation_commutator_defect
#print axioms OperatorTheoryNotes.CrouzeixPerturbedDilation.perturbed_two_dilation_commutator_defect'
