import Mathlib
import OperatorTheoryNotes.CrouzeixPerturbedDilation

/-!
# Numerical annuli, extremal rigidity for perturbed `2`-dilations, and the complete COR
counterexample

## (C) Crouzeix's numerical-annulus constant

`annulusConst R = 2 + √(4 + 2 / (R² + 1))` is the constant of Crouzeix's numerical-annulus
estimate (arXiv:2512.11813). We prove its algebraic identity, the bounds
`4 < annulusConst R ≤ 2 + √5` for `R ≥ 1`, and its antitonicity; likewise for the quantum-annulus
constant `quantumConst R = 1 + √(1 + 2/(R²+1))`.

Machine-checked parts of the proof in arXiv:2512.11813 (matrices `w(A) < R`, `w(A⁻¹) < R`):

* (C2) the extremal-pair reduction `K² ≤ 2aK + b ⇒ K ≤ a + √(a² + b)` and its specialisation
  to `a ≤ 2`, `b ≤ 2/(R²+1)` (`le_annulusConst_of_sq_le`), resp. `a ≤ 1` (quantum case);
* (C3) the Hilbert-space extremal-vector inequality
  `‖F x‖² ≤ ‖S − c₁‖ ‖F x‖ + |⟪F (G − c₂) x, x⟫|` for `S = F + G†`, `FG = GF`, `⟪F x, x⟫ = 0`;
* (C4) positivity of the double-layer kernels on both boundary circles, via the congruence
  identities `X (σ Y* + σ̄ Y) X* = σ X + σ̄ X*` (`X Y = 1`) and
  `2 Y Y* − σ Y* − σ̄ Y = A (2 − σ̄ B* − σ B) A*` (`Y = σ − A`, `A B = 1`);
* (C5) the pointwise kernel identities of Lemma 1 (arXiv:2512.11813v1 has a single lemma; `lem8` is its TeX label);
* (C6) the trivial case of diagonal operators (constant `1`).

Not formalized (cited): existence of an extremal inner function `f₀` and of the maximising
vector with `⟪f₀(A)x₀, x₀⟫ = 0`, the representing-measure bound for `⟪f₀(A)(g₀(A) − c₂)x₀, x₀⟫`,
the Poisson-integral evaluations of Lemma 1, and the integral identity `S(1, A) = 2 I`.
For operators on infinite-dimensional spaces see Crouzeix–Greenbaum, arXiv:2609.22460v2, §4.3
(`K ≤ 4` when `w(A) < R` and `w(A⁻¹) < R`; better than the constant `annulusConst R > 4`
formalized here), and Lorist–Schwenninger, arXiv:2608.03841v2, §3(v) (quantum annulus,
constant `2`). For the completely bounded setting see the OpenAI manuscripts cited in (A3) below.

Discrepancy recorded: the closing displays of Section 4 of arXiv:2512.11813 write `2/(R+1)`
where Lemma 1 gives `2/(R²+1)`; the introduction's constants (used here) are the justified ones
(`two_div_sq_add_one_le_two_div_add_one`).

## (B) Extremal rigidity for the Lorist–Schwenninger perturbed `2`-dilation

In the setting of `CrouzeixPerturbedDilation.key_inequality` with `ρ = 2`, if `‖T‖ ≤ 2` and the
norm is attained at a unit vector `x`, then `T† T x = 4 x` (`extremal_forces_defect_zero`), and
every step of the telescoping argument is an equality (`extremal_forces_all_step_defects_zero`):
`2 mₙ - mₙ₊₁ = -U²/2`, `U² = -2 m₁` and `‖(T†)ⁿ x‖ = U/2` for all `n ≥ 1`.

## (A) Numerical radius of the nilpotent and the complete COR counterexample

(A1) For `J = [[0, 1], [0, 0]]` on `ℂ²`, `‖J‖ = 1 = 2 w(J)`: the classical constant `2` in
`‖A‖ ≤ 2 w(A)` is attained. This is *not* a counterexample to anything.

(A2) The exact counterexample of arXiv:2608.27346v4 (Theorem 1.3; Lemmas 8.1–8.4, Corollary 8.5) to the complete
Clouâtre–Ostermann–Ransford conjecture (cf. J. Operator Theory 90(1) (2023) 209–221): the algebra
`𝒜 = {X(a,c,u) = aP + c(I-P) + uN} ⊂ M₃(ℂ)`, the homomorphism `θ(X(a,c,u)) = [[a, 16u/19],[0, c]]`,
the antilinear map `α`, and the witness `B = 2P + 6N - I`. Machine-checked here:

* the algebra: `P² = P`, `PN = N`, `NP = N² = 0`, the product formula, `θ` unital, multiplicative
  and injective on `𝒜`, `𝒜 ∩ 𝒜* = ℂ I`, noncommutativity, `α(I) = I`, `α(P)`, `α(N)`;
* the strict norm violation `2 ‖B‖ < ‖θ(B)‖` (`cor_counterexample_norm_violation`);
* the rational positivity certificates: `v* w = 0`, `‖v‖² = 17`, `‖w‖² = 21`, positivity of the
  Gram matrix `G`, `Γ_Φ = Φ_{θ,α}` on `𝒜`, `M M⁻¹ = I`, the exact value of `D₀ Q D₀` and its
  positive definiteness by diagonal dominance.

Not formalized, and cited from the paper: the passage from these certificates to complete
positivity (Choi's theorem) and complete contractivity (Arveson) of `Γ_Φ` and of the completion
`Γ_α`, hence the statement that `α` and `Φ_{θ,α}` are complete contractions.

(A3) Exact real-algebraic constants of arXiv:2608.27346: `χ(r) = (1 + √(1 − r²))/r` with
`χ(1/√2) = 1 + √2`, `χ(4/5) = 2`, `2 ≤ χ(r) ↔ r ≤ 4/5` (the `q`-numerical complete spectral
constants for `d = 2, 3`), and the polynomial facts of the `τ`-optimisation lemma.
For sharp constants of scaled `q`-numerical ranges see also Aouichaoui–O'Loughlin,
arXiv:2608.09866, Theorem 2.2 and Corollary 2.3 (exact constant
`max{1, 2|q|/(1 + √(1 − |q|²))}`), and Kaunisto–O'Loughlin–Virtanen, arXiv:2610.00443,
Theorem 2.2 and Corollary 3.1.

Status of the complete (cb) Crouzeix conjecture: the method of Lorist–Schwenninger does not give
the cb version (arXiv:2608.03841v2, §3(iv)). The complete Crouzeix conjecture with constant `2`,
in all dimensions and for operators on any Hilbert space, is proved in manuscripts of OpenAI
(23 and 26 Sep 2026, result family 325 of github.com/openai/math). It is formalized in Lean
(`OAI.CrouzeixHilbert.hilbert`, `OAI.DirectCrouzeix.complete_crouzeix`) and was independently
rebuilt (Beltran12138/oai-math-recheck); the manuscripts are not peer reviewed. For `d ≤ 3` see
Åhag–Czyż–Virtanen (arXiv:2608.27346) and Looi (arXiv:2611.01416). The status of the cb analogue
of Jin's rigidity theorem (`ψ(A) = 2 ⇒ W(A)` is a disc) has not been checked. Not addressed here:
the correct class of algebras for the complete COR conjecture.
-/

open scoped InnerProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap Filter Topology

namespace OperatorTheoryNotes.CompleteCorAndNumericalAnnuli

/-! ### (C) The Crouzeix numerical-annulus constant `2 + √(4 + 2/(R²+1))` -/

/-- Crouzeix's numerical-annulus constant (`arXiv:2512.11813`). -/
noncomputable def annulusConst (R : ℝ) : ℝ := 2 + Real.sqrt (4 + 2 / (R ^ 2 + 1))

/-- The radicand is positive for every real `R`. -/
theorem annulus_radicand_pos (R : ℝ) : 0 < 4 + 2 / (R ^ 2 + 1) := by
  have h : 0 < R ^ 2 + 1 := by positivity
  have : 0 < 2 / (R ^ 2 + 1) := by positivity
  linarith

/-- Exact algebraic defining identity: `(annulusConst R − 2)² · (R² + 1) = 4 R² + 6`. -/
theorem annulus_const_identity (R : ℝ) :
    (annulusConst R - 2) ^ 2 * (R ^ 2 + 1) = 4 * R ^ 2 + 6 := by
  have hpos : 0 < R ^ 2 + 1 := by positivity
  have hrad : (annulusConst R - 2) ^ 2 = 4 + 2 / (R ^ 2 + 1) := by
    unfold annulusConst
    rw [add_sub_cancel_left, Real.sq_sqrt (le_of_lt (annulus_radicand_pos R))]
  rw [hrad]
  field_simp
  ring

/-- Lower bound: `annulusConst R > 4` for all real `R`. -/
theorem annulus_const_gt_four (R : ℝ) : 4 < annulusConst R := by
  unfold annulusConst
  have h : (2 : ℝ) < Real.sqrt (4 + 2 / (R ^ 2 + 1)) := by
    have h4 : (4 : ℝ) < 4 + 2 / (R ^ 2 + 1) := by
      have : 0 < R ^ 2 + 1 := by positivity
      have : 0 < 2 / (R ^ 2 + 1) := by positivity
      linarith
    have := Real.sqrt_lt_sqrt (by norm_num) h4
    rwa [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  linarith

/-- Upper bound at `R ≥ 1`: `annulusConst R ≤ 2 + √5`, with equality only at `R = 1`. -/
theorem annulus_const_le (R : ℝ) (hR : 1 ≤ R) : annulusConst R ≤ 2 + Real.sqrt 5 := by
  unfold annulusConst
  have hle : 4 + 2 / (R ^ 2 + 1) ≤ 5 := by
    have h2 : (2 : ℝ) ≤ R ^ 2 + 1 := by nlinarith
    have hpos : 0 < R ^ 2 + 1 := by positivity
    have : 2 / (R ^ 2 + 1) ≤ 2 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  have := Real.sqrt_le_sqrt hle
  linarith

/-- Antitonicity: `annulusConst` is nonincreasing in `R` on `[0, ∞)`. -/
theorem annulus_const_antitone {R R' : ℝ} (hR : 0 ≤ R) (hle : R ≤ R') :
    annulusConst R' ≤ annulusConst R := by
  unfold annulusConst
  have hpos : 0 < R ^ 2 + 1 := by positivity
  have hpos' : 0 < R' ^ 2 + 1 := by positivity
  have hsq : R ^ 2 ≤ R' ^ 2 := by nlinarith
  have hdiv : 2 / (R' ^ 2 + 1) ≤ 2 / (R ^ 2 + 1) := by
    apply div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
  have := Real.sqrt_le_sqrt (by linarith : 4 + 2 / (R' ^ 2 + 1) ≤ 4 + 2 / (R ^ 2 + 1))
  linarith

/-- Trivial Laurent-split operator bound: for bounded operators on a normed space,
`‖P + Q‖ ≤ ‖P‖ + ‖Q‖`.  This is the elementary reduction behind the annulus decomposition
`‖p(A) + q(A⁻¹)‖ ≤ ‖p(A)‖ + ‖q(A⁻¹)‖`; the *sharp* Crouzeix constant `annulusConst R` on the
right-hand side is not formalized here. -/
theorem laurent_split_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (P Q : E →L[ℂ] F) :
    ‖P + Q‖ ≤ ‖P‖ + ‖Q‖ := norm_add_le P Q

/-! ### (B) Extremal rigidity for the perturbed `2`-dilation -/

section Rigidity

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open OperatorTheoryNotes.CrouzeixPerturbedDilation

/-- If `‖T‖ ≤ 2` and `‖T x‖ = 2` for a unit vector `x`, then `T† (T x) = 4 • x`. -/
theorem extremal_forces_defect_zero {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 2) {x : H}
    (hx : ‖x‖ = 1) (hTx : ‖T x‖ = 2) :
    (T†) (T x) = ((4 : ℝ) : ℂ) • x := by
  have hdef := norm_defect_sq_le (T := T) (κ := 2) hT hx
  rw [hTx] at hdef
  have hzero : (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2 - (2 : ℝ) ^ 2) = 0 := by ring
  rw [hzero] at hdef
  have hnn : 0 ≤ ‖(T†) (T x) - (((2 : ℝ) ^ 2 : ℝ) : ℂ) • x‖ ^ 2 := by positivity
  have heq : ‖(T†) (T x) - (((2 : ℝ) ^ 2 : ℝ) : ℂ) • x‖ ^ 2 = 0 := le_antisymm hdef hnn
  have hvec : (T†) (T x) - (((2 : ℝ) ^ 2 : ℝ) : ℂ) • x = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp heq
  rw [sub_eq_zero] at hvec
  rw [hvec]
  norm_num

/-- In the perturbed `2`-dilation setting (`Q` a contraction, `V` an isometry), if `‖T x‖ = 2`
for a unit vector `x`, then `Re ⟪E₁ (T x), x⟫ ≤ 0`, where `E₁ = perturbation 2 T Q V 1`. -/
theorem extremal_first_order_nonpos {T : H →L[ℂ] H} {Q : K →L[ℂ] K} {V : H →L[ℂ] K}
    (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖) {x : H} (hx : ‖x‖ = 1) (hTx : ‖T x‖ = 2) :
    (⟪perturbation 2 T Q V 1 (T x), x⟫_ℂ).re ≤ 0 := by
  have hfo := first_order_estimate (ρ := 2) (by norm_num) (T := T) (Q := Q) (V := V)
    hQ hV (κ := 2) (by norm_num) hx
  rw [hTx] at hfo
  have hnn : 0 ≤ (2 : ℝ) * ‖(Q†) (V (T x)) - ((2 : ℝ) : ℂ) • V x‖ ^ 2 := by positivity
  nlinarith [hfo, hnn]

/-- **All-order extremal rigidity.** In the setting of `key_inequality` with `ρ = κ = 2`, assume
`‖T‖ ≤ 2` and `‖T x‖ = 2` for a unit vector `x`. Put `m n = Re ⟪E n x, (T†)ⁿ x⟫` and
`U = ‖Q† V T x - 2 V x‖`. Then every step inequality of the telescoping argument is an equality:
`2 m n - m (n + 1) = -U² / 2` for all `n ≥ 1`, the first-order estimate is an equality
`U² = -2 m 1`, and `‖(T†)ⁿ x‖ = U / 2` for all `n ≥ 1`. -/
theorem extremal_forces_all_step_defects_zero {M : ℝ} {T : H →L[ℂ] H} {Q : K →L[ℂ] K}
    {V : H →L[ℂ] K} (hQ : ‖Q‖ ≤ 1) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hE : ∀ n, 1 ≤ n → ‖perturbation 2 T Q V n‖ ≤ M)
    (hc : ∀ n, 1 ≤ n → perturbation 2 T Q V n * T = T * perturbation 2 T Q V n)
    (hT : ‖T‖ ≤ 2) {x : H} (hx : ‖x‖ = 1) (hTx : ‖T x‖ = 2) :
    let m : ℕ → ℝ := fun n => (⟪perturbation 2 T Q V n x, ((T†) ^ n) x⟫_ℂ).re
    let U : ℝ := ‖(Q†) (V (T x)) - (2 : ℂ) • V x‖
    (∀ n, 1 ≤ n → 2 * m n - m (n + 1) = -(U ^ 2 / 2)) ∧ U ^ 2 = -2 * m 1 ∧
      ∀ n, 1 ≤ n → ‖((T†) ^ n) x‖ = U / 2 := by
  intro m U
  set E := perturbation 2 T Q V with hEdef
  set u := (Q†) (V (T x)) - (2 : ℂ) • V x with hu
  have hr : (T†) (T x) = ((4 : ℝ) : ℂ) • x := extremal_forces_defect_zero hT hx hTx
  have hpow := fun {n : ℕ} (hn : 1 ≤ n) (y : H) =>
    norm_adjoint_pow_le (by norm_num : (0 : ℝ) ≤ 2) hQ hV hE hn y
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hE 1 le_rfl)
  -- the sequence `m` is bounded
  have hmB : ∀ n, 1 ≤ n → |m n| ≤ M * (2 + M) := by
    intro n hn
    have e1 : ‖E n x‖ ≤ M := (le_opNorm _ _).trans (by rw [hx, mul_one]; exact hE n hn)
    have e2 : ‖((T†) ^ n) x‖ ≤ 2 + M := by simpa [hx] using hpow hn x
    calc |m n| ≤ ‖⟪E n x, ((T†) ^ n) x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖E n x‖ * ‖((T†) ^ n) x‖ := norm_inner_le_norm _ _
      _ ≤ M * (2 + M) := mul_le_mul e1 e2 (norm_nonneg _) hM0
  -- commuting `E (n+1)` past `T`
  have hshift : ∀ n, m (n + 1) = (⟪E (n + 1) (T x), ((T†) ^ n) x⟫_ℂ).re := by
    intro n
    simp only [m]
    rw [pow_succ', mul_apply_eq_comp, adjoint_inner_right]
    have := congrArg (fun A : H →L[ℂ] H => A x) (hc (n + 1) (by omega))
    simp only [mul_apply_eq_comp] at this
    rw [this]
  -- the vector identity (with zero defect)
  have hvec : ∀ n, ((2 : ℝ) : ℂ) • E n x - E (n + 1) (T x) =
      ((2 : ℝ) : ℂ) • ((T†) ^ n) x - ((2 : ℝ) : ℂ) • (V†) (((Q†) ^ n) u) := by
    intro n
    have hQ1 : ((Q†) ^ (n + 1)) (V (T x)) = ((Q†) ^ n) (u + (2 : ℂ) • V x) := by
      rw [pow_succ, mul_apply_eq_comp, hu, sub_add_cancel]
    have hT1 : ((T†) ^ (n + 1)) (T x) = ((T†) ^ n) (((4 : ℝ) : ℂ) • x) := by
      rw [pow_succ, mul_apply_eq_comp, hr]
    simp only [hEdef, perturbation_apply, hQ1, hT1, map_add, map_smul]
    push_cast
    module
  -- the exact one-step identity
  have hid : ∀ n, 2 * m n - m (n + 1) = 2 * ‖((T†) ^ n) x‖ ^ 2
      - 2 * (⟪(V†) (((Q†) ^ n) u), ((T†) ^ n) x⟫_ℂ).re := by
    intro n
    rw [hshift n]
    simp only [m]
    have h1 : 2 * (⟪E n x, ((T†) ^ n) x⟫_ℂ).re - (⟪E (n + 1) (T x), ((T†) ^ n) x⟫_ℂ).re =
        (⟪((2 : ℝ) : ℂ) • E n x - E (n + 1) (T x), ((T†) ^ n) x⟫_ℂ).re := by
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
        Complex.re_ofReal_mul]
    rw [h1, hvec n, inner_sub_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have : RCLike.re ⟪((T†) ^ n) x, ((T†) ^ n) x⟫_ℂ = ‖((T†) ^ n) x‖ ^ 2 :=
      inner_self_eq_norm_sq _
    simp only [RCLike.re_to_complex] at this
    rw [this]
  -- `⟪b, a⟫` is controlled by `U ‖a‖`
  have hba : ∀ n, (⟪(V†) (((Q†) ^ n) u), ((T†) ^ n) x⟫_ℂ).re ≤ U * ‖((T†) ^ n) x‖ := by
    intro n
    have hbU : ‖(V†) (((Q†) ^ n) u)‖ ≤ U :=
      (norm_adjoint_apply_le V hV _).trans (norm_adjoint_pow_apply_le Q hQ n u)
    have := re_inner_le_norm (𝕜 := ℂ) ((V†) (((Q†) ^ n) u)) (((T†) ^ n) x)
    simp only [RCLike.re_to_complex] at this
    exact this.trans (by gcongr)
  -- shifted sequence `e n = m n + U² / 2`
  set e : ℕ → ℝ := fun n => m n + U ^ 2 / 2 with he
  have hstep : ∀ n, 0 ≤ 2 * e n - e (n + 1) := by
    intro n
    have h1 := hid n
    have h2 := hba n
    simp only [he]
    nlinarith [sq_nonneg (‖((T†) ^ n) x‖ - U / 2), norm_nonneg u]
  have heB : ∀ n, 1 ≤ n → |e n| ≤ M * (2 + M) + U ^ 2 / 2 := by
    intro n hn
    have := hmB n hn
    simp only [he]
    calc |m n + U ^ 2 / 2| ≤ |m n| + |U ^ 2 / 2| := abs_add_le _ _
      _ ≤ M * (2 + M) + U ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ U ^ 2 / 2)]; linarith
  -- `e n ≥ 0`, by the telescoping lemma applied to the shifted sequence
  have he_nonneg : ∀ n, 1 ≤ n → 0 ≤ e n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have := telescoping_lower_bound (fun k => e (k + j)) (κ := 2) (c := 0)
      (B := M * (2 + M) + U ^ 2 / 2) (by norm_num)
      (fun k hk => heB (k + j) (by omega))
      (fun k _ => by
        have := hstep (k + j)
        simp only [neg_zero]
        rw [show k + 1 + j = k + j + 1 by omega]
        exact this)
    simpa [Nat.add_comm] using this
  -- `e 1 ≤ 0` from the first-order estimate
  have hm1 : m 1 = (⟪E 1 (T x), x⟫_ℂ).re := by
    have := hshift 0
    simpa using this
  have he1 : e 1 ≤ 0 := by
    have hfo := first_order_estimate (ρ := 2) (by norm_num) (T := T) (Q := Q) (V := V)
      hQ hV (κ := 2) (by norm_num) hx
    rw [hTx, ← hEdef, ← hm1, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hfo
    simp only [he]
    have : U = ‖(Q†) (V (T x)) - (2 : ℂ) • V x‖ := rfl
    rw [← this] at hfo
    nlinarith
  have he_nonpos : ∀ n, 1 ≤ n → e n ≤ 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact he1
    | succ n hn ih => have := hstep n; linarith
  have he0 : ∀ n, 1 ≤ n → e n = 0 := fun n hn =>
    le_antisymm (he_nonpos n hn) (he_nonneg n hn)
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · have h1 := he0 n hn
    have h2 := he0 (n + 1) (by omega)
    simp only [he] at h1 h2
    linarith
  · have h1 := he0 1 le_rfl
    simp only [he] at h1
    linarith
  · have h1 := he0 n hn
    have h2 := he0 (n + 1) (by omega)
    simp only [he] at h1 h2
    have h3 := hid n
    have h4 := hba n
    have hsq : (‖((T†) ^ n) x‖ - U / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖((T†) ^ n) x‖ - U / 2)]
    have := pow_eq_zero_iff two_ne_zero |>.mp hsq
    linarith

end Rigidity

/-! ### (A1) The nilpotent Jordan block on `ℂ²` -/

section Nilpotent

/-- Shorthand for `ℂ²` with the Euclidean (`ℓ²`) norm. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- First standard basis vector `e₀`. -/
noncomputable def e0 : C2 := EuclideanSpace.single 0 (1 : ℂ)

/-- Second standard basis vector `e₁`. -/
noncomputable def e1 : C2 := EuclideanSpace.single 1 (1 : ℂ)

@[simp] theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

@[simp] theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

/-- `⟪e₀, x⟫ = x 0`. -/
theorem inner_e0 (x : C2) : ⟪e0, x⟫_ℂ = x 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

/-- `⟪e₁, x⟫ = x 1`. -/
theorem inner_e1 (x : C2) : ⟪e1, x⟫_ℂ = x 1 := by
  simp [e1, EuclideanSpace.inner_single_left]

/-- The `2×2` nilpotent Jordan block `J = [[0,1],[0,0]]`, realized as `x ↦ ⟪e₁, x⟫ • e₀`. -/
noncomputable def J : C2 →L[ℂ] C2 := (innerSL ℂ e1).smulRight e0

@[simp] theorem J_apply (x : C2) : J x = x 1 • e0 := by
  simp [J, innerSL_apply_apply, inner_e1]

/-- Pointwise bound `‖J x‖ ≤ ‖x‖`. -/
theorem norm_J_apply_le (x : C2) : ‖J x‖ ≤ ‖x‖ := by
  rw [J_apply, norm_smul, norm_e0, mul_one]
  have h := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  have h1 : ‖x 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖x 0‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- `‖J‖ = 1`. -/
theorem nilpotent_norm_eq_one : ‖J‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
      rw [one_mul]; exact norm_J_apply_le x
  · have hJe1 : J e1 = e0 := by simp [e1]
    have : ‖e0‖ ≤ ‖J‖ * ‖e1‖ := by rw [← hJe1]; exact J.le_opNorm e1
    rwa [norm_e0, norm_e1, mul_one] at this

/-- Every value of the numerical range of `J` has modulus at most `1/2`. -/
theorem nilpotent_numRadius_le_half (x : C2) (hx : ‖x‖ = 1) :
    ‖⟪J x, x⟫_ℂ‖ ≤ 1 / 2 := by
  rw [J_apply, inner_smul_left, inner_e0, norm_mul, Complex.norm_conj]
  have h := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two, hx] at h
  nlinarith [sq_nonneg (‖x 1‖ - ‖x 0‖), norm_nonneg (x 0), norm_nonneg (x 1)]

/-- The value `1/2` is attained at a unit vector, so `w(J) = 1/2`. -/
theorem nilpotent_numRadius_attained :
    ∃ x : C2, ‖x‖ = 1 ∧ ‖⟪J x, x⟫_ℂ‖ = 1 / 2 := by
  set s : ℝ := Real.sqrt 2 / 2 with hs
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs0 : 0 ≤ s := by positivity
  refine ⟨WithLp.toLp 2 ![(s : ℂ), (s : ℂ)], ?_, ?_⟩
  · have h : ‖(WithLp.toLp 2 ![(s : ℂ), (s : ℂ)] : C2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Complex.norm_real, abs_of_nonneg hs0]
      linarith
    have h0 := norm_nonneg (WithLp.toLp 2 ![(s : ℂ), (s : ℂ)] : C2)
    nlinarith
  · rw [J_apply, inner_smul_left, inner_e0]
    simp [Complex.norm_real, abs_of_nonneg hs0]
    nlinarith

/-- `‖J‖ = 2 · w(J)`, where `w(J) = 1/2` is the numerical radius. This only shows that the
classical constant `2` in `‖A‖ ≤ 2 w(A)` is attained; it says nothing about the complete
Clouâtre–Ostermann–Ransford conjecture (for that see `cor_counterexample_norm_violation`). -/
theorem nilpotent_norm_eq_two_mul_numRadius :
    ‖J‖ = 2 * (1 / 2) ∧ (∀ x : C2, ‖x‖ = 1 → ‖⟪J x, x⟫_ℂ‖ ≤ 1 / 2) ∧
      (∃ x : C2, ‖x‖ = 1 ∧ ‖⟪J x, x⟫_ℂ‖ = 1 / 2) :=
  ⟨by rw [nilpotent_norm_eq_one]; norm_num, nilpotent_numRadius_le_half,
    nilpotent_numRadius_attained⟩

/-- A diagonal operator `D = diag(d₀, d₁)` on `ℂ²`. -/
noncomputable def diagOp (d0 d1 : ℂ) : C2 →L[ℂ] C2 :=
  (innerSL ℂ e0).smulRight (d0 • e0) + (innerSL ℂ e1).smulRight (d1 • e1)

@[simp] theorem diagOp_apply (d0 d1 : ℂ) (x : C2) :
    diagOp d0 d1 x = x 0 • (d0 • e0) + x 1 • (d1 • e1) := by
  simp [diagOp, innerSL_apply_apply, inner_e0, inner_e1]

theorem diagOp_numRange_e0 (d0 d1 : ℂ) : ‖⟪diagOp d0 d1 e0, e0⟫_ℂ‖ = ‖d0‖ := by
  simp [e0, e1]

theorem diagOp_numRange_e1 (d0 d1 : ℂ) : ‖⟪diagOp d0 d1 e1, e1⟫_ℂ‖ = ‖d1‖ := by
  simp [e0, e1]

/-- `‖D x‖ ≤ C ‖x‖` whenever `‖d₀‖, ‖d₁‖ ≤ C`. -/
theorem diagOp_norm_apply_le {d0 d1 : ℂ} {C : ℝ} (h0 : ‖d0‖ ≤ C) (h1 : ‖d1‖ ≤ C) (x : C2) :
    ‖diagOp d0 d1 x‖ ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) h0
  have hnorm : ‖diagOp d0 d1 x‖ ^ 2 = ‖x 0‖ ^ 2 * ‖d0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖d1‖ ^ 2 := by
    rw [diagOp_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e0, e1, mul_pow]
  have hx := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at hx
  have hbound : ‖diagOp d0 d1 x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hnorm, mul_pow, hx]
    have a0 : ‖d0‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have a1 : ‖d1‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_le_mul_of_nonneg_left a0 (sq_nonneg ‖x 0‖),
      mul_le_mul_of_nonneg_left a1 (sq_nonneg ‖x 1‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hbound

/-- For a diagonal operator `D = diag(d₀, d₁)` on `ℂ²`, the operator norm is at most the larger of
the two diagonal values `|⟪D eᵢ, eᵢ⟫|` of its numerical range, so `‖D‖ ≤ w(D)`. -/
theorem diagOp_norm_le_max_diag_inner (d0 d1 : ℂ) :
    ‖diagOp d0 d1‖ ≤ max ‖⟪diagOp d0 d1 e0, e0⟫_ℂ‖ ‖⟪diagOp d0 d1 e1, e1⟫_ℂ‖ := by
  rw [diagOp_numRange_e0, diagOp_numRange_e1]
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
  intro x
  exact diagOp_norm_apply_le (le_max_left _ _) (le_max_right _ _) x

end Nilpotent

/-! ### (A2) The exact counterexample to the complete COR conjecture (arXiv:2608.27346) -/

section CorCounterexample

open Matrix

/-- The idempotent `P = [[1, -5/2, 1], [0, 0, 0], [0, 0, 0]]`. -/
noncomputable def corP : Matrix (Fin 3) (Fin 3) ℂ := !![1, -5 / 2, 1; 0, 0, 0; 0, 0, 0]

/-- The nilpotent `N = E₁₂`. -/
def corN : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- The element `X(a, c, u) = a P + c (I - P) + u N` of the algebra `𝒜`. -/
noncomputable def corX (a c u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  a • corP + c • (1 - corP) + u • corN

/-- The three-dimensional algebra `𝒜 = {X(a, c, u)} ⊂ M₃(ℂ)`. -/
def corAlg : Set (Matrix (Fin 3) (Fin 3) ℂ) := {b | ∃ a c u, b = corX a c u}

theorem corX_eq (a c u : ℂ) :
    corX a c u = !![a, u - 5 / 2 * (a - c), a - c; 0, c, 0; 0, 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corX, corP, corN] <;> ring

theorem corP_mul_corP : corP * corP = corP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corP, Matrix.mul_apply, Fin.sum_univ_three]

theorem corP_mul_corN : corP * corN = corN := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corP, corN, Matrix.mul_apply, Fin.sum_univ_three]

theorem corN_mul_corP : corN * corP = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corP, corN, Matrix.mul_apply, Fin.sum_univ_three]

theorem corN_mul_corN : corN * corN = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corN, Matrix.mul_apply, Fin.sum_univ_three]

/-- The product formula `X(a,c,u) X(a',c',u') = X(aa', cc', au' + uc')`. -/
theorem corX_mul (a c u a' c' u' : ℂ) :
    corX a c u * corX a' c' u' = corX (a * a') (c * c') (a * u' + u * c') := by
  rw [corX_eq, corX_eq, corX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem corX_one : corX 1 1 0 = 1 := by
  rw [corX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem corX_injective {a c u a' c' u' : ℂ} (h : corX a c u = corX a' c' u') :
    a = a' ∧ c = c' ∧ u = u' := by
  rw [corX_eq, corX_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp at h00 h11 h01
  subst h00 h11
  exact ⟨rfl, rfl, by linear_combination h01⟩

theorem one_mem_corAlg : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ corAlg := ⟨1, 1, 0, corX_one.symm⟩

theorem mul_mem_corAlg {b b' : Matrix (Fin 3) (Fin 3) ℂ} (hb : b ∈ corAlg)
    (hb' : b' ∈ corAlg) : b * b' ∈ corAlg := by
  obtain ⟨a, c, u, rfl⟩ := hb
  obtain ⟨a', c', u', rfl⟩ := hb'
  exact ⟨_, _, _, corX_mul a c u a' c' u'⟩

theorem corP_mem : corP ∈ corAlg := ⟨1, 0, 0, by simp [corX]⟩

theorem corN_mem : corN ∈ corAlg := ⟨0, 0, 1, by simp [corX]⟩

/-- `𝒜` is noncommutative: `P N ≠ N P`. -/
theorem corP_mul_corN_ne : corP * corN ≠ corN * corP := by
  rw [corP_mul_corN, corN_mul_corP]
  intro h
  have := congrFun (congrFun h 0) 1
  simp [corN] at this

/-- `𝒜 ∩ 𝒜* = ℂ I`: if `b = X(a,c,u)` and `bᴴ ∈ 𝒜`, then `a = c` and `u = 0`. -/
theorem corX_conjTranspose_mem {a c u : ℂ} (h : (corX a c u)ᴴ ∈ corAlg) :
    a = c ∧ u = 0 := by
  obtain ⟨a', c', u', h⟩ := h
  rw [corX_eq, corX_eq] at h
  have h20 := congrFun (congrFun h 2) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [conjTranspose_apply] at h20 h10
  have hac : a = c := by
    have := congrArg star h20
    simpa [sub_eq_zero] using this
  subst hac
  simpa using h10

/-- The homomorphism `θ : 𝒜 → T₂ ⊂ M₂(ℂ)`, written as a (linear) function of the matrix entries:
`θ(X(a,c,u)) = [[a, 16u/19], [0, c]]`. -/
noncomputable def corTheta (b : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![b 0 0, 16 / 19 * (b 0 1 + 5 / 2 * (b 0 0 - b 1 1)); 0, b 1 1]

theorem corTheta_corX (a c u : ℂ) : corTheta (corX a c u) = !![a, 16 * u / 19; 0, c] := by
  rw [corX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corTheta]
  ring

theorem corTheta_one : corTheta 1 = 1 := by
  rw [← corX_one, corTheta_corX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `θ` is multiplicative on `𝒜`. -/
theorem corTheta_mul {b b' : Matrix (Fin 3) (Fin 3) ℂ} (hb : b ∈ corAlg) (hb' : b' ∈ corAlg) :
    corTheta (b * b') = corTheta b * corTheta b' := by
  obtain ⟨a, c, u, rfl⟩ := hb
  obtain ⟨a', c', u', rfl⟩ := hb'
  rw [corX_mul, corTheta_corX, corTheta_corX, corTheta_corX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `θ` is injective on `𝒜`. -/
theorem corTheta_injOn : Set.InjOn corTheta corAlg := by
  rintro _ ⟨a, c, u, rfl⟩ _ ⟨a', c', u', rfl⟩ h
  rw [corTheta_corX, corTheta_corX] at h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp at h00 h11 h01
  rw [h00, h11, h01]

/-- The antilinear map `α : 𝒜 → 𝒜` with `α(I) = I`, `α(P) = 7/17 P + 3/8 N`,
`α(N) = 4/21 (I - P)`, written in the coordinates `a = b₀₀`, `c = b₁₁`,
`u = b₀₁ + 5/2 (b₀₀ - b₁₁)` of `b = X(a, c, u)`. -/
noncomputable def corAlpha (b : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  corX (7 / 17 * star (b 0 0) + 10 / 17 * star (b 1 1))
    (star (b 1 1) + 4 / 21 * star (b 0 1 + 5 / 2 * (b 0 0 - b 1 1)))
    (3 / 8 * star (b 0 0) - 3 / 8 * star (b 1 1))

theorem corAlpha_mem (b : Matrix (Fin 3) (Fin 3) ℂ) : corAlpha b ∈ corAlg := ⟨_, _, _, rfl⟩

/-- `α` is the antilinear extension of its values on `I`, `P`, `N`:
`α(X(a,c,u)) = ā α(P) + c̄ (I - α(P)) + ū α(N)`. -/
theorem corAlpha_corX (a c u : ℂ) :
    corAlpha (corX a c u) =
      star a • ((7 / 17 : ℂ) • corP + (3 / 8 : ℂ) • corN)
        + star c • (1 - ((7 / 17 : ℂ) • corP + (3 / 8 : ℂ) • corN))
        + star u • ((4 / 21 : ℂ) • (1 - corP)) := by
  unfold corAlpha
  rw [corX_eq, corX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corP, corN] <;> ring

theorem corAlpha_one : corAlpha 1 = 1 := by
  rw [← corX_one, corAlpha_corX]
  simp [corX_one]

theorem corAlpha_corP : corAlpha corP = (7 / 17 : ℂ) • corP + (3 / 8 : ℂ) • corN := by
  have : corP = corX 1 0 0 := by simp [corX]
  rw [this, corAlpha_corX]
  simp [corX]

theorem corAlpha_corN : corAlpha corN = (4 / 21 : ℂ) • (1 - corP) := by
  have : corN = corX 0 0 1 := by simp [corX]
  rw [this, corAlpha_corX]
  simp

/-- The symmetrized map `Φ_{θ,α}(b) = ½ (θ(b) + θ(α(b))ᴴ)`. -/
noncomputable def corPhi (b : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (corTheta b + (corTheta (corAlpha b))ᴴ)

/-- The frame vector `v = (4, 0, -1)`. -/
def corV : Fin 3 → ℂ := ![4, 0, -1]

/-- The frame vector `w = (1, 2, 4)`. -/
def corW : Fin 3 → ℂ := ![1, 2, 4]

/-- The map `Γ_Φ(Z) = [[v*Zv/17, v*Zw/19], [w*Zv/19, w*Zw/21]]` on `M₃(ℂ)`. -/
noncomputable def corGamma (Z : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star corV ⬝ᵥ (Z *ᵥ corV) / 17, star corV ⬝ᵥ (Z *ᵥ corW) / 19;
     star corW ⬝ᵥ (Z *ᵥ corV) / 19, star corW ⬝ᵥ (Z *ᵥ corW) / 21]

theorem corV_dotProduct_corW : star corV ⬝ᵥ corW = 0 := by
  simp [corV, corW, dotProduct, Fin.sum_univ_three, Complex.conj_ofNat]

theorem corV_dotProduct_self : star corV ⬝ᵥ corV = 17 := by
  simp [corV, dotProduct, Fin.sum_univ_three, Complex.conj_ofNat]; norm_num

theorem corW_dotProduct_self : star corW ⬝ᵥ corW = 21 := by
  simp [corW, dotProduct, Fin.sum_univ_three, Complex.conj_ofNat]; norm_num

theorem corGamma_one : corGamma 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corGamma, corV, corW, dotProduct, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

theorem corGamma_corP : corGamma corP = !![12 / 17, 0; 3 / 19, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corGamma, corP, corV, corW, dotProduct, mulVec, Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

theorem corGamma_corN : corGamma corN = !![0, 8 / 19; 0, 2 / 21] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corGamma, corN, corV, corW, dotProduct, mulVec, Fin.sum_univ_three, Complex.conj_ofNat]
  norm_num

theorem corTheta_corAlpha_corP : corTheta (corAlpha corP) = !![7 / 17, 6 / 19; 0, 0] := by
  have : corAlpha corP = corX (7 / 17) 0 (3 / 8) := by
    rw [corAlpha_corP]; simp [corX]
  rw [this, corTheta_corX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

theorem corTheta_corAlpha_corN : corTheta (corAlpha corN) = !![0, 0; 0, 4 / 21] := by
  have : corAlpha corN = corX 0 (4 / 21) 0 := by
    rw [corAlpha_corN]; simp [corX]
  rw [this, corTheta_corX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Γ_Φ` restricted to `𝒜` is the symmetrized map `Φ_{θ,α}`. -/
theorem corGamma_eq_corPhi {b : Matrix (Fin 3) (Fin 3) ℂ} (hb : b ∈ corAlg) :
    corGamma b = corPhi b := by
  obtain ⟨a, c, u, rfl⟩ := hb
  have hα : corAlpha (corX a c u) = corX (7 / 17 * star a + 10 / 17 * star c)
      (star c + 4 / 21 * star u) (3 / 8 * star a - 3 / 8 * star c) := by
    unfold corAlpha
    rw [corX_eq a c u]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rw [sub_add_cancel]
  rw [corPhi, hα, corTheta_corX, corTheta_corX, corX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corGamma, corV, corW, dotProduct, mulVec, Fin.sum_univ_three,
      conjTranspose_apply, Complex.conj_ofNat] <;> ring

/-- The Gram matrix `G = [[1/17, 1/19], [1/19, 1/21]]` of the Schur multiplier in `Γ_Φ`. -/
noncomputable def corGram : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 17, 1 / 19; 1 / 19, 1 / 21]

/-- The determinant certificate `19² - 17 · 21 = 4 > 0`. -/
theorem corGram_det_certificate : (19 : ℤ) ^ 2 - 17 * 21 = 4 := by norm_num

/-- `G` is positive definite: `Re (z* G z) ≥ (|z₀|² + |z₁|²) / 6783 > 0` for `z ≠ 0`. -/
theorem corGram_re_quadForm_ge (z : Fin 2 → ℂ) :
    (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) / 6783 ≤ (star z ⬝ᵥ (corGram *ᵥ z)).re := by
  simp only [corGram, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.sq_norm,
    Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re]
  nlinarith [sq_nonneg (398 * (z 0).re + 357 * (z 1).re),
    sq_nonneg (398 * (z 0).im + 357 * (z 1).im)]

/-- Real form of a diagonal-dominance estimate used below. -/
theorem two_mul_mul_mul_ge (h a b : ℝ) : -(|h| * (a ^ 2 + b ^ 2)) ≤ 2 * h * a * b := by
  rcases abs_cases h with ⟨hh, _⟩ | ⟨hh, _⟩ <;> rw [hh] <;>
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

/-- Diagonal dominance for a real symmetric `3 × 3` matrix acting on `ℂ³`:
`Re (z* H z) ≥ Σᵢ (hᵢᵢ - Σ_{j ≠ i} |hᵢⱼ|) |zᵢ|²`. -/
theorem re_quadForm_ge_of_diag_dominance (h00 h01 h02 h11 h12 h22 : ℝ) (z : Fin 3 → ℂ) :
    (h00 - |h01| - |h02|) * ‖z 0‖ ^ 2 + (h11 - |h01| - |h12|) * ‖z 1‖ ^ 2
        + (h22 - |h02| - |h12|) * ‖z 2‖ ^ 2 ≤
      (star z ⬝ᵥ (!![(h00 : ℂ), h01, h02; h01, h11, h12; h02, h12, h22] *ᵥ z)).re := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val', cons_val_fin_one,
    Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re]
  nlinarith [two_mul_mul_mul_ge h01 (z 0).re (z 1).re, two_mul_mul_mul_ge h01 (z 0).im (z 1).im,
    two_mul_mul_mul_ge h02 (z 0).re (z 2).re, two_mul_mul_mul_ge h02 (z 0).im (z 2).im,
    two_mul_mul_mul_ge h12 (z 1).re (z 2).re, two_mul_mul_mul_ge h12 (z 1).im (z 2).im]

/-! #### The completion data for `α` (rational matrices) -/

/-- `P` over `ℚ`. -/
def compP : Matrix (Fin 3) (Fin 3) ℚ := !![1, -5 / 2, 1; 0, 0, 0; 0, 0, 0]

/-- `N` over `ℚ`. -/
def compN : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- `U = α(P) + 5/2 α(N) = 7/17 P + 3/8 N + 10/21 (I - P)`. -/
def compU : Matrix (Fin 3) (Fin 3) ℚ := (7 / 17 : ℚ) • compP + (3 / 8 : ℚ) • compN
  + (10 / 21 : ℚ) • (1 - compP)

/-- `V = α(N) = 4/21 (I - P)`. -/
def compV : Matrix (Fin 3) (Fin 3) ℚ := (4 / 21 : ℚ) • (1 - compP)

/-- `M = 1/6 [[4, 1, 0], [1, 2, 0], [0, 0, 2]]`. -/
def compM : Matrix (Fin 3) (Fin 3) ℚ := (1 / 6 : ℚ) • !![4, 1, 0; 1, 2, 0; 0, 0, 2]

/-- The stated inverse of `M`. -/
def compMinv : Matrix (Fin 3) (Fin 3) ℚ := !![12 / 7, -6 / 7, 0; -6 / 7, 24 / 7, 0; 0, 0, 3]

/-- The residual `Q = I - M - V* M⁻¹ V - (U - M)* M⁻¹ (U - M)`. -/
def compQ : Matrix (Fin 3) (Fin 3) ℚ :=
  1 - compM - compVᴴ * compMinv * compV - (compU - compM)ᴴ * compMinv * (compU - compM)

/-- `D₀ = diag(1, 2, 1)`. -/
def compD0 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 2, 0; 0, 0, 1]

/-- The integer certificate matrix: `D₀ Q D₀ = compCert / 1189524`. -/
def compCert : Matrix (Fin 3) (Fin 3) ℤ :=
  !![237356, -18081, -22540; -18081, 454919, 374228; -22540, 374228, 508268]

theorem compP_map : compP.map (Rat.cast : ℚ → ℂ) = corP := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [compP, corP]

theorem compN_map : compN.map (Rat.cast : ℚ → ℂ) = corN := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [compN, corN]

/-- `U - 5/2 V = α(P)` and `V = α(N)`: the interpolation data match `α`. -/
theorem compU_compV_map :
    (compU - (5 / 2 : ℚ) • compV).map (Rat.cast : ℚ → ℂ) = corAlpha corP ∧
      compV.map (Rat.cast : ℚ → ℂ) = corAlpha corN := by
  rw [corAlpha_corP, corAlpha_corN]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [compU, compV, compP, compN, corP, corN] <;> norm_num

/-- `P + 5/2 N = E₁₁ + E₁₃`. -/
theorem corP_add_corN : corP + (5 / 2 : ℂ) • corN = single 0 0 1 + single 0 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [corP, corN]
  norm_num

theorem compM_mul_compMinv : compM * compMinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compM, compMinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem compMinv_mul_compM : compMinv * compM = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compM, compMinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The exact certificate `D₀ Q D₀ = (1/1189524) · compCert`. -/
theorem compD0_compQ_compD0 :
    compD0 * compQ * compD0 = (1 / 1189524 : ℚ) • compCert.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [compQ, Matrix.mul_apply, Matrix.sub_apply, conjTranspose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [compD0, compU, compV, compM, compMinv, compP, compN, compCert] <;>
    norm_num

/-- The diagonal-dominance margins `196735, 62610, 111500` of `compCert`. -/
theorem compCert_margins :
    (237356 : ℤ) - 18081 - 22540 = 196735 ∧ (454919 : ℤ) - 18081 - 374228 = 62610 ∧
      (508268 : ℤ) - 22540 - 374228 = 111500 := by norm_num

/-- Positive definiteness of `compCert` (hence of `D₀ Q D₀` and `Q`) on `ℂ³`, by diagonal
dominance: `Re (z* H z) ≥ 196735 |z₀|² + 62610 |z₁|² + 111500 |z₂|²`. -/
theorem compCert_re_quadForm_ge (z : Fin 3 → ℂ) :
    196735 * ‖z 0‖ ^ 2 + 62610 * ‖z 1‖ ^ 2 + 111500 * ‖z 2‖ ^ 2 ≤
      (star z ⬝ᵥ (compCert.map (Int.cast : ℤ → ℂ) *ᵥ z)).re := by
  have h := re_quadForm_ge_of_diag_dominance 237356 (-18081) (-22540) 454919 374228 508268 z
  have hm : compCert.map (Int.cast : ℤ → ℂ) =
      !![((237356 : ℝ) : ℂ), ((-18081 : ℝ) : ℂ), ((-22540 : ℝ) : ℂ);
        ((-18081 : ℝ) : ℂ), ((454919 : ℝ) : ℂ), ((374228 : ℝ) : ℂ);
        ((-22540 : ℝ) : ℂ), ((374228 : ℝ) : ℂ), ((508268 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [compCert]
  rw [hm]
  norm_num [abs_of_neg, abs_of_pos] at h ⊢
  linarith

theorem compCert_re_quadForm_pos {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (compCert.map (Int.cast : ℤ → ℂ) *ᵥ z)).re := by
  have h := compCert_re_quadForm_ge z
  have hne : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (funext hcon)
  obtain ⟨i, hi⟩ := hne
  have hi' : 0 < ‖z i‖ := norm_pos_iff.mpr hi
  have h0 := sq_nonneg ‖z 0‖
  have h1 := sq_nonneg ‖z 1‖
  have h2 := sq_nonneg ‖z 2‖
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi' <;>
    nlinarith [sq_pos_of_pos hi']

/-! #### The strict norm violation `‖θ(B)‖ > 2 ‖B‖` -/

/-- The witness `B = 2P + 6N - I = [[1, 1, 2], [0, -1, 0], [0, 0, -1]]`. -/
def corB : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 2; 0, -1, 0; 0, 0, -1]

theorem corB_eq : corB = (2 : ℂ) • corP + (6 : ℂ) • corN - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [corB, corP, corN] <;> norm_num

theorem corB_mem : corB ∈ corAlg := ⟨1, -1, 6, by rw [corX_eq]; ext i j; fin_cases i <;>
  fin_cases j <;> simp [corB] <;> norm_num⟩

theorem corB_mul_self : corB * corB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corB, Matrix.mul_apply, Fin.sum_univ_three]

theorem corTheta_corB : corTheta corB = !![1, 96 / 19; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [corTheta, corB]
  norm_num

/-- The real quadratic-form estimate behind `‖B‖² ≤ 343/50`
(`343/50 = 6.86 > (7 + 3√5)/2 ≈ 6.854`). -/
theorem corB_real_quad_le (y0 y1 y2 : ℝ) :
    (y0 + y1 + 2 * y2) ^ 2 + y1 ^ 2 + y2 ^ 2 ≤ 343 / 50 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
  nlinarith [sq_nonneg (y0 - 50 / 293 * y1 - 100 / 293 * y2),
    sq_nonneg (y1 - 34300 / 68699 * y2), sq_nonneg y2]

theorem corB_norm_apply_sq_le (x : EuclideanSpace ℂ (Fin 3)) :
    ‖toEuclideanCLM (𝕜 := ℂ) corB x‖ ^ 2 ≤ 343 / 50 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three]
  have h0 : (toEuclideanCLM (𝕜 := ℂ) corB x) 0 = x 0 + x 1 + 2 * x 2 := by
    simp [corB, mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : (toEuclideanCLM (𝕜 := ℂ) corB x) 1 = -x 1 := by
    simp [corB, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (toEuclideanCLM (𝕜 := ℂ) corB x) 2 = -x 2 := by
    simp [corB, mulVec, dotProduct, Fin.sum_univ_three]
  rw [h0, h1, h2]
  have hre := corB_real_quad_le (x 0).re (x 1).re (x 2).re
  have him := corB_real_quad_le (x 0).im (x 1).im (x 2).im
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat]
  nlinarith [hre, him]

theorem corB_norm_sq_le : ‖toEuclideanCLM (𝕜 := ℂ) corB‖ ^ 2 ≤ 343 / 50 := by
  have hle : ‖toEuclideanCLM (𝕜 := ℂ) corB‖ ≤ Real.sqrt (343 / 50) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h := corB_norm_apply_sq_le x
    have hs : (Real.sqrt (343 / 50) * ‖x‖) ^ 2 = 343 / 50 * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hs ▸ h)
  calc ‖toEuclideanCLM (𝕜 := ℂ) corB‖ ^ 2 ≤ Real.sqrt (343 / 50) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 343 / 50 := Real.sq_sqrt (by norm_num)

/-- `‖θ(B)‖² ≥ 4535665 / 164977 ≈ 27.4927`, witnessed by `y = (4, 21)`. -/
theorem corTheta_corB_norm_sq_ge :
    4535665 / 164977 ≤ ‖toEuclideanCLM (𝕜 := ℂ) (corTheta corB)‖ ^ 2 := by
  set y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![4, 21] with hy
  have hy2 : ‖y‖ ^ 2 = 457 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [hy]
    norm_num
  have hTy2 : ‖toEuclideanCLM (𝕜 := ℂ) (corTheta corB) y‖ ^ 2 = 4535665 / 361 := by
    rw [hy, toEuclideanCLM_toLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, corTheta_corB]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [show (4 : ℂ) + 96 / 19 * 21 = ((2092 / 19 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real]
    norm_num
  have hle := (toEuclideanCLM (𝕜 := ℂ) (corTheta corB)).le_opNorm y
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow, hTy2, hy2] at hsq
  have : (4535665 / 164977 : ℝ) = 4535665 / 361 / 457 := by norm_num
  rw [this, div_le_iff₀ (by norm_num)]
  exact hsq

/-- **The strict norm violation** of the complete COR counterexample (arXiv:2608.27346):
`2 ‖B‖ < ‖θ(B)‖` for operator norms on `ℓ²`. (Exactly, `‖B‖ = (3 + √5)/2` and
`‖θ(B)‖ = (48 + √2665)/19`; here only the rational bounds `‖B‖² ≤ 6.86` and
`‖θ(B)‖² ≥ 27.49` are used.) -/
theorem cor_counterexample_norm_violation :
    2 * ‖toEuclideanCLM (𝕜 := ℂ) corB‖ < ‖toEuclideanCLM (𝕜 := ℂ) (corTheta corB)‖ := by
  have h1 := corB_norm_sq_le
  have h2 := corTheta_corB_norm_sq_ge
  have h3 := norm_nonneg (toEuclideanCLM (𝕜 := ℂ) corB)
  have h4 := norm_nonneg (toEuclideanCLM (𝕜 := ℂ) (corTheta corB))
  nlinarith

end CorCounterexample

/-! ### (C2) The extremal-pair reduction behind Crouzeix's annulus estimates -/

section AnnulusReduction

/-- Crouzeix's quantum-annulus constant `1 + √(1 + 2/(R²+1))` (arXiv:2512.11813, eq. (1)). -/
noncomputable def quantumConst (R : ℝ) : ℝ := 1 + Real.sqrt (1 + 2 / (R ^ 2 + 1))

/-- Root bound for the extremal quadratic inequality: if `0 ≤ K`, `0 ≤ b` and
`K² ≤ 2 a K + b`, then `K ≤ a + √(a² + b)`. -/
theorem le_add_sqrt_of_sq_le {K a b : ℝ} (hb : 0 ≤ b) (h : K ^ 2 ≤ 2 * a * K + b) :
    K ≤ a + Real.sqrt (a ^ 2 + b) := by
  have hab : 0 ≤ a ^ 2 + b := by positivity
  have hs := Real.sq_sqrt hab
  have hs0 := Real.sqrt_nonneg (a ^ 2 + b)
  by_contra hlt
  push Not at hlt
  have h1 : Real.sqrt (a ^ 2 + b) < K - a := by linarith
  nlinarith [mul_lt_mul'' h1 h1 hs0 hs0]

/-- Monotonicity of `a + √(a² + b)` in `a ≥ 0` and `b`. -/
theorem add_sqrt_mono {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hbb : b ≤ b') :
    a + Real.sqrt (a ^ 2 + b) ≤ a' + Real.sqrt (a' ^ 2 + b') := by
  have : a ^ 2 + b ≤ a' ^ 2 + b' := by nlinarith
  have := Real.sqrt_le_sqrt this
  linarith

/-- `annulusConst R = a + √(a² + b)` with `a = 2`, `b = 2/(R²+1)`. -/
theorem annulusConst_eq_add_sqrt (R : ℝ) :
    annulusConst R = 2 + Real.sqrt (2 ^ 2 + 2 / (R ^ 2 + 1)) := by
  unfold annulusConst; norm_num

/-- `quantumConst R = a + √(a² + b)` with `a = 1`, `b = 2/(R²+1)`. -/
theorem quantumConst_eq_add_sqrt (R : ℝ) :
    quantumConst R = 1 + Real.sqrt (1 ^ 2 + 2 / (R ^ 2 + 1)) := by
  unfold quantumConst; norm_num

/-- **Numerical-annulus reduction.** If `K² ≤ 2 a K + b` with `0 ≤ a ≤ 2` and
`0 ≤ b ≤ 2/(R²+1)`, then `K ≤ annulusConst R`. In arXiv:2512.11813 this is applied with
`K = K(A,R)`, `2a = ‖S(f₀,A) − γ₁ I‖ ≤ 4` and `b = ‖g₀ − γ(f₀)‖_∞ ≤ 2/(R²+1)`. -/
theorem le_annulusConst_of_sq_le {K a b R : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2) (hb0 : 0 ≤ b)
    (hb : b ≤ 2 / (R ^ 2 + 1)) (h : K ^ 2 ≤ 2 * a * K + b) : K ≤ annulusConst R := by
  rw [annulusConst_eq_add_sqrt]
  exact (le_add_sqrt_of_sq_le hb0 h).trans (add_sqrt_mono ha0 ha hb)

/-- **Quantum-annulus reduction.** If `K² ≤ 2 a K + b` with `0 ≤ a ≤ 1` and
`0 ≤ b ≤ 2/(R²+1)`, then `K ≤ quantumConst R`. -/
theorem le_quantumConst_of_sq_le {K a b R : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb0 : 0 ≤ b)
    (hb : b ≤ 2 / (R ^ 2 + 1)) (h : K ^ 2 ≤ 2 * a * K + b) : K ≤ quantumConst R := by
  rw [quantumConst_eq_add_sqrt]
  exact (le_add_sqrt_of_sq_le hb0 h).trans (add_sqrt_mono ha0 ha hb)

/-- Exact identity: `(quantumConst R − 1)² · (R² + 1) = R² + 3`. -/
theorem quantumConst_identity (R : ℝ) :
    (quantumConst R - 1) ^ 2 * (R ^ 2 + 1) = R ^ 2 + 3 := by
  have hpos : 0 < R ^ 2 + 1 := by positivity
  have hrad : 0 ≤ 1 + 2 / (R ^ 2 + 1) := by positivity
  have : (quantumConst R - 1) ^ 2 = 1 + 2 / (R ^ 2 + 1) := by
    unfold quantumConst
    rw [add_sub_cancel_left, Real.sq_sqrt hrad]
  rw [this]
  field_simp
  ring

/-- `2 < quantumConst R` for every real `R`. -/
theorem two_lt_quantumConst (R : ℝ) : 2 < quantumConst R := by
  unfold quantumConst
  have h1 : (1 : ℝ) < 1 + 2 / (R ^ 2 + 1) := by
    have : 0 < 2 / (R ^ 2 + 1) := by positivity
    linarith
  have := Real.sqrt_lt_sqrt (by norm_num) h1
  rw [Real.sqrt_one] at this
  linarith

/-- `quantumConst R ≤ 1 + √2` for `R ≥ 1`, with equality at `R = 1`. -/
theorem quantumConst_le (R : ℝ) (hR : 1 ≤ R) : quantumConst R ≤ 1 + Real.sqrt 2 := by
  unfold quantumConst
  have h2 : 2 / (R ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have := Real.sqrt_le_sqrt (by linarith : 1 + 2 / (R ^ 2 + 1) ≤ 2)
  linarith

theorem quantumConst_one : quantumConst 1 = 1 + Real.sqrt 2 := by
  unfold quantumConst; norm_num

/-- The numerical-annulus constant is strictly smaller than twice the quantum one. -/
theorem annulusConst_lt_two_mul_quantumConst (R : ℝ) :
    annulusConst R < 2 * quantumConst R := by
  unfold annulusConst quantumConst
  have hb : 0 < 2 / (R ^ 2 + 1) := by positivity
  have hrad : 0 ≤ 1 + 2 / (R ^ 2 + 1) := by positivity
  have h2 : 2 * Real.sqrt (1 + 2 / (R ^ 2 + 1)) = Real.sqrt (4 + 4 * (2 / (R ^ 2 + 1))) := by
    rw [show (4 : ℝ) + 4 * (2 / (R ^ 2 + 1)) = 2 ^ 2 * (1 + 2 / (R ^ 2 + 1)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have := Real.sqrt_lt_sqrt (annulus_radicand_pos R).le
    (by linarith : 4 + 2 / (R ^ 2 + 1) < 4 + 4 * (2 / (R ^ 2 + 1)))
  linarith

/-- **Discrepancy in arXiv:2512.11813.** Lemma 1 gives `b ≤ 2/(R²+1)`, which yields the constants
stated in the introduction (eqs. (1)–(2)); the closing displays of Section 4 write `2/(R+1)`.
For `R ≥ 1` the former is the sharper quantity, so the introduction's constants are the ones
justified by the argument. -/
theorem two_div_sq_add_one_le_two_div_add_one {R : ℝ} (hR : 1 ≤ R) :
    2 / (R ^ 2 + 1) ≤ 2 / (R + 1) := by
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  nlinarith

theorem two_div_sq_add_one_lt_two_div_add_one {R : ℝ} (hR : 1 < R) :
    2 / (R ^ 2 + 1) < 2 / (R + 1) := by
  apply div_lt_div_of_pos_left (by norm_num) (by linarith)
  nlinarith

end AnnulusReduction

/-! ### (C3) The extremal-vector inequality (Section 2 of arXiv:2512.11813)

If `S = F + G†`, `F` and `G` commute, `x` is a unit vector with `⟪F x, x⟫ = 0`, then for all
`c₁, c₂ ∈ ℂ`, `‖F x‖² ≤ ‖S − c₁ I‖ ‖F x‖ + |⟪F (G − c₂ I) x, x⟫|`. With `F = f₀(A)`,
`G = g₀(A)` (the Cauchy transform of `conj f₀`), `S = S(f₀, A)` and `x` a maximising unit
vector, this is the inequality leading to `K(A,R) ≤ a + √(a² + b)`. The existence of `f₀`, the
orthogonality `⟪f₀(A)x₀, x₀⟫ = 0`, and the representing-measure bound for the last term are
cited, not formalized. -/

section ExtremalVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extremal_vector_inner_eq (F G S : H →L[ℂ] H) (hS : S = F + G†) (hFG : F * G = G * F)
    (c₁ c₂ : ℂ) {x : H} (h0 : ⟪F x, x⟫_ℂ = 0) :
    ⟪F x, F x⟫_ℂ = ⟪F x, (S - c₁ • (1 : H →L[ℂ] H)) x⟫_ℂ
      - ⟪F ((G - c₂ • (1 : H →L[ℂ] H)) x), x⟫_ℂ := by
  have hGF : F (G x) = G (F x) := by
    have := congrArg (fun T : H →L[ℂ] H => T x) hFG
    simpa using this
  subst hS
  simp only [sub_apply, add_apply,
    smul_apply, one_apply_eq_self, map_sub, map_smul,
    inner_sub_right, inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left,
    adjoint_inner_right, h0, hGF]
  ring

theorem extremal_vector_sq_le (F G S : H →L[ℂ] H) (hS : S = F + G†) (hFG : F * G = G * F)
    (c₁ c₂ : ℂ) {x : H} (hx : ‖x‖ = 1) (h0 : ⟪F x, x⟫_ℂ = 0) :
    ‖F x‖ ^ 2 ≤ ‖S - c₁ • (1 : H →L[ℂ] H)‖ * ‖F x‖
      + ‖⟪F ((G - c₂ • (1 : H →L[ℂ] H)) x), x⟫_ℂ‖ := by
  have he := extremal_vector_inner_eq F G S hS hFG c₁ c₂ h0
  rw [inner_self_eq_norm_sq_to_K] at he
  have h1 : ‖⟪F x, (S - c₁ • (1 : H →L[ℂ] H)) x⟫_ℂ‖
      ≤ ‖S - c₁ • (1 : H →L[ℂ] H)‖ * ‖F x‖ := by
    calc _ ≤ ‖F x‖ * ‖(S - c₁ • (1 : H →L[ℂ] H)) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖F x‖ * (‖S - c₁ • (1 : H →L[ℂ] H)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [hx]; ring
  calc ‖F x‖ ^ 2 = ‖⟪F x, (S - c₁ • (1 : H →L[ℂ] H)) x⟫_ℂ
          - ⟪F ((G - c₂ • (1 : H →L[ℂ] H)) x), x⟫_ℂ‖ := by rw [← he]; simp [norm_pow]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- **Extremal-vector form of the numerical-annulus bound.** Under the hypotheses of
`extremal_vector_sq_le`, if `‖S − c₁ I‖ ≤ 4` and `|⟪F (G − c₂ I) x, x⟫| ≤ 2/(R²+1)`, then
`‖F x‖ ≤ annulusConst R`. -/
theorem extremal_vector_le_annulusConst (F G S : H →L[ℂ] H) (hS : S = F + G†)
    (hFG : F * G = G * F) (c₁ c₂ : ℂ) {R : ℝ} {x : H} (hx : ‖x‖ = 1) (h0 : ⟪F x, x⟫_ℂ = 0)
    (hSb : ‖S - c₁ • (1 : H →L[ℂ] H)‖ ≤ 4)
    (hGb : ‖⟪F ((G - c₂ • (1 : H →L[ℂ] H)) x), x⟫_ℂ‖ ≤ 2 / (R ^ 2 + 1)) :
    ‖F x‖ ≤ annulusConst R := by
  have h := extremal_vector_sq_le F G S hS hFG c₁ c₂ hx h0
  refine le_annulusConst_of_sq_le (a := ‖S - c₁ • (1 : H →L[ℂ] H)‖ / 2) (by positivity)
    (by linarith) (norm_nonneg _) hGb ?_
  nlinarith [norm_nonneg (F x)]

/-- Quantum-annulus analogue: `‖S − c₁ I‖ ≤ 2` gives `‖F x‖ ≤ quantumConst R`. -/
theorem extremal_vector_le_quantumConst (F G S : H →L[ℂ] H) (hS : S = F + G†)
    (hFG : F * G = G * F) (c₁ c₂ : ℂ) {R : ℝ} {x : H} (hx : ‖x‖ = 1) (h0 : ⟪F x, x⟫_ℂ = 0)
    (hSb : ‖S - c₁ • (1 : H →L[ℂ] H)‖ ≤ 2)
    (hGb : ‖⟪F ((G - c₂ • (1 : H →L[ℂ] H)) x), x⟫_ℂ‖ ≤ 2 / (R ^ 2 + 1)) :
    ‖F x‖ ≤ quantumConst R := by
  have h := extremal_vector_sq_le F G S hS hFG c₁ c₂ hx h0
  refine le_quantumConst_of_sq_le (a := ‖S - c₁ • (1 : H →L[ℂ] H)‖ / 2) (by positivity)
    (by linarith) (norm_nonneg _) hGb ?_
  nlinarith [norm_nonneg (F x)]

end ExtremalVector

/-! ### (C4) Positivity of the double-layer kernels (Section 4 of arXiv:2512.11813)

For `σ` on the boundary of the annulus and `X = (σ I − A)⁻¹`, the (rescaled) double-layer
kernels are `σ X + σ̄ X†` on the outer circle and `2 I − σ X − σ̄ X†` on the inner circle
(`σ = r e^{-iθ}`). Both factor as congruences `X M X†`; the middle factor `M` is positive when
`w(A) ≤ |σ|`, resp. `|σ| w(A⁻¹) ≤ 1`. -/

section KernelPositivity

/-- Congruence identity in a star algebra: if `X Y = 1`, then
`X (σ Y* + σ̄ Y) X* = σ X + σ̄ X*`. -/
theorem kernel_congruence {𝓐 : Type*} [Ring 𝓐] [StarRing 𝓐] [Algebra ℂ 𝓐] [StarModule ℂ 𝓐]
    (σ : ℂ) (X Y : 𝓐) (hXY : X * Y = 1) :
    X * (σ • star Y + (starRingEnd ℂ σ) • Y) * star X = σ • X + (starRingEnd ℂ σ) • star X := by
  have h1 : Y * star X = star (X * Y) * 0 + Y * star X := by simp
  have hs : star Y * star X = 1 := by rw [← star_mul, hXY, star_one]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_assoc, hs, mul_one, hXY, one_mul]

/-- Inner-circle congruence: if `X Y = 1` then
`2 − σ X − σ̄ X* = X (2 Y Y* − σ Y* − σ̄ Y) X*`. -/
theorem kernel_congruence_inner {𝓐 : Type*} [Ring 𝓐] [StarRing 𝓐] [Algebra ℂ 𝓐]
    [StarModule ℂ 𝓐] (σ : ℂ) (X Y : 𝓐) (hXY : X * Y = 1) :
    X * ((2 : 𝓐) * (Y * star Y) - (σ • star Y + (starRingEnd ℂ σ) • Y)) * star X
      = 2 - (σ • X + (starRingEnd ℂ σ) • star X) := by
  have hs : star Y * star X = 1 := by rw [← star_mul, hXY, star_one]
  rw [mul_sub, sub_mul, kernel_congruence σ X Y hXY]
  congr 1
  have h1 : X * (Y * star Y) * star X = 1 := by
    rw [← mul_assoc X Y, hXY, one_mul, hs]
  rw [two_mul, mul_add, add_mul, h1, one_add_one_eq_two]

/-- The inner middle factor: with `Y = σ − A` and `A B = 1`,
`2 Y Y* − σ Y* − σ̄ Y = A (2 − σ̄ B* − σ B) A*`. -/
theorem inner_middle_factor {𝓐 : Type*} [Ring 𝓐] [StarRing 𝓐] [Algebra ℂ 𝓐]
    [StarModule ℂ 𝓐] (σ : ℂ) (A B : 𝓐) (hAB : A * B = 1) :
    (2 : 𝓐) * ((algebraMap ℂ 𝓐 σ - A) * star (algebraMap ℂ 𝓐 σ - A))
      - (σ • star (algebraMap ℂ 𝓐 σ - A) + (starRingEnd ℂ σ) • (algebraMap ℂ 𝓐 σ - A))
      = A * (2 - ((starRingEnd ℂ σ) • star B + σ • B)) * star A := by
  have hs : star B * star A = 1 := by rw [← star_mul, hAB, star_one]
  have h2 : (2 : 𝓐) = (2 : ℂ) • (1 : 𝓐) := by rw [two_smul, one_add_one_eq_two]
  rw [h2]
  simp only [star_sub, Algebra.algebraMap_eq_smul_one, star_smul,
    star_one, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_sub, smul_smul, mul_assoc, hs, RCLike.star_def]
  rw [← mul_assoc A B, hAB, one_mul]
  have hc : (starRingEnd ℂ) σ * σ = σ * (starRingEnd ℂ) σ := mul_comm _ _
  rw [hc]
  module

end KernelPositivity

section KernelPositivityOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Congruence preserves positivity of the real quadratic form. -/
theorem re_inner_congr_nonneg (X M : H →L[ℂ] H) (hM : ∀ y, 0 ≤ (⟪y, M y⟫_ℂ).re) (x : H) :
    0 ≤ (⟪x, (X * M * star X) x⟫_ℂ).re := by
  have : ⟪x, (X * M * star X) x⟫_ℂ = ⟪(X†) x, M ((X†) x)⟫_ℂ := by
    rw [star_eq_adjoint]
    exact (adjoint_inner_left X (M ((X†) x)) x).symm
  rw [this]; exact hM _

omit [CompleteSpace H] in
/-- `Re ⟪y, (c I) y⟫ = c ‖y‖²` for real `c`. -/
theorem re_inner_real_smul_one (c : ℝ) (y : H) :
    (⟪y, (((c : ℂ)) • (1 : H →L[ℂ] H)) y⟫_ℂ).re = c * ‖y‖ ^ 2 := by
  rw [smul_apply, one_apply_eq_self, inner_smul_right, Complex.re_ofReal_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) y

/-- Real part of the quadratic form of `τ̄ B* + τ B`: it equals `2 Re (τ̄ ⟪B y, y⟫)`, hence is at
most `2 |τ| w(B) ‖y‖²`. -/
theorem re_inner_twisted_real_part_le (B : H →L[ℂ] H) (τ : ℂ) {ρ : ℝ}
    (hw : ∀ y, ‖⟪B y, y⟫_ℂ‖ ≤ ρ * ‖y‖ ^ 2) (y : H) :
    (⟪y, ((starRingEnd ℂ τ) • star B + τ • B) y⟫_ℂ).re ≤ 2 * (‖τ‖ * (ρ * ‖y‖ ^ 2)) := by
  have e : (⟪y, ((starRingEnd ℂ τ) • star B + τ • B) y⟫_ℂ).re
      = 2 * ((starRingEnd ℂ τ) * ⟪B y, y⟫_ℂ).re := by
    rw [star_eq_adjoint]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
      adjoint_inner_right, Complex.add_re]
    rw [← inner_conj_symm y (B y)]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [e]
  have h1 : ((starRingEnd ℂ τ) * ⟪B y, y⟫_ℂ).re ≤ ‖τ‖ * (ρ * ‖y‖ ^ 2) := by
    calc _ ≤ ‖(starRingEnd ℂ τ) * ⟪B y, y⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖τ‖ * ‖⟪B y, y⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw y) (norm_nonneg _)
  linarith

/-- The outer middle factor: `σ (σ − A)* + σ̄ (σ − A) = 2|σ|² − (σ A* + σ̄ A)`. -/
theorem outer_middle_factor (A : H →L[ℂ] H) (σ : ℂ) :
    σ • star (σ • (1 : H →L[ℂ] H) - A) + (starRingEnd ℂ σ) • (σ • (1 : H →L[ℂ] H) - A)
      = ((2 * ‖σ‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
        - ((starRingEnd ℂ (starRingEnd ℂ σ)) • star A + (starRingEnd ℂ σ) • A) := by
  have h : (((2 * ‖σ‖ ^ 2 : ℝ)) : ℂ) = σ * star σ + starRingEnd ℂ σ * σ := by
    rw [← starRingEnd_apply, Complex.mul_conj, mul_comm (starRingEnd ℂ σ), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [h, Complex.conj_conj]
  simp only [star_sub, star_smul, star_one, smul_sub, add_smul, smul_smul, ← starRingEnd_apply]
  abel

/-- **Outer-circle kernel positivity (numerical annulus).** If `X (σ I − A) = I` and
`w(A) ≤ |σ|`, then `σ X + σ̄ X*` is positive: `0 ≤ Re ⟪x, (σ X + σ̄ X*) x⟫`. -/
theorem outer_kernel_nonneg (A X : H →L[ℂ] H) (σ : ℂ)
    (hX : X * (σ • (1 : H →L[ℂ] H) - A) = 1)
    (hw : ∀ y, ‖⟪A y, y⟫_ℂ‖ ≤ ‖σ‖ * ‖y‖ ^ 2) (x : H) :
    0 ≤ (⟪x, (σ • X + (starRingEnd ℂ σ) • star X) x⟫_ℂ).re := by
  rw [← kernel_congruence σ X (σ • (1 : H →L[ℂ] H) - A) hX]
  apply re_inner_congr_nonneg
  intro y
  rw [outer_middle_factor, sub_apply, inner_sub_right, Complex.sub_re, re_inner_real_smul_one]
  have h := re_inner_twisted_real_part_le A (starRingEnd ℂ σ) hw y
  rw [Complex.norm_conj] at h
  nlinarith

/-- **Inner-circle kernel positivity (numerical annulus).** If `X (σ I − A) = I`, `A B = I` and
`|σ| w(B) ≤ 1`, then `2 I − σ X − σ̄ X*` is positive. -/
theorem inner_kernel_nonneg (A B X : H →L[ℂ] H) (σ : ℂ)
    (hX : X * (σ • (1 : H →L[ℂ] H) - A) = 1) (hAB : A * B = 1) {ρ : ℝ}
    (hw : ∀ y, ‖⟪B y, y⟫_ℂ‖ ≤ ρ * ‖y‖ ^ 2) (hρ : ‖σ‖ * ρ ≤ 1) (x : H) :
    0 ≤ (⟪x, (2 - (σ • X + (starRingEnd ℂ σ) • star X)) x⟫_ℂ).re := by
  have hm := inner_middle_factor σ A B hAB
  rw [Algebra.algebraMap_eq_smul_one] at hm
  rw [← kernel_congruence_inner σ X (σ • (1 : H →L[ℂ] H) - A) hX, hm]
  apply re_inner_congr_nonneg
  have hA : ∀ M : H →L[ℂ] H, (∀ y, 0 ≤ (⟪y, M y⟫_ℂ).re) →
      ∀ y, 0 ≤ (⟪y, (A * M * star A) y⟫_ℂ).re := fun M hM => re_inner_congr_nonneg A M hM
  apply hA
  intro y
  have h2 : (2 : H →L[ℂ] H) = ((2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [show (((2 : ℝ)) : ℂ) = 2 by norm_num, two_smul, one_add_one_eq_two]
  rw [h2, sub_apply, inner_sub_right, Complex.sub_re, re_inner_real_smul_one]
  have h := re_inner_twisted_real_part_le B σ hw y
  have hy : ‖σ‖ * (ρ * ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 := by
    rw [← mul_assoc]; nlinarith [sq_nonneg ‖y‖]
  linarith

end KernelPositivityOperators

/-! ### (C5) The scalar kernel identities of Lemma 1 of arXiv:2512.11813

For `σ = R e^{iθ}` and `c = cos θ`, `D = R⁴ − 2 R² c + 1`, the double-layer kernel at the point
`r = 1/R` is `μ(σ, r) = (R/π)(R² − c)/D`. The proof of Lemma 1 uses the two identities below;
the integral evaluations `∫₀^{2π} …dθ = 1` and `= 2/(R²+1)` (Poisson integrals) are checked
numerically only and are not formalized. -/

section KernelIdentities

theorem kernel_denominator_pos {R c : ℝ} (hR : 1 < R) (hc : c ≤ 1) :
    0 < R ^ 4 - 2 * R ^ 2 * c + 1 := by
  have e : R ^ 4 - 2 * R ^ 2 * c + 1 = (R ^ 2 - 1) ^ 2 + 2 * R ^ 2 * (1 - c) := by ring
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ 2 * R ^ 2 * (1 - c) := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  rw [e]; nlinarith

/-- `μ(σ, r) − 1/(2πR) = (R⁴ − 1) / (2πR D)`, which is positive for `R > 1`. -/
theorem kernel_shift_identity {R c : ℝ} (hR : 1 < R) (hc : c ≤ 1) :
    R / Real.pi * ((R ^ 2 - c) / (R ^ 4 - 2 * R ^ 2 * c + 1)) - 1 / (2 * Real.pi * R)
      = (R ^ 4 - 1) / (2 * Real.pi * R * (R ^ 4 - 2 * R ^ 2 * c + 1)) := by
  have hD := kernel_denominator_pos hR hc
  have hpi := Real.pi_pos
  have hR0 : 0 < R := by linarith
  have hR2 : R ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨D, hDdef⟩ : ∃ D, D = R ^ 4 - 2 * R ^ 2 * c + 1 := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hDne : D ≠ 0 := hD.ne'
  field_simp
  rw [hDdef]
  ring

theorem kernel_shift_pos {R c : ℝ} (hR : 1 < R) (hc : c ≤ 1) :
    0 < (R ^ 4 - 1) / (2 * Real.pi * R * (R ^ 4 - 2 * R ^ 2 * c + 1)) := by
  have hD := kernel_denominator_pos hR hc
  have hR4 : 0 < R ^ 4 - 1 := by nlinarith [sq_nonneg (R ^ 2 - 1)]
  have := Real.pi_pos
  apply div_pos hR4; positivity

/-- Second identity of Lemma 1: subtracting the mean-value term `γ(f)` leaves the kernel
`(1/π)·((R²−1)/(R²+1))·R²(1 + c)/D` (per unit `θ`, `ds = R dθ`), nonnegative for `c ≥ −1`. -/
theorem kernel_mean_identity {R c : ℝ} (hR : 1 < R) (hc : c ≤ 1) :
    ((R ^ 4 - 1) / (2 * Real.pi * R * (R ^ 4 - 2 * R ^ 2 * c + 1))
        - 1 / (2 * Real.pi * R) * ((R ^ 2 - 1) / (R ^ 2 + 1))) * R
      = 1 / Real.pi * ((R ^ 2 - 1) / (R ^ 2 + 1)) *
          (R ^ 2 * (1 + c) / (R ^ 4 - 2 * R ^ 2 * c + 1)) := by
  have hD := kernel_denominator_pos hR hc
  have hpi := Real.pi_pos
  have hR0 : 0 < R := by linarith
  have hR2 : R ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨D, hDdef⟩ : ∃ D, D = R ^ 4 - 2 * R ^ 2 * c + 1 := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hDne : D ≠ 0 := hD.ne'
  field_simp
  rw [hDdef]
  ring

theorem kernel_mean_nonneg {R c : ℝ} (hR : 1 < R) (hc1 : -1 ≤ c) (hc : c ≤ 1) :
    0 ≤ 1 / Real.pi * ((R ^ 2 - 1) / (R ^ 2 + 1)) *
          (R ^ 2 * (1 + c) / (R ^ 4 - 2 * R ^ 2 * c + 1)) := by
  have hD := kernel_denominator_pos hR hc
  have hR2 : 0 ≤ R ^ 2 - 1 := by nlinarith
  have := Real.pi_pos
  have h1c : 0 ≤ 1 + c := by linarith
  positivity

end KernelIdentities

/-! ### (C6) Normal (diagonal) operators in the annulus

For a diagonal operator the spectral constant of any set containing its eigenvalues is `1`.
Here: on `ℂ²`, if `w(D) ≤ R` and `w(D⁻¹) ≤ R` then the eigenvalues lie in the closed annulus
`R⁻¹ ≤ |dᵢ| ≤ R`, and `‖f(D)‖ ≤ sup |f|` over the eigenvalues, for every function `f`
(`f(D) = diag(f(d₀), f(d₁))`). -/

section DiagonalAnnulus

theorem diagOp_numerical_annulus {d0 d1 : ℂ} {R : ℝ} (hR : 0 < R) (h0 : d0 ≠ 0) (h1 : d1 ≠ 0)
    (hw : ∀ x : C2, ‖x‖ = 1 → ‖⟪diagOp d0 d1 x, x⟫_ℂ‖ ≤ R)
    (hw' : ∀ x : C2, ‖x‖ = 1 → ‖⟪diagOp d0⁻¹ d1⁻¹ x, x⟫_ℂ‖ ≤ R) :
    (R⁻¹ ≤ ‖d0‖ ∧ ‖d0‖ ≤ R) ∧ (R⁻¹ ≤ ‖d1‖ ∧ ‖d1‖ ≤ R) := by
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have a0 := hw e0 he0; have a1 := hw e1 he1
  have b0 := hw' e0 he0; have b1 := hw' e1 he1
  rw [diagOp_numRange_e0] at a0 b0
  rw [diagOp_numRange_e1] at a1 b1
  rw [norm_inv] at b0 b1
  have p0 : 0 < ‖d0‖ := norm_pos_iff.mpr h0
  have p1 : 0 < ‖d1‖ := norm_pos_iff.mpr h1
  refine ⟨⟨?_, a0⟩, ⟨?_, a1⟩⟩
  · rw [inv_le_comm₀ hR p0]; exact b0
  · rw [inv_le_comm₀ hR p1]; exact b1

/-- `‖f(D)‖ ≤ C` for a diagonal `D` whenever `|f| ≤ C` at both eigenvalues: the annulus (indeed
every set containing the eigenvalues) is a spectral set, with constant `1`, for normal `D`. -/
theorem diagOp_functional_calculus_le (f : ℂ → ℂ) {d0 d1 : ℂ} {C : ℝ} (h0 : ‖f d0‖ ≤ C)
    (h1 : ‖f d1‖ ≤ C) : ‖diagOp (f d0) (f d1)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) h0)
    (diagOp_norm_apply_le h0 h1)

/-- Combined: a diagonal operator in the numerical annulus satisfies `‖f(D)‖ ≤ 1` for every `f`
bounded by `1` on the closed annulus `R⁻¹ ≤ |z| ≤ R`. -/
theorem diagOp_annulus_spectral {d0 d1 : ℂ} {R : ℝ} (hR : 0 < R) (h0 : d0 ≠ 0) (h1 : d1 ≠ 0)
    (hw : ∀ x : C2, ‖x‖ = 1 → ‖⟪diagOp d0 d1 x, x⟫_ℂ‖ ≤ R)
    (hw' : ∀ x : C2, ‖x‖ = 1 → ‖⟪diagOp d0⁻¹ d1⁻¹ x, x⟫_ℂ‖ ≤ R) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, R⁻¹ ≤ ‖z‖ → ‖z‖ ≤ R → ‖f z‖ ≤ 1) :
    ‖diagOp (f d0) (f d1)‖ ≤ 1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := diagOp_numerical_annulus hR h0 h1 hw hw'
  exact diagOp_functional_calculus_le f (hf _ a b) (hf _ c d)

end DiagonalAnnulus

/-! ### (A3) Exact constants from arXiv:2608.27346

**`q`-numerical ranges.** With `χ(r) = (1 + √(1 − r²))/r`, Theorem "q-complete-constants" gives
`C^{cb}_{q,d} = max{1, 2/χ(|q|)}` for `d = 2, 3` and `C^{cb}_{q,d} ≤ max{1, (1+√2)/χ(|q|)}` in
general. We verify the real-algebraic facts used there: `χ(1/√2) = 1 + √2`, `χ(4/5) = 2`,
`2 ≤ χ(r) ↔ r ≤ 4/5`, and `1 + √2 ≤ χ(r)` for `r ≤ 1/√2`. The operator statements are cited.

**Optimisation lemma.** For `q_s(τ) = 2 s² τ (1 − τ)² + 4 τ − 3` we verify the values and the
derivative bound used in Lemma "tau-optimization", and the value `2√(4 − s²)` at `τ = 1/2`. -/

section QNumericalConstants

/-- `χ(r) = (1 + √(1 − r²)) / r`. -/
noncomputable def chi (r : ℝ) : ℝ := (1 + Real.sqrt (1 - r ^ 2)) / r

theorem chi_four_fifths : chi (4 / 5) = 2 := by
  unfold chi
  rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem chi_inv_sqrt_two : chi (1 / Real.sqrt 2) = 1 + Real.sqrt 2 := by
  unfold chi
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [div_pow, h2]; norm_num) (by positivity)]
    field_simp; rw [h2]; norm_num
  rw [hs]
  field_simp
  ring

theorem two_le_chi_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 2 ≤ chi r ↔ r ≤ 4 / 5 := by
  unfold chi
  rw [le_div_iff₀ hr0]
  have hrad : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hs0 := Real.sqrt_nonneg (1 - r ^ 2)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : 0 ≤ 2 * r - 1 := by linarith
    have h3 : (2 * r - 1) ^ 2 ≤ Real.sqrt (1 - r ^ 2) ^ 2 :=
      pow_le_pow_left₀ h1 (by linarith) 2
    nlinarith
  · intro h
    rcases le_total (2 * r - 1) 0 with h1 | h1
    · linarith
    · have h3 := Real.sqrt_le_sqrt (by nlinarith : (2 * r - 1) ^ 2 ≤ 1 - r ^ 2)
      rw [Real.sqrt_sq h1] at h3
      linarith

/-- The sharp `d = 2, 3` constant `max{1, 2/χ(r)}` equals `1` exactly when `r ≤ 4/5`. -/
theorem two_div_chi_le_one_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    2 / chi r ≤ 1 ↔ r ≤ 4 / 5 := by
  have hc : 0 < chi r := by unfold chi; positivity
  rw [div_le_one hc]
  exact two_le_chi_iff hr0 hr1

theorem one_add_sqrt_two_le_chi {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / Real.sqrt 2) :
    1 + Real.sqrt 2 ≤ chi r := by
  unfold chi
  rw [le_div_iff₀ hr0]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have hr2 : r * Real.sqrt 2 ≤ 1 := by rwa [le_div_iff₀ hp] at hr
  have hrr : r ^ 2 ≤ 1 / 2 := by nlinarith
  have hs : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - r ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith
  rw [hhalf] at hs
  nlinarith

/-- `q_s(τ) = 2 s² τ (1 − τ)² + 4 τ − 3`. -/
def qPoly (s τ : ℝ) : ℝ := 2 * s ^ 2 * τ * (1 - τ) ^ 2 + 4 * τ - 3

theorem qPoly_values (s : ℝ) :
    qPoly s 0 = -3 ∧ qPoly s 1 = 1 ∧ qPoly s (1 / 2) = s ^ 2 / 4 - 1 ∧
      qPoly s (3 / 4) = 3 * s ^ 2 / 32 := by
  unfold qPoly; refine ⟨by ring, by ring, by ring, by ring⟩

/-- Derivative bound: `2 s² (1 − τ)(1 − 3τ) + 4 ≥ 4 − 2 s²/3 > 0` for `|s| ≤ 2`. -/
theorem qPoly_deriv_pos {s τ : ℝ} (hs : s ^ 2 ≤ 4) :
    4 - 2 * s ^ 2 / 3 ≤ 2 * s ^ 2 * (1 - τ) * (1 - 3 * τ) + 4 ∧
      0 < 4 - 2 * s ^ 2 / 3 := by
  constructor
  · nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (3 * τ - 2))]
  · nlinarith

theorem qPoly_hasDerivAt (s τ : ℝ) :
    HasDerivAt (qPoly s) (2 * s ^ 2 * (1 - τ) * (1 - 3 * τ) + 4) τ := by
  have h1 := ((hasDerivAt_id τ).const_mul (2 * s ^ 2)).mul
    (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).pow 2)
  have h2 := (h1.add ((hasDerivAt_id τ).const_mul 4)).sub (hasDerivAt_const τ (3 : ℝ))
  convert h2 using 1
  · funext t; simp [qPoly]
  · simp; ring

/-- At `τ = 1/2` the expression of Lemma "tau-optimization" equals `2√(4 − s²)`:
`(1/τ²)(τ/(1 − τ) − s² τ²)^{1/2} = 2 √(4 − s²)`. -/
theorem eta_at_half (s : ℝ) :
    1 / (1 / 2 : ℝ) ^ 2 * Real.sqrt ((1 / 2) / (1 - 1 / 2) - s ^ 2 * (1 / 2) ^ 2)
      = 2 * Real.sqrt (4 - s ^ 2) := by
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) - s ^ 2 * (1 / 2) ^ 2 = (4 - s ^ 2) / 4 by ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- `L_{1/2}(s) = s⁴ / (4 (4 − s²))`, where `L_τ(s) = τ³(1 − τ) s⁴ / (1 − τ(1 − τ) s²)`. -/
theorem L_at_half {s : ℝ} (hs : s ^ 2 < 4) :
    (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) * s ^ 4 / (1 - 1 / 2 * (1 - 1 / 2) * s ^ 2)
      = s ^ 4 / (4 * (4 - s ^ 2)) := by
  rw [div_eq_div_iff (by nlinarith) (by nlinarith)]
  ring

end QNumericalConstants

end OperatorTheoryNotes.CompleteCorAndNumericalAnnuli
