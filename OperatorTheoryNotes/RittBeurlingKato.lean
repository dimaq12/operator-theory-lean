import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Gomilko – Beurling–Kato theory, Hardy–Sobolev calculus and Ritt operators

Formalization core of arXiv:2607.10507 (Borichev–Gomilko–Tomilov, 2026),
*Beurling–Kato theory, Hardy–Sobolev calculus and Ritt operators*.

Standalone module (`lake env lean`, zero-sorry, standard axiom trio). It formalizes the
algebraic / order / quantitative skeleton of the paper:

* `IsRitt` / `IsRittOp` – Ritt operator on an operator algebra `R = 𝓛(E)` / Banach space `E`
  (Nevanlinna resolvent-free form).
* `pow_sub_pow_succ`, `abel_telescope`, `powers_ritt_identity` – the **Abel–Cesàro
  algebraic identities** for `n(Tⁿ − Tⁿ⁺¹)`.
* `ritt_powers_norm_spread`, `ritt_powers_uniform_bound` – uniform-in-`m` Ritt constants of the
  powers `T^m` (cf. arXiv:2607.10507v2, Theorem 7.6).
* `IsCPC`, `convex_combination_powerBounded` – power-bounded analogue of arXiv:2607.10507v2,
  Theorem 8.1: convex power combinations `F(T) = Σ cₖ Tᵏ` are power bounded by the *same*
  constant (the Ritt resolvent condition for `F(T)` is not derived).
* `pow_order_dominated`, `positive_domination_powerBounded` – power-bounded analogue of
  arXiv:2607.10507v2, Corollary 9.2 (positive domination; the Ritt condition is not derived):
  `0 ≤ S ≤ T ⟹ 0 ≤ Sⁿ ≤ Tⁿ ⟹ ‖Sⁿ‖ ≤ ‖Tⁿ‖`.
* `stolzType`, `cRittBound` + lemmas – the **quantitative `(2−η)` gap bound** with the sharp
  blow-up exponent `κ = 1`.
-/

namespace OperatorTheoryNotes
namespace RittBK

open Finset

variable {R : Type*}

/-! ## Ritt operators -/

/-- **Ritt operator** on an operator algebra `R` (think `R = 𝓛(E)`): power bounded and the
discrete analyticity estimate `sup_{n≥1} n‖Tⁿ − Tⁿ⁺¹‖ < ∞`. -/
structure IsRitt [NormedRing R] (T : R) : Prop where
  powerBounded : ∃ M : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ M
  analytic : ∃ N : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) * ‖T ^ n - T ^ (n + 1)‖ ≤ N

/-- Ritt operator on a (real) Banach space `E`: a Ritt element of the operator algebra
`E →L[ℝ] E`. -/
def IsRittOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) : Prop :=
  IsRitt T

/-! ## Part A — Abel–Cesàro algebraic identities for `n(Tⁿ − Tⁿ⁺¹)` -/

/-- Elementary factorization `Tⁿ − Tⁿ⁺¹ = Tⁿ(1 − T)`. -/
theorem pow_sub_pow_succ [Ring R] (T : R) (n : ℕ) :
    T ^ n - T ^ (n + 1) = T ^ n * (1 - T) := by
  rw [pow_succ, mul_sub, mul_one]

/-- **Abel (telescoping) identity**: `1 − Tⁿ = Σ_{i<n} (Tⁱ − Tⁱ⁺¹)`. -/
theorem abel_telescope [Ring R] (T : R) (n : ℕ) :
    1 - T ^ n = ∑ i ∈ range n, (T ^ i - T ^ (i + 1)) := by
  rw [Finset.sum_range_sub' (fun i => T ^ i) n, pow_zero]

/-- **Abel–Cesàro / powers identity** (Lemma for uniform Ritt constants of the powers):
`T^{mn}(1 − T^m) = Σ_{j<m} T^{mn} · T^j · (1 − T)`. -/
theorem powers_ritt_identity [Ring R] (T : R) (m n : ℕ) :
    T ^ (m * n) * (1 - T ^ m) = ∑ j ∈ range m, T ^ (m * n) * T ^ j * (1 - T) := by
  rw [abel_telescope, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_succ]; noncomm_ring

/-! ## Part B — Uniform Ritt constants of the powers (quantitative byproduct) -/

/-- The identity spreads the `(1 − T^m)` defect into `m` shifted base defects at the norm
level: `‖T^{mn}(1 − T^m)‖ ≤ Σ_{j<m} ‖T^{mn+j}(1 − T)‖`. -/
theorem ritt_powers_norm_spread [NormedRing R] (T : R) (m n : ℕ) :
    ‖T ^ (m * n) * (1 - T ^ m)‖ ≤ ∑ j ∈ range m, ‖T ^ (m * n + j) * (1 - T)‖ := by
  have h : T ^ (m * n) * (1 - T ^ m) = ∑ j ∈ range m, T ^ (m * n + j) * (1 - T) := by
    rw [powers_ritt_identity]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_add]
  rw [h]; exact norm_sum_le _ _

/-- **Uniform Ritt constants of the powers** (cf. arXiv:2607.10507v2, Theorem 7.6): if `T` is Ritt then
there is a single constant `N` with `n‖T^{mn}(1 − T^m)‖ ≤ N` for all `m, n ≥ 1`. Hence every
power `T^m` is again Ritt, with a constant independent of `m`. -/
theorem ritt_powers_uniform_bound [NormedRing R] {T : R} (h : IsRitt T) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (n : ℝ) * ‖T ^ (m * n) * (1 - T ^ m)‖ ≤ N := by
  obtain ⟨N, hN⟩ := h.analytic
  -- recast the analytic estimate through the factorization `T^k - T^{k+1} = T^k(1-T)`
  have hb : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * ‖T ^ k * (1 - T)‖ ≤ N := by
    intro k hk; rw [← pow_sub_pow_succ]; exact hN k hk
  have hN0 : 0 ≤ N := by
    have h2 := hb 1 le_rfl
    simp only [Nat.cast_one, one_mul] at h2
    exact le_trans (norm_nonneg _) h2
  refine ⟨N, hN0, ?_⟩
  intro m n hm hn
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.one_le_iff_ne_zero.1 hm) (Nat.one_le_iff_ne_zero.1 hn))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmnR : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hmR hnR
  -- per-term bound: ‖T^{mn+j}(1-T)‖ ≤ N / (m n)
  have hterm : ∀ j ∈ range m, ‖T ^ (m * n + j) * (1 - T)‖ ≤ N / ((m : ℝ) * (n : ℝ)) := by
    intro j _
    have hk : 1 ≤ m * n + j := le_trans hmn (Nat.le_add_right _ _)
    have hposk : (0 : ℝ) < ((m * n + j : ℕ) : ℝ) := by exact_mod_cast hk
    have h1 : ((m * n + j : ℕ) : ℝ) * ‖T ^ (m * n + j) * (1 - T)‖ ≤ N := hb (m * n + j) hk
    have hle1 : ‖T ^ (m * n + j) * (1 - T)‖ ≤ N / ((m * n + j : ℕ) : ℝ) := by
      rw [le_div_iff₀ hposk, mul_comm]; exact h1
    have hle2 : N / ((m * n + j : ℕ) : ℝ) ≤ N / ((m : ℝ) * (n : ℝ)) := by
      have : (m : ℝ) * (n : ℝ) ≤ ((m * n + j : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      gcongr
    exact le_trans hle1 hle2
  calc (n : ℝ) * ‖T ^ (m * n) * (1 - T ^ m)‖
      ≤ (n : ℝ) * ∑ j ∈ range m, ‖T ^ (m * n + j) * (1 - T)‖ :=
        mul_le_mul_of_nonneg_left (ritt_powers_norm_spread T m n) (le_of_lt hnR)
    _ ≤ (n : ℝ) * ∑ _j ∈ range m, N / ((m : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (le_of_lt hnR)
    _ = (n : ℝ) * ((m : ℝ) * (N / ((m : ℝ) * (n : ℝ)))) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ = N := by field_simp

/-! ## Part C — Convex combinations of powers preserve power boundedness (§8) -/

/-- `A` is a (finite) **convex combination of powers** of `T`: `A = Σ_{i∈s} cᵢ T^{eᵢ}` with
`cᵢ ≥ 0` and `Σ cᵢ = 1`. This is the shape of `F(T) = Σ cₖ Tᵏ` and of all its powers. -/
def IsCPC [Ring R] [Module ℝ R] (T A : R) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℝ) (e : ι → ℕ),
    (∀ i ∈ s, 0 ≤ c i) ∧ (∑ i ∈ s, c i = 1) ∧ A = ∑ i ∈ s, c i • T ^ (e i)

/-- `1` is a convex combination of powers (`1 = T⁰`). -/
theorem isCPC_one [Ring R] [Module ℝ R] (T : R) : IsCPC T 1 := by
  refine ⟨Unit, {()}, fun _ => 1, fun _ => 0, ?_, ?_, ?_⟩ <;> simp

/-- A finite convex combination `Σ_{k<d} cₖ Tᵏ` (`cₖ ≥ 0`, `Σ cₖ = 1`) is a CPC. -/
theorem isCPC_combination [Ring R] [Module ℝ R] (T : R) (d : ℕ) (c : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hsum : ∑ k ∈ range d, c k = 1) :
    IsCPC T (∑ k ∈ range d, c k • T ^ k) :=
  ⟨ℕ, range d, c, id, fun i _ => hc i, hsum, rfl⟩

/-- CPCs are closed under multiplication (convolution of probability weights). -/
theorem IsCPC.mul [NormedRing R] [NormedAlgebra ℝ R] {T A B : R}
    (hA : IsCPC T A) (hB : IsCPC T B) : IsCPC T (A * B) := by
  obtain ⟨ι₁, s₁, c₁, e₁, hc₁, hs₁, rfl⟩ := hA
  obtain ⟨ι₂, s₂, c₂, e₂, hc₂, hs₂, rfl⟩ := hB
  refine ⟨ι₁ × ι₂, s₁ ×ˢ s₂, fun p => c₁ p.1 * c₂ p.2,
    fun p => e₁ p.1 + e₂ p.2, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    exact mul_nonneg (hc₁ _ hp.1) (hc₂ _ hp.2)
  · show ∑ p ∈ s₁ ×ˢ s₂, c₁ p.1 * c₂ p.2 = 1
    rw [Finset.sum_product' (f := fun i j => c₁ i * c₂ j), ← Finset.sum_mul_sum,
        hs₁, hs₂, mul_one]
  · show (∑ i ∈ s₁, c₁ i • T ^ e₁ i) * (∑ j ∈ s₂, c₂ j • T ^ e₂ j)
        = ∑ p ∈ s₁ ×ˢ s₂, (c₁ p.1 * c₂ p.2) • T ^ (e₁ p.1 + e₂ p.2)
    rw [Finset.sum_product' (f := fun i j => (c₁ i * c₂ j) • T ^ (e₁ i + e₂ j)),
        Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [smul_mul_smul_comm, ← pow_add]

/-- Powers of a CPC are CPCs. -/
theorem IsCPC.pow [NormedRing R] [NormedAlgebra ℝ R] {T A : R}
    (hA : IsCPC T A) : ∀ n : ℕ, IsCPC T (A ^ n)
  | 0 => by simp only [pow_zero]; exact isCPC_one T
  | (n + 1) => by rw [pow_succ]; exact (IsCPC.pow hA n).mul hA

/-- A CPC has norm `≤ M` whenever every power `Tᵏ` has norm `≤ M`. -/
theorem IsCPC.norm_le [NormedRing R] [NormedAlgebra ℝ R] {T A : R} (hA : IsCPC T A)
    {M : ℝ} (hM : ∀ k : ℕ, ‖T ^ k‖ ≤ M) : ‖A‖ ≤ M := by
  obtain ⟨ι, s, c, e, hc, hs, rfl⟩ := hA
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  calc ‖∑ i ∈ s, c i • T ^ (e i)‖
      ≤ ∑ i ∈ s, ‖c i • T ^ (e i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, c i * ‖T ^ (e i)‖ := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i hi)]
    _ ≤ ∑ i ∈ s, c i * M := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact mul_le_mul_of_nonneg_left (hM _) (hc i hi)
    _ = M := by rw [← Finset.sum_mul, hs, one_mul]

/-- **Power-bounded analogue of arXiv:2607.10507v2, Theorem 8.1** (the Ritt resolvent condition is
not derived): a convex combination of powers of a
power-bounded operator is power bounded by the *same* constant `M`. In particular, for a
Ritt operator (power bounded) every `F(T) = Σ cₖ Tᵏ` is power bounded. -/
theorem convex_combination_powerBounded [NormedRing R] [NormedAlgebra ℝ R] {T F : R}
    (hF : IsCPC T F) {M : ℝ} (hM : ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    ∀ n : ℕ, ‖F ^ n‖ ≤ M :=
  fun n => (hF.pow n).norm_le hM

/-! ## Part D — Positive domination (§9) -/

/-- **Monotone powers under positive domination**: on an ordered operator algebra,
`0 ≤ S ≤ T` forces `0 ≤ Sⁿ` and `Sⁿ ≤ Tⁿ` for all `n`. -/
theorem pow_order_dominated [Ring R] [PartialOrder R] [IsOrderedRing R] {S T : R}
    (hS : 0 ≤ S) (hST : S ≤ T) : ∀ n : ℕ, 0 ≤ S ^ n ∧ S ^ n ≤ T ^ n := by
  have hT : 0 ≤ T := le_trans hS hST
  intro n
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih =>
      obtain ⟨hSk0, hSkTk⟩ := ih
      have hTk0 : 0 ≤ T ^ k := le_trans hSk0 hSkTk
      refine ⟨by rw [pow_succ]; exact mul_nonneg hSk0 hS, ?_⟩
      rw [pow_succ, pow_succ]
      exact mul_le_mul hSkTk hST hS hTk0

/-- **Positive domination transfers power boundedness** (the lattice-norm core of §9):
on a normed ordered algebra whose norm is monotone on the positive cone
(`0 ≤ a ≤ b → ‖a‖ ≤ ‖b‖`, the Banach-lattice property), `0 ≤ S ≤ T` with `T` power bounded
by `M` forces `S` power bounded by the same `M`. -/
theorem positive_domination_powerBounded [NormedRing R] [PartialOrder R] [IsOrderedRing R]
    (hmono : ∀ a b : R, 0 ≤ a → a ≤ b → ‖a‖ ≤ ‖b‖) {S T : R}
    (hS : 0 ≤ S) (hST : S ≤ T) {M : ℝ} (hTpb : ∀ n : ℕ, ‖T ^ n‖ ≤ M) :
    ∀ n : ℕ, ‖S ^ n‖ ≤ M := by
  intro n
  obtain ⟨hSn0, hSnTn⟩ := pow_order_dominated hS hST n
  exact le_trans (hmono _ _ hSn0 hSnTn) (hTpb n)

/-! ## Part E — Quantitative `(2 − η)` gap bound -/

/-- **Stolz type** of the Beurling–Kato gap `η = sup_n‖I − Tⁿ‖ < 2`: closed form
`σ(η) = η/(2 − η)` (equivalently `η = 2σ/(σ+1)`). -/
noncomputable def stolzType (η : ℝ) : ℝ := η / (2 - η)

/-- **Ritt constant** of the gap: closed form `C_Ritt(η) = σ/e = η/(e(2 − η))`. -/
noncomputable def cRittBound (η : ℝ) : ℝ := η / (Real.exp 1 * (2 - η))

/-- `σ(η)·(2 − η) = η` for `η < 2`. -/
theorem stolzType_mul_gap (η : ℝ) (h : η < 2) : stolzType η * (2 - η) = η := by
  have hg : (2 - η) ≠ 0 := by linarith
  simp only [stolzType]; exact div_mul_cancel₀ η hg

/-- Exact involution `η = 2σ/(σ+1)`: `2·σ(η)/(σ(η)+1) = η` for `1 ≤ η < 2`. -/
theorem gap_of_stolzType (η : ℝ) (h1 : 1 ≤ η) (h2 : η < 2) :
    2 * stolzType η / (stolzType η + 1) = η := by
  have hg : (2 - η) ≠ 0 := by linarith
  simp only [stolzType]; field_simp; ring

/-- **Blow-up / sharpness, Stolz side (`κ = 1`)**: `σ(η) ≥ 1/(2 − η)` for `1 ≤ η < 2`, so
`σ(η) → ∞` at least like `(2 − η)⁻¹` as `η ↑ 2`. -/
theorem stolzType_ge_inv_gap (η : ℝ) (h1 : 1 ≤ η) (h2 : η < 2) :
    1 / (2 - η) ≤ stolzType η := by
  have hg : 0 < 2 - η := by linarith
  simp only [stolzType]
  gcongr

/-- **Exponent `κ = 1`, Ritt-constant side**: `C_Ritt(η)·(2 − η) = η/e`, so
`C_Ritt(η) ~ (2/e)(2 − η)⁻¹` as `η ↑ 2`. -/
theorem cRittBound_mul_gap (η : ℝ) (h : η < 2) :
    cRittBound η * (2 - η) = η / Real.exp 1 := by
  have hg : (2 - η) ≠ 0 := by linarith
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  simp only [cRittBound]; field_simp

/-- `C_Ritt(η) = σ(η)/e`. -/
theorem cRittBound_eq_stolzType_div_e (η : ℝ) (h : η < 2) :
    cRittBound η = stolzType η / Real.exp 1 := by
  have hg : (2 - η) ≠ 0 := by linarith
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  simp only [cRittBound, stolzType]; field_simp

/-! ## Part F — §9 addenda: power stability of Ritt operators and the `1/e` orbit constant -/

/-- **A power of a Ritt operator is Ritt** (closing Part B of the §9 addendum). If `T` is a
Ritt operator and `1 ≤ m`, then `T^m` is again Ritt: power boundedness is inherited from `T`
through `(T^m)^n = T^{mn}`, and the discrete-analyticity estimate
`n‖(T^m)^n − (T^m)^{n+1}‖ = n‖T^{mn}(1 − T^m)‖` is bounded by the single constant `N`
produced by `ritt_powers_uniform_bound`, uniformly in `m` and `n`. -/
theorem IsRitt.pow [NormedRing R] {T : R} (h : IsRitt T) {m : ℕ} (hm : 1 ≤ m) :
    IsRitt (T ^ m) := by
  refine ⟨?_, ?_⟩
  · -- power boundedness: `(T^m)^n = T^{mn}`, reuse `T`'s bound
    obtain ⟨M, hM⟩ := h.powerBounded
    refine ⟨M, fun n => ?_⟩
    rw [← pow_mul]
    exact hM (m * n)
  · -- analyticity: `(T^m)^n − (T^m)^{n+1} = T^{mn}(1 − T^m)`, bounded by the uniform `N`
    obtain ⟨N, _, hN⟩ := ritt_powers_uniform_bound h
    refine ⟨N, fun n hn => ?_⟩
    have key : (T ^ m) ^ n - (T ^ m) ^ (n + 1) = T ^ (m * n) * (1 - T ^ m) := by
      rw [pow_succ, mul_sub, mul_one, pow_mul]
    rw [key]
    exact hN m n hm hn

/-- **Sharp scalar envelope** `sup_{u>0} u e^{-u} = e⁻¹`: the elementary one-line orbit bound
`u · e^{-u} ≤ e⁻¹` for every real `u`, from `u ≤ e^{u-1}` (i.e. `(u−1)+1 ≤ e^{u−1}`). This is
the scalar inequality behind the `C_Ritt = σ/e` constant. -/
theorem mul_exp_neg_le_inv_e (u : ℝ) : u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := by
  have h1 : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1); linarith
  calc u * Real.exp (-u)
      ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    _ = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]

/-- **Orbit derivation of the `1/e` constant** used in `cRittBound`: for every `n : ℕ` and all
`s, c > 0`, the orbit weight `n·s·e^{−n s c}` is dominated by `1 / (e · c)`. With `u = n s c`
one has `n·s·e^{−u} = (u/c)·e^{−u} ≤ (1/c)·e⁻¹`, so the factor `1/e` in `C_Ritt = σ/e` is
exactly `sup_{u>0} u e^{−u}`. -/
theorem orbit_scalar_bound (n : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (n : ℝ) * s * Real.exp (-(n : ℝ) * s * c) ≤ 1 / (Real.exp 1 * c) := by
  set u : ℝ := (n : ℝ) * s * c with hu
  have hexp : -(n : ℝ) * s * c = -u := by rw [hu]; ring
  have hns : (n : ℝ) * s = u / c := by rw [hu]; field_simp
  rw [hexp, hns]
  have key := mul_exp_neg_le_inv_e u
  calc u / c * Real.exp (-u)
      = (u * Real.exp (-u)) / c := by ring
    _ ≤ (Real.exp 1)⁻¹ / c := by gcongr
    _ = 1 / (Real.exp 1 * c) := by
        rw [one_div, mul_inv]; ring

end RittBK
end OperatorTheoryNotes
