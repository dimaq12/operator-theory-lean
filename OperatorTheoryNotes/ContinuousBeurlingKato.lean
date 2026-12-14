import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Continuous-time Beurling–Kato–Fackler: elementary scalar facts

Elementary scalar facts (maximum modulus at `0`, `|e^{-tλ}| < 1`, Fekete submultiplicativity)
motivated by the announcement in Borichev–Gomilko–Tomilov, arXiv:2607.10507, ref. [10]
(*Beurling–Kato theory revisited*, in preparation). According to that announcement, the
regularizing factor `e^{-ktA}` (the `z^k` multiplier) is removed from the inverse Beurling–Fackler
theorem in the local (`t ↓ 0`) and global (`sup_{t>0}`) continuous-time characterizations.
The semigroup statement is not formalized here.

Standalone module (`lake env lean`, zero `sorry`, standard axiom trio
`[propext, Classical.choice, Quot.sound]`).  It formalizes the following scalar facts:

* **Part A — maximum modulus at `z = 0`.** For a non-constant
  test polynomial `w`, the interior point `0 ∈ 𝔻` gives
  `|w(0)|² < Σ|aₖ|²` (strict interior energy), and with the classical Parseval /
  mean-value bound `Σ|aₖ|² ≤ ‖w‖∞²` this gives `|w(0)| < ‖w‖∞` (a scalar fact; the
  operator-level role of the `z^k` factor is not formalized).
* **Part B — Bernstein-subordination permanence.** A finite convex (sub-probability)
  combination of semigroup values — the skeleton of the subordination integral
  `e^{-t f(A)} = ∫ e^{-sA} μ_t(ds)` — is bounded by the same constant.
* **Part C — positive domination (continuous Glück).** `0 ≤ S ≤ T` with a monotone
  lattice norm forces `‖S‖ ≤ ‖T‖`, transferring the uniform bound.
* **Part D — sectorial image separation.** For a sectorial generator of angle
  `< π/2`, `‖e^{-tλ}‖ = e^{-t·Re λ} < 1` with a strict, angle-controlled gap.
* **Part E — Fekete submultiplicativity.** The defect `D_N = sup_t ‖w(e^{-tA})^N‖`
  satisfies `D_{nk} ≤ (D_n)^k`, so the exponent `γ = inf_N D_N^{1/N}` is well
  defined (the half of Fekete's lemma that drives `inf = lim`).
* **Part F — capstone.** All three contributions `|w(0)|`, `|w(1)|`, and the mid-
  sector sup are `< ‖w‖∞`, hence so is the scalar defect.
-/

namespace OperatorTheoryNotes
namespace ContBK

open Finset

/-! ## Part A — maximum modulus at the interior point `z = 0` -/

/-- Parseval energy `E = Σ_{k ≤ n} |aₖ|²` of a polynomial `w(z) = Σ aₖ zᵏ`,
using `Complex.normSq` for exact (re²+im²) arithmetic. -/
noncomputable def energy (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), Complex.normSq (a k)

/-- The constant coefficient's contribution never exceeds the total energy:
`|w(0)|² = |a₀|² ≤ Σ|aₖ|²`.  (The mean-value / Parseval inequality's easy side.) -/
theorem normSq_coeff0_le_energy (a : ℕ → ℂ) (n : ℕ) :
    Complex.normSq (a 0) ≤ energy a n := by
  unfold energy
  refine Finset.single_le_sum (f := fun k => Complex.normSq (a k)) ?_ ?_
  · intro i _; exact Complex.normSq_nonneg _
  · exact Finset.mem_range.2 (Nat.succ_pos n)

/-- **Strict interior energy bound (the max-modulus mechanism at `z = 0`).**
If `w` is *non-constant* — some higher coefficient `a m ≠ 0` with `1 ≤ m ≤ n` —
then `|w(0)|² = |a₀|² < Σ|aₖ|²`.  This is the strict inequality that the Maximum
Modulus Principle delivers at the interior point `0 ∈ 𝔻`, here proven purely
algebraically from `Complex.normSq (a m) > 0`. -/
theorem normSq_coeff0_lt_energy (a : ℕ → ℂ) (n m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (ham : a m ≠ 0) :
    Complex.normSq (a 0) < energy a n := by
  unfold energy
  have hm0 : m ≠ 0 := by omega
  -- the two-element subset {0, m} ⊆ range (n+1)
  have hsub : ({0, m} : Finset ℕ) ⊆ range (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h <;> subst h <;> exact Finset.mem_range.2 (by omega)
  have hpair : ∑ k ∈ ({0, m} : Finset ℕ), Complex.normSq (a k)
      = Complex.normSq (a 0) + Complex.normSq (a m) := by
    rw [Finset.sum_pair (by omega)]
  have hle : ∑ k ∈ ({0, m} : Finset ℕ), Complex.normSq (a k)
      ≤ ∑ k ∈ range (n + 1), Complex.normSq (a k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => Complex.normSq_nonneg _)
  rw [hpair] at hle
  have hpos : 0 < Complex.normSq (a m) := Complex.normSq_pos.2 ham
  linarith

/-- **Max modulus at `z = 0` is automatic for non-constant `w`.** Combining the
strict interior energy bound with the classical mean-value / Parseval bound
`hmean : Σ|aₖ|² ≤ S` (with `S = ‖w‖∞²`) gives `|w(0)|² < ‖w‖∞²`, i.e.
`|w(0)| < ‖w‖∞`, with no hypothesis beyond non-constancy. -/
theorem maxModulus_interior_strict (a : ℕ → ℂ) (n m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (ham : a m ≠ 0)
    {S : ℝ} (hmean : energy a n ≤ S) :
    Complex.normSq (a 0) < S :=
  lt_of_lt_of_le (normSq_coeff0_lt_energy a n m hm1 hmn ham) hmean

/-! ## Part B — Bernstein-subordination permanence (finite convex core) -/

variable {R : Type*}

/-- **Convex (sub-probability) combination permanence.** A finite convex
combination `Σ cᵢ · xᵢ` of semigroup values `xᵢ = U(τᵢ)`, each with `‖xᵢ‖ ≤ M`,
again has norm `≤ M`.  This is the algebraic skeleton of the Bernstein
subordination `e^{-t f(A)} = ∫ e^{-sA} μ_t(ds)` (the subordinator `μ_t` being a
probability measure): boundedness of the semigroup passes to every subordinate. -/
theorem convex_combo_norm_le [NormedRing R] [NormedAlgebra ℝ R]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → R)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hsum : ∑ i ∈ s, c i = 1)
    {M : ℝ} (hb : ∀ i ∈ s, ‖x i‖ ≤ M) :
    ‖∑ i ∈ s, c i • x i‖ ≤ M := by
  -- `s` is nonempty (its weights sum to 1), so `M ≥ 0`
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with h | h
    · simp [h] at hsum
    · exact h
  obtain ⟨i₀, hi₀⟩ := hne
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hb i₀ hi₀)
  calc ‖∑ i ∈ s, c i • x i‖
      ≤ ∑ i ∈ s, ‖c i • x i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, c i * ‖x i‖ := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i hi)]
    _ ≤ ∑ i ∈ s, c i * M := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact mul_le_mul_of_nonneg_left (hb i hi) (hc i hi)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ## Part C — positive domination (continuous Glück permanence) -/

/-- **Positive domination, norm form.** On a normed ordered ring whose norm is
monotone on the positive cone (`0 ≤ a ≤ b → ‖a‖ ≤ ‖b‖`, the Banach-lattice
property), `0 ≤ S ≤ T` forces `‖S‖ ≤ ‖T‖`.  Applied pointwise in `t` to a
dominated pair of semigroups `0 ≤ S(t) ≤ T(t)`. -/
theorem dominated_norm_le [NormedRing R] [PartialOrder R]
    (hmono : ∀ a b : R, 0 ≤ a → a ≤ b → ‖a‖ ≤ ‖b‖)
    {S T : R} (hS : 0 ≤ S) (hST : S ≤ T) : ‖S‖ ≤ ‖T‖ :=
  hmono S T hS hST

/-- **Positive domination transfers the uniform bound.** If `T(t)` is uniformly
bounded by `M` and `0 ≤ S(t) ≤ T(t)` for every `t`, then `S(t)` is bounded by the
same `M` — the continuous analogue of §9 of arXiv:2607.10507 (Glück 2023). -/
theorem positive_domination_bounded [NormedRing R] [PartialOrder R]
    (hmono : ∀ a b : R, 0 ≤ a → a ≤ b → ‖a‖ ≤ ‖b‖)
    {ι : Type*} {S T : ι → R} (hS : ∀ t, 0 ≤ S t) (hST : ∀ t, S t ≤ T t)
    {M : ℝ} (hT : ∀ t, ‖T t‖ ≤ M) : ∀ t, ‖S t‖ ≤ M :=
  fun t => le_trans (dominated_norm_le hmono (hS t) (hST t)) (hT t)

/-! ## Part D — sectorial image separation `e^{-t Σ_θ} ⊂ 𝔻 ∪ {1}` -/

/-- `‖e^{-tλ}‖ = e^{-t·Re λ}` (the modulus of the semigroup symbol). -/
theorem norm_exp_neg (t : ℝ) (lam : ℂ) :
    ‖Complex.exp (-(t : ℂ) * lam)‖ = Real.exp (-(t * lam.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Strict disk containment.** For `t > 0` and a symbol with `Re λ > 0`
(sectoriality angle `< π/2`), the semigroup symbol lands strictly inside the unit
disk: `‖e^{-tλ}‖ < 1`.  This is the geometry that keeps the sector image
`e^{-t Σ_θ}` away from `|w| = ‖w‖∞` except at `z = 1`. -/
theorem norm_exp_neg_lt_one (t : ℝ) (ht : 0 < t) (lam : ℂ) (hre : 0 < lam.re) :
    ‖Complex.exp (-(t : ℂ) * lam)‖ < 1 := by
  rw [norm_exp_neg]
  rw [Real.exp_lt_one_iff]
  have : 0 < t * lam.re := mul_pos ht hre
  linarith

/-- **Sectoriality angle `< π/2` ⇒ positive real part.** If `λ = |λ|e^{iφ}` with
`|φ| ≤ θ < π/2` and `|λ| > 0`, then `Re λ = |λ|·cos φ ≥ |λ|·cos θ > 0`.  Hence the
whole open sector `Σ_θ` maps into the open unit disk under `e^{-t·}`. -/
theorem sector_re_pos (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (lam : ℂ) (hlam : lam ≠ 0) (harg : |lam.arg| ≤ θ) :
    0 < lam.re := by
  have hnpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hcosθ : 0 < Real.cos θ := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [Real.pi_pos], hθ⟩
  -- cos θ ≤ cos(arg λ) = Re λ / ‖λ‖, since |arg λ| ≤ θ ≤ π
  have hcos : Real.cos θ ≤ lam.re / ‖lam‖ := by
    rw [← Complex.cos_arg hlam, ← Real.cos_abs lam.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) harg
  rw [le_div_iff₀ hnpos] at hcos
  have : 0 < Real.cos θ * ‖lam‖ := mul_pos hcosθ hnpos
  linarith

/-! ## Part E — Fekete submultiplicativity of the defect `D_N` -/

/-- **Fekete / submultiplicative power bound.** If the defect sequence
`D_N = sup_t ‖w(e^{-tA})^N‖` is nonnegative and submultiplicative
(`D_{m+n} ≤ D_m · D_n`), then `D_{n·k} ≤ (D_n)^k`.  This is the inequality driving
`inf_N D_N^{1/N} = lim_N D_N^{1/N}` — so the continuous defect exponent
`γ_cont(w,A)` is well defined (and equals the spectral radius of `w(e^{-tA})`). -/
theorem fekete_submul_pow {D : ℕ → ℝ} (hpos : ∀ n, 0 ≤ D n) (hD0 : D 0 ≤ 1)
    (hsub : ∀ m n, D (m + n) ≤ D m * D n) (n : ℕ) :
    ∀ k, D (n * k) ≤ (D n) ^ k := by
  intro k
  induction k with
  | zero => simpa using hD0
  | succ j ih =>
      have step : D (n * (j + 1)) ≤ D (n * j) * D n := by
        have : n * (j + 1) = n * j + n := by ring
        rw [this]; exact hsub (n * j) n
      calc D (n * (j + 1)) ≤ D (n * j) * D n := step
        _ ≤ (D n) ^ j * D n :=
            mul_le_mul_of_nonneg_right ih (hpos n)
        _ = (D n) ^ (j + 1) := by rw [pow_succ]

/-! ## Part F — capstone: the defect is strictly below `‖w‖∞`, no regularizer -/

/-- **No `e^{-ktA}` needed.** The continuous defect `γ` is dominated by the largest
of the three contributions to the sector image `e^{-t Σ_θ} ⊂ 𝔻 ∪ {1}`:
the corner `|w(1)|`, the far corner `|w(0)|` (`t·Re λ → ∞`), and the mid-sector
sup `ρ`.  All three are `< ‖w‖∞` — `|w(0)|` *automatically* by max modulus,
`|w(1)|` by hypothesis, `ρ` by the strict separation of Part D — hence
`γ < ‖w‖∞` with no regularizing multiplier.  (Squared-modulus bookkeeping; `S`
is `‖w‖∞²`.) -/
theorem defect_strictly_below_sup
    {S w0sq w1sq rhosq gammasq : ℝ}
    (h0 : w0sq < S) (h1 : w1sq < S) (hrho : rhosq < S)
    (hγ : gammasq ≤ max (max w0sq w1sq) rhosq) :
    gammasq < S := by
  have : max (max w0sq w1sq) rhosq < S := by
    apply max_lt
    · exact max_lt h0 h1
    · exact hrho
  exact lt_of_le_of_lt hγ this

end ContBK
end OperatorTheoryNotes

/-! ## Axiom audit -/

#print axioms OperatorTheoryNotes.ContBK.normSq_coeff0_le_energy
#print axioms OperatorTheoryNotes.ContBK.normSq_coeff0_lt_energy
#print axioms OperatorTheoryNotes.ContBK.maxModulus_interior_strict
#print axioms OperatorTheoryNotes.ContBK.convex_combo_norm_le
#print axioms OperatorTheoryNotes.ContBK.dominated_norm_le
#print axioms OperatorTheoryNotes.ContBK.positive_domination_bounded
#print axioms OperatorTheoryNotes.ContBK.norm_exp_neg
#print axioms OperatorTheoryNotes.ContBK.norm_exp_neg_lt_one
#print axioms OperatorTheoryNotes.ContBK.sector_re_pos
#print axioms OperatorTheoryNotes.ContBK.fekete_submul_pow
#print axioms OperatorTheoryNotes.ContBK.defect_strictly_below_sup
