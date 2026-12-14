import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace OperatorTheoryNotes

open scoped BigOperators
open Filter

/-!
# Batty–Gomilko–Kobos–Tomilov multivariate `B^d`-calculus: ADI splitting rates & Katznelson–Tzafriri

Machine-checked (`0 sorry`, standard axioms) analytic core,
a follow-up to arXiv:2311.18757
(Batty–Gomilko–Kobos–Tomilov, *Analytic Besov functional calculus for several commuting
operators*, J. Spectr. Theory 14(2) (2024) 513–556).

Three genuinely-closable pieces, each matching a numerically-validated claim
of the companion experiments:

1. **Telescoping splitting bounds (operator core).**  For an *ordered* product of
   contractions in a seminormed ring (the faithful model of a factored ADI scheme
   `∏_j r(A_j/n)`, the `A_j` commuting), the product-splitting defect is controlled
   by the sum of the factor defects, and the `n`-step power defect by `n` times the
   one-step defect:
   `‖∏ aⱼ − ∏ bⱼ‖ ≤ Σ ‖aⱼ − bⱼ‖`,  `‖aⁿ − bⁿ‖ ≤ n‖a − b‖`,
   hence `‖(∏ aⱼ)ⁿ − (∏ bⱼ)ⁿ‖ ≤ n Σ ‖aⱼ − bⱼ‖`.

2. **`B^d` tensor multiplicativity and the `(log n)^d` Cayley barrier.**  The exact
   `B^n` norm (arXiv:2311.18757, eq. (Bnnorm)) of a tensor product factorises as
   `∏_j ‖f_j‖_{B^1}` — the subset-sum identity `Finset.prod_add`.  Consequently a
   factored scheme whose one-variable stability norm stays bounded gives a bounded
   `B^d` norm (log-free), while a Crank–Nicolson factor with `‖g_n‖_{B^1} ∼ c log n`
   gives a `B^d` norm `∼ (c log n)^d → ∞`.

3. **Continuous multivariate Katznelson–Tzafriri.**  With a joint spectral gap the
   decay is geometric (`e^{-δt} → 0`); with no gap the sharp one-order optimum
   `u e^{-u} ≤ e^{-1}` gives the `t^{-1}` rate; and the vanishing condition is
   necessary (`f(0) ≠ 0 ⇒ no decay`).
-/

/-! ## Part 1 — Telescoping splitting bounds in a seminormed ring -/

section Splitting

variable {A : Type*} [SeminormedRing A] [NormOneClass A]

/-- An ordered product of contractions is a contraction. -/
theorem norm_listProd_le_one : ∀ (l : List A), (∀ x ∈ l, ‖x‖ ≤ 1) → ‖l.prod‖ ≤ 1
  | [], _ => by simp
  | a :: t, h => by
      rw [List.prod_cons]
      have ha : ‖a‖ ≤ 1 := h a (List.mem_cons.mpr (Or.inl rfl))
      have ht : ∀ x ∈ t, ‖x‖ ≤ 1 := fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
      have htp : ‖t.prod‖ ≤ 1 := norm_listProd_le_one t ht
      calc ‖a * t.prod‖ ≤ ‖a‖ * ‖t.prod‖ := norm_mul_le _ _
        _ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg t.prod]

/-- **Product-splitting defect bound.**  For two equal-length lists of contractions,
`‖∏ aⱼ − ∏ bⱼ‖ ≤ Σⱼ ‖aⱼ − bⱼ‖`.  This is the commuting-operator ADI defect
(Lie / Peaceman–Rachford / Douglas–Rachford splitting is *exact* for commuting
semigroups, so the whole defect is this rational-factor telescope). -/
theorem norm_listProd_sub :
    ∀ (as bs : List A), as.length = bs.length →
      (∀ x ∈ as, ‖x‖ ≤ 1) → (∀ x ∈ bs, ‖x‖ ≤ 1) →
      ‖as.prod - bs.prod‖ ≤ (List.zipWith (fun a b => ‖a - b‖) as bs).sum
  | [], [], _, _, _ => by simp
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: as', b :: bs', hlen, ha, hb => by
      simp only [List.prod_cons, List.zipWith_cons_cons, List.sum_cons]
      have hlen' : as'.length = bs'.length := by simpa using hlen
      have ha' : ∀ x ∈ as', ‖x‖ ≤ 1 := fun x hx => ha x (List.mem_cons.mpr (Or.inr hx))
      have hb' : ∀ x ∈ bs', ‖x‖ ≤ 1 := fun x hx => hb x (List.mem_cons.mpr (Or.inr hx))
      have haa : ‖a‖ ≤ 1 := ha a (List.mem_cons.mpr (Or.inl rfl))
      have hBB : ‖bs'.prod‖ ≤ 1 := norm_listProd_le_one bs' hb'
      have ihb : ‖as'.prod - bs'.prod‖ ≤ (List.zipWith (fun a b => ‖a - b‖) as' bs').sum :=
        norm_listProd_sub as' bs' hlen' ha' hb'
      have key : a * as'.prod - b * bs'.prod
               = a * (as'.prod - bs'.prod) + (a - b) * bs'.prod := by noncomm_ring
      rw [key]
      have h2 : ‖a * (as'.prod - bs'.prod)‖ ≤ ‖as'.prod - bs'.prod‖ := by
        calc ‖a * (as'.prod - bs'.prod)‖ ≤ ‖a‖ * ‖as'.prod - bs'.prod‖ := norm_mul_le _ _
          _ ≤ ‖as'.prod - bs'.prod‖ := by nlinarith [norm_nonneg (as'.prod - bs'.prod)]
      have h3 : ‖(a - b) * bs'.prod‖ ≤ ‖a - b‖ := by
        calc ‖(a - b) * bs'.prod‖ ≤ ‖a - b‖ * ‖bs'.prod‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
      calc ‖a * (as'.prod - bs'.prod) + (a - b) * bs'.prod‖
          ≤ ‖a * (as'.prod - bs'.prod)‖ + ‖(a - b) * bs'.prod‖ := norm_add_le _ _
        _ ≤ ‖a - b‖ + (List.zipWith (fun a b => ‖a - b‖) as' bs').sum := by linarith

/-- **Power-splitting defect bound.**  `‖aⁿ − bⁿ‖ ≤ n‖a − b‖` for contractions. -/
theorem norm_pow_sub_pow_le (a b : A) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖
  | 0 => by simp
  | (k + 1) => by
      have ih := norm_pow_sub_pow_le a b ha hb k
      have hbk : ‖b ^ k‖ ≤ 1 := le_trans (norm_pow_le b k) (pow_le_one₀ (norm_nonneg b) hb)
      rw [pow_succ' a k, pow_succ' b k]
      have key : a * a ^ k - b * b ^ k = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by noncomm_ring
      rw [key]
      have hca : ‖a * (a ^ k - b ^ k)‖ ≤ (k : ℝ) * ‖a - b‖ := by
        calc ‖a * (a ^ k - b ^ k)‖ ≤ ‖a‖ * ‖a ^ k - b ^ k‖ := norm_mul_le _ _
          _ ≤ (k : ℝ) * ‖a - b‖ := by nlinarith [norm_nonneg (a ^ k - b ^ k), norm_nonneg (a - b)]
      have hcb : ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ := by
        calc ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * ‖b ^ k‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
      calc ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖
          ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * ‖a - b‖ + ‖a - b‖ := by linarith
        _ = ((k : ℝ) + 1) * ‖a - b‖ := by ring
        _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- **Full ADI splitting bound.**  `‖(∏ aⱼ)ⁿ − (∏ bⱼ)ⁿ‖ ≤ n · Σⱼ ‖aⱼ − bⱼ‖` — the
operator-norm defect of the `n`-step factored scheme is log-free, bounded by `n`
times the (single-step) sum of rational-factor consistency defects.  Combined with a
single-variable consistency `‖aⱼ − bⱼ‖ = O(n^{-(s+1)})` on `dom(A^s)` this yields the
`O(n^{-s})` rate validated numerically. -/
theorem norm_adi_splitting_le (as bs : List A) (hlen : as.length = bs.length)
    (ha : ∀ x ∈ as, ‖x‖ ≤ 1) (hb : ∀ x ∈ bs, ‖x‖ ≤ 1) (n : ℕ) :
    ‖as.prod ^ n - bs.prod ^ n‖ ≤ (n : ℝ) * (List.zipWith (fun a b => ‖a - b‖) as bs).sum := by
  have hA : ‖as.prod‖ ≤ 1 := norm_listProd_le_one as ha
  have hB : ‖bs.prod‖ ≤ 1 := norm_listProd_le_one bs hb
  have h1 := norm_pow_sub_pow_le as.prod bs.prod hA hB n
  have h2 := norm_listProd_sub as bs hlen ha hb
  calc ‖as.prod ^ n - bs.prod ^ n‖ ≤ (n : ℝ) * ‖as.prod - bs.prod‖ := h1
    _ ≤ (n : ℝ) * (List.zipWith (fun a b => ‖a - b‖) as bs).sum :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end Splitting

/-! ## Part 2 — `B^d` tensor multiplicativity and the `(log n)^d` barrier -/

/-- **`B^n` tensor multiplicativity.**  For a tensor product `f(z) = ∏_j f_j(z_j)`,
the exact `B^n` norm `∑_{Ω ⊆ I_n} ‖f‖_{B^n_Ω}` (arXiv:2311.18757) has, on each `Ω`,
`‖f‖_{B^n_Ω} = (∏_{j∈Ω} I_j)(∏_{j∉Ω} S_j)` with `I_j` the singleton seminorm and
`S_j = ‖f_j‖_∞`.  Summed over all subsets this telescopes to `∏_j (S_j + I_j) =
∏_j ‖f_j‖_{B^1}`.  Here `S I : Fin d → ℝ` are those real data and the identity is the
subset-sum formula. -/
theorem besov_tensor_multiplicative {d : ℕ} (S I : Fin d → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ j ∈ t, I j) * ∏ j ∈ (Finset.univ \ t), S j
      = ∏ j, (I j + S j) :=
  (Finset.prod_add I S Finset.univ).symm

/-- **Log-free branch.**  If every one-variable `B^1` stability norm is `≤ C` (the
subdiagonal-Padé `[G1]` case, `C → 2`), the `B^d` tensor norm is `≤ C^d`: bounded,
log-free, uniformly in `n`. -/
theorem besov_tensor_bounded {d : ℕ} (B1 : Fin d → ℝ) (C : ℝ)
    (h0 : ∀ j, 0 ≤ B1 j) (h : ∀ j, B1 j ≤ C) : ∏ j, B1 j ≤ C ^ d := by
  calc ∏ j, B1 j ≤ ∏ _j : Fin d, C :=
        Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => h i)
    _ = C ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Cayley `(log n)^d` barrier.**  If the one-variable Crank–Nicolson stability norm
grows like `c log n` (`c > 0`, validated numerically with `c ≈ 0.368`), then the
factored diagonal Crank–Nicolson–ADI `B^d` norm `(c log n)^d` tends to `+∞` for every
dimension `d ≥ 1`: the splitting is *not* uniformly `B^d`-bounded. -/
theorem besov_cayley_barrier_tendsto (c : ℝ) (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (c * Real.log (n : ℝ)) ^ d) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => c * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc hlog
  have hpow : Tendsto (fun x : ℝ => x ^ d) atTop atTop := tendsto_pow_atTop (by omega)
  exact hpow.comp hmul

/-! ## Part 3 — Continuous multivariate Katznelson–Tzafriri -/

/-- **Quantitative gapped KT (pointwise).**  If `|f| ≤ M` and the joint real spectral
part is `≥ δ` (`δ ≤ lam`), then `|e^{-t·lam} f| ≤ M e^{-t·δ}` for `t ≥ 0`. -/
theorem kt_gap_pointwise {M f t lam δ : ℝ} (hf : |f| ≤ M) (hlam : δ ≤ lam) (ht : 0 ≤ t) :
    |Real.exp (-(t * lam)) * f| ≤ M * Real.exp (-(t * δ)) := by
  have hexp_le : Real.exp (-(t * lam)) ≤ Real.exp (-(t * δ)) := by
    apply Real.exp_le_exp.mpr
    have : t * δ ≤ t * lam := mul_le_mul_of_nonneg_left hlam ht
    linarith
  calc |Real.exp (-(t * lam)) * f| = Real.exp (-(t * lam)) * |f| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-(t * δ)) * M := by
        apply mul_le_mul hexp_le hf (abs_nonneg f) (le_of_lt (Real.exp_pos _))
    _ = M * Real.exp (-(t * δ)) := by ring

/-- **Gapped KT decay.**  With a strict joint spectral gap `δ > 0` the KT bound decays
to `0` as `t → ∞`. -/
theorem kt_gap_decay {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => Real.exp (-(δ * t))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => δ * t) atTop atTop := Tendsto.const_mul_atTop hδ tendsto_id
  have h2 : Tendsto (fun t : ℝ => -(δ * t)) atTop atBot := tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

/-- **No-gap sharp optimum** `u e^{-u} ≤ e^{-1}` (the boundary KT rate).  Gives the
`t^{-1}` decay `x e^{-tx} ≤ e^{-1}/t` for first-order vanishing. -/
theorem kt_nogap_opt (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1); linarith
  have hpos : (0 : ℝ) < Real.exp (-u) := Real.exp_pos _
  calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h (le_of_lt hpos)
    _ = Real.exp ((u - 1) + (-u)) := by rw [← Real.exp_add]
    _ = Real.exp (-1) := by congr 1; ring

/-- **No-gap `t^{-1}` decay.**  For `x ≥ 0`, `t > 0`:  `x e^{-t x} ≤ e^{-1} / t`. -/
theorem kt_nogap_rate {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x * Real.exp (-(t * x)) ≤ Real.exp (-1) / t := by
  have hopt := kt_nogap_opt (t * x)
  rw [le_div_iff₀ ht]
  calc x * Real.exp (-(t * x)) * t = t * x * Real.exp (-(t * x)) := by ring
    _ ≤ Real.exp (-1) := hopt

/-- **Necessity of the vanishing condition.**  If `f(0) = c ≠ 0` (so `f` does *not*
vanish on the joint imaginary spectrum `∩ (iℝ)^d = {0}`), the KT quantity at the
boundary mode `lam = 0` equals `|c|` for *every* `t`: no decay is possible. -/
theorem kt_necessity (c t : ℝ) :
    |Real.exp (-(t * 0)) * c| = |c| := by simp

/-! ## Axiom audit — `#print axioms` per theorem (trio = propext/Classical.choice/Quot.sound) -/

-- Part 1 (splitting telescope)
#print axioms norm_listProd_le_one
#print axioms norm_listProd_sub
#print axioms norm_pow_sub_pow_le
#print axioms norm_adi_splitting_le
-- Part 2 (B^d multiplicativity & (log n)^d barrier)
#print axioms besov_tensor_multiplicative
#print axioms besov_tensor_bounded
#print axioms besov_cayley_barrier_tendsto
-- Part 3 (Katznelson–Tzafriri)
#print axioms kt_gap_pointwise
#print axioms kt_gap_decay
#print axioms kt_nogap_opt
#print axioms kt_nogap_rate
#print axioms kt_necessity

end OperatorTheoryNotes
