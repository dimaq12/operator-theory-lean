import Mathlib
import OperatorTheoryNotes.SimilarityInclusionReduction
import OperatorTheoryNotes.UpperOnesGrowthSharp
import OperatorTheoryNotes.LpWeightedCrouzeixTransfer
import OperatorTheoryNotes.CrouzeixSharpTwo

/-!
# Mixed Banach–Mazur similarity reduction for the `ℓ_p` Crouzeix bound

This module concerns Question 4.18 of Müller–Tomilov (arXiv:2606.22693): is there `C_p` with
`‖f(T)‖_{p→p} ≤ C_p n^{|1/p-1/2|} sup_{W_p(T)} |f|` for all `T ∈ M_n(ℂ)`? The question remains
open; the results below concern the similarity method only.

`SimilarityInclusionReduction` factors `f(T) = S f(S⁻¹ T S) S⁻¹` through `ℓ_2 → ℓ_2` norms of `S`,
`S⁻¹` and then pays `n^{|1/p-1/2|}` once more; for the rank-one matrices `colOnes`, `rowOnes` the
inclusion `W_2(S⁻¹TS) ⊆ W_p(T)` forces `κ_2(S) ≥ n^{|1/p-1/2|}/2`, so that route gives at best the
exponent `2|1/p-1/2|`. Here the factorization is taken through the mixed norms
`ℓ_p →(S⁻¹) ℓ_2 →(f(S⁻¹TS)) ℓ_2 →(S) ℓ_p`.

Main statements:

* `lp_bound_of_mixed_similarity`, `hasWBoundFor_of_mixed_similarity`: if `W_2(S⁻¹TS) ⊆ L` and the
  Hilbert Crouzeix inequality holds for `S⁻¹TS` with constant `K`, then
  `‖f(T)‖_{p→p} ≤ K ‖S‖_{2→p} ‖S⁻¹‖_{p→2} sup_L |f|`; `lp_bound_of_mixed_similarity_two` is the
  case `K = 2` (`CrouzeixSharpTwo`, after Lorist–Schwenninger arXiv:2608.03841v2 and Jin 2026);
  `crouzeixBoundWith_one_add_sqrt_two` gives `K = 1 + √2`.
* `card_rpow_le_mixed_condition`: for every invertible `S` and `1 ≤ p`,
  `‖S‖_{2→p} ‖S⁻¹‖_{p→2} ≥ n^{|1/p-1/2|}` (the Banach–Mazur distance between `ℓ_p^n` and `ℓ_2^n`, which is due to Gurariĭ–Kadec–Macaev,
  AMS Transl. (2) 76 (1968) 207–216; the proof averages over Rademacher signs). Since `S = 1` attains `n^{|1/p-1/2|}`, uniformly
  bounded mixed condition numbers are impossible and the scale `n^{|1/p-1/2|}` is optimal.
* `mixed_condition_density_diag_le`: for every probability vector `u` with `u_j ≥ θ/n`, the diagonal
  `S = diag(u_j^{1/p-1/2})` has `‖S‖_{2→p} ‖S⁻¹‖_{p→2} ≤ (n/θ)^{|1/p-1/2|}` (Hölder; change of density in the spirit of Lewis, Studia Math. 63 (1978) 207–212, Maurey,
  Astérisque 11 (1974), and Pisier, CBMS 60 (1986); John's theorem alone gives only `√n`). This alone
  gains nothing over `S = 1`, since already `S = 1` has mixed condition number `n^{|1/p-1/2|}`; the content of a reduction is always
  the inclusion `W_2(S⁻¹TS) ⊆ W_p(T)`.
* `ball_subset_spatialRange_colOnes`, `ball_subset_spatialRange_rowOnes`: for `n ≥ 3`,
  `D(1/2, (n-1)^{1/p}/2) ⊆ W_p(colOnes)` and `D(1/2, (n-1)^{1-1/p}/2) ⊆ W_p(rowOnes)`.
* `colOnes_similarity_inclusion`, `rowOnes_similarity_inclusion`: for an explicit diagonal
  `S = diag(γ, 1, …, 1)` the inclusion `W_2(S⁻¹TS) ⊆ W_p(T)` holds (`W_2(S⁻¹TS)` is a disc-bounded
  ellipse with foci `0, 1`).
* `colOnes_hasWBoundFor`, `rowOnes_hasWBoundFor` (parametric in `K`), and the specializations
  `*_one_add_sqrt_two`, `*_two`: for `n ≥ 3`, `1 < p`,
  `‖f(T)‖_{p→p} ≤ K (1 + (1 - 2^{-ε})^{-1/2}) n^{|1/p-1/2|} sup_{W_p(T)} |f|` with `ε = 2/p`
  (`colOnes`) and `ε = 2 - 2/p` (`rowOnes`). The barrier `n^{2|1/p-1/2|}` of the `κ_2`-route does
  not occur for these matrices. (Both matrices are idempotents; for them a bound with a constant
  independent of `n` also follows from `T² = T` and the Cauchy estimate on the disc above, which
  is not formalized here. The result is a statement about the similarity method, not evidence on
  Question 4.18 in general.)
-/

open Polynomial

namespace OperatorTheoryNotes.BanachMazurSimilarityReduction

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity
  OperatorTheoryNotes.HilbertRangeInsideLpRange OperatorTheoryNotes.CrouzeixPalenciaGeneral
  OperatorTheoryNotes.SimilarityInclusionReduction

open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The mixed factorization -/

/-- `CrouzeixBoundWith K B`: the Hilbert-space Crouzeix inequality with constant `K` for `B`. -/
def CrouzeixBoundWith (K : ℝ) (B : Matrix ι ι ℂ) : Prop :=
  ∀ (f : ℂ[X]) (M : ℝ), (∀ z ∈ spatialRangeN 2 B, ‖f.eval z‖ ≤ M) →
    ∀ x : ι → ℂ, lpN 2 ((aeval B f).mulVec x) ≤ K * M * lpN 2 x

/-- The Crouzeix–Palencia constant `1 + √2` is available for every matrix. -/
theorem crouzeixBoundWith_one_add_sqrt_two (B : Matrix ι ι ℂ) :
    CrouzeixBoundWith (1 + √2) B :=
  crouzeixPalenciaBound B

/-- **Mixed similarity bound.** If `W_2(S' T S) ⊆ L`, `|f| ≤ M` on `L`, the matrix `S' T S`
satisfies the Crouzeix inequality with constant `K`, `‖S‖_{2→p} ≤ a` and `‖S'‖_{p→2} ≤ b`, then
`‖f(T)‖_{p→p} ≤ K a b M`. There is no additional factor `n^{|1/p - 1/2|}`. -/
theorem lp_bound_of_mixed_similarity {p K a b : ℝ} (T S S' : Matrix ι ι ℂ) (h : S * S' = 1)
    (h' : S' * S = 1) (hK0 : 0 ≤ K) (hK : CrouzeixBoundWith K (S' * T * S)) (ha : 0 ≤ a)
    (hS : ∀ y, lpN p (S.mulVec y) ≤ a * lpN 2 y) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN p x)
    {L : Set ℂ} (hincl : spatialRangeN 2 (S' * T * S) ⊆ L) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ L, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ K * a * b * M * lpN p x := by
  rw [aeval_eq_conj T S S' h h' f, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hKM : 0 ≤ K * M := mul_nonneg hK0 hM0
  calc lpN p (S.mulVec ((aeval (S' * T * S) f).mulVec (S'.mulVec x)))
      ≤ a * lpN 2 ((aeval (S' * T * S) f).mulVec (S'.mulVec x)) := hS _
    _ ≤ a * (K * M * lpN 2 (S'.mulVec x)) := by
        gcongr; exact hK f M (fun z hz => hM z (hincl hz)) _
    _ ≤ a * (K * M * (b * lpN p x)) := by gcongr; exact hS' x
    _ = K * a * b * M * lpN p x := by ring

/-- The mixed similarity bound in the form `HasWBoundFor` when `W_2(S' T S) ⊆ W_p(T)`. -/
theorem hasWBoundFor_of_mixed_similarity {p K a b : ℝ} (hp : 0 < p) (T S S' : Matrix ι ι ℂ)
    (h : S * S' = 1) (h' : S' * S = 1) (hK0 : 0 ≤ K) (hK : CrouzeixBoundWith K (S' * T * S))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ y, lpN p (S.mulVec y) ≤ a * lpN 2 y) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN p x)
    (hincl : spatialRangeN 2 (S' * T * S) ⊆ spatialRangeN p T) :
    HasWBoundFor p T (K * a * b) := by
  intro f M hM0 hM x
  have h1 := lp_bound_of_mixed_similarity T S S' h h' hK0 hK ha hS hS' hincl f hM0 hM x
  have h2 : lpN p ((aeval T f).mulVec x) ≤ (K * a * b * M) * lpN p x := h1
  have := UpperOnesGrowthSharp.sum_rpow_le_of_lpN_le hp (by positivity) h2
  simpa [mul_comm, mul_assoc, mul_left_comm] using this

/-! ## The Banach–Mazur lower bound -/

/-- The Rademacher sign vector attached to `ε : ι → Bool`. -/
def signVec (ε : ι → Bool) : ι → ℂ := fun j => if ε j then 1 else -1

omit [DecidableEq ι] in
lemma norm_signVec (ε : ι → Bool) (j : ι) : ‖signVec ε j‖ = 1 := by
  unfold signVec; split_ifs <;> simp

omit [DecidableEq ι] in
lemma conj_signVec (ε : ι → Bool) (j : ι) : starRingEnd ℂ (signVec ε j) = signVec ε j := by
  unfold signVec; split_ifs <;> simp

/-- Orthogonality of Rademacher signs. -/
lemma sum_signVec_mul (j k : ι) :
    ∑ ε : ι → Bool, signVec ε j * signVec ε k = if j = k then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with hjk
  · subst hjk
    have h1 : ∀ ε : ι → Bool, signVec ε j * signVec ε j = 1 := by
      intro ε; unfold signVec; split_ifs <;> norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · have hinv : Function.Involutive (fun ε : ι → Bool => Function.update ε j (!ε j)) := by
      intro ε; funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have hneg : ∀ ε : ι → Bool, signVec (Function.update ε j (!ε j)) j *
        signVec (Function.update ε j (!ε j)) k = -(signVec ε j * signVec ε k) := by
      intro ε
      have hk : Function.update ε j (!ε j) k = ε k := Function.update_of_ne (Ne.symm hjk) _ _
      simp only [signVec, Function.update_self, hk]
      cases ε j <;> cases ε k <;> simp
    have := Equiv.sum_comp hinv.toPerm (fun ε => signVec ε j * signVec ε k)
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at this
    linear_combination (-1 / 2 : ℂ) * this

omit [DecidableEq ι] in
lemma lpN_two_sq_eq (y : ι → ℂ) : lpN 2 y ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
  rw [lpN_two_sq]; simp

/-- Averaging over signs: `∑_ε ‖M ε‖_2² = 2^n ∑_{i,j} |M_{ij}|²`. -/
lemma sum_lpN_two_sq_signVec (M : Matrix ι ι ℂ) :
    ∑ ε : ι → Bool, lpN 2 (M.mulVec (signVec ε)) ^ 2 =
      2 ^ Fintype.card ι * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [lpN_two_sq_eq]
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * starRingEnd ℂ z := fun z => by
    rw [RCLike.mul_conj]; norm_cast
  simp only [hsq, Matrix.mulVec, dotProduct, map_sum, map_mul, conj_signVec, Finset.sum_mul,
    Finset.mul_sum]
  calc ∑ ε : ι → Bool, ∑ i, ∑ j, ∑ k, M i k * signVec ε k * (starRingEnd ℂ (M i j) * signVec ε j)
      = ∑ i, ∑ j, ∑ k, M i k * starRingEnd ℂ (M i j) * ∑ ε : ι → Bool, signVec ε j * signVec ε k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ => ?_
        ring
    _ = ∑ i, ∑ j, 2 ^ Fintype.card ι * (M i j * starRingEnd ℂ (M i j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [sum_signVec_mul, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]; ring

omit [DecidableEq ι] in
lemma lpN_signVec {p : ℝ} (_hp : 0 < p) (ε : ι → Bool) :
    lpN p (signVec ε) = (Fintype.card ι : ℝ) ^ (1 / p) := by
  simp [lpN, norm_signVec, Finset.card_univ]

lemma lpN_single_one {p : ℝ} (hp : 0 < p) (j : ι) : lpN p (Pi.single j (1 : ℂ)) = 1 := by
  rw [lpN, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi, Real.zero_rpow hp.ne']
  · simp

omit [DecidableEq ι] in
lemma norm_le_lpN {p : ℝ} (hp : 0 < p) (x : ι → ℂ) (j : ι) : ‖x j‖ ≤ lpN p x := by
  have h1 : ‖x j‖ ^ p ≤ ∑ i, ‖x i‖ ^ p :=
    Finset.single_le_sum (f := fun i => ‖x i‖ ^ p) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.mem_univ j)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h2

/-- `n ≤ C n^{r}` with `C ≥ 0` gives `n^{1-r} ≤ C`. -/
lemma rpow_le_of_le_mul_rpow {n C r : ℝ} (hn : 0 < n) (h : n ≤ C * n ^ r) : n ^ (1 - r) ≤ C := by
  have hr : 0 < n ^ r := Real.rpow_pos_of_pos hn r
  rw [Real.rpow_sub hn, Real.rpow_one, div_le_iff₀ hr]
  exact h

/-- **Banach–Mazur lower bound.** For every invertible `S` (with `S S' = 1`) and `1 ≤ p`,
`‖S‖_{2→p} ‖S'‖_{p→2} ≥ n^{|1/p - 1/2|}`: if `‖S y‖_p ≤ a ‖y‖_2` and `‖S' x‖_2 ≤ b ‖x‖_p`, then
`n^{|1/p - 1/2|} ≤ a b`. This is the Banach–Mazur distance `d(ℓ_p^n, ℓ_2^n) = n^{|1/p-1/2|}`
restricted to the identity factorization; the proof averages over Rademacher signs. -/
theorem card_rpow_le_mixed_condition [Nonempty ι] {p a b : ℝ} (hp : 1 ≤ p) (S S' : Matrix ι ι ℂ)
    (h : S * S' = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ y, lpN p (S.mulVec y) ≤ a * lpN 2 y) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN p x) :
    (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2| ≤ a * b := by
  have hp0 : 0 < p := by linarith
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Fintype.card_pos
  have h2n : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  -- reduce to the squared inequality
  suffices hsq : n ^ (2 * |1 / p - 1 / 2|) ≤ (a * b) ^ 2 by
    have e : n ^ (2 * |1 / p - 1 / 2|) = (n ^ |1 / p - 1 / 2|) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hn.le]; norm_cast
    rw [e] at hsq
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hn.le _) (mul_nonneg ha hb) two_ne_zero).1 hsq
  have hsign := fun (M : Matrix ι ι ℂ) => sum_lpN_two_sq_signVec M
  rcases le_total 2 p with h2 | h2
  · -- `p ≥ 2`: columns of `S'`
    have habs : 2 * |1 / p - 1 / 2| = 1 - 2 / p := by
      rw [abs_sub_comm, abs_of_nonneg]
      · ring
      · rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) h2
    rw [habs]
    have hcol : ∀ j, 1 ≤ a ^ 2 * ∑ i, ‖S' i j‖ ^ 2 := by
      intro j
      have e1 : S.mulVec (S'.mulVec (Pi.single j 1)) = Pi.single j 1 := by
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      have h1 := hS (S'.mulVec (Pi.single j 1))
      rw [e1, lpN_single_one hp0] at h1
      have h1' := pow_le_pow_left₀ zero_le_one h1 2
      rw [one_pow, mul_pow, lpN_two_sq_eq] at h1'
      simpa [Matrix.mulVec_single_one, Matrix.col] using h1'
    have hsum : n ≤ a ^ 2 * ∑ i, ∑ j, ‖S' i j‖ ^ 2 := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol j
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      rw [Finset.sum_comm, Finset.mul_sum]; exact this
    have hupper : 2 ^ Fintype.card ι * ∑ i, ∑ j, ‖S' i j‖ ^ 2 ≤
        2 ^ Fintype.card ι * (b ^ 2 * n ^ (2 / p)) := by
      rw [← hsign S']
      calc ∑ ε : ι → Bool, lpN 2 (S'.mulVec (signVec ε)) ^ 2
          ≤ ∑ _ε : ι → Bool, (b * n ^ (1 / p)) ^ 2 := by
            refine Finset.sum_le_sum fun ε _ => ?_
            have := hS' (signVec ε)
            rw [lpN_signVec hp0] at this
            exact pow_le_pow_left₀ (lpN_nonneg _ _) this 2
        _ = 2 ^ Fintype.card ι * (b ^ 2 * n ^ (2 / p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul, mul_pow, ← Real.rpow_natCast (n ^ (1 / p)), ← Real.rpow_mul hn.le]
            push_cast; ring_nf
    have hS'2 := le_of_mul_le_mul_left hupper h2n
    apply rpow_le_of_le_mul_rpow hn
    calc n ≤ a ^ 2 * ∑ i, ∑ j, ‖S' i j‖ ^ 2 := hsum
      _ ≤ a ^ 2 * (b ^ 2 * n ^ (2 / p)) := by gcongr
      _ = (a * b) ^ 2 * n ^ (2 / p) := by ring
  · -- `p ≤ 2`: rows of `S`
    have habs : 2 * |1 / p - 1 / 2| = 1 - (2 - 2 / p) := by
      rw [abs_of_nonneg]
      · ring
      · rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 h2
    rw [habs]
    have hrow : ∀ i, 1 ≤ b ^ 2 * ∑ k, ‖S i k‖ ^ 2 := by
      intro i
      have hii : ∑ k, S i k * S' k i = 1 := by
        have := congrFun (congrFun h i) i
        simpa [Matrix.mul_apply] using this
      have hcs : (∑ k, ‖S i k‖ * ‖S' k i‖) ^ 2 ≤ (∑ k, ‖S i k‖ ^ 2) * ∑ k, ‖S' k i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h1 : 1 ≤ ∑ k, ‖S i k‖ * ‖S' k i‖ := by
        calc (1 : ℝ) = ‖∑ k, S i k * S' k i‖ := by rw [hii]; simp
          _ ≤ ∑ k, ‖S i k * S' k i‖ := norm_sum_le _ _
          _ = _ := by simp
      have hcolS' : ∑ k, ‖S' k i‖ ^ 2 ≤ b ^ 2 := by
        have := hS' (Pi.single i 1)
        rw [lpN_single_one hp0, mul_one] at this
        have h' := pow_le_pow_left₀ (lpN_nonneg _ _) this 2
        rw [lpN_two_sq_eq] at h'
        simpa [Matrix.mulVec_single_one, Matrix.col] using h'
      have h1' : 1 ≤ (∑ k, ‖S i k‖ * ‖S' k i‖) ^ 2 := by nlinarith
      calc (1 : ℝ) ≤ (∑ k, ‖S i k‖ ^ 2) * ∑ k, ‖S' k i‖ ^ 2 := h1'.trans hcs
        _ ≤ (∑ k, ‖S i k‖ ^ 2) * b ^ 2 := by
            gcongr
        _ = _ := by ring
    have hsum : n ≤ b ^ 2 * ∑ k, ∑ i, ‖Sᴴ k i‖ ^ 2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      rw [Finset.sum_comm, Finset.mul_sum]
      simpa [Matrix.conjTranspose_apply] using this
    -- `‖S^* ε‖_2 ≤ a n^{1 - 1/p}`
    have hadj : ∀ ε : ι → Bool, lpN 2 (Sᴴ.mulVec (signVec ε)) ≤ a * n ^ (1 - 1 / p) := by
      intro ε
      set w := Sᴴ.mulVec (signVec ε)
      have hid : ((lpN 2 w ^ 2 : ℝ) : ℂ) =
          ∑ i, signVec ε i * starRingEnd ℂ ((S.mulVec w) i) := by
        rw [lpN_two_sq_eq]; push_cast
        have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = starRingEnd ℂ z * z := fun z => by
          rw [mul_comm, RCLike.mul_conj]; norm_cast
        simp only [hsq]
        conv_lhs => enter [2, k, 2]; rw [show w k = ∑ i, starRingEnd ℂ (S i k) * signVec ε i by
          simp [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      have hle : lpN 2 w ^ 2 ≤ n ^ (1 - 1 / p) * (a * lpN 2 w) := by
        have e1 : lpN 2 w ^ 2 = ‖((lpN 2 w ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [e1, hid]
        calc ‖∑ i, signVec ε i * starRingEnd ℂ ((S.mulVec w) i)‖
            ≤ ∑ i, ‖(S.mulVec w) i‖ := by
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              simp [norm_signVec]
          _ = lpN 1 (S.mulVec w) := by simp [lpN]
          _ ≤ n ^ (1 / 1 - 1 / p) * lpN p (S.mulVec w) := lpN_le_card_rpow_mul one_pos hp _
          _ ≤ n ^ (1 - 1 / p) * (a * lpN 2 w) := by
              rw [div_one]; gcongr; exact hS w
      rcases eq_or_lt_of_le (lpN_nonneg 2 w) with h0 | hpos
      · rw [← h0]; positivity
      · nlinarith
    have hupper : 2 ^ Fintype.card ι * ∑ k, ∑ i, ‖Sᴴ k i‖ ^ 2 ≤
        2 ^ Fintype.card ι * (a ^ 2 * n ^ (2 - 2 / p)) := by
      rw [← hsign Sᴴ]
      calc ∑ ε : ι → Bool, lpN 2 (Sᴴ.mulVec (signVec ε)) ^ 2
          ≤ ∑ _ε : ι → Bool, (a * n ^ (1 - 1 / p)) ^ 2 :=
            Finset.sum_le_sum fun ε _ => pow_le_pow_left₀ (lpN_nonneg _ _) (hadj ε) 2
        _ = 2 ^ Fintype.card ι * (a ^ 2 * n ^ (2 - 2 / p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul, mul_pow, ← Real.rpow_natCast (n ^ (1 - 1 / p)), ← Real.rpow_mul hn.le]
            push_cast; ring_nf
    have hS2 := le_of_mul_le_mul_left hupper h2n
    apply rpow_le_of_le_mul_rpow hn
    calc n ≤ b ^ 2 * ∑ k, ∑ i, ‖Sᴴ k i‖ ^ 2 := hsum
      _ ≤ b ^ 2 * (a ^ 2 * n ^ (2 - 2 / p)) := by gcongr
      _ = (a * b) ^ 2 * n ^ (2 - 2 / p) := by ring

/-! ## Hölder density scaling -/

omit [DecidableEq ι] in
lemma lpN_rpow_eq {p : ℝ} (hp : 0 < p) (y : ι → ℂ) : lpN p y ^ p = ∑ j, ‖y j‖ ^ p := by
  rw [lpN, one_div, Real.rpow_inv_rpow
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp.ne']

/-- `p > 2`: `‖diag(u^{1/2-1/p}) x‖_2 ≤ (∑ u)^{1/2-1/p} ‖x‖_p` (Hölder). -/
lemma lpN_two_diag_density_le {p : ℝ} (hp : 2 < p) (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hsum : ∑ j, u j = 1) (x : ι → ℂ) :
    lpN 2 ((Matrix.diagonal fun j => ((u j ^ (1 / 2 - 1 / p) : ℝ) : ℂ)).mulVec x) ≤ lpN p x := by
  have hp0 : 0 < p := by linarith
  set P : ℝ := p / (p - 2)
  set Q : ℝ := p / 2
  have hPQ : P.HolderConjugate Q := by
    refine ⟨?_, by positivity, by positivity⟩
    simp only [P, Q, inv_div, inv_one]; field_simp; ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hPQ
    (f := fun j => u j ^ (1 - 2 / p)) (g := fun j => ‖x j‖ ^ (2 : ℝ))
    (fun j _ => Real.rpow_nonneg (hu j) _) (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hf : ∀ j, (u j ^ (1 - 2 / p)) ^ P = u j := fun j => by
    rw [← Real.rpow_mul (hu j)]
    have : (1 - 2 / p) * P = 1 := by simp only [P]; field_simp
    rw [this, Real.rpow_one]
  have hg : ∀ j, (‖x j‖ ^ (2 : ℝ)) ^ Q = ‖x j‖ ^ p := fun j => by
    rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; simp only [Q]; ring
  simp only [hf, hg, hsum, Real.one_rpow, one_mul] at hH
  -- left side is `‖S' x‖_2²`
  have hL : lpN 2 ((Matrix.diagonal fun j => ((u j ^ (1 / 2 - 1 / p) : ℝ) : ℂ)).mulVec x) ^ 2 =
      ∑ j, u j ^ (1 - 2 / p) * ‖x j‖ ^ (2 : ℝ) := by
    rw [lpN_two_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu j) _), mul_pow, Real.rpow_two, ← Real.rpow_natCast,
      ← Real.rpow_mul (hu j)]
    norm_num; left; ring_nf
  have hR : (∑ j, ‖x j‖ ^ p) ^ (1 / Q) = lpN p x ^ 2 := by
    rw [lpN, ← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; simp only [Q]; push_cast; ring
  rw [hR, ← hL] at hH
  exact (pow_le_pow_iff_left₀ (lpN_nonneg _ _) (lpN_nonneg _ _) two_ne_zero).1 hH

/-- `p < 2`: `‖diag(u^{1/p-1/2}) y‖_p ≤ (∑ u)^{1/p-1/2} ‖y‖_2` (Hölder). -/
lemma lpN_diag_density_le_two {p : ℝ} (hp0 : 0 < p) (hp : p < 2) (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hsum : ∑ j, u j = 1) (y : ι → ℂ) :
    lpN p ((Matrix.diagonal fun j => ((u j ^ (1 / p - 1 / 2) : ℝ) : ℂ)).mulVec y) ≤ lpN 2 y := by
  set P : ℝ := 2 / (2 - p)
  set Q : ℝ := 2 / p
  have h2p : 0 < 2 - p := by linarith
  have hPQ : P.HolderConjugate Q := by
    refine ⟨?_, by positivity, by positivity⟩
    simp only [P, Q, inv_div, inv_one]; field_simp; ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hPQ
    (f := fun j => u j ^ (1 - p / 2)) (g := fun j => ‖y j‖ ^ p)
    (fun j _ => Real.rpow_nonneg (hu j) _) (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hf : ∀ j, (u j ^ (1 - p / 2)) ^ P = u j := fun j => by
    rw [← Real.rpow_mul (hu j)]
    have : (1 - p / 2) * P = 1 := by simp only [P]; field_simp
    rw [this, Real.rpow_one]
  have hg : ∀ j, (‖y j‖ ^ p) ^ Q = ‖y j‖ ^ (2 : ℝ) := fun j => by
    rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; simp only [Q]; field_simp
  simp only [hf, hg, hsum, Real.one_rpow, one_mul] at hH
  have hL : lpN p ((Matrix.diagonal fun j => ((u j ^ (1 / p - 1 / 2) : ℝ) : ℂ)).mulVec y) ^ p =
      ∑ j, u j ^ (1 - p / 2) * ‖y j‖ ^ p := by
    rw [lpN_rpow_eq hp0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hu j) _), Real.mul_rpow (Real.rpow_nonneg (hu j) _)
      (norm_nonneg _), ← Real.rpow_mul (hu j)]
    congr 2; field_simp
  have hR : (∑ j, ‖y j‖ ^ (2 : ℝ)) ^ (1 / Q) = lpN 2 y ^ p := by
    rw [lpN, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; simp only [Q]; field_simp
  rw [hR, ← hL] at hH
  exact (Real.rpow_le_rpow_iff (lpN_nonneg _ _) (lpN_nonneg _ _) hp0).1 hH

/-- **Hölder density scaling.** Let `1 ≤ p`, `θ > 0`, and let `u` be a probability vector with
`u_j ≥ θ / n`. For `S = diag(u_j^{1/p-1/2})`, `S' = diag(u_j^{1/2-1/p})` one has `S S' = S' S = 1`
and `‖S‖_{2→p} ‖S'‖_{p→2} ≤ θ^{-|1/p-1/2|} n^{|1/p-1/2|}`, for every such `u`. -/
theorem mixed_condition_density_diag_le {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (u : ι → ℝ)
    (hu : ∀ j, θ / (Fintype.card ι : ℝ) ≤ u j) (hsum : ∑ j, u j = 1) :
    let S := Matrix.diagonal fun j => ((u j ^ (1 / p - 1 / 2) : ℝ) : ℂ)
    let S' := Matrix.diagonal fun j => ((u j ^ (1 / 2 - 1 / p) : ℝ) : ℂ)
    S * S' = 1 ∧ S' * S = 1 ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (∀ y, lpN p (S.mulVec y) ≤ a * lpN 2 y) ∧ (∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN p x) ∧
      a * b = (Fintype.card ι / θ : ℝ) ^ |1 / p - 1 / 2| := by
  intro S S'
  have hp0 : 0 < p := by linarith
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso; simp at hsum
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmin : 0 < θ / (Fintype.card ι : ℝ) := div_pos hθ hn
  have hu0 : ∀ j, 0 < u j := fun j => lt_of_lt_of_le hmin (hu j)
  have hmul : S * S' = 1 := by
    simp only [S, S', Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul,
      ← Real.rpow_add (hu0 _)]
    simp [Matrix.diagonal_one]
  have hmul' : S' * S = 1 := by
    simp only [S, S', Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul,
      ← Real.rpow_add (hu0 _)]
    simp [Matrix.diagonal_one]
  refine ⟨hmul, hmul', ?_⟩
  have hinv : (θ / (Fintype.card ι : ℝ))⁻¹ = Fintype.card ι / θ := inv_div _ _
  rcases le_total 2 p with h2 | h2
  · -- `p ≥ 2`
    have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
      rw [abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) h2
    have he : 0 ≤ 1 / 2 - 1 / p := by rw [← habs]; exact abs_nonneg _
    refine ⟨(Fintype.card ι / θ : ℝ) ^ (1 / 2 - 1 / p), 1, by positivity, zero_le_one, ?_, ?_, ?_⟩
    · intro y
      refine (lpN_anti (by norm_num) h2 _).trans ?_
      refine LpWeightedCrouzeixTransfer.lpN_diagonal_mulVec_le (by norm_num) _
        (by positivity) (fun j => ?_) y
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu0 j).le _),
        show 1 / p - 1 / 2 = -(1 / 2 - 1 / p) by ring, Real.rpow_neg (hu0 j).le, ← hinv,
        Real.inv_rpow hmin.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmin _) (Real.rpow_le_rpow hmin.le (hu j) he)
    · intro x
      rcases eq_or_lt_of_le h2 with heq | hlt
      · subst heq
        simp only [S', sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
        rw [show (Matrix.diagonal fun _ : ι => (1 : ℂ)) = 1 from Matrix.diagonal_one,
          Matrix.one_mulVec]
      · rw [one_mul]
        exact lpN_two_diag_density_le hlt u (fun j => (hu0 j).le) hsum x
    · rw [habs, mul_one]
  · -- `p ≤ 2`
    have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 := by
      rw [abs_of_nonneg]
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 h2
    have he : 0 ≤ 1 / p - 1 / 2 := by rw [← habs]; exact abs_nonneg _
    refine ⟨1, (Fintype.card ι / θ : ℝ) ^ (1 / p - 1 / 2), zero_le_one, by positivity, ?_, ?_, ?_⟩
    · intro y
      rcases eq_or_lt_of_le h2 with heq | hlt
      · subst heq
        simp only [S, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
        rw [show (Matrix.diagonal fun _ : ι => (1 : ℂ)) = 1 from Matrix.diagonal_one,
          Matrix.one_mulVec]
      · rw [one_mul]
        exact lpN_diag_density_le_two hp0 hlt u (fun j => (hu0 j).le) hsum y
    · intro x
      refine (lpN_anti hp0 h2 _).trans ?_
      refine LpWeightedCrouzeixTransfer.lpN_diagonal_mulVec_le hp0 _
        (by positivity) (fun j => ?_) x
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hu0 j).le _),
        show 1 / 2 - 1 / p = -(1 / p - 1 / 2) by ring, Real.rpow_neg (hu0 j).le, ← hinv,
        Real.inv_rpow hmin.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmin _) (Real.rpow_le_rpow hmin.le (hu j) he)
    · rw [habs, one_mul]

/-! ## Sums of unimodular numbers -/

lemma exists_unit_mul (ζ : ℂ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ζ = (‖ζ‖ : ℂ) * ω := by
  by_cases h : ζ = 0
  · exact ⟨1, by simp, by simp [h]⟩
  · have hne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    refine ⟨ζ / ‖ζ‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    · rw [mul_div_cancel₀ _ hne]

lemma exists_two_units (ζ : ℂ) (hζ : ‖ζ‖ ≤ 2) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u + v = ζ := by
  obtain ⟨ω, hω, hζω⟩ := exists_unit_mul ζ
  have hr0 : 0 ≤ ‖ζ‖ := norm_nonneg _
  set h := Real.sqrt (1 - ‖ζ‖ ^ 2 / 4)
  have hh : h ^ 2 = 1 - ‖ζ‖ ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hn : ∀ s : ℝ, s ^ 2 = 1 - ‖ζ‖ ^ 2 / 4 →
      ‖((‖ζ‖ / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
    intro s hs
    rw [Complex.norm_add_mul_I, hs]
    rw [show (‖ζ‖ / 2) ^ 2 + (1 - ‖ζ‖ ^ 2 / 4) = 1 by ring, Real.sqrt_one]
  refine ⟨ω * (((‖ζ‖ / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I),
    ω * (((‖ζ‖ / 2 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · rw [norm_mul, hω, hn h hh, one_mul]
  · rw [norm_mul, hω, hn (-h) (by rw [neg_sq]; exact hh), one_mul]
  · push_cast; linear_combination (-1 : ℂ) * hζω

/-- Every `ζ` with `|ζ| ≤ N + 2` is a sum of `N + 2` unimodular numbers indexed by any finset of
cardinality `N + 2`. -/
lemma exists_units_sum (N : ℕ) : ∀ (s : Finset ι), s.card = N + 2 → ∀ ζ : ℂ,
    ‖ζ‖ ≤ (N : ℝ) + 2 → ∃ u : ι → ℂ, (∀ j ∈ s, ‖u j‖ = 1) ∧ ∑ j ∈ s, u j = ζ := by
  induction N with
  | zero =>
    intro s hs ζ hζ
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    obtain ⟨u, v, hu, hv, huv⟩ := exists_two_units ζ (by simpa using hζ)
    refine ⟨fun j => if j = a then u else v, ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [hu]
      · simp [Ne.symm hab, hv]
    · rw [Finset.sum_pair hab]; simp [Ne.symm hab, huv]
  | succ N ih =>
    intro s hs ζ hζ
    have hne : s.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨a, ha⟩ := hne
    obtain ⟨ω, hω, hζω⟩ := exists_unit_mul ζ
    have hcard : (s.erase a).card = N + 2 := by rw [Finset.card_erase_of_mem ha]; omega
    have hζ' : ‖ζ - ω‖ ≤ (N : ℝ) + 2 := by
      have e : ζ - ω = ((‖ζ‖ - 1 : ℝ) : ℂ) * ω := by push_cast; linear_combination hζω
      rw [e, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      push_cast at hζ
      constructor <;> nlinarith [norm_nonneg ζ, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain ⟨u', hu', hsum'⟩ := ih (s.erase a) hcard (ζ - ω) hζ'
    refine ⟨Function.update u' a ω, ?_, ?_⟩
    · intro j hj
      by_cases hja : j = a
      · subst hja; simp [hω]
      · rw [Function.update_of_ne hja]; exact hu' j (Finset.mem_erase.2 ⟨hja, hj⟩)
    · rw [← Finset.add_sum_erase s _ ha, Function.update_self,
        Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _),
        hsum']
      ring

/-! ## Large discs inside `W_p` of the rank-one idempotents -/

lemma card_erase_real (i0 : ι) :
    ((Finset.univ.erase i0).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i0⟩)]
  simp

/-- Parameters `t = 2^{-1/p}`, `ρ = x^{1/p}`, `s = t/ρ` used in the disc constructions. -/
lemma disc_params {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    let t : ℝ := (1 / 2 : ℝ) ^ (1 / p)
    let ρ : ℝ := x ^ (1 / p)
    0 < t ∧ 0 < ρ ∧ t ^ p = 1 / 2 ∧ ρ ^ p = x ∧ (t / ρ) ^ p = 1 / (2 * x) ∧
      t * (t / ρ) ^ (p - 1) = ρ / (2 * x) ∧ t ^ (p - 1) * (t / ρ) = 1 / (2 * ρ) := by
  intro t ρ
  have hp0 : 0 < p := by linarith
  have ht : 0 < t := by positivity
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hx _
  have htp : t ^ p = 1 / 2 := by
    simp only [t]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hρp : ρ ^ p = x := by
    simp only [ρ]; rw [← Real.rpow_mul hx.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have e1 : t * t ^ (p - 1) = t ^ p := by
    rw [← Real.rpow_one_add' ht.le (by linarith)]; ring_nf
  have e2 : ρ ^ (p - 1) = ρ ^ p / ρ := Real.rpow_sub_one hρ.ne' p
  have e3 : t ^ (p - 1) * t = t ^ p := by rw [mul_comm, e1]
  refine ⟨ht, hρ, htp, hρp, ?_, ?_, ?_⟩
  · rw [Real.div_rpow ht.le hρ.le, htp, hρp]; field_simp
  · rw [Real.div_rpow ht.le hρ.le, mul_div_assoc', e1, e2, htp, hρp]; field_simp
  · rw [mul_div_assoc', e3, htp]; field_simp

/-- `D(1/2, x^{1/p}/2) ⊆ W_p(colOnes)`, `x = n - 1 ≥ 2`. -/
theorem ball_subset_spatialRange_colOnes {p : ℝ} (hp : 1 < p) (i0 : ι)
    (hn : 3 ≤ Fintype.card ι) {z : ℂ}
    (hz : ‖z - 1 / 2‖ ≤ ((Fintype.card ι : ℝ) - 1) ^ (1 / p) / 2) :
    z ∈ spatialRangeN p (colOnes i0) := by
  have hp0 : 0 < p := by linarith
  set s := Finset.univ.erase i0 with hs_def
  set x : ℝ := (Fintype.card ι : ℝ) - 1 with hx_def
  have hs : s.card = (Fintype.card ι - 3) + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have hN : ((Fintype.card ι - 3 : ℕ) : ℝ) + 2 = x := by
    rw [hx_def, Nat.cast_sub hn]; push_cast; ring
  have hx : 2 ≤ x := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  obtain ⟨ht, hρ, htp, -, hsp, hκ, -⟩ := disc_params hp (by linarith : 0 < x)
  set t : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  set ρ : ℝ := x ^ (1 / p)
  set s0 : ℝ := t / ρ
  have hs0 : 0 < s0 := div_pos ht hρ
  set κ0 : ℝ := t * s0 ^ (p - 1)
  have hκpos : 0 < κ0 := by rw [hκ]; positivity
  set ζ : ℂ := (z - 1 / 2) / (κ0 : ℂ)
  have hζ : ‖ζ‖ ≤ ((Fintype.card ι - 3 : ℕ) : ℝ) + 2 := by
    rw [hN, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκpos, div_le_iff₀ hκpos,
      hκ]
    calc ‖z - 1 / 2‖ ≤ ρ / 2 := hz
      _ = x * (ρ / (2 * x)) := by field_simp
  obtain ⟨u, hu, hsum⟩ := exists_units_sum _ s hs ζ hζ
  refine ⟨fun j => if j = i0 then (t : ℂ) else (s0 : ℂ) * starRingEnd ℂ (u j), ?_, ?_⟩
  · beta_reduce
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl (fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj), norm_mul, Complex.norm_conj, hu j hj, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0])]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, htp, Finset.sum_const, nsmul_eq_mul,
      ← hs_def, card_erase_real, ← hx_def, hsp]
    field_simp; ring
  · unfold pairingN
    rw [colOnes_mulVec]
    beta_reduce
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl (fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj), norm_mul, Complex.norm_conj, hu j hj, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0])]
    have hterm : ∀ j ∈ s, (t : ℂ) * starRingEnd ℂ ((s0 : ℂ) * starRingEnd ℂ (u j)) *
        ((s0 ^ (p - 2) : ℝ) : ℂ) = (κ0 : ℂ) * u j := by
      intro j _
      have e : s0 * s0 ^ (p - 2) = s0 ^ (p - 1) := by
        rw [← Real.rpow_one_add' hs0.le (by linarith)]; ring_nf
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, κ0]
      rw [← e]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]
    simp only [ζ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.conj_ofReal]
    have e0 : (t : ℂ) * t * ((t ^ (p - 2) : ℝ) : ℂ) = ((t ^ p : ℝ) : ℂ) := by
      rw [← rpow_sub_two_mul_sq (p := p) ht]; push_cast; ring
    rw [e0, htp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hκpos.ne')]
    push_cast; ring

/-- `D(1/2, x^{1-1/p}/2) ⊆ W_p(rowOnes)`, `x = n - 1 ≥ 2`. -/
theorem ball_subset_spatialRange_rowOnes {p : ℝ} (hp : 1 < p) (i0 : ι)
    (hn : 3 ≤ Fintype.card ι) {z : ℂ}
    (hz : ‖z - 1 / 2‖ ≤ ((Fintype.card ι : ℝ) - 1) ^ (1 - 1 / p) / 2) :
    z ∈ spatialRangeN p (rowOnes i0) := by
  have hp0 : 0 < p := by linarith
  set s := Finset.univ.erase i0 with hs_def
  set x : ℝ := (Fintype.card ι : ℝ) - 1 with hx_def
  have hs : s.card = (Fintype.card ι - 3) + 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have hN : ((Fintype.card ι - 3 : ℕ) : ℝ) + 2 = x := by
    rw [hx_def, Nat.cast_sub hn]; push_cast; ring
  have hx : 2 ≤ x := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  obtain ⟨ht, hρ, htp, hρp, hsp, -, hκ⟩ := disc_params hp (by linarith : 0 < x)
  set t : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  set ρ : ℝ := x ^ (1 / p)
  set s0 : ℝ := t / ρ
  have hs0 : 0 < s0 := div_pos ht hρ
  set κ1 : ℝ := t ^ (p - 1) * s0
  have hκpos : 0 < κ1 := by rw [hκ]; positivity
  have hxρ : x ^ (1 - 1 / p) = x / ρ := by
    rw [Real.rpow_sub (by linarith), Real.rpow_one]
  set ζ : ℂ := (z - 1 / 2) / (κ1 : ℂ)
  have hζ : ‖ζ‖ ≤ ((Fintype.card ι - 3 : ℕ) : ℝ) + 2 := by
    rw [hN, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκpos, div_le_iff₀ hκpos,
      hκ]
    calc ‖z - 1 / 2‖ ≤ x ^ (1 - 1 / p) / 2 := hz
      _ = x * (1 / (2 * ρ)) := by rw [hxρ]; field_simp
  obtain ⟨u, hu, hsum⟩ := exists_units_sum _ s hs ζ hζ
  refine ⟨fun j => if j = i0 then (t : ℂ) else (s0 : ℂ) * u j, ?_, ?_⟩
  · beta_reduce
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl (fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj), norm_mul, hu j hj, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0])]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, htp, Finset.sum_const, nsmul_eq_mul,
      ← hs_def, card_erase_real, ← hx_def, hsp]
    field_simp; ring
  · unfold pairingN
    rw [rowOnes_mulVec, Finset.sum_eq_single i0]
    · beta_reduce
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]),
        ← Finset.mul_sum, ← hs_def, hsum]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.conj_ofReal]
      have e0 : (t : ℂ) * ((t ^ (p - 2) : ℝ) : ℂ) = ((t ^ (p - 1) : ℝ) : ℂ) := by
        have : t * t ^ (p - 2) = t ^ (p - 1) := by
          rw [← Real.rpow_one_add' ht.le (by linarith)]; ring_nf
        rw [← this]; push_cast; ring
      have e1 : t ^ (p - 1) * t = 1 / 2 := by
        rw [mul_comm, ← Real.rpow_one_add' ht.le (by linarith)]; ring_nf; exact htp
      simp only [ζ]
      rw [mul_assoc, e0]
      have e2 : ((t ^ (p - 1) : ℝ) : ℂ) * ((s0 : ℂ) * ((z - 1 / 2) / (κ1 : ℂ))) = z - 1 / 2 := by
        rw [← mul_assoc, show ((t ^ (p - 1) : ℝ) : ℂ) * (s0 : ℂ) = (κ1 : ℂ) by
          simp only [κ1]; push_cast; ring, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hκpos.ne')]
      symm
      calc ((t : ℂ) + (s0 : ℂ) * ((z - 1 / 2) / (κ1 : ℂ))) * ((t ^ (p - 1) : ℝ) : ℂ)
          = ((t ^ (p - 1) * t : ℝ) : ℂ) +
              ((t ^ (p - 1) : ℝ) : ℂ) * ((s0 : ℂ) * ((z - 1 / 2) / (κ1 : ℂ))) := by
            push_cast; ring
        _ = z := by rw [e1, e2]; push_cast; ring
    · intro j _ hj; simp [hj]
    · simp

/-! ## `W_2` of the diagonally rescaled idempotents -/

/-- Scalar inequality behind the ellipse estimate: `|s - 1/2| + B ≤ √(1 + Λ)/2` whenever
`0 ≤ s ≤ 1` and `B² ≤ Λ s (1 - s)`. -/
lemma abs_sub_half_add_le {s B Λ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hBs : B ^ 2 ≤ Λ * (s * (1 - s))) : |s - 1 / 2| + B ≤ Real.sqrt (1 + Λ) / 2 := by
  set Z := 2 * |s - 1 / 2|
  set Y := 2 * B
  have hZ0 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = (2 * s - 1) ^ 2 := by
    simp only [Z]; rw [mul_pow, sq_abs]; ring
  have hY : Y ^ 2 ≤ Λ * (1 - Z ^ 2) := by
    simp only [Y]; rw [hZ2]; nlinarith
  have hZ1 : Z ^ 2 ≤ 1 := by rw [hZ2]; nlinarith
  have key : (Z + Y) ^ 2 ≤ 1 + Λ := by
    have h1 : 1 + Λ - (Z + Y) ^ 2 ≥ 1 - Z ^ 2 + Λ * Z ^ 2 - 2 * Z * Y := by nlinarith
    rcases eq_or_lt_of_le hΛ with h0 | hpos
    · subst h0
      have : Y = 0 := by nlinarith [sq_nonneg Y]
      rw [this]; nlinarith
    · have h2 : Λ * (1 - Z ^ 2 + Λ * Z ^ 2 - 2 * Z * Y) ≥ 0 := by
        nlinarith [sq_nonneg (Y - Λ * Z)]
      have h3 : 1 - Z ^ 2 + Λ * Z ^ 2 - 2 * Z * Y ≥ 0 := by
        by_contra hc; push_neg at hc; nlinarith
      linarith
  have hsq : |s - 1 / 2| + B = (Z + Y) / 2 := by simp only [Z, Y]; ring
  rw [hsq]
  have : Z + Y ≤ Real.sqrt (1 + Λ) := Real.le_sqrt_of_sq_le key
  linarith

/-- Cauchy–Schwarz for the off-diagonal part of a unit vector. -/
lemma norm_sum_erase_sq_le (i0 : ι) (y : ι → ℂ) (hy : ∑ j, ‖y j‖ ^ (2 : ℝ) = 1) :
    (∑ j ∈ Finset.univ.erase i0, ‖y j‖) ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * (1 - ‖y i0‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0) (fun _ => (1 : ℝ))
    (fun j => ‖y j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [card_erase_real] at hcs
  have hy' : ∑ j, ‖y j‖ ^ 2 = 1 := by simpa [Real.rpow_two] using hy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hy'
  rw [show 1 - ‖y i0‖ ^ 2 = ∑ j ∈ Finset.univ.erase i0, ‖y j‖ ^ 2 by linarith]
  exact hcs

/-- The disc estimate for a pairing value `z = |a|² + w` with `|w| ≤ g |a| R`,
`R² ≤ x (1 - |a|²)`. -/
lemma norm_sub_half_le_of_decomp {z a w : ℂ} {g R x : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x)
    (hR : 0 ≤ R) (ha1 : ‖a‖ ^ 2 ≤ 1) (hz : z = ((‖a‖ ^ 2 : ℝ) : ℂ) + w)
    (hw : ‖w‖ ≤ g * ‖a‖ * R) (hRx : R ^ 2 ≤ x * (1 - ‖a‖ ^ 2)) :
    ‖z - 1 / 2‖ ≤ Real.sqrt (1 + g ^ 2 * x) / 2 := by
  have e : z - 1 / 2 = (((‖a‖ ^ 2 - 1 / 2 : ℝ)) : ℂ) + w := by rw [hz]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hB : (g * ‖a‖ * R) ^ 2 ≤ (g ^ 2 * x) * (‖a‖ ^ 2 * (1 - ‖a‖ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hRx (by positivity : 0 ≤ g ^ 2 * ‖a‖ ^ 2)
    nlinarith
  have := abs_sub_half_add_le (sq_nonneg ‖a‖) ha1 (by positivity) (by positivity) hB
  linarith

/-- The diagonal matrix `diag(γ at i0, 1 elsewhere)`. -/
def dg (i0 : ι) (γ : ℂ) : Matrix ι ι ℂ := Matrix.diagonal fun j => if j = i0 then γ else 1

lemma dg_mul_dg (i0 : ι) (γ δ : ℂ) : dg i0 γ * dg i0 δ = dg i0 (γ * δ) := by
  simp only [dg, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; split_ifs <;> simp

lemma dg_one (i0 : ι) : dg i0 1 = 1 := by
  simp [dg, Matrix.diagonal_one]

lemma dg_mul_inv (i0 : ι) {γ : ℂ} (hγ : γ ≠ 0) : dg i0 γ * dg i0 γ⁻¹ = 1 := by
  rw [dg_mul_dg, mul_inv_cancel₀ hγ, dg_one]

lemma dg_inv_mul (i0 : ι) {γ : ℂ} (hγ : γ ≠ 0) : dg i0 γ⁻¹ * dg i0 γ = 1 := by
  rw [dg_mul_dg, inv_mul_cancel₀ hγ, dg_one]

lemma dg_mulVec (i0 : ι) (γ : ℂ) (y : ι → ℂ) :
    (dg i0 γ).mulVec y = y + Pi.single i0 ((γ - 1) * y i0) := by
  funext j
  by_cases hj : j = i0
  · subst hj; simp [dg, Matrix.mulVec_diagonal]; ring
  · simp [dg, Matrix.mulVec_diagonal, hj]

lemma lpN_single {q : ℝ} (hq : 0 < q) (i0 : ι) (w : ℂ) : lpN q (Pi.single i0 w) = ‖w‖ := by
  rw [lpN, Finset.sum_eq_single i0]
  · simp only [Pi.single_eq_same]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one]
  · intro i _ hi; simp [hi, Real.zero_rpow hq.ne']
  · simp

/-- `‖diag(γ,1,…,1) y‖_q ≤ ‖y‖_q + |γ - 1| |y_{i0}|`. -/
lemma lpN_dg_le_add {q : ℝ} (hq : 1 ≤ q) (i0 : ι) (γ : ℂ) (y : ι → ℂ) :
    lpN q ((dg i0 γ).mulVec y) ≤ lpN q y + ‖γ - 1‖ * ‖y i0‖ := by
  rw [dg_mulVec]
  refine (lpN_add_le hq _ _).trans ?_
  rw [lpN_single (by linarith), norm_mul]

/-- `‖diag(γ,1,…,1) y‖_q ≤ max(|γ|, 1) ‖y‖_q`. -/
lemma lpN_dg_le {q : ℝ} (hq : 0 < q) (i0 : ι) (γ : ℂ) {C : ℝ} (hC1 : 1 ≤ C) (hγ : ‖γ‖ ≤ C)
    (y : ι → ℂ) : lpN q ((dg i0 γ).mulVec y) ≤ C * lpN q y :=
  LpWeightedCrouzeixTransfer.lpN_diagonal_mulVec_le hq _ (by linarith)
    (fun j => by split_ifs <;> simp [hγ, hC1]) y

/-- `diag(γ⁻¹,1,…) · colOnes · diag(γ,1,…)`. -/
lemma conj_colOnes (i0 : ι) {γ : ℂ} (hγ : γ ≠ 0) :
    dg i0 γ⁻¹ * colOnes i0 * dg i0 γ =
      Matrix.of fun j k => if k = i0 then (if j = i0 then 1 else γ) else 0 := by
  ext j k
  simp only [dg, Matrix.diagonal_mul, Matrix.mul_diagonal, colOnes, Matrix.of_apply]
  by_cases hk : k = i0 <;> by_cases hj : j = i0 <;> simp [hk, hj, hγ]

/-- `diag(γ⁻¹,1,…) · rowOnes · diag(γ,1,…)`. -/
lemma conj_rowOnes (i0 : ι) {γ : ℂ} (hγ : γ ≠ 0) :
    dg i0 γ⁻¹ * rowOnes i0 * dg i0 γ =
      Matrix.of fun j k => if j = i0 then (if k = i0 then 1 else γ⁻¹) else 0 := by
  ext j k
  simp only [dg, Matrix.diagonal_mul, Matrix.mul_diagonal, rowOnes, Matrix.of_apply]
  by_cases hk : k = i0 <;> by_cases hj : j = i0 <;> simp [hk, hj, hγ]

lemma norm_sq_le_one_of_unit (y : ι → ℂ) (hy : ∑ j, ‖y j‖ ^ (2 : ℝ) = 1) (i0 : ι) :
    ‖y i0‖ ^ 2 ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => ‖y j‖ ^ (2 : ℝ))
    (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i0)
  simp only [hy] at h
  simpa [Real.rpow_two] using h

/-- `W_2` of the rescaled column matrix lies in `D(1/2, √(1 + g² x)/2)`, `x = n - 1`. -/
theorem norm_sub_half_le_of_mem_range_colVec (i0 : ι) {g : ℝ} (hg : 0 ≤ g) {z : ℂ}
    (hz : z ∈ spatialRangeN 2
      (Matrix.of fun j k => if k = i0 then (if j = i0 then (1 : ℂ) else (g : ℂ)) else 0)) :
    ‖z - 1 / 2‖ ≤ Real.sqrt (1 + g ^ 2 * ((Fintype.card ι : ℝ) - 1)) / 2 := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hx : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
    linarith
  refine norm_sub_half_le_of_decomp (a := y i0)
    (w := (g : ℂ) * y i0 * ∑ j ∈ Finset.univ.erase i0, starRingEnd ℂ (y j)) hg hx
    (Finset.sum_nonneg fun j _ => norm_nonneg (y j)) (norm_sq_le_one_of_unit y hy i0) ?_ ?_
    (norm_sum_erase_sq_le i0 y hy)
  · rw [pairingN_two, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul]
    rw [Finset.mul_sum]
    congr 1
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Finset.ne_of_mem_erase hj)]
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp

/-- `W_2` of the rescaled row matrix lies in `D(1/2, √(1 + g² x)/2)`, `x = n - 1`. -/
theorem norm_sub_half_le_of_mem_range_rowVec (i0 : ι) {g : ℝ} (hg : 0 ≤ g) {z : ℂ}
    (hz : z ∈ spatialRangeN 2
      (Matrix.of fun j k => if j = i0 then (if k = i0 then (1 : ℂ) else (g : ℂ)) else 0)) :
    ‖z - 1 / 2‖ ≤ Real.sqrt (1 + g ^ 2 * ((Fintype.card ι : ℝ) - 1)) / 2 := by
  obtain ⟨y, hy, rfl⟩ := hz
  have hx : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i0⟩
    linarith
  refine norm_sub_half_le_of_decomp (a := y i0)
    (w := (g : ℂ) * starRingEnd ℂ (y i0) * ∑ j ∈ Finset.univ.erase i0, y j) hg hx
    (Finset.sum_nonneg fun j _ => norm_nonneg (y j)) (norm_sq_le_one_of_unit y hy i0) ?_ ?_
    (norm_sum_erase_sq_le i0 y hy)
  · rw [pairingN_two, Finset.sum_eq_single i0]
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]),
        ← Finset.mul_sum, add_mul, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro j _ hj; simp [Matrix.mulVec, dotProduct, hj]
    · simp
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg,
      Complex.norm_conj]
    gcongr
    exact norm_sum_le _ _

/-! ## The scale parameters -/

/-- The scale `√min{1, (x^ε - 1)/x}` of the diagonal similarity (`x = n - 1`). -/
def scaleOf (ε x : ℝ) : ℝ := Real.sqrt (min 1 ((x ^ ε - 1) / x))

/-- The constant `1 + (1 - 2^{-ε})^{-1/2}`. -/
def ratioConst (ε : ℝ) : ℝ := 1 + Real.sqrt ((1 - (2 : ℝ) ^ (-ε))⁻¹)

lemma scaleOf_pos {ε x : ℝ} (hε : 0 < ε) (hx : 2 ≤ x) : 0 < scaleOf ε x := by
  have h1 : 1 < x ^ ε := Real.one_lt_rpow (by linarith) hε
  exact Real.sqrt_pos.2 (lt_min one_pos (div_pos (by linarith) (by linarith)))

lemma scaleOf_le_one (ε x : ℝ) : scaleOf ε x ≤ 1 := by
  rw [scaleOf, Real.sqrt_le_one]; exact min_le_left _ _

lemma scaleOf_sq_mul_le {ε x : ℝ} (hε : 0 < ε) (hx : 2 ≤ x) :
    scaleOf ε x ^ 2 * x ≤ x ^ ε - 1 := by
  have h1 : 1 < x ^ ε := Real.one_lt_rpow (by linarith) hε
  rw [scaleOf, Real.sq_sqrt (le_min zero_le_one (div_pos (by linarith) (by linarith)).le)]
  calc min 1 ((x ^ ε - 1) / x) * x ≤ (x ^ ε - 1) / x * x := by
        gcongr; exact min_le_right _ _
    _ = x ^ ε - 1 := by field_simp

lemma one_le_ratio_sqrt {ε : ℝ} (hε : 0 < ε) : 1 ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-ε))⁻¹) := by
  have h1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 0 < (2 : ℝ) ^ (-ε) := by positivity
  rw [Real.one_le_sqrt]
  rw [one_le_inv₀ (by linarith)]; linarith

lemma sqrt_two_le_ratioConst {ε : ℝ} (hε : 0 < ε) : √2 ≤ ratioConst ε := by
  have := one_le_ratio_sqrt hε
  have h2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold ratioConst; linarith

/-- For `0 < ε ≤ 1` and `2 ≤ x ≤ n`: `scaleOf ε x ⁻¹ ≤ (1 - 2^{-ε})^{-1/2} n^{(1-ε)/2}`. -/
lemma inv_scaleOf_le {x ε n : ℝ} (hx : 2 ≤ x) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hxn : x ≤ n) :
    (scaleOf ε x)⁻¹ ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-ε))⁻¹) * n ^ ((1 - ε) / 2) := by
  have hxe : x ^ ε ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hε1
  have h2e : (2 : ℝ) ^ ε ≤ x ^ ε := Real.rpow_le_rpow (by norm_num) hx hε0.le
  have h2gt : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε0
  have hm : (x ^ ε - 1) / x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hn0 : 0 ≤ n := by linarith
  rw [scaleOf, min_eq_right hm, ← Real.sqrt_inv, inv_div]
  have hC : x / (x ^ ε - 1) ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * n ^ (1 - ε) := by
    have e1 : (2 : ℝ) ^ (-ε) = ((2 : ℝ) ^ ε)⁻¹ := Real.rpow_neg (by norm_num) ε
    have e2 : x ^ (1 - ε) = x / x ^ ε := by rw [Real.rpow_sub (by linarith), Real.rpow_one]
    have hn1 : x ^ (1 - ε) ≤ n ^ (1 - ε) := Real.rpow_le_rpow (by linarith) hxn (by linarith)
    have hC0 : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
      rw [e1]; apply inv_nonneg.2; rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h2gt.le
    calc x / (x ^ ε - 1) ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * x ^ (1 - ε) := by
          rw [e1, e2]
          set A := x ^ ε
          set a := (2 : ℝ) ^ ε
          have hA : 0 < A - 1 := by linarith
          have e3 : (1 - a⁻¹)⁻¹ * (x / A) = a * x / ((a - 1) * A) := by
            field_simp
          rw [e3, div_le_div_iff₀ hA (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h2e (by linarith : (0 : ℝ) ≤ x)]
      _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * n ^ (1 - ε) := by gcongr
  calc Real.sqrt (x / (x ^ ε - 1)) ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-ε))⁻¹ * n ^ (1 - ε)) :=
        Real.sqrt_le_sqrt hC
    _ = Real.sqrt ((1 - (2 : ℝ) ^ (-ε))⁻¹) * n ^ ((1 - ε) / 2) := by
        rw [Real.sqrt_mul' _ (Real.rpow_nonneg hn0 _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hn0]
        congr 2; ring

/-- For `1 ≤ ε` and `2 ≤ x`: `scaleOf ε x ⁻¹ ≤ √2`. -/
lemma inv_scaleOf_le_sqrt_two {x ε : ℝ} (hx : 2 ≤ x) (hε : 1 ≤ ε) : (scaleOf ε x)⁻¹ ≤ √2 := by
  have hxe : x ≤ x ^ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hε
  have hmin : 1 / 2 ≤ min 1 ((x ^ ε - 1) / x) :=
    le_min (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hpos : 0 < scaleOf ε x := scaleOf_pos (by linarith) hx
  have hm0 : 0 ≤ min 1 ((x ^ ε - 1) / x) := le_min zero_le_one (div_nonneg (by linarith) (by linarith))
  rw [inv_le_iff_one_le_mul₀' hpos, scaleOf, ← Real.sqrt_mul hm0, Real.le_sqrt zero_le_one
    (mul_nonneg hm0 (by norm_num))]
  nlinarith

/-! ## Closure of the column-of-ones and row-of-ones obstructions -/

lemma card_sub_one_ge (hn : 3 ≤ Fintype.card ι) : (2 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
  have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  linarith

/-- **Inclusion for `colOnes`.** With `c = scaleOf (2/p) (n-1)` and `S = diag(c, 1, …, 1)`,
`W_2(S⁻¹ colOnes S) ⊆ W_p(colOnes)` (`n ≥ 3`, `1 < p`). -/
theorem colOnes_similarity_inclusion {p : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι) :
    spatialRangeN 2 (dg i0 ((scaleOf (2 / p) ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ)⁻¹ * colOnes i0 *
      dg i0 ((scaleOf (2 / p) ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ)) ⊆ spatialRangeN p (colOnes i0) := by
  have hp0 : 0 < p := by linarith
  set x : ℝ := (Fintype.card ι : ℝ) - 1
  have hx := card_sub_one_ge hn
  set c := scaleOf (2 / p) x
  have hc : 0 < c := scaleOf_pos (by positivity) hx
  rw [conj_colOnes i0 (Complex.ofReal_ne_zero.2 hc.ne')]
  intro z hz
  apply ball_subset_spatialRange_colOnes hp i0 hn
  refine (norm_sub_half_le_of_mem_range_colVec i0 hc.le hz).trans ?_
  have hsq := scaleOf_sq_mul_le (by positivity : 0 < 2 / p) hx
  have hρ : (x ^ (1 / p)) ^ 2 = x ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
  gcongr
  rw [← Real.sqrt_sq (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (1 / p)), hρ]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Inclusion for `rowOnes`.** With `c = scaleOf (2 - 2/p) (n-1)` and `S = diag(c⁻¹, 1, …, 1)`,
`W_2(S⁻¹ rowOnes S) ⊆ W_p(rowOnes)` (`n ≥ 3`, `1 < p`). -/
theorem rowOnes_similarity_inclusion {p : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι) :
    spatialRangeN 2 (dg i0 ((scaleOf (2 - 2 / p) ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) * rowOnes i0 *
      dg i0 ((scaleOf (2 - 2 / p) ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ)⁻¹) ⊆
      spatialRangeN p (rowOnes i0) := by
  have hp0 : 0 < p := by linarith
  set x : ℝ := (Fintype.card ι : ℝ) - 1
  have hx := card_sub_one_ge hn
  have hε : 0 < 2 - 2 / p := by
    have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
    linarith
  set c := scaleOf (2 - 2 / p) x
  have hc : 0 < c := scaleOf_pos hε hx
  have hc' : ((c : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')
  have := conj_rowOnes i0 hc'
  rw [inv_inv] at this
  rw [this]
  intro z hz
  apply ball_subset_spatialRange_rowOnes hp i0 hn
  refine (norm_sub_half_le_of_mem_range_rowVec i0 hc.le hz).trans ?_
  have hsq := scaleOf_sq_mul_le hε hx
  have hρ : (x ^ (1 - 1 / p)) ^ 2 = x ^ (2 - 2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
  gcongr
  rw [← Real.sqrt_sq (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (1 - 1 / p)), hρ]
  exact Real.sqrt_le_sqrt (by linarith)

lemma norm_ofReal_inv_sub_one {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖((c : ℂ))⁻¹ - 1‖ ≤ c⁻¹ := by
  have h1 : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.2 hc1
  rw [show ((c : ℂ))⁻¹ - 1 = ((c⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

lemma norm_ofReal_inv {c : ℝ} (hc : 0 < c) : ‖((c : ℂ))⁻¹‖ = c⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]

lemma norm_ofReal_of_pos {c : ℝ} (hc : 0 < c) : ‖(c : ℂ)‖ = c := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]

/-- **Closure for `colOnes`.** If every `n × n` matrix satisfies the Hilbert Crouzeix inequality
with constant `K`, then for `n ≥ 3`, `1 < p`:
`‖f(colOnes)‖_{p→p} ≤ K (1 + (1 - 2^{-2/p})^{-1/2}) n^{|1/p-1/2|} sup_{W_p(colOnes)} |f|`.
The barrier `n^{2|1/p-1/2|}` of the `κ_2`-reduction does not occur. -/
theorem colOnes_hasWBoundFor {p K : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι)
    (hK0 : 0 ≤ K) (hK : ∀ B : Matrix ι ι ℂ, CrouzeixBoundWith K B) :
    HasWBoundFor p (colOnes i0)
      (K * ratioConst (2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  set N : ℝ := (Fintype.card ι : ℝ)
  set x : ℝ := N - 1
  have hx := card_sub_one_ge hn
  have hxN : x ≤ N := by simp [x]
  set c := scaleOf (2 / p) x
  have hc : 0 < c := scaleOf_pos (by positivity) hx
  have hc1 : c ≤ 1 := scaleOf_le_one _ _
  have hcne : ((c : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set S := dg i0 (c : ℂ)
  set S' := dg i0 ((c : ℂ))⁻¹
  have h : S * S' = 1 := dg_mul_inv i0 hcne
  have h' : S' * S = 1 := dg_inv_mul i0 hcne
  have hincl := colOnes_similarity_inclusion hp i0 hn
  have hR1 := one_le_ratio_sqrt (by positivity : 0 < 2 / p)
  rcases le_total 2 p with h2 | h2
  · have habs : |1 / p - 1 / 2| = (1 - 2 / p) / 2 := by
      rw [abs_sub_comm, abs_of_nonneg]
      · ring
      · rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) h2
    have hε1 : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact h2
    have hinv := inv_scaleOf_le hx (by positivity) hε1 hxN
    have hS : ∀ y, lpN p (S.mulVec y) ≤ 1 * lpN 2 y := fun y =>
      (lpN_anti (by norm_num) h2 _).trans
        (lpN_dg_le (q := 2) (by norm_num) i0 _ le_rfl (by rw [norm_ofReal_of_pos hc]; exact hc1) y)
    have hS' : ∀ v, lpN 2 (S'.mulVec v) ≤ (ratioConst (2 / p) * N ^ |1 / p - 1 / 2|) * lpN p v := by
      intro v
      have hcmp : lpN 2 v ≤ N ^ (1 / 2 - 1 / p) * lpN p v := lpN_le_card_rpow_mul two_pos h2 v
      have hv0 := norm_le_lpN hp0 v i0
      have hNa : N ^ (1 / 2 - 1 / p) = N ^ |1 / p - 1 / 2| := by rw [habs]; congr 1; ring
      refine (lpN_dg_le_add (by norm_num) i0 _ v).trans ?_
      calc lpN 2 v + ‖((c : ℂ))⁻¹ - 1‖ * ‖v i0‖
          ≤ N ^ (1 / 2 - 1 / p) * lpN p v + c⁻¹ * lpN p v := by
            gcongr
            exact norm_ofReal_inv_sub_one hc hc1
        _ ≤ N ^ |1 / p - 1 / 2| * lpN p v +
              (Real.sqrt ((1 - (2 : ℝ) ^ (-(2 / p)))⁻¹) * N ^ |1 / p - 1 / 2|) * lpN p v := by
            rw [hNa]
            have h5 : c⁻¹ ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-(2 / p)))⁻¹) * N ^ |1 / p - 1 / 2| := by
              rw [habs]; exact hinv
            have := mul_le_mul_of_nonneg_right h5 (lpN_nonneg p v)
            linarith
        _ = _ := by unfold ratioConst; ring
    have := hasWBoundFor_of_mixed_similarity hp0 (colOnes i0) S S' h h' hK0 (hK _) zero_le_one
      (by unfold ratioConst; positivity) hS hS' hincl
    convert this using 1 <;> ring
  · have habs : |1 / p - 1 / 2| = 1 / p - 1 / 2 := by
      rw [abs_of_nonneg]
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 h2
    have hε1 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    have hinv := inv_scaleOf_le_sqrt_two hx hε1
    have hS : ∀ y, lpN p (S.mulVec y) ≤ N ^ |1 / p - 1 / 2| * lpN 2 y := by
      intro y
      have h1 := lpN_dg_le hp0 i0 (c : ℂ) le_rfl (by rw [norm_ofReal_of_pos hc]; exact hc1) y
      have h2' : lpN p y ≤ N ^ (1 / p - 1 / 2) * lpN 2 y := lpN_le_card_rpow_mul hp0 h2 y
      rw [habs]; linarith
    have hS' : ∀ v, lpN 2 (S'.mulVec v) ≤ ratioConst (2 / p) * lpN p v := by
      intro v
      have h1 := lpN_dg_le (q := 2) (by norm_num) i0 ((c : ℂ))⁻¹ (one_le_inv₀ hc |>.2 hc1)
        (le_of_eq (norm_ofReal_inv hc)) v
      have h3 : lpN 2 v ≤ lpN p v := lpN_anti hp0 h2 v
      have h4 : c⁻¹ ≤ ratioConst (2 / p) := hinv.trans (sqrt_two_le_ratioConst (by positivity))
      calc lpN 2 (S'.mulVec v) ≤ c⁻¹ * lpN 2 v := h1
        _ ≤ ratioConst (2 / p) * lpN p v :=
            mul_le_mul h4 h3 (lpN_nonneg _ _) ((inv_pos.2 hc).le.trans h4)
    have := hasWBoundFor_of_mixed_similarity hp0 (colOnes i0) S S' h h' hK0 (hK _)
      (by positivity) (by unfold ratioConst; positivity) hS hS' hincl
    convert this using 1 <;> ring

/-- **Closure for `rowOnes`.** If every `n × n` matrix satisfies the Hilbert Crouzeix inequality
with constant `K`, then for `n ≥ 3`, `1 < p`:
`‖f(rowOnes)‖_{p→p} ≤ K (1 + (1 - 2^{-(2-2/p)})^{-1/2}) n^{|1/p-1/2|} sup_{W_p(rowOnes)} |f|`. -/
theorem rowOnes_hasWBoundFor {p K : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι)
    (hK0 : 0 ≤ K) (hK : ∀ B : Matrix ι ι ℂ, CrouzeixBoundWith K B) :
    HasWBoundFor p (rowOnes i0)
      (K * ratioConst (2 - 2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) := by
  have hp0 : 0 < p := by linarith
  set N : ℝ := (Fintype.card ι : ℝ)
  set x : ℝ := N - 1
  have hx := card_sub_one_ge hn
  have hxN : x ≤ N := by simp [x]
  have hε : 0 < 2 - 2 / p := by
    have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
    linarith
  set c := scaleOf (2 - 2 / p) x
  have hc : 0 < c := scaleOf_pos hε hx
  have hc1 : c ≤ 1 := scaleOf_le_one _ _
  have hcne : ((c : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set S := dg i0 ((c : ℂ))⁻¹
  set S' := dg i0 (c : ℂ)
  have h : S * S' = 1 := by
    have := dg_inv_mul i0 hcne; exact this
  have h' : S' * S = 1 := dg_mul_inv i0 hcne
  have hincl := rowOnes_similarity_inclusion hp i0 hn
  have hR1 := one_le_ratio_sqrt hε
  rcases le_total 2 p with h2 | h2
  · have habs : |1 / p - 1 / 2| = 1 / 2 - 1 / p := by
      rw [abs_sub_comm, abs_of_nonneg]
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) h2
    have hε1 : 1 ≤ 2 - 2 / p := by
      have : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact h2
      linarith
    have hinv := inv_scaleOf_le_sqrt_two hx hε1
    have h4 : c⁻¹ ≤ ratioConst (2 - 2 / p) := hinv.trans (sqrt_two_le_ratioConst hε)
    have hS : ∀ y, lpN p (S.mulVec y) ≤ ratioConst (2 - 2 / p) * lpN 2 y := by
      intro y
      refine (lpN_anti (by norm_num) h2 _).trans ?_
      have h1 := lpN_dg_le (q := 2) (by norm_num) i0 ((c : ℂ))⁻¹ (one_le_inv₀ hc |>.2 hc1)
        (le_of_eq (norm_ofReal_inv hc)) y
      exact h1.trans (mul_le_mul_of_nonneg_right h4 (lpN_nonneg _ _))
    have hS' : ∀ v, lpN 2 (S'.mulVec v) ≤ N ^ |1 / p - 1 / 2| * lpN p v := by
      intro v
      have h1 := lpN_dg_le (q := 2) (by norm_num) i0 (c : ℂ) le_rfl
        (by rw [norm_ofReal_of_pos hc]; exact hc1) v
      have hcmp : lpN 2 v ≤ N ^ (1 / 2 - 1 / p) * lpN p v := lpN_le_card_rpow_mul two_pos h2 v
      rw [habs]; linarith
    have := hasWBoundFor_of_mixed_similarity hp0 (rowOnes i0) S S' h h' hK0 (hK _)
      (by unfold ratioConst; positivity) (by positivity) hS hS' hincl
    convert this using 1 <;> ring
  · have habs : |1 / p - 1 / 2| = (1 - (2 - 2 / p)) / 2 := by
      rw [abs_of_nonneg]
      · ring
      · rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 h2
    have hε1 : 2 - 2 / p ≤ 1 := by
      have : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
      linarith
    have hinv := inv_scaleOf_le hx hε hε1 hxN
    have hS : ∀ y, lpN p (S.mulVec y) ≤ (ratioConst (2 - 2 / p) * N ^ |1 / p - 1 / 2|) * lpN 2 y := by
      intro y
      have hcmp : lpN p y ≤ N ^ (1 / p - 1 / 2) * lpN 2 y := lpN_le_card_rpow_mul hp0 h2 y
      have hy0 := norm_le_lpN two_pos y i0
      have hNa : N ^ (1 / p - 1 / 2) = N ^ |1 / p - 1 / 2| := by rw [habs]; congr 1; ring
      refine (lpN_dg_le_add hp.le i0 _ y).trans ?_
      calc lpN p y + ‖((c : ℂ))⁻¹ - 1‖ * ‖y i0‖
          ≤ N ^ (1 / p - 1 / 2) * lpN 2 y + c⁻¹ * lpN 2 y := by
            gcongr
            exact norm_ofReal_inv_sub_one hc hc1
        _ ≤ N ^ |1 / p - 1 / 2| * lpN 2 y +
              (Real.sqrt ((1 - (2 : ℝ) ^ (-(2 - 2 / p)))⁻¹) * N ^ |1 / p - 1 / 2|) * lpN 2 y := by
            rw [hNa]
            have h5 : c⁻¹ ≤ Real.sqrt ((1 - (2 : ℝ) ^ (-(2 - 2 / p)))⁻¹) * N ^ |1 / p - 1 / 2| := by
              rw [habs]; exact hinv
            have := mul_le_mul_of_nonneg_right h5 (lpN_nonneg 2 y)
            linarith
        _ = _ := by unfold ratioConst; ring
    have hS' : ∀ v, lpN 2 (S'.mulVec v) ≤ 1 * lpN p v := by
      intro v
      have h1 := lpN_dg_le (q := 2) (by norm_num) i0 (c : ℂ) le_rfl
        (by rw [norm_ofReal_of_pos hc]; exact hc1) v
      have h3 : lpN 2 v ≤ lpN p v := lpN_anti hp0 h2 v
      linarith
    have := hasWBoundFor_of_mixed_similarity hp0 (rowOnes i0) S S' h h' hK0 (hK _)
      (by unfold ratioConst; positivity) zero_le_one hS hS' hincl
    convert this using 1 <;> ring

/-- The closure for `colOnes` with the formalized Crouzeix–Palencia constant `1 + √2`. -/
theorem colOnes_hasWBoundFor_one_add_sqrt_two {p : ℝ} (hp : 1 < p) (i0 : ι)
    (hn : 3 ≤ Fintype.card ι) :
    HasWBoundFor p (colOnes i0)
      ((1 + √2) * ratioConst (2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) :=
  colOnes_hasWBoundFor hp i0 hn (by positivity) crouzeixBoundWith_one_add_sqrt_two

/-- The closure for `rowOnes` with the formalized Crouzeix–Palencia constant `1 + √2`. -/
theorem rowOnes_hasWBoundFor_one_add_sqrt_two {p : ℝ} (hp : 1 < p) (i0 : ι)
    (hn : 3 ≤ Fintype.card ι) :
    HasWBoundFor p (rowOnes i0)
      ((1 + √2) * ratioConst (2 - 2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) :=
  rowOnes_hasWBoundFor hp i0 hn (by positivity) crouzeixBoundWith_one_add_sqrt_two

/-! ## Specialization to the sharp Crouzeix constant `2` -/

/-- The sharp constant `2` (Lorist–Schwenninger, Jin) is available for every matrix. -/
theorem crouzeixBoundWith_two (B : Matrix ι ι ℂ) : CrouzeixBoundWith 2 B :=
  CrouzeixSharpTwo.crouzeixTwoBound_matrix B

/-- **Mixed similarity bound with constant `2`:**
`‖f(T)‖_{p→p} ≤ 2 ‖S‖_{2→p} ‖S⁻¹‖_{p→2} sup_L |f|` whenever `W_2(S⁻¹ T S) ⊆ L`. -/
theorem lp_bound_of_mixed_similarity_two {p a b : ℝ} (T S S' : Matrix ι ι ℂ) (h : S * S' = 1)
    (h' : S' * S = 1) (ha : 0 ≤ a)
    (hS : ∀ y, lpN p (S.mulVec y) ≤ a * lpN 2 y) (hS' : ∀ x, lpN 2 (S'.mulVec x) ≤ b * lpN p x)
    {L : Set ℂ} (hincl : spatialRangeN 2 (S' * T * S) ⊆ L) (f : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ L, ‖f.eval z‖ ≤ M) (x : ι → ℂ) :
    lpN p ((aeval T f).mulVec x) ≤ 2 * a * b * M * lpN p x :=
  lp_bound_of_mixed_similarity T S S' h h' zero_le_two (crouzeixBoundWith_two _) ha hS hS'
    hincl f hM0 hM x

/-- The closure for `colOnes` with constant `2`. -/
theorem colOnes_hasWBoundFor_two {p : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι) :
    HasWBoundFor p (colOnes i0)
      (2 * ratioConst (2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) :=
  colOnes_hasWBoundFor hp i0 hn zero_le_two crouzeixBoundWith_two

/-- The closure for `rowOnes` with constant `2`. -/
theorem rowOnes_hasWBoundFor_two {p : ℝ} (hp : 1 < p) (i0 : ι) (hn : 3 ≤ Fintype.card ι) :
    HasWBoundFor p (rowOnes i0)
      (2 * ratioConst (2 - 2 / p) * (Fintype.card ι : ℝ) ^ |1 / p - 1 / 2|) :=
  rowOnes_hasWBoundFor hp i0 hn zero_le_two crouzeixBoundWith_two

/-! ## Concrete instances -/

/-- A concrete instance: the column of ones on `ℂ³` in `ℓ_3`. -/
theorem colOnes_fin_three_hasWBoundFor :
    HasWBoundFor 3 (colOnes (0 : Fin 3))
      (2 * ratioConst (2 / 3) * (3 : ℝ) ^ |(1 : ℝ) / 3 - 1 / 2|) := by
  have := colOnes_hasWBoundFor_two (p := 3) (by norm_num) (0 : Fin 3) (by simp)
  rwa [Fintype.card_fin, Nat.cast_ofNat] at this

/-- A concrete instance: the row of ones on `ℂ³` in `ℓ_{3/2}`. -/
theorem rowOnes_fin_three_hasWBoundFor :
    HasWBoundFor (3 / 2) (rowOnes (0 : Fin 3))
      (2 * ratioConst (2 - 2 / (3 / 2)) * (3 : ℝ) ^ |(1 : ℝ) / (3 / 2) - 1 / 2|) := by
  have := rowOnes_hasWBoundFor_two (p := 3 / 2) (by norm_num) (0 : Fin 3) (by simp)
  rwa [Fintype.card_fin, Nat.cast_ofNat] at this

/-- A concrete instance of the Banach–Mazur bound: the identity on `ℂ⁴` in `ℓ_4` has
`‖I‖_{2→4} ‖I‖_{4→2} ≥ 4^{1/4}`. -/
theorem identity_fin_four_mixed_condition {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : ∀ y : Fin 4 → ℂ, lpN 4 y ≤ a * lpN 2 y) (hS' : ∀ x : Fin 4 → ℂ, lpN 2 x ≤ b * lpN 4 x) :
    (4 : ℝ) ^ |(1 : ℝ) / 4 - 1 / 2| ≤ a * b := by
  have := card_rpow_le_mixed_condition (ι := Fin 4) (p := 4) (by norm_num) 1 1 (Matrix.one_mul 1)
    ha hb (by simpa using hS) (by simpa using hS')
  rwa [Fintype.card_fin, Nat.cast_ofNat] at this

end

end OperatorTheoryNotes.BanachMazurSimilarityReduction
