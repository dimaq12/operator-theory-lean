import Mathlib
import OperatorTheoryNotes.SarnakChowlaDescent

set_option linter.style.header false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open scoped BigOperators Topology Classical
open Filter Finset

namespace OperatorTheoryNotes.ComplexityDichotomyDescent

open OperatorTheoryNotes.SarnakChowla

/-!
# The Kolmogorov / asymptotic-metric complexity dichotomy
for the universal "Sarnak ⇒ Chowla" subsequence question (
arXiv `1710.07049` (Gomilko–Kwietniak–Lemańczyk, Lecture Notes in Math., Springer, 2018,
237–247), `1905.06563`).

Gomilko–Kwietniak–Lemańczyk proved (via Tao's logarithmic descent) that
"Sarnak ⇒ Chowla **along a subsequence**", with the subsequence depending
on the dynamical system, and left OPEN whether a **universal** subsequence
of full weighted (logarithmic) density `1` exists.  This module formalizes
two abstract measure/density-level statements (`0 sorry`, `0` custom axioms).
The GKL question on a universal subsequence is not addressed: the uncountable
side below is an elementary example over all binary sequences.

* **`countable_diagonal_universal_descent`** — the COUNTABLE side.  For any
  countable family of nonnegative "defects" `b : ℕ → ℕ → ℝ` (`b m` the
  `m`-th sequence) each with vanishing weighted average, there is a SINGLE
  set `S` of weighted density `1` along which `b m n → 0` **simultaneously
  for every `m`**.  A genuine diagonal/density theorem: the combiner
  `c n = ∑' m, 2⁻ᵐ · min (b m n) 1` is itself a defect (geometric-tail
  dominated), so the single-sequence Koopman–von Neumann descent
  (`logarithmic_to_cesaro_descent`, reused from the companion module)
  applies to `c`, and `2⁻ᵐ · min (b m n) 1 ≤ c n` forces every member down.

* **`spike_not_tendsto_of_infinite`**, **`exists_sparse_spike_log`**,
  **`no_universal_set_for_all_spikes`** — the UNCOUNTABLE side.  An EXACT
  "moving rare spike" counterexample: for any infinite candidate set `S`
  there is a binary defect `b ∈ {0,1}` with `wavg wlog b → 0` (its
  weighted-Besov distance to `0` is `0`) that equals `1` infinitely often
  on `S`, hence does not converge along `S`.  Therefore NO fixed set of
  density `1` is universal for the continuum family of all moving spikes:
  `d_w`-separability alone fails; universality needs the uniform asymptotic
  metric `d_∞`.

Status: Sarnak's and Chowla's conjectures stay entirely OPEN; nothing
here resolves them.  The proved objects are the abstract countable diagonal
descent theorem and an elementary uncountable example.
-/

/-- Weighted density of a set `S` at scale `N`
(`= (∑_{i<N, i∈S} w i) / (∑_{i<N} w i)`). -/
noncomputable def weightedDensity (w : ℕ → ℝ) (S : Set ℕ) (N : ℕ) : ℝ :=
  (∑ i ∈ (Finset.range N).filter (· ∈ S), w i) / Wsum w N

/-- For a nonnegative sequence, the `∀ε∃K`-form of descent along `S` is the
same as convergence to `0` along the filter `atTop ⊓ 𝓟 S`. -/
lemma tendsto_inf_principal_nhds0_of_forall {f : ℕ → ℝ} {S : Set ℕ}
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → n ∈ S → f n < ε) :
    Tendsto f (atTop ⊓ 𝓟 S) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop K] with n hn hnS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]
  exact hK n hn hnS

section Diagonal

variable {w : ℕ → ℝ} {b : ℕ → ℕ → ℝ}

/-- The Koopman–von Neumann **diagonal combiner**
`c n = ∑' m, 2⁻ᵐ · min (b m n) 1`. -/
noncomputable def combiner (b : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, (1 / 2 : ℝ) ^ m * min (b m n) 1

lemma combiner_summable (hb : ∀ m n, 0 ≤ b m n) (n : ℕ) :
    Summable (fun m => (1 / 2 : ℝ) ^ m * min (b m n) 1) := by
  have hle : ∀ m, (1 / 2 : ℝ) ^ m * min (b m n) 1 ≤ (1 / 2 : ℝ) ^ m := fun m => by
    calc (1 / 2 : ℝ) ^ m * min (b m n) 1
        ≤ (1 / 2 : ℝ) ^ m * 1 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ m := by ring
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by positivity) (le_min (hb m n) (by norm_num)))
    hle (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma combiner_nonneg (hb : ∀ m n, 0 ≤ b m n) (n : ℕ) : 0 ≤ combiner b n :=
  tsum_nonneg (fun m => mul_nonneg (by positivity) (le_min (hb m n) (by norm_num)))

lemma term_le_combiner (hb : ∀ m n, 0 ≤ b m n) (m n : ℕ) :
    (1 / 2 : ℝ) ^ m * min (b m n) 1 ≤ combiner b n :=
  (combiner_summable hb n).le_tsum m
    (fun k _ => mul_nonneg (by positivity) (le_min (hb k n) (by norm_num)))

lemma combiner_split (hb : ∀ m n, 0 ≤ b m n) (n M : ℕ) :
    combiner b n = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (b m n) 1)
      + ∑' m, (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1 := by
  show (∑' m : ℕ, (1 / 2 : ℝ) ^ m * min (b m n) 1) = _
  exact (Summable.sum_add_tsum_nat_add M (combiner_summable hb n)).symm

lemma combiner_tail_bound (hb : ∀ m n, 0 ≤ b m n) (n M : ℕ) :
    ∑' m, (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1 ≤ 2 * (1 / 2 : ℝ) ^ M := by
  have hg : Summable (fun m => (1 / 2 : ℝ) ^ (m + M)) := by
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hle : ∀ m, (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1 ≤ (1 / 2 : ℝ) ^ (m + M) :=
    fun m => by
      calc (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1
          ≤ (1 / 2 : ℝ) ^ (m + M) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (1 / 2 : ℝ) ^ (m + M) := by ring
  have hmt : Summable (fun m => (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1) :=
    hg.of_nonneg_of_le
      (fun m => mul_nonneg (by positivity) (le_min (hb (m + M) n) (by norm_num))) hle
  calc ∑' m, (1 / 2 : ℝ) ^ (m + M) * min (b (m + M) n) 1
      ≤ ∑' m, (1 / 2 : ℝ) ^ (m + M) := hmt.tsum_mono hg hle
    _ = (∑' m, (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ M := by
        simp_rw [pow_add]; rw [tsum_mul_right]
    _ = 2 * (1 / 2 : ℝ) ^ M := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- The diagonal combiner `c` is itself a nonnegative defect: its weighted
averages tend to `0` (finite part `→ 0` plus geometric tail `2·2⁻ᴹ`). -/
lemma combiner_wavg_tendsto_zero (hw : ∀ n, 0 ≤ w n) (hb : ∀ m n, 0 ≤ b m n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : ∀ m, Tendsto (wavg w (b m)) atTop (𝓝 0)) :
    Tendsto (wavg w (combiner b)) atTop (𝓝 0) := by
  have hmin_nonneg : ∀ m n, 0 ≤ min (b m n) 1 := fun m n => le_min (hb m n) (by norm_num)
  have hwavg_min : ∀ m, Tendsto (wavg w (fun n => min (b m n) 1)) atTop (𝓝 0) := by
    intro m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (havg m)
      (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · intro N
      exact div_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hmin_nonneg m i)) (Wsum_nonneg hw N)
    · intro N
      show (∑ i ∈ Finset.range N, w i * min (b m i) 1) / Wsum w N
          ≤ (∑ i ∈ Finset.range N, w i * b m i) / Wsum w N
      apply div_le_div_of_nonneg_right ?_ (Wsum_nonneg hw N)
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ M < ε / 2 := by
    obtain ⟨M, hMlt⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨M, by linarith⟩
  have hfin : Tendsto
      (fun N => ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N)
      atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun N => ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N)
        atTop (𝓝 (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * 0)) :=
      tendsto_finsetSum _ (fun m _ => (hwavg_min m).const_mul _)
    simpa using h0
  have hev : ∀ᶠ N in atTop,
      (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N) < ε / 2
        ∧ 0 < Wsum w N := by
    have e1 : ∀ᶠ N in atTop,
        (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N) < ε / 2 := by
      have := hfin.eventually_mem (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
      simpa only [Set.mem_Iio] using this
    have e2 := hWtop.eventually_gt_atTop 0
    filter_upwards [e1, e2] with N h1 h2 using ⟨h1, h2⟩
  rw [eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hfinlt, hWpos⟩ := hN0 N hN
  rw [Real.dist_eq, sub_zero]
  have hge : 0 ≤ wavg w (combiner b) N :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (combiner_nonneg hb i))
      (Wsum_nonneg hw N)
  rw [abs_of_nonneg hge]
  have hci : ∀ i, combiner b i
      ≤ (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (b m i) 1) + 2 * (1 / 2 : ℝ) ^ M := by
    intro i
    rw [combiner_split hb i M]
    have := combiner_tail_bound hb i M
    linarith
  have swapeq : (∑ i ∈ Finset.range N,
        w i * (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (b m i) 1))
      = ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * (∑ i ∈ Finset.range N, w i * min (b m i) 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hnum : (∑ i ∈ Finset.range N, w i * combiner b i)
      ≤ (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * (∑ i ∈ Finset.range N, w i * min (b m i) 1))
        + 2 * (1 / 2 : ℝ) ^ M * Wsum w N := by
    have step1 : (∑ i ∈ Finset.range N, w i * combiner b i)
        ≤ ∑ i ∈ Finset.range N,
            (w i * (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * min (b m i) 1)
              + w i * (2 * (1 / 2 : ℝ) ^ M)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hci i) (hw i)
    refine le_trans step1 (le_of_eq ?_)
    rw [Finset.sum_add_distrib, swapeq]
    congr 1
    rw [← Finset.sum_mul, mul_comm]
    rfl
  have hAeq : (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N)
      = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * (∑ i ∈ Finset.range N, w i * min (b m i) 1))
        / Wsum w N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    show (1 / 2 : ℝ) ^ m * ((∑ i ∈ Finset.range N, w i * min (b m i) 1) / Wsum w N)
        = (1 / 2 : ℝ) ^ m * (∑ i ∈ Finset.range N, w i * min (b m i) 1) / Wsum w N
    rw [mul_div_assoc]
  have hlhs : wavg w (combiner b) N
      = (∑ i ∈ Finset.range N, w i * combiner b i) / Wsum w N := rfl
  have hdecomp : wavg w (combiner b) N
      ≤ (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m * wavg w (fun n => min (b m n) 1) N)
        + 2 * (1 / 2 : ℝ) ^ M := by
    rw [hlhs, hAeq, div_le_iff₀ hWpos, add_mul, div_mul_cancel₀ _ (ne_of_gt hWpos)]
    exact hnum
  linarith [hdecomp, hfinlt, hM]

/-- **Countable Diagonal Universal Descent Theorem**.

For nonnegative weights `w` with `Wsum w → ∞` and a **countable** family of
nonnegative defects `b : ℕ → ℕ → ℝ` (each `b m` with vanishing weighted
average), there is a SINGLE set `S` of weighted density `1` along which
`b m n → 0` **simultaneously for every `m`**.  Closes the countable half of
the universal-subsequence dichotomy of `1905.06563`; Sarnak and Chowla
themselves stay OPEN. -/
theorem countable_diagonal_universal_descent
    (hw : ∀ n, 0 ≤ w n) (hb : ∀ m n, 0 ≤ b m n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : ∀ m, Tendsto (wavg w (b m)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (weightedDensity w S) atTop (𝓝 1)
      ∧ ∀ m : ℕ, Tendsto (b m) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  obtain ⟨S, hS1, hS2⟩ :=
    logarithmic_to_cesaro_descent hw (combiner_nonneg hb) hWtop
      (combiner_wavg_tendsto_zero hw hb hWtop havg)
  refine ⟨S, hS1, ?_⟩
  intro m
  apply tendsto_inf_principal_nhds0_of_forall (fun n => hb m n)
  intro ε hε
  set ε' := min ε 1 with hε'def
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le1 : ε' ≤ 1 := min_le_right _ _
  have hε'leε : ε' ≤ ε := min_le_left _ _
  obtain ⟨K, hK⟩ := hS2 ((1 / 2 : ℝ) ^ m * ε') (by positivity)
  refine ⟨K, fun n hn hnS => ?_⟩
  have hcn : combiner b n < (1 / 2 : ℝ) ^ m * ε' := hK n hn hnS
  have hterm : (1 / 2 : ℝ) ^ m * min (b m n) 1 ≤ combiner b n := term_le_combiner hb m n
  have hlt : (1 / 2 : ℝ) ^ m * min (b m n) 1 < (1 / 2 : ℝ) ^ m * ε' := lt_of_le_of_lt hterm hcn
  have hmin_lt : min (b m n) 1 < ε' := lt_of_mul_lt_mul_left hlt (by positivity)
  have hbn_lt1 : b m n < 1 := by
    by_contra h
    push_neg at h
    rw [min_eq_right h] at hmin_lt
    linarith [hε'le1]
  rw [min_eq_left (le_of_lt hbn_lt1)] at hmin_lt
  exact lt_of_lt_of_le hmin_lt hε'leε

end Diagonal

section Obstruction

/-- The canonical logarithmic weight `w n = 1/(n+1)`. -/
noncomputable def wlog : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)

lemma wlog_nonneg : ∀ n, 0 ≤ wlog n := fun n => by unfold wlog; positivity

lemma wlog_Wtop : Tendsto (Wsum wlog) atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have heq : (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) = Wsum wlog := by
    funext N; rfl
  rwa [heq] at h

/-- **Moving-spike obstruction core** (weight-free, always true).  If `T ⊆ S`
and `T` is infinite, the indicator of `T` does NOT tend to `0` along
`atTop ⊓ 𝓟 S` (it keeps hitting `1` on `S`). -/
theorem spike_not_tendsto_of_infinite {S T : Set ℕ} (hTS : T ⊆ S) (hT : T.Infinite) :
    ¬ Tendsto (Set.indicator T (fun _ => (1 : ℝ))) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  intro h
  rw [Metric.tendsto_nhds] at h
  have hev := h 1 (by norm_num)
  rw [eventually_inf_principal, eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  obtain ⟨t, htT, htK⟩ := hT.exists_notMem_finset (Finset.range K)
  have hKt : K ≤ t := by rw [Finset.mem_range, not_lt] at htK; exact htK
  have hdist := hK t hKt (hTS htT)
  rw [Set.indicator_of_mem htT, Real.dist_eq, sub_zero] at hdist
  norm_num at hdist

/-- **Moving rare spikes defeat any fixed infinite set** (logarithmic weight).
For any infinite `S` there is a binary defect `b ∈ {0,1}` with
`wavg wlog b → 0` (weighted density `0`) that nevertheless does not tend to
`0` along `atTop ⊓ 𝓟 S`.  Exact `d_w = 0` counterexample to universality. -/
theorem exists_sparse_spike_log {S : Set ℕ} (hS : S.Infinite) :
    ∃ b : ℕ → ℝ,
      (∀ n, b n = 0 ∨ b n = 1)
      ∧ Tendsto (wavg wlog b) atTop (𝓝 0)
      ∧ ¬ Tendsto b (atTop ⊓ 𝓟 S) (𝓝 0) := by
  classical
  set p : ℕ → Prop := fun n => n ∈ S with hp
  have hpinf : (Set.ofPred p).Infinite := by
    have he : Set.ofPred p = S := by ext x; simp [hp]
    rwa [he]
  set t : ℕ → ℕ := fun k => Nat.nth p (2 ^ k) with htdef
  have hmem : ∀ k, t k ∈ S := fun k => Nat.nth_mem_of_infinite hpinf (2 ^ k)
  have hpow_sm : StrictMono (fun k => 2 ^ k) := fun a c h => Nat.pow_lt_pow_right (by norm_num) h
  have hsm : StrictMono t := (Nat.nth_strictMono hpinf).comp hpow_sm
  have hge : ∀ k, 2 ^ k ≤ t k := fun k => (Nat.nth_strictMono hpinf).le_apply
  set T : Set ℕ := Set.range t with hTdef
  have hTS : T ⊆ S := by rintro x ⟨k, rfl⟩; exact hmem k
  have hTinf : T.Infinite := Set.infinite_range_of_injective hsm.injective
  refine ⟨Set.indicator T (fun _ => (1 : ℝ)), ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ T
    · right; rw [Set.indicator_of_mem hn]
    · left; rw [Set.indicator_of_notMem hn]
  · have hWtop := wlog_Wtop
    have hk_le : ∀ k, k ≤ t k := fun k => le_trans (le_of_lt Nat.lt_two_pow_self) (hge k)
    have hnum_bound : ∀ N,
        (∑ i ∈ Finset.range N, wlog i * Set.indicator T (fun _ => (1 : ℝ)) i) ≤ 2 := by
      intro N
      have hrw : (∑ i ∈ Finset.range N, wlog i * Set.indicator T (fun _ => (1 : ℝ)) i)
          = ∑ i ∈ (Finset.range N).filter (· ∈ T), wlog i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i ∈ T
        · rw [Set.indicator_of_mem hi, if_pos hi]; ring
        · rw [Set.indicator_of_notMem hi, if_neg hi]; ring
      rw [hrw]
      have hsub : (Finset.range N).filter (· ∈ T) ⊆ Finset.image t (Finset.range N) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hiN, k, hk⟩ := hi
        rw [Finset.mem_range] at hiN
        rw [Finset.mem_image]
        refine ⟨k, ?_, hk⟩
        rw [Finset.mem_range]
        have hki : k ≤ i := by rw [← hk]; exact hk_le k
        omega
      calc (∑ i ∈ (Finset.range N).filter (· ∈ T), wlog i)
          ≤ ∑ i ∈ Finset.image t (Finset.range N), wlog i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wlog_nonneg i)
        _ = ∑ k ∈ Finset.range N, wlog (t k) :=
            Finset.sum_image (fun x _ y _ hxy => hsm.injective hxy)
        _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            rw [wlog, div_pow, one_pow]
            apply one_div_le_one_div_of_le (by positivity)
            have hcast : (2 : ℝ) ^ k ≤ (t k : ℝ) := by
              have := hge k
              calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
                _ ≤ (t k : ℝ) := by exact_mod_cast this
            linarith
        _ ≤ 2 := by
            have hgsum : Summable (fun k => (1 / 2 : ℝ) ^ k) :=
              summable_geometric_of_lt_one (by norm_num) (by norm_num)
            have hsplit := Summable.sum_add_tsum_nat_add N hgsum
            have htail : 0 ≤ ∑' k, (1 / 2 : ℝ) ^ (k + N) := tsum_nonneg (fun k => by positivity)
            have hval : (∑' k, (1 / 2 : ℝ) ^ k) = 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
            linarith [hsplit, htail, hval]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun N => 2 / Wsum wlog N) atTop (𝓝 0) from
        Tendsto.div_atTop tendsto_const_nhds hWtop)
      (Filter.Eventually.of_forall (fun N =>
        div_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg (wlog_nonneg i)
            (Set.indicator_nonneg (fun _ _ => by norm_num) i))
          (Wsum_nonneg wlog_nonneg N)))
      (Filter.Eventually.of_forall (fun N => ?_))
    show (∑ i ∈ Finset.range N, wlog i * Set.indicator T (fun _ => (1 : ℝ)) i) / Wsum wlog N
        ≤ 2 / Wsum wlog N
    exact div_le_div_of_nonneg_right (hnum_bound N) (Wsum_nonneg wlog_nonneg N)
  · exact spike_not_tendsto_of_infinite hTS hTinf

/-- **No fixed set of density `1` is universal** for the continuum family of
moving spikes (logarithmic weight).  Even though every binary defect below
has vanishing weighted average (the `d_w = 0` condition), no single infinite
set `S` makes them all converge: `d_w`-separability alone cannot yield a
universal subsequence.  (A density-`1` set is in particular infinite, so this
rules out any density-`1` universal set.) -/
theorem no_universal_set_for_all_spikes :
    ¬ ∃ S : Set ℕ, S.Infinite ∧
        ∀ b : ℕ → ℝ, (∀ n, b n = 0 ∨ b n = 1) → Tendsto (wavg wlog b) atTop (𝓝 0) →
          Tendsto b (atTop ⊓ 𝓟 S) (𝓝 0) := by
  rintro ⟨S, hSinf, hUniv⟩
  obtain ⟨b, hbin, hbavg, hbfail⟩ := exists_sparse_spike_log hSinf
  exact hbfail (hUniv b hbin hbavg)

end Obstruction

-- Axiom audit for the trio (expect: propext, Classical.choice, Quot.sound only).
#print axioms countable_diagonal_universal_descent
#print axioms exists_sparse_spike_log
#print axioms no_universal_set_for_all_spikes

end OperatorTheoryNotes.ComplexityDichotomyDescent
