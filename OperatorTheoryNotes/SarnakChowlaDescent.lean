import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open scoped BigOperators Topology Classical
open Filter Finset

namespace OperatorTheoryNotes.SarnakChowla

/-!
# A weighted-density Koopman–von Neumann lemma (`0 sorry`)

(ergodic theory and analytic number theory,
arXiv `1710.07049` (Lecture Notes in Math., Springer, 2018, 237–247), `1905.06563`,
`2006.09958` (J. Mod. Dyn. 17 (2021))).

This module formalizes the **clean functional-analytic kernel** of the
Gomilko–Kwietniak–Lemańczyk program and of the argument of T. Tao (*Equivalence of the
logarithmically averaged Chowla and Sarnak conjectures*, in: Number Theory — Diophantine
Problems, Uniform Distribution and Applications, Springer 2017, 391–421,
doi:10.1007/978-3-319-55357-3_21)
(the "Banach" theorem of `1905.06563`, "Functional formulation of Tao's
result"): *from the convergence of weighted (logarithmic / harmonic)
averages one extracts a full-density subsequence on which the underlying
"defect" vanishes.*

The number theory — Sarnak's conjecture, Chowla's conjecture, their
logarithmic equivalence (Tao), Furstenberg systems, the MRT class — is
**NOT** formalized here, and in particular Sarnak and Chowla remain the
famous OPEN problems they are.  What *is* genuinely closed, and is proved
below with `0 sorry` and only the standard axioms, is the abstract
measure- and density-theoretic mechanism that the whole ergodic argument
rests on, stripped of its dynamical dressing:

* `second_moment` in the paper is a nonnegative scalar sequence
  `b : ℕ → ℝ`, `b n = φ(‖(1/n)∑ Sₙf‖)` (so `b ≥ 0`);
* "logarithmic average → 0" is `Tendsto (weighted average of b) → 0`
  for nonnegative weights `w` with `∑_{i<N} w i → ∞`
  (the logarithmic case is `w n = 1/(n+1)`);
* the conclusion `(property)`+`(lio1A)` of the Banach theorem is exactly:
  there is a set `S` of **full weighted density** along which `b n → 0`.

## Main results

* `markov_badset_density_tendsto_zero` — the quantitative Markov / second-
  moment density bound: for every threshold `t > 0` the weighted density
  of `{ n : t ≤ b n }` tends to `0`
  (`density ≤ (1/t) · weighted-average`).  This is the finite/quantitative
  heart and the source of the explicit density estimate used in the
  numerical experiments.

* `logarithmic_to_cesaro_descent` — **weighted-density Koopman–von Neumann lemma** (the
  declaration name is historical: the conclusion concerns a set of full weighted density, and no
  passage to Cesàro averages is made; such a passage is false in general, see
  `FixedSystemCesaroTransfer.cesaro_blockends_not_convergent`).  For
  nonnegative weights `w` and a nonnegative sequence `b` whose weighted
  averages tend to `0`, there exists a set `S ⊆ ℕ` of weighted density `1`
  such that `b n → 0` along `S`.  Specializing `w n = 1/(n+1)` gives Tao's
  "full logarithmic density" subsequence.

No claim is made that Sarnak ⇒ Chowla, or that either conjecture is
resolved: those stay open.  The extraction below is the general mechanism
that converts *their logarithmic hypotheses* into *density-1 statements*.
-/

/-- Partial sums of the (nonnegative) weights; `Wsum w N = ∑_{i<N} w i`.
For the logarithmic case `w n = 1/(n+1)` this is the harmonic number. -/
noncomputable def Wsum (w : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, w i

/-- Weighted average of `b` with weights `w`: `(∑_{i<N} w i · b i)/Wsum w N`.
The logarithmic average of `b` is `wavg (fun n => 1/(n+1)) b`. -/
noncomputable def wavg (w b : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, w i * b i) / Wsum w N

section Descent

variable {w b : ℕ → ℝ}

lemma Wsum_nonneg (hw : ∀ n, 0 ≤ w n) (N : ℕ) : 0 ≤ Wsum w N :=
  Finset.sum_nonneg fun i _ => hw i

lemma Wsum_mono (hw : ∀ n, 0 ≤ w n) {m n : ℕ} (hmn : m ≤ n) :
    Wsum w m ≤ Wsum w n := by
  unfold Wsum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun i _ _ => hw i)
  exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hmn)

/-- **Markov / second-moment density bound.**  If the weighted averages of
a nonnegative `b` tend to `0`, then for every threshold `t > 0` the
weighted density of `{ i : t ≤ b i }` tends to `0`.  Quantitatively the
density is `≤ (1/t)·(weighted average)`. -/
theorem markov_badset_density_tendsto_zero
    (hw : ∀ n, 0 ≤ w n) (hb : ∀ n, 0 ≤ b n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : Tendsto (wavg w b) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun N => (∑ i ∈ (Finset.range N).filter (fun i => t ≤ b i), w i) / Wsum w N)
      atTop (𝓝 0) := by
  -- key pointwise bound:  t · (bad mass) ≤ ∑ w i b i
  have key : ∀ N,
      t * (∑ i ∈ (Finset.range N).filter (fun i => t ≤ b i), w i)
        ≤ ∑ i ∈ Finset.range N, w i * b i := by
    intro N
    have h1 : t * (∑ i ∈ (Finset.range N).filter (fun i => t ≤ b i), w i)
        = ∑ i ∈ (Finset.range N).filter (fun i => t ≤ b i), t * w i := by
      rw [Finset.mul_sum]
    rw [h1]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i => t ≤ b i) (Finset.range N))
      (fun i _ _ => mul_nonneg (hw i) (hb i)))
    apply Finset.sum_le_sum
    intro i hi
    have hti : t ≤ b i := (Finset.mem_filter.1 hi).2
    have : t * w i ≤ b i * w i := mul_le_mul_of_nonneg_right hti (hw i)
    rwa [mul_comm (b i) (w i)] at this
  -- eventually W N > 0
  have hWpos : ∀ᶠ N in atTop, (0:ℝ) < Wsum w N := by
    have := hWtop.eventually_gt_atTop 0
    simpa using this
  -- upper bound function (1/t)·wavg → 0
  have hupper : Tendsto (fun N => (1/t) * wavg w b N) atTop (𝓝 0) := by
    have : Tendsto (fun N => (1/t) * wavg w b N) atTop (𝓝 ((1/t) * 0)) :=
      havg.const_mul _
    simpa using this
  -- squeeze between 0 and (1/t)·wavg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · -- 0 ≤ bad density
    filter_upwards [hWpos] with N hN
    apply div_nonneg _ (le_of_lt hN)
    exact Finset.sum_nonneg fun i _ => hw i
  · -- bad density ≤ (1/t)·wavg
    filter_upwards [hWpos] with N hN
    have hW0 : Wsum w N ≠ 0 := ne_of_gt hN
    have hA : (∑ i ∈ (Finset.range N).filter (fun i => t ≤ b i), w i)
        ≤ 1 / t * (∑ i ∈ Finset.range N, w i * b i) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ht, mul_comm]
      exact key N
    unfold wavg
    rw [div_le_iff₀ hN, mul_assoc, div_mul_cancel₀ _ hW0]
    exact hA

end Descent

/-- Finite geometric tail: `∑_{j ∈ [k,N)} (1/2)^{j+1} ≤ (1/2)^k`. -/
lemma geom_tail_le (k N : ℕ) :
    ∑ j ∈ Finset.Ico k N, (1/2 : ℝ) ^ (j + 1) ≤ (1/2) ^ k := by
  rcases Nat.lt_or_ge N k with hkN | hkN
  · -- N < k, empty range
    rw [Finset.Ico_eq_empty (by omega)]
    simp
  · -- k ≤ N, exact telescoping value (1/2)^k - (1/2)^N
    have tele : ∀ M : ℕ, k ≤ M →
        ∑ j ∈ Finset.Ico k M, (1/2 : ℝ) ^ (j + 1) = (1/2) ^ k - (1/2) ^ M := by
      intro M
      induction M with
      | zero => intro hM; obtain rfl := Nat.le_zero.1 hM; simp
      | succ p ih =>
        intro hM
        rcases Nat.lt_or_ge k (p + 1) with hk | hk
        · have hkp : k ≤ p := Nat.lt_succ_iff.1 hk
          rw [Finset.sum_Ico_succ_top hkp, ih hkp]
          ring
        · have hkeq : k = p + 1 := le_antisymm hM hk
          subst hkeq; simp
    rw [tele N hkN]
    have : (0:ℝ) ≤ (1/2) ^ N := by positivity
    linarith

section MainDescent

variable {w b : ℕ → ℝ}

/-- **Weighted-density Koopman–von Neumann lemma** (cf. Koopman–von Neumann, Proc. Natl. Acad.
Sci. USA 18 (1932) 255–263).

Let `w ≥ 0` be weights whose partial sums `Wsum w` tend to `+∞`
(logarithmic case: `w n = 1/(n+1)`, `Wsum w N ≈ log N`), and let `b ≥ 0`
be the (scalar) "second-moment defect".  If the weighted averages of `b`
tend to `0` (the *logarithmic* hypothesis, e.g. logarithmic Chowla /
logarithmic Mobius orthogonality), then there is a set `S ⊆ ℕ` of
**full weighted density** (`density 1`) along which `b n → 0` (a
density-1 conclusion, not a statement about Cesàro averages).

This is the density-extraction step of Tao's argument (Tao 2017; cf. 1905.06563, "Functional formulation
of Tao's result", eq. (property)+(lio1A)) with the dynamics erased.  It
does **not** prove Sarnak ⇒ Chowla and does not resolve either conjecture;
it is the clean functional-analytic kernel that turns their logarithmic
hypotheses into density-1 statements. -/
theorem logarithmic_to_cesaro_descent
    (hw : ∀ n, 0 ≤ w n) (hb : ∀ n, 0 ≤ b n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : Tendsto (wavg w b) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N => (∑ i ∈ (Finset.range N).filter (· ∈ S), w i) / Wsum w N)
        atTop (𝓝 1)
      ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → n ∈ S → b n < ε := by
  classical
  -- for each j, the bad set {1/(j+1) ≤ b} has weighted density → 0
  have hdens : ∀ j : ℕ, Tendsto
      (fun N => (∑ i ∈ (Finset.range N).filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i)
        / Wsum w N) atTop (𝓝 0) := fun j =>
    markov_badset_density_tendsto_zero hw hb hWtop havg (by positivity)
  -- choose `M j` so that for `N ≥ M j` the j-th bad density is `< (1/2)^(j+1)`
  have hMexists : ∀ j : ℕ, ∃ M : ℕ, ∀ N, M ≤ N →
      (∑ i ∈ (Finset.range N).filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) / Wsum w N
        < (1/2 : ℝ)^(j+1) := by
    intro j
    have hpos : (0:ℝ) < (1/2 : ℝ)^(j+1) := by positivity
    have hev : ∀ᶠ N in atTop,
        (∑ i ∈ (Finset.range N).filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) / Wsum w N
          < (1/2 : ℝ)^(j+1) := by
      have := (hdens j).eventually_mem (Iio_mem_nhds hpos)
      simpa only [Set.mem_Iio] using this
    rw [eventually_atTop] at hev
    exact hev
  choose M hM using hMexists
  -- boundary sequence:  bd 0 = M 0,  bd (j+1) = max (bd j + 1) (M (j+1))
  set bd : ℕ → ℕ := fun j => Nat.rec (M 0) (fun j' prev => max (prev + 1) (M (j'+1))) j
    with hbd
  have bd0 : bd 0 = M 0 := rfl
  have bdS : ∀ j, bd (j+1) = max (bd j + 1) (M (j+1)) := fun _ => rfl
  have bd_mono : StrictMono bd := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [bdS]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have bd_ge_M : ∀ j, M j ≤ bd j := by
    intro j; cases j with
    | zero => rw [bd0]
    | succ j' => rw [bdS]; exact le_max_right _ _
  have bd_ge_self : ∀ j, j ≤ bd j := by
    intro j; induction j with
    | zero => exact Nat.zero_le _
    | succ p ih =>
      rw [bdS]
      have h1 : bd p + 1 ≤ max (bd p + 1) (M (p+1)) := le_max_left _ _
      omega
  -- property (P'):  for all `N ≥ bd j`, j-th bad density < (1/2)^(j+1)
  have hP : ∀ j N, bd j ≤ N →
      (∑ i ∈ (Finset.range N).filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) / Wsum w N
        < (1/2 : ℝ)^(j+1) := fun j N hN => hM j N (le_trans (bd_ge_M j) hN)
  -- block index
  set blk : ℕ → ℕ := fun n => Nat.findGreatest (fun j => bd j ≤ n) n with hblk
  have blk_le : ∀ n, blk n ≤ n := fun n => Nat.findGreatest_le n
  have blk_spec : ∀ n, bd 0 ≤ n → bd (blk n) ≤ n := fun n h =>
    Nat.findGreatest_spec (P := fun j => bd j ≤ n) (Nat.zero_le n) h
  have blk_ge : ∀ J i, bd J ≤ i → J ≤ blk i := fun J i hJi =>
    Nat.le_findGreatest (le_trans (bd_ge_self J) hJi) hJi
  have blk_lt : ∀ n, n < bd (blk n + 1) := by
    intro n
    rcases Nat.lt_or_ge (blk n + 1) (n + 1) with h | h
    · have hle : blk n + 1 ≤ n := Nat.lt_succ_iff.1 h
      have hng := Nat.findGreatest_is_greatest (P := fun j => bd j ≤ n)
        (Nat.lt_succ_self (blk n)) hle
      exact not_le.1 hng
    · have hn : n ≤ blk n := Nat.lt_succ_iff.1 h
      have heq : blk n = n := le_antisymm (blk_le n) hn
      rw [heq]
      exact lt_of_lt_of_le (Nat.lt_succ_self n) (bd_ge_self (n+1))
  have blk_lt_imp : ∀ i k, blk i < k → i < bd k := by
    intro i k hik
    calc i < bd (blk i + 1) := blk_lt i
      _ ≤ bd k := bd_mono.monotone (show blk i + 1 ≤ k by omega)
  -- the "bad" predicate and the target set S
  set inB : ℕ → Prop := fun n => bd 0 ≤ n ∧ (1:ℝ)/(blk n + 1) ≤ b n with hinB
  refine ⟨{n | ¬ inB n}, ?_, ?_⟩
  · -- density of S tends to 1, via density of B tends to 0
    -- first: density of B → 0
    have hdensB : Tendsto
        (fun N => (∑ i ∈ (Finset.range N).filter inB, w i) / Wsum w N) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (1/2 : ℝ)^k < ε/2 :=
        exists_pow_lt_of_lt_one (by positivity) (by norm_num)
      -- eventually:  Wsum w (bd k) / Wsum w N < ε/2  and  0 < Wsum w N
      have hconst : Tendsto (fun N => Wsum w (bd k) / Wsum w N) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds hWtop
      have hev : ∀ᶠ N in atTop,
          Wsum w (bd k) / Wsum w N < ε/2 ∧ 0 < Wsum w N := by
        have e1 : ∀ᶠ N in atTop, Wsum w (bd k) / Wsum w N < ε/2 := by
          have := hconst.eventually_mem (Iio_mem_nhds (show (0:ℝ) < ε/2 by positivity))
          simpa only [Set.mem_Iio] using this
        have e2 : ∀ᶠ N in atTop, 0 < Wsum w N := hWtop.eventually_gt_atTop 0
        filter_upwards [e1, e2] with N h1 h2 using ⟨h1, h2⟩
      rw [eventually_atTop] at hev
      obtain ⟨N0, hN0⟩ := hev
      refine ⟨N0, fun N hN => ?_⟩
      obtain ⟨hlt, hWpos⟩ := hN0 N hN
      -- the block set used for the "high" part
      set s : Finset ℕ := ((Finset.range N).filter inB).filter (fun i => ¬ blk i < k)
        with hsdef
      set t : Finset ℕ := (Finset.range N).filter (fun j => k ≤ j) with htdef
      -- inner bound per block j ∈ t
      have inner_bound : ∀ j ∈ t,
          (∑ i ∈ s.filter (fun i => blk i = j), w i) ≤ (1/2 : ℝ)^(j+1) * Wsum w N := by
        intro j hj
        set N' : ℕ := min (bd (j+1)) N with hN'def
        have hN'leN : N' ≤ N := min_le_right _ _
        -- membership facts for every `i` in the fiber over block `j`
        have hfiber_mem : ∀ i ∈ s.filter (fun i => blk i = j),
            i < N' ∧ (1:ℝ)/(j+1) ≤ b i ∧ bd j ≤ i := by
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨hi_s, hblkj⟩ := hi
          rw [hsdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi_s
          obtain ⟨⟨hiN, hiB⟩, _⟩ := hi_s
          have hiB' := hiB; rw [hinB] at hiB'
          obtain ⟨hib0, hibb⟩ := hiB'
          refine ⟨lt_min (by rw [← hblkj]; exact blk_lt i) hiN,
                  by rw [← hblkj]; exact hibb, ?_⟩
          have hbs := blk_spec i hib0
          rw [hblkj] at hbs; exact hbs
        rcases Nat.lt_or_ge N' (bd j) with hcase | hcase
        · -- N' < bd j ⇒ the fiber is EMPTY ⇒ the inner sum is 0
          have hempty : s.filter (fun i => blk i = j) = ∅ := by
            apply Finset.filter_false_of_mem
            intro i hiS hblkj
            have hmem : i ∈ s.filter (fun i => blk i = j) :=
              Finset.mem_filter.2 ⟨hiS, hblkj⟩
            obtain ⟨hiN', _, hbdji⟩ := hfiber_mem i hmem
            omega
          rw [hempty, Finset.sum_empty]
          exact mul_nonneg (by positivity) (Wsum_nonneg hw N)
        · -- bd j ≤ N' ⇒ apply the Markov property (P')
          have hsub : s.filter (fun i => blk i = j)
              ⊆ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i) := by
            intro i hi
            obtain ⟨hiN', hibb, _⟩ := hfiber_mem i hi
            rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hiN', hibb⟩
          have hmass : (∑ i ∈ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i)
              ≤ (1/2 : ℝ)^(j+1) * Wsum w N' := by
            rcases eq_or_lt_of_le (Wsum_nonneg hw N') with hz | hz
            · have hle : (∑ i ∈ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i)
                  ≤ Wsum w N' := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset _ _) (fun i _ _ => hw i)
              have hge : 0 ≤ (∑ i ∈ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) :=
                Finset.sum_nonneg fun i _ => hw i
              have hmz : (∑ i ∈ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) = 0 := by
                rw [← hz] at hle; linarith
              rw [hmz, ← hz]; simp
            · have hdiv := hP j N' hcase
              rw [div_lt_iff₀ hz] at hdiv
              linarith
          calc (∑ i ∈ s.filter (fun i => blk i = j), w i)
              ≤ (∑ i ∈ (Finset.range N').filter (fun i => (1:ℝ)/(j+1) ≤ b i), w i) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
            _ ≤ (1/2 : ℝ)^(j+1) * Wsum w N' := hmass
            _ ≤ (1/2 : ℝ)^(j+1) * Wsum w N :=
                mul_le_mul_of_nonneg_left (Wsum_mono hw hN'leN) (by positivity)
      -- "high" part ≤ Wsum N * (1/2)^k
      have hmaps : ∀ i ∈ s, blk i ∈ t := by
        intro i hi
        rw [hsdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨⟨hiN, _⟩, hblk_ge⟩ := hi
        rw [htdef, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (blk_le i) hiN, not_lt.1 hblk_ge⟩
      have hfiber : (∑ j ∈ t, ∑ i ∈ s.filter (fun i => blk i = j), w i)
          = ∑ i ∈ s, w i := Finset.sum_fiberwise_of_maps_to hmaps w
      have hhigh : (∑ i ∈ s, w i) ≤ Wsum w N * (1/2 : ℝ)^k := by
        rw [← hfiber]
        have h1 : (∑ j ∈ t, ∑ i ∈ s.filter (fun i => blk i = j), w i)
            ≤ ∑ j ∈ t, (1/2 : ℝ)^(j+1) * Wsum w N :=
          Finset.sum_le_sum inner_bound
        have h2 : (∑ j ∈ t, (1/2 : ℝ)^(j+1) * Wsum w N)
            = Wsum w N * ∑ j ∈ t, (1/2 : ℝ)^(j+1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have ht_eq : t = Finset.Ico k N := by
          rw [htdef]; ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          tauto
        have h3 : (∑ j ∈ t, (1/2 : ℝ)^(j+1)) ≤ (1/2 : ℝ)^k := by
          rw [ht_eq]; exact geom_tail_le k N
        calc (∑ j ∈ t, ∑ i ∈ s.filter (fun i => blk i = j), w i)
            ≤ Wsum w N * ∑ j ∈ t, (1/2 : ℝ)^(j+1) := by rw [← h2]; exact h1
          _ ≤ Wsum w N * (1/2 : ℝ)^k := by
              apply mul_le_mul_of_nonneg_left h3 (Wsum_nonneg hw N)
      -- "low" part ≤ Wsum (bd k)
      have hlow : (∑ i ∈ ((Finset.range N).filter inB).filter (fun i => blk i < k), w i)
          ≤ Wsum w (bd k) := by
        have hsubset : ((Finset.range N).filter inB).filter (fun i => blk i < k)
            ⊆ Finset.range (bd k) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨_, hblk⟩ := hi
          exact Finset.mem_range.2 (blk_lt_imp i k hblk)
        calc (∑ i ∈ ((Finset.range N).filter inB).filter (fun i => blk i < k), w i)
            ≤ ∑ i ∈ Finset.range (bd k), w i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => hw i)
          _ = Wsum w (bd k) := rfl
      -- assemble:  B-mass ≤ Wsum (bd k) + Wsum N * (1/2)^k
      have hmain : (∑ i ∈ (Finset.range N).filter inB, w i)
          ≤ Wsum w (bd k) + Wsum w N * (1/2 : ℝ)^k := by
        have hsplit := Finset.sum_filter_add_sum_filter_not
          ((Finset.range N).filter inB) (fun i => blk i < k) w
        rw [← hsplit]
        have hhigh' : (∑ i ∈ ((Finset.range N).filter inB).filter (fun i => ¬ blk i < k), w i)
            ≤ Wsum w N * (1/2 : ℝ)^k := by rw [← hsdef]; exact hhigh
        linarith [hlow, hhigh']
      -- conclude the ε-bound on the density of B at scale N
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hw i) hWpos.le),
        div_lt_iff₀ hWpos]
      have hCk : Wsum w (bd k) < (ε/2) * Wsum w N := (div_lt_iff₀ hWpos).1 hlt
      have hpowk : Wsum w N * (1/2 : ℝ)^k < Wsum w N * (ε/2) :=
        mul_lt_mul_of_pos_left hk hWpos
      calc (∑ i ∈ (Finset.range N).filter inB, w i)
          ≤ Wsum w (bd k) + Wsum w N * (1/2 : ℝ)^k := hmain
        _ < (ε/2) * Wsum w N + Wsum w N * (ε/2) := by linarith
        _ = ε * Wsum w N := by ring
    -- turn density(B) → 0 into density(S) → 1
    have hlimit : Tendsto
        (fun N => 1 - (∑ i ∈ (Finset.range N).filter inB, w i) / Wsum w N)
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdensB
    rw [sub_zero] at hlimit
    refine hlimit.congr' ?_
    filter_upwards [hWtop.eventually_gt_atTop 0] with N hN
    have hW0 : Wsum w N ≠ 0 := ne_of_gt hN
    have hWdef : (∑ i ∈ Finset.range N, w i) = Wsum w N := rfl
    -- reduce to a pointwise identity, robust to the `Decidable` instance used
    rw [eq_comm, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hW0]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← hWdef]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : inB i <;> simp [h]
  · -- b n → 0 along S
    intro ε hε
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (1:ℝ)/(J+1) < ε := by
      obtain ⟨J, hJgt⟩ := exists_nat_gt (1/ε)
      refine ⟨J, ?_⟩
      have hJ1 : (0:ℝ) < (J:ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hJ1]
      have h2 : (1:ℝ) < (J:ℝ) * ε := by
        rw [div_lt_iff₀ hε] at hJgt; linarith
      nlinarith [h2, hε]
    refine ⟨bd J, fun n hn hnS => ?_⟩
    have hbdJn : bd J ≤ n := hn
    have hb0n : bd 0 ≤ n := le_trans (bd_mono.monotone (Nat.zero_le J)) hbdJn
    have hJblk : J ≤ blk n := blk_ge J n hbdJn
    have hnotB : ¬ ((1:ℝ)/(blk n + 1) ≤ b n) := by
      intro hcon
      exact hnS ⟨hb0n, hcon⟩
    have hlt : b n < (1:ℝ)/(blk n + 1) := not_le.1 hnotB
    have hmono : (1:ℝ)/(blk n + 1) ≤ 1/(J + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (J:ℝ) + 1 ≤ (blk n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hJblk 1
      exact this
    linarith

end MainDescent

section BanachOrbit

/-!
## Banach-space orbit corollary

The descent lemma `logarithmic_to_cesaro_descent` is stated for a scalar
nonnegative defect `b : ℕ → ℝ`.  In the Gomilko–Kwietniak–Lemańczyk / Tao
setting that defect is the *norm* `b n = ‖Aₙ x‖` of the orbit of a vector
`x` under a sequence of bounded operators `Aₙ` on a Banach space `E`
(e.g. `Aₙ = (1/n)∑_{k<n} Sᵏ`, the Cesàro/ergodic averages).  Since
`‖·‖ ≥ 0` the scalar hypotheses are automatic, and the lemma yields a
weighted-density-`1` set `S` along which the orbit converges to `0` in the
norm of `E`.  These are genuine infinite-dimensional corollaries (`E` an
arbitrary normed space, `Aₙ` arbitrary bounded operators), obtained by
specializing the already-proved kernel; they do **NOT** prove Sarnak's or
Chowla's conjecture — those remain the famous OPEN problems.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Banach-space-valued descent.**  For a sequence `A : ℕ → E` in a normed
space whose weighted norm-averages tend to `0`, there is a set `S` of
weighted density `1` along which `A n → 0` in norm. -/
theorem banach_valued_logarithmic_to_cesaro_descent
    {w : ℕ → ℝ} (A : ℕ → E)
    (hw : ∀ n, 0 ≤ w n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : Tendsto (wavg w (fun n => ‖A n‖)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N => (∑ i ∈ (Finset.range N).filter (· ∈ S), w i) / Wsum w N)
        atTop (𝓝 1)
      ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → n ∈ S → ‖A n‖ < ε :=
  logarithmic_to_cesaro_descent hw (fun n => norm_nonneg (A n)) hWtop havg

/-- **Banach-space bounded-operator orbit descent** (`b n = ‖Aₙ x‖`).

Let `A : ℕ → E →L[ℝ] E` be a sequence of bounded operators on a normed
space `E`, and `x : E`.  If the weighted averages of the orbit norms
`‖Aₙ x‖` tend to `0`, then there is a set `S ⊆ ℕ` of weighted density `1`
along which the orbit converges to `0`: `‖Aₙ x‖ → 0` as `n → ∞` in `S`.
Specializing `w n = 1/(n+1)` gives Tao's full logarithmic-density
subsequence for a bounded-operator orbit on a Banach space.  Sarnak's and
Chowla's conjectures remain open; this is only the functional-analytic
descent kernel applied to an operator orbit. -/
theorem banach_orbit_logarithmic_to_cesaro_descent
    {w : ℕ → ℝ} (A : ℕ → E →L[ℝ] E) (x : E)
    (hw : ∀ n, 0 ≤ w n)
    (hWtop : Tendsto (Wsum w) atTop atTop)
    (havg : Tendsto (wavg w (fun n => ‖A n x‖)) atTop (𝓝 0)) :
    ∃ S : Set ℕ,
      Tendsto (fun N => (∑ i ∈ (Finset.range N).filter (· ∈ S), w i) / Wsum w N)
        atTop (𝓝 1)
      ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → n ∈ S → ‖A n x‖ < ε :=
  logarithmic_to_cesaro_descent hw (fun n => norm_nonneg (A n x)) hWtop havg

end BanachOrbit

end OperatorTheoryNotes.SarnakChowla
