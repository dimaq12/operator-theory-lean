import Mathlib

/-!
# Geometric means of sectoriality-preserving functions

Batty, Gomilko and Tomilov (Adv. Math. 308 (2017) 896–940; arXiv:1602.00494, Section on question (Q1)) consider, for a Banach
space `X`, the class `𝓕_X` of `𝓝𝓟₊`-functions `f` such that `f(A) ∈ Sect_X(ω)` whenever
`ω ∈ [0, π/2)` and `A ∈ Sect_X(ω)` has dense range. Their Proposition `fsubx` shows that `𝓕_X`
is closed under reciprocals, sums and compositions, and the subsequent remark asks whether the
geometric mean `(f g)^{1/2}` of `f, g ∈ 𝓕_X` is necessarily in `𝓕_X`.

This file formalizes the function-theoretic core of a negative answer for every Banach space
with a conditional basis (in particular for `ℓ²`):

* super-lacunary scales `S j = 2^(4^j)`, so `S (j+1) = S j ^ 4`;
* the complete Bernstein (Stieltjes-type) functions
  `f z = 1 + ∑ₘ S₂ₘ z / (z + S₂ₘ²)`, `h z = 1 + ∑ₘ S₂ₘ₊₁ z / (z + S₂ₘ₊₁²)`;
  both series converge locally uniformly on the right half-plane, `f` and `h` are holomorphic
  there, and both map each point `z` with `Re z > 0` into the closed sector of half-angle
  `|arg z|` (`fC_mem_sector`); hence `Re (f/h) > 0` and `ψ = (f/h)^{1/2}` is holomorphic on the
  right half-plane, has positive real part and is real and positive on `(0, ∞)`;
* the oscillation: `f/h → ∞` along `t = S(2n+2)²` and `f/h → 0` along `t = S(2n+1)²`, so the
  limit `ψ(∞)` does not exist in `[0, ∞]` (`psi_no_limit_at_top`);
* the two scalar steps of the proof of Proposition `limits` of the paper: the
  intermediate-value selection of a strictly increasing level sequence `tₙ → ∞` with
  `exp(-ψ(tₙ)) ∈ {2c₁, 2c₂}` prescribed by a sign pattern, and the identity
  `g(A) = (c₁ + c₂) I + (c₂ - c₁) B` on finite sums, which transfers unboundedness of the sign
  multiplier `B` to the diagonal multiplier `g(A)`.

Paper-level (not formalized here): `f, h ∈ 𝓒𝓑𝓕 ⊆ 𝓕_X` (Corollary `TCbf1` of the paper; for
our functions the Stieltjes measure is `∑ S_j δ_{S_j²}`), closure of `𝓕_X` under reciprocals
(Proposition `fsubx`), sectoriality of angle `0` of a diagonal operator with respect to a
Schauder basis (Haase, Lemma 9.1.2), identification of `exp(-ψ(A))` with the diagonal multiplier
of the values `exp(-ψ(tₙ))`, Proposition 2.5 of Batty–Haase–Mubeen (unbounded `exp(-ψ(A))`
excludes generation), and existence of a conditional basis of `ℓ²` (Babenko).
-/

namespace OperatorTheoryNotes.SectorialGeometricMeanCounterexample

open Filter Topology Finset

noncomputable section

/-! ## Super-lacunary scales -/

/-- The scales `S j = 2^(4^j)`. -/
def S (j : ℕ) : ℝ := (2 : ℝ) ^ (4 ^ j)

theorem S_succ (j : ℕ) : S (j + 1) = S j ^ 4 := by
  unfold S; rw [pow_succ, pow_mul]

theorem two_le_S (j : ℕ) : 2 ≤ S j := by
  unfold S
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (4 ^ j) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by norm_num))

theorem S_pos (j : ℕ) : 0 < S j := lt_of_lt_of_le two_pos (two_le_S j)

theorem two_mul_S_le (j : ℕ) : 2 * S j ≤ S (j + 1) := by
  rw [S_succ]
  have h := two_le_S j
  have h3 : (2 : ℝ) ^ 3 ≤ S j ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  nlinarith

theorem S_add_two (j : ℕ) : S (j + 2) = S j ^ 16 := by
  rw [S_succ, S_succ, ← pow_mul]

theorem S_ge_linear (j : ℕ) : 2 * (j : ℝ) + 2 ≤ S j := by
  induction j with
  | zero => simp [S]
  | succ n ih =>
    have := two_mul_S_le n
    have := two_le_S n
    push_cast; linarith

theorem tendsto_S_comp {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => S (p n)) atTop atTop := by
  have h1 : Tendsto (fun n => 2 * ((p n : ℕ) : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact (tendsto_natCast_atTop_atTop.comp hp).const_mul_atTop two_pos
  exact tendsto_atTop_mono (fun n => S_ge_linear (p n)) h1

/-! ## Doubling sequences and Stieltjes-type series on `[0, ∞)` -/

/-- A sequence with `1 ≤ σ 0` and `2 σ k ≤ σ (k+1)`. -/
structure Doubling (σ : ℕ → ℝ) : Prop where
  one_le : 1 ≤ σ 0
  double : ∀ k, 2 * σ k ≤ σ (k + 1)

namespace Doubling

variable {σ : ℕ → ℝ} (hσ : Doubling σ)
include hσ

theorem pow_mul_le (n k : ℕ) : 2 ^ k * σ n ≤ σ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hσ.double (n + k)
    rw [pow_succ, ← add_assoc]; nlinarith

theorem one_le_apply (k : ℕ) : 1 ≤ σ k := by
  have h := hσ.pow_mul_le 0 k
  rw [zero_add] at h
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [hσ.one_le]

theorem pos (k : ℕ) : 0 < σ k := lt_of_lt_of_le one_pos (hσ.one_le_apply k)

theorem sum_range_le (n : ℕ) : ∑ k ∈ range (n + 1), σ k ≤ 2 * σ n := by
  induction n with
  | zero => simp; linarith [hσ.pos 0]
  | succ n ih =>
    rw [sum_range_succ]; have := hσ.double n; linarith

end Doubling

/-- The Stieltjes-type term `c t / (t + c²)`. -/
def term (c t : ℝ) : ℝ := c * t / (t + c ^ 2)

theorem term_nonneg {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : 0 ≤ term c t := by
  unfold term; positivity

theorem term_le_div {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : term c t ≤ t / c := by
  unfold term
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [sq_nonneg c, mul_nonneg ht ht]

theorem term_le_self {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : term c t ≤ c := by
  unfold term
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_pos hc 3]

theorem term_sq {c : ℝ} (hc : 0 < c) : term c (c ^ 2) = c / 2 := by
  unfold term
  field_simp
  ring

/-- The series `1 + ∑ₖ σₖ t / (t + σₖ²)`. -/
def F (σ : ℕ → ℝ) (t : ℝ) : ℝ := 1 + ∑' k, term (σ k) t

theorem summable_term {σ : ℕ → ℝ} (hσ : Doubling σ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Summable fun k => term (σ (k + n)) t := by
  refine Summable.of_nonneg_of_le (fun k => term_nonneg (hσ.pos _) ht) (fun k => ?_)
    ((summable_geometric_two.mul_left (t / σ n)))
  calc term (σ (k + n)) t ≤ t / σ (k + n) := term_le_div (hσ.pos _) ht
    _ ≤ t / (2 ^ k * σ n) := by
        rw [add_comm k n]
        exact div_le_div_of_nonneg_left ht (by have := hσ.pos n; positivity) (hσ.pow_mul_le n k)
    _ = t / σ n * (1 / 2) ^ k := by
        have := (hσ.pos n).ne'; rw [one_div_pow]; field_simp

theorem tail_le {σ : ℕ → ℝ} (hσ : Doubling σ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑' k, term (σ (k + n)) t ≤ 2 * t / σ n := by
  calc ∑' k, term (σ (k + n)) t ≤ ∑' k, t / σ n * (1 / 2) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_term hσ ht n)
          (summable_geometric_two.mul_left _)
        calc term (σ (k + n)) t ≤ t / σ (k + n) := term_le_div (hσ.pos _) ht
          _ ≤ t / (2 ^ k * σ n) := by
              rw [add_comm k n]
              exact div_le_div_of_nonneg_left ht (by have := hσ.pos n; positivity)
                (hσ.pow_mul_le n k)
          _ = t / σ n * (1 / 2) ^ k := by
              have := (hσ.pos n).ne'; rw [one_div_pow]; field_simp
    _ = 2 * t / σ n := by
        rw [Summable.tsum_mul_left _ summable_geometric_two, tsum_geometric_two]; ring

theorem F_upper {σ : ℕ → ℝ} (hσ : Doubling σ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    F σ t ≤ 1 + 2 * σ n + 2 * t / σ (n + 1) := by
  unfold F
  have hs := summable_term hσ ht 0
  simp only [add_zero] at hs
  rw [← hs.sum_add_tsum_nat_add (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), term (σ k) t ≤ ∑ k ∈ range (n + 1), σ k :=
    sum_le_sum fun k _ => term_le_self (hσ.pos k) ht
  have h2 := tail_le hσ ht (n + 1)
  have h3 := hσ.sum_range_le n
  linarith

theorem F_lower {σ : ℕ → ℝ} (hσ : Doubling σ) (n : ℕ) : 1 + σ n / 2 ≤ F σ (σ n ^ 2) := by
  unfold F
  have ht : (0 : ℝ) ≤ σ n ^ 2 := sq_nonneg _
  have hs := summable_term hσ ht 0
  simp only [add_zero] at hs
  have := hs.le_tsum n (fun k _ => term_nonneg (hσ.pos k) ht)
  rw [term_sq (hσ.pos n)] at this
  linarith

theorem one_le_F {σ : ℕ → ℝ} (hσ : Doubling σ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ F σ t := by
  unfold F
  have := tsum_nonneg (fun k => term_nonneg (hσ.pos k) ht) (L := SummationFilter.unconditional ℕ)
  linarith

theorem continuousOn_F {σ : ℕ → ℝ} (hσ : Doubling σ) : ContinuousOn (F σ) (Set.Ici 0) := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  -- continuity on `[0, x + 1]`, a neighbourhood of `x` within `[0, ∞)`
  have hc : ContinuousOn (fun t => ∑' k, term (σ k) t) (Set.Icc 0 (x + 1)) := by
    refine continuousOn_tsum (u := fun k => (x + 1) * (1 / 2) ^ k) (fun k => ?_)
      (summable_geometric_two.mul_left _) (fun k t ht => ?_)
    · have hk := hσ.pos k
      unfold term
      refine ((continuous_const.mul continuous_id).continuousOn).div
        ((continuous_id.add continuous_const).continuousOn) (fun t ht => ?_)
      have ht0 : (0 : ℝ) ≤ t := ht.1
      exact ne_of_gt (show (0 : ℝ) < t + σ k ^ 2 by positivity)
    · have ht0 : 0 ≤ t := ht.1
      rw [Real.norm_of_nonneg (term_nonneg (hσ.pos k) ht0)]
      calc term (σ k) t ≤ t / σ k := term_le_div (hσ.pos k) ht0
        _ ≤ (x + 1) / (2 ^ k * σ 0) := by
            have h1 := hσ.pow_mul_le 0 k; rw [zero_add] at h1
            exact div_le_div₀ (by linarith) ht.2 (by have := hσ.pos 0; positivity) h1
        _ ≤ (x + 1) / 2 ^ k := by
            apply div_le_div_of_nonneg_left (by linarith) (by positivity)
            have := hσ.one_le; have : (0 : ℝ) < 2 ^ k := by positivity
            nlinarith
        _ = (x + 1) * (1 / 2) ^ k := by rw [one_div_pow]; field_simp
  have hmem : Set.Icc (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ici 0] x := by
    refine mem_nhdsWithin.2 ⟨Set.Iio (x + 1), isOpen_Iio, by simp, fun y hy => ?_⟩
    exact ⟨hy.2, le_of_lt hy.1⟩
  have := (hc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hmem
  exact (continuousWithinAt_const.add this)

/-! ## The two complete Bernstein functions and their ratio on `(0, ∞)` -/

/-- Even scales `S (2k)`. -/
def σe (k : ℕ) : ℝ := S (2 * k)

/-- Odd scales `S (2k+1)`. -/
def σo (k : ℕ) : ℝ := S (2 * k + 1)

theorem doubling_σe : Doubling σe where
  one_le := by have := two_le_S 0; simp only [σe, mul_zero]; linarith
  double k := by
    simp only [σe]
    have h1 := two_mul_S_le (2 * k)
    have h2 := two_mul_S_le (2 * k + 1)
    have := S_pos (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]; linarith

theorem doubling_σo : Doubling σo where
  one_le := by have := two_le_S 1; simp only [σo, mul_zero, zero_add]; linarith
  double k := by
    simp only [σo]
    have h1 := two_mul_S_le (2 * k + 1)
    have h2 := two_mul_S_le (2 * k + 2)
    have := S_pos (2 * k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring]; linarith

/-- `f t = 1 + ∑ₘ S₂ₘ t / (t + S₂ₘ²)`. -/
def f (t : ℝ) : ℝ := F σe t

/-- `h t = 1 + ∑ₘ S₂ₘ₊₁ t / (t + S₂ₘ₊₁²)`. -/
def h (t : ℝ) : ℝ := F σo t

theorem f_def (t : ℝ) : f t = F σe t := rfl

theorem h_def (t : ℝ) : h t = F σo t := rfl

/-- Even test points `S(2n+2)²`. -/
def tEven (n : ℕ) : ℝ := S (2 * n + 2) ^ 2

/-- Odd test points `S(2n+1)²`. -/
def tOdd (n : ℕ) : ℝ := S (2 * n + 1) ^ 2

theorem tendsto_tEven : Tendsto tEven atTop atTop := by
  have h1 := tendsto_S_comp (p := fun n => 2 * n + 2)
    (tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id)
  exact tendsto_atTop_mono (fun n => by
    unfold tEven; have := two_le_S (2 * n + 2); nlinarith) h1

theorem tendsto_tOdd : Tendsto tOdd atTop atTop := by
  have h1 := tendsto_S_comp (p := fun n => 2 * n + 1)
    (tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id)
  exact tendsto_atTop_mono (fun n => by
    unfold tOdd; have := two_le_S (2 * n + 1); nlinarith) h1

/-- At the even test points `f/h ≥ S(2n+1)³ / 8`. -/
theorem ratio_lower_even (n : ℕ) : S (2 * n + 1) ^ 3 / 8 ≤ f (tEven n) / h (tEven n) := by
  set u := S (2 * n + 1) with hu
  have hu2 : 2 ≤ u := two_le_S _
  have ht : tEven n = σe (n + 1) ^ 2 := by
    simp only [tEven, σe]; ring_nf
  have hfl : 1 + u ^ 4 / 2 ≤ f (tEven n) := by
    have := F_lower doubling_σe (n + 1)
    have hσ : σe (n + 1) = u ^ 4 := by
      simp only [σe, hu]; rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, S_succ]
    rw [hσ] at this; rw [f_def, ht, hσ]; exact this
  have hhu : h (tEven n) ≤ 4 * u := by
    have := F_upper doubling_σo (t := tEven n) (by unfold tEven; positivity) n
    have h1 : σo n = u := rfl
    have h2 : σo (n + 1) = u ^ 16 := by
      simp only [σo, hu]; rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, S_add_two]
    have h3 : tEven n = u ^ 8 := by
      unfold tEven; rw [show 2 * n + 2 = 2 * n + 1 + 1 by ring, S_succ, ← hu]; ring
    rw [h1, h2, h3] at this
    have h4 : 2 * u ^ 8 / u ^ 16 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have e : u ^ 16 = u ^ 8 * u ^ 8 := by ring
      have : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      rw [e]; nlinarith
    rw [h_def, h3]; linarith
  have hh1 : 1 ≤ h (tEven n) := one_le_F doubling_σo (by unfold tEven; positivity)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  calc u ^ 3 * h (tEven n) ≤ u ^ 3 * (4 * u) :=
        mul_le_mul_of_nonneg_left hhu (by positivity)
    _ ≤ f (tEven n) * 8 := by nlinarith

/-- At the odd test points `f/h ≤ 8 / S(2n)³`. -/
theorem ratio_upper_odd (n : ℕ) : f (tOdd n) / h (tOdd n) ≤ 8 / S (2 * n) ^ 3 := by
  set v := S (2 * n) with hv
  have hv2 : 2 ≤ v := two_le_S _
  have ht : tOdd n = σo n ^ 2 := rfl
  have hhl : 1 + v ^ 4 / 2 ≤ h (tOdd n) := by
    have := F_lower doubling_σo n
    have hσ : σo n = v ^ 4 := by simp only [σo, hv]; rw [S_succ]
    rw [hσ] at this; rw [h_def, ht, hσ]; exact this
  have hfu : f (tOdd n) ≤ 4 * v := by
    have := F_upper doubling_σe (t := tOdd n) (by unfold tOdd; positivity) n
    have h1 : σe n = v := rfl
    have h2 : σe (n + 1) = v ^ 16 := by
      simp only [σe, hv]; rw [show 2 * (n + 1) = 2 * n + 2 by ring, S_add_two]
    have h3 : tOdd n = v ^ 8 := by
      unfold tOdd; rw [S_succ, ← hv]; ring
    rw [h1, h2, h3] at this
    have h4 : 2 * v ^ 8 / v ^ 16 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have e : v ^ 16 = v ^ 8 * v ^ 8 := by ring
      have : (2 : ℝ) ^ 8 ≤ v ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      rw [e]; nlinarith
    rw [f_def, h3]; linarith
  have hh0 : 0 < h (tOdd n) := by
    have := one_le_F doubling_σo (t := tOdd n) (by unfold tOdd; positivity)
    rw [h_def]; linarith
  rw [div_le_div_iff₀ hh0 (by positivity)]
  calc f (tOdd n) * v ^ 3 ≤ 4 * v * v ^ 3 :=
        mul_le_mul_of_nonneg_right hfu (by positivity)
    _ ≤ 8 * h (tOdd n) := by nlinarith

theorem ratio_tendsto_atTop_even :
    Tendsto (fun n => f (tEven n) / h (tEven n)) atTop atTop := by
  have hS := tendsto_S_comp (p := fun n => 2 * n + 1)
    (tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id)
  have h3 : Tendsto (fun n => S (2 * n + 1) ^ 3 / 8) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num)).comp hS).atTop_div_const (by norm_num)
  exact tendsto_atTop_mono ratio_lower_even h3

theorem ratio_tendsto_zero_odd :
    Tendsto (fun n => f (tOdd n) / h (tOdd n)) atTop (𝓝 0) := by
  have hS := tendsto_S_comp (p := fun n => 2 * n)
    (tendsto_atTop_mono (fun n => show n ≤ _ by omega) tendsto_id)
  have h3 : Tendsto (fun n => 8 / S (2 * n) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hS)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => ?_)
    ratio_upper_odd
  have := one_le_F doubling_σe (t := tOdd n) (by unfold tOdd; positivity)
  have := one_le_F doubling_σo (t := tOdd n) (by unfold tOdd; positivity)
  exact div_nonneg (by rw [f_def]; linarith) (by rw [h_def]; linarith)

/-- The geometric mean `ψ = (f · (1/h))^{1/2}` on `(0, ∞)`. -/
def psi (t : ℝ) : ℝ := Real.sqrt (f t / h t)

theorem psi_tendsto_atTop_even : Tendsto (fun n => psi (tEven n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ratio_tendsto_atTop_even

theorem psi_tendsto_zero_odd : Tendsto (fun n => psi (tOdd n)) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp ratio_tendsto_zero_odd
  rw [Real.sqrt_zero] at this
  exact this

/-- `ψ(∞)` does not exist in `[0, ∞]`: `ψ` has no finite limit and does not tend to `+∞`. -/
theorem psi_no_limit_at_top :
    (¬ ∃ L : ℝ, Tendsto psi atTop (𝓝 L)) ∧ ¬ Tendsto psi atTop atTop := by
  constructor
  · rintro ⟨L, hL⟩
    exact not_tendsto_atTop_of_tendsto_nhds (hL.comp tendsto_tEven) psi_tendsto_atTop_even
  · intro hT
    exact not_tendsto_atTop_of_tendsto_nhds psi_tendsto_zero_odd (hT.comp tendsto_tOdd)

theorem continuousOn_psi : ContinuousOn psi (Set.Ici 0) := by
  unfold psi
  refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div (continuousOn_F doubling_σe)
    (continuousOn_F doubling_σo) (fun t ht => ?_))
  have := one_le_F doubling_σo (t := t) ht
  exact ne_of_gt (lt_of_lt_of_le one_pos this)

theorem psi_pos {t : ℝ} (ht : 0 ≤ t) : 0 < psi t := by
  unfold psi
  have := one_le_F doubling_σe ht
  have := one_le_F doubling_σo ht
  exact Real.sqrt_pos.2 (div_pos (by rw [f_def]; linarith) (by rw [h_def]; linarith))

/-! ## The complex extension: holomorphy and sector preservation on `Re z > 0` -/

/-- Complex Stieltjes-type term `c z / (z + c²)`. -/
def termC (c : ℝ) (z : ℂ) : ℂ := c * z / (z + (c : ℂ) ^ 2)

/-- Complex series `1 + ∑ₖ σₖ z / (z + σₖ²)`. -/
def FC (σ : ℕ → ℝ) (z : ℂ) : ℂ := 1 + ∑' k, termC (σ k) z

/-- The closed sector of half-angle `|arg z|` on the side of `z`. -/
def Sector (z w : ℂ) : Prop :=
  0 ≤ w.re ∧ 0 ≤ w.im * z.im ∧ |w.im| * z.re ≤ |z.im| * w.re

theorem norm_add_sq_ge {c : ℝ} {z : ℂ} (hz : 0 < z.re) : c ^ 2 ≤ ‖z + (c : ℂ) ^ 2‖ := by
  have h1 : (z + (c : ℂ) ^ 2).re = z.re + c ^ 2 := by simp [pow_two]
  calc c ^ 2 ≤ z.re + c ^ 2 := by linarith
    _ = (z + (c : ℂ) ^ 2).re := h1.symm
    _ ≤ |(z + (c : ℂ) ^ 2).re| := le_abs_self _
    _ ≤ ‖z + (c : ℂ) ^ 2‖ := Complex.abs_re_le_norm _

theorem add_sq_ne_zero {c : ℝ} {z : ℂ} (hz : 0 < z.re) : z + (c : ℂ) ^ 2 ≠ 0 := by
  intro h0
  have : (z + (c : ℂ) ^ 2).re = z.re + c ^ 2 := by simp [pow_two]
  rw [h0, Complex.zero_re] at this
  nlinarith [sq_nonneg c]

theorem norm_termC_le {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ‖termC c z‖ ≤ ‖z‖ / c := by
  unfold termC
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
    div_le_div_iff₀ (by have := norm_add_sq_ge (c := c) hz; nlinarith) hc]
  have := norm_add_sq_ge (c := c) hz
  have := norm_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg z)]

/-- Each term maps `z` (with `Re z > 0`) into the closed sector of `z`. -/
theorem termC_mem_sector {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Sector z (termC c z) := by
  have hne := add_sq_ne_zero (c := c) hz
  set D := Complex.normSq (z + (c : ℂ) ^ 2) with hD
  have hDpos : 0 < D := Complex.normSq_pos.2 hne
  have hre : (termC c z).re = c * (Complex.normSq z + c ^ 2 * z.re) / D := by
    unfold termC
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two,
      Complex.add_re, Complex.add_im, Complex.normSq_apply, hD]
    field_simp
    ring
  have him : (termC c z).im = c * (c ^ 2 * z.im) / D := by
    unfold termC
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two,
      Complex.add_re, Complex.add_im, Complex.normSq_apply, hD]
    field_simp
    ring
  have hN : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; positivity
  · rw [him, div_mul_eq_mul_div]
    apply div_nonneg _ hDpos.le
    have : 0 ≤ z.im * z.im := mul_self_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hc.le (sq_nonneg c)) this]
  · rw [hre, him, abs_div, abs_of_pos hDpos, abs_mul, abs_mul, abs_of_pos hc,
      abs_of_nonneg (sq_nonneg c), div_mul_eq_mul_div, mul_div_assoc']
    rw [div_le_div_iff_of_pos_right hDpos]
    have : 0 ≤ |z.im| * Complex.normSq z := mul_nonneg (abs_nonneg _) hN
    nlinarith [mul_nonneg hc.le this]

theorem sector_add {z a b : ℂ} (hz : 0 < z.re) (ha : Sector z a) (hb : Sector z b) :
    Sector z (a + b) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨by simp; linarith, by simp; nlinarith, ?_⟩
  simp only [Complex.add_re, Complex.add_im]
  calc |a.im + b.im| * z.re ≤ (|a.im| + |b.im|) * z.re :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hz.le
    _ ≤ |z.im| * (a.re + b.re) := by nlinarith

theorem sector_zero (z : ℂ) : Sector z 0 := by simp [Sector]

theorem sector_one {z : ℂ} : Sector z 1 := by
  refine ⟨by simp, by simp, by simp [abs_nonneg]⟩

theorem isClosed_sector (z : ℂ) : IsClosed {w | Sector z w} := by
  unfold Sector
  refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re)
    (IsClosed.inter (isClosed_le continuous_const (Complex.continuous_im.mul continuous_const))
      (isClosed_le ((continuous_abs.comp Complex.continuous_im).mul continuous_const)
        (continuous_const.mul Complex.continuous_re)))

theorem summable_termC {σ : ℕ → ℝ} (hσ : Doubling σ) {z : ℂ} (hz : 0 < z.re) :
    Summable fun k => termC (σ k) z := by
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ * (1 / 2) ^ k)
    (summable_geometric_two.mul_left _) (fun k => ?_)
  calc ‖termC (σ k) z‖ ≤ ‖z‖ / σ k := norm_termC_le (hσ.pos k) hz
    _ ≤ ‖z‖ / 2 ^ k := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        have h1 := hσ.pow_mul_le 0 k; rw [zero_add] at h1
        have := hσ.one_le; have : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith
    _ = ‖z‖ * (1 / 2) ^ k := by rw [one_div_pow]; field_simp

/-- `FC σ` maps `z` with `Re z > 0` into the closed sector of `z`; in particular
`|arg (FC σ z)| ≤ |arg z|` and `Re (FC σ z) ≥ 1`. -/
theorem fC_mem_sector {σ : ℕ → ℝ} (hσ : Doubling σ) {z : ℂ} (hz : 0 < z.re) :
    Sector z (FC σ z) := by
  unfold FC
  refine sector_add hz sector_one ?_
  have hs := (summable_termC hσ hz).hasSum
  refine (isClosed_sector z).mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => simpa using sector_zero z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sector_add hz (termC_mem_sector (hσ.pos a) hz) ih

theorem one_le_re_FC {σ : ℕ → ℝ} (hσ : Doubling σ) {z : ℂ} (hz : 0 < z.re) :
    1 ≤ (FC σ z).re := by
  have h := (fC_mem_sector hσ hz)
  unfold FC at *
  have hs : Sector z (∑' k, termC (σ k) z) := by
    have hs := (summable_termC hσ hz).hasSum
    refine (isClosed_sector z).mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
    induction s using Finset.induction_on with
    | empty => simpa using sector_zero z
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact sector_add hz (termC_mem_sector (hσ.pos a) hz) ih
  have := hs.1
  simp only [Complex.add_re, Complex.one_re]; linarith

theorem differentiableAt_termC (c : ℝ) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (termC c) w := by
  have hf : termC c = fun z : ℂ => (c : ℂ) * z / (z + (c : ℂ) ^ 2) := rfl
  rw [hf]
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (c : ℂ) * z) w := differentiableAt_id.const_mul _
  have h2 : DifferentiableAt ℂ (fun z : ℂ => z + (c : ℂ) ^ 2) w := differentiableAt_id.add_const _
  exact h1.div h2 (add_sq_ne_zero hw)

theorem differentiableOn_FC {σ : ℕ → ℝ} (hσ : Doubling σ) :
    DifferentiableOn ℂ (FC σ) {z | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℂ, U = {w | 0 < w.re} ∩ Metric.ball 0 R := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]; exact (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hzU : z ∈ U := by rw [hUdef]; exact ⟨hz', by simp [hR]⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, termC (σ k) w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => R * (1 / 2) ^ k)
      (summable_geometric_two.mul_left _) (fun k => ?_) hU (fun k w hw => ?_)
    · intro w hw
      rw [hUdef] at hw
      exact (differentiableAt_termC (σ k) hw.1).differentiableWithinAt
    · rw [hUdef] at hw
      have hw1 : 0 < w.re := hw.1
      have hw2 : ‖w‖ < R := by simpa using hw.2
      calc ‖termC (σ k) w‖ ≤ ‖w‖ / σ k := norm_termC_le (hσ.pos k) hw1
        _ ≤ R / 2 ^ k := by
            have h1 := hσ.pow_mul_le 0 k; rw [zero_add] at h1
            have := hσ.one_le; have : (0 : ℝ) < 2 ^ k := by positivity
            exact div_le_div₀ (by rw [hR]; positivity) hw2.le (by positivity) (by nlinarith)
        _ = R * (1 / 2) ^ k := by rw [one_div_pow]; field_simp
  have := (hd z hzU).differentiableAt (hU.mem_nhds hzU)
  exact ((differentiableAt_const _).add this).differentiableWithinAt

/-- Complex extensions of `f` and `h`. -/
def fC (z : ℂ) : ℂ := FC σe z

def hC (z : ℂ) : ℂ := FC σo z

/-- The geometric mean `ψ(z) = (f(z) · (1/h)(z))^{1/2}` (principal branch). -/
def psiC (z : ℂ) : ℂ := (fC z * (hC z)⁻¹) ^ (1 / 2 : ℂ)

/-- `Re (f · (1/h)) > 0` on the right half-plane: both factors lie in the sector of `z`. -/
theorem re_fC_mul_inv_hC_pos {z : ℂ} (hz : 0 < z.re) : 0 < (fC z * (hC z)⁻¹).re := by
  obtain ⟨-, a2, a3⟩ := fC_mem_sector doubling_σe hz
  obtain ⟨-, b2, b3⟩ := fC_mem_sector doubling_σo hz
  have ha1 := one_le_re_FC doubling_σe hz
  have hb1 := one_le_re_FC doubling_σo hz
  set a := FC σe z
  set b := FC σo z
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hb1; linarith
  -- the imaginary parts of `a` and `b` have the same sign
  have hab : 0 ≤ a.im * b.im := by
    rcases eq_or_ne z.im 0 with h0 | h0
    · rw [h0, abs_zero, zero_mul] at a3
      have : |a.im| = 0 := le_antisymm
        (by nlinarith [abs_nonneg a.im]) (abs_nonneg _)
      rw [abs_eq_zero.1 this, zero_mul]
    · have hz2 : 0 < z.im * z.im := mul_self_pos.2 h0
      have : 0 ≤ (a.im * z.im) * (b.im * z.im) := mul_nonneg a2 b2
      nlinarith
  have hre : (a * b⁻¹).re = (a.re * b.re + a.im * b.im) / Complex.normSq b := by
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]; ring
  show 0 < (a * b⁻¹).re
  rw [hre]
  exact div_pos (by nlinarith) (Complex.normSq_pos.2 hb0)

/-- `ψ` is holomorphic on the right half-plane. -/
theorem differentiableOn_psiC : DifferentiableOn ℂ psiC {z | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf := (differentiableOn_FC doubling_σe z hz).differentiableAt (hU.mem_nhds hz)
  have hh := (differentiableOn_FC doubling_σo z hz).differentiableAt (hU.mem_nhds hz)
  have hh0 : FC σo z ≠ 0 := fun h0 => by
    have := one_le_re_FC doubling_σo hz'; rw [h0, Complex.zero_re] at this; linarith
  have hq : DifferentiableAt ℂ (fun w => fC w * (hC w)⁻¹) z := hf.mul (hh.inv hh0)
  exact (hq.cpow_const (Or.inl (re_fC_mul_inv_hC_pos hz'))).differentiableWithinAt

/-- `Re ψ > 0` on the right half-plane. -/
theorem re_psiC_pos {z : ℂ} (hz : 0 < z.re) : 0 < (psiC z).re := by
  have hw := re_fC_mul_inv_hC_pos hz
  set w := fC z * (hC z)⁻¹
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
  unfold psiC
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im, Complex.log_re, div_eq_mul_inv]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  have := abs_lt.1 harg
  constructor <;> linarith [Real.pi_pos, this.1, this.2]

/-- On the positive half-line the complex series restrict to the real ones. -/
theorem FC_ofReal {σ : ℕ → ℝ} (t : ℝ) : FC σ (t : ℂ) = (F σ t : ℂ) := by
  unfold FC F termC term
  push_cast [Complex.ofReal_tsum]
  rfl

/-- On `(0, ∞)`, `ψ` is real and coincides with `√(f/h)`. -/
theorem psiC_ofReal {t : ℝ} (ht : 0 < t) : psiC (t : ℂ) = (psi t : ℂ) := by
  unfold psiC psi fC hC f h
  rw [FC_ofReal, FC_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by
      have h1 := one_le_F doubling_σe ht.le; have h2 := one_le_F doubling_σo ht.le
      exact mul_nonneg (zero_le_one.trans h1) (inv_nonneg.2 (zero_le_one.trans h2)))]
  · simp [div_eq_mul_inv]

/-! ## The scalar steps of Proposition `limits` -/

/-- Intermediate-value selection: if a continuous `φ` on `[0, ∞)` is frequently `≤ lo` and
frequently `≥ hi` at `+∞`, then any prescribed sequence of levels in `[lo, hi]` is attained along
a strictly increasing sequence `tₙ → ∞` with `tₙ ≥ 1`. -/
theorem exists_strictMono_levels {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0)) {lo hi : ℝ}
    (hlo : ∀ T, ∃ a, T < a ∧ φ a ≤ lo) (hhi : ∀ T, ∃ b, T < b ∧ hi ≤ φ b)
    (y : ℕ → ℝ) (hy : ∀ n, y n ∈ Set.Icc lo hi) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ (∀ n, 1 ≤ t n) ∧
      ∀ n, φ (t n) = y n := by
  have key : ∀ T : ℝ, ∀ n : ℕ, ∃ s, max T 0 < s ∧ φ s = y n := by
    intro T n
    obtain ⟨a, ha, hfa⟩ := hlo (max T 0)
    obtain ⟨b, hb, hfb⟩ := hhi (max T 0)
    have hsub : Set.uIcc a b ⊆ Set.Ioi (max T 0) := by
      intro x hx
      rcases Set.mem_uIcc.1 hx with hx | hx
      · exact lt_of_lt_of_le ha hx.1
      · exact lt_of_lt_of_le hb hx.1
    have hc : ContinuousOn φ (Set.uIcc a b) := hφ.mono fun x hx =>
      le_of_lt (lt_of_le_of_lt (le_max_right T 0) (hsub hx))
    have hyab : y n ∈ Set.uIcc (φ a) (φ b) :=
      Set.mem_uIcc.2 (Or.inl ⟨le_trans hfa (hy n).1, le_trans (hy n).2 hfb⟩)
    obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc hc hyab
    exact ⟨s, hsub hs, hfs⟩
  choose g hg using key
  let t : ℕ → ℝ := fun n => Nat.rec (g 1 0) (fun k tk => g (max tk ((k : ℝ) + 2)) (k + 1)) n
  have t_zero : t 0 = g 1 0 := rfl
  have t_succ : ∀ k, t (k + 1) = g (max (t k) ((k : ℝ) + 2)) (k + 1) := fun k => rfl
  have hge : ∀ n : ℕ, (n : ℝ) + 1 ≤ t n := by
    intro n
    cases n with
    | zero =>
      have := (hg 1 0).1; rw [t_zero]; simp only [CharP.cast_eq_zero, zero_add]
      exact le_trans (le_max_left 1 0) this.le
    | succ k =>
      have := (hg (max (t k) ((k : ℝ) + 2)) (k + 1)).1
      rw [t_succ]; push_cast
      have h2 : (k : ℝ) + 2 ≤ max (max (t k) ((k : ℝ) + 2)) 0 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
  refine ⟨t, strictMono_nat_of_lt_succ fun k => ?_, ?_, fun n => ?_, fun n => ?_⟩
  · have := (hg (max (t k) ((k : ℝ) + 2)) (k + 1)).1
    rw [t_succ]
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) this
  · refine tendsto_atTop_mono (fun n => hge n) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · have := hge n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  · cases n with
    | zero => rw [t_zero]; exact (hg 1 0).2
    | succ k => rw [t_succ]; exact (hg _ _).2

/-- For the geometric mean `ψ`, `exp(-ψ)` is frequently close to `0` and frequently close to
`1` at `+∞`; hence for any `0 < 2c₁ < 2c₂ < 1` and any sign pattern `b` there is a strictly
increasing `tₙ → ∞` with `exp(-ψ(tₙ)) = (c₁ + c₂) + (c₂ - c₁) bₙ`. -/
theorem exists_levels_exp_neg_psi {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h12 : c₁ < c₂) (h2 : 2 * c₂ < 1)
    (b : ℕ → ℝ) (hb : ∀ n, b n = 1 ∨ b n = -1) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ (∀ n, 1 ≤ t n) ∧
      ∀ n, Real.exp (-psi (t n)) = (c₁ + c₂) + (c₂ - c₁) * b n := by
  have hcont : ContinuousOn (fun s => Real.exp (-psi s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn continuousOn_psi.neg
  -- along even test points `exp(-ψ) → 0`
  have hE : Tendsto (fun n => Real.exp (-psi (tEven n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp psi_tendsto_atTop_even
  -- along odd test points `exp(-ψ) → 1`
  have hO : Tendsto (fun n => Real.exp (-psi (tOdd n))) atTop (𝓝 1) := by
    have := ((Real.continuous_exp.comp continuous_neg).tendsto 0).comp psi_tendsto_zero_odd
    simpa [Function.comp_def] using this
  have hlo : ∀ T, ∃ a, T < a ∧ Real.exp (-psi a) ≤ 2 * c₁ := by
    intro T
    have e1 := (hE.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * c₁)))
    have e2 := tendsto_tEven.eventually (eventually_gt_atTop T)
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    exact ⟨tEven n, hn2, hn1.le⟩
  have hhi : ∀ T, ∃ a, T < a ∧ 2 * c₂ ≤ Real.exp (-psi a) := by
    intro T
    have e1 := (hO.eventually (lt_mem_nhds h2))
    have e2 := tendsto_tOdd.eventually (eventually_gt_atTop T)
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    exact ⟨tOdd n, hn2, hn1.le⟩
  refine exists_strictMono_levels hcont hlo hhi _ (fun n => ?_)
  rcases hb n with h | h <;> rw [h] <;> constructor <;> linarith

/-- Transfer of unboundedness in the proof of Proposition `limits`: if the sign multiplier
`eₙ ↦ bₙ eₙ` is unbounded on finite sums, so is the multiplier with symbol
`γₙ = (c₁ + c₂) + (c₂ - c₁) bₙ` whenever `c₁ < c₂`. -/
theorem unbounded_multiplier_of_unbounded_signs {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (e : ℕ → X) (b : ℕ → ℝ) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hB : ∀ K : ℝ, ∃ (s : Finset ℕ) (a : ℕ → ℂ),
      K * ‖∑ n ∈ s, a n • e n‖ < ‖∑ n ∈ s, ((b n : ℂ) * a n) • e n‖) :
    ∀ K : ℝ, ∃ (s : Finset ℕ) (a : ℕ → ℂ),
      K * ‖∑ n ∈ s, a n • e n‖ <
        ‖∑ n ∈ s, (((c₁ + c₂ + (c₂ - c₁) * b n : ℝ) : ℂ) * a n) • e n‖ := by
  intro K
  have hd : 0 < c₂ - c₁ := sub_pos.2 h12
  obtain ⟨s, a, hs⟩ := hB ((K + |c₁ + c₂|) / (c₂ - c₁))
  refine ⟨s, a, ?_⟩
  set x := ∑ n ∈ s, a n • e n
  set y := ∑ n ∈ s, ((b n : ℂ) * a n) • e n
  have hid : ∑ n ∈ s, (((c₁ + c₂ + (c₂ - c₁) * b n : ℝ) : ℂ) * a n) • e n =
      ((c₁ + c₂ : ℝ) : ℂ) • x + ((c₂ - c₁ : ℝ) : ℂ) • y := by
    simp only [x, y, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1; push_cast; ring
  rw [hid]
  have hy : ‖((c₂ - c₁ : ℝ) : ℂ) • y‖ = (c₂ - c₁) * ‖y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hx : ‖((c₁ + c₂ : ℝ) : ℂ) • x‖ = |c₁ + c₂| * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖((c₂ - c₁ : ℝ) : ℂ) • y‖ ≤
      ‖((c₁ + c₂ : ℝ) : ℂ) • x + ((c₂ - c₁ : ℝ) : ℂ) • y‖ + ‖((c₁ + c₂ : ℝ) : ℂ) • x‖ := by
    have := norm_sub_le (((c₁ + c₂ : ℝ) : ℂ) • x + ((c₂ - c₁ : ℝ) : ℂ) • y)
      (((c₁ + c₂ : ℝ) : ℂ) • x)
    rwa [add_sub_cancel_left] at this
  have hs' : (K + |c₁ + c₂|) * ‖x‖ < (c₂ - c₁) * ‖y‖ := by
    have := mul_lt_mul_of_pos_left hs hd
    rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at this
  rw [hy, hx] at htri
  nlinarith

/-! ## Contrast: orthonormal bases

For a diagonal operator with respect to an orthonormal basis (a positive self-adjoint operator),
every symbol bounded by `1` gives a contraction; in particular `exp(-s ψ(A))` is a contraction
for all `s ≥ 0`. A conditional (non-orthogonal) basis is therefore essential above. -/

/-- Parseval for finite sums in an orthonormal family. -/
theorem norm_sq_orthonormal_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℕ → E} (hv : Orthonormal ℂ v) (l : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, l i • v i‖ ^ 2 = ∑ i ∈ s, ‖l i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, hv.inner_sum l l s, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']
  norm_cast

/-- Diagonal multipliers with symbols bounded by `1` are contractions on an orthonormal family. -/
theorem orthonormal_multiplier_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℕ → E} (hv : Orthonormal ℂ v) (γ a : ℕ → ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) (s : Finset ℕ) :
    ‖∑ i ∈ s, (γ i * a i) • v i‖ ≤ ‖∑ i ∈ s, a i • v i‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_sq_orthonormal_sum hv, norm_sq_orthonormal_sum hv]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow]
  have h1 : ‖γ i‖ ^ 2 ≤ 1 := by
    have := hγ i; have := norm_nonneg (γ i); nlinarith
  have h2 := sq_nonneg ‖a i‖
  nlinarith

/-- Summary of the function-theoretic part: `ψ = (f · (1/h))^{1/2}` with `f, h` the
super-lacunary Stieltjes series is holomorphic on the right half-plane with positive real part,
real and positive on `(0, ∞)`, and has no limit in `[0, ∞]` at `+∞`. -/
theorem geometric_mean_npPlus_without_limit :
    DifferentiableOn ℂ psiC {z | 0 < z.re} ∧
    (∀ z : ℂ, 0 < z.re → 0 < (psiC z).re) ∧
    (∀ t : ℝ, 0 < t → psiC (t : ℂ) = (psi t : ℂ) ∧ 0 < psi t) ∧
    (¬ ∃ L : ℝ, Tendsto psi atTop (𝓝 L)) ∧ ¬ Tendsto psi atTop atTop :=
  ⟨differentiableOn_psiC, fun _ hz => re_psiC_pos hz,
    fun _ ht => ⟨psiC_ofReal ht, psi_pos ht.le⟩, psi_no_limit_at_top⟩

end

end OperatorTheoryNotes.SectorialGeometricMeanCounterexample
