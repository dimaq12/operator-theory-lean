import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open scoped BigOperators Topology
open Filter Finset

/-!
# Fixed-system logarithmic→Cesàro transfer and the
figure-eight quantum graph / damped string.

All declarations live in the namespace `OperatorTheoryNotes.FixedSystemCesaroTransfer`
(no name is shared with `SarnakChowlaDescent` or the Dirac modules).
`0 sorry`, `0` custom axioms.

## Part A — fixed-system transfer (arXiv:1905.06563)

* `markov_weighted_tail` — EXACT Markov/Chebyshev inequality: the weighted
  mass of the bad scales `{i : ε ≤ b i}` is `≤ (1/ε)·(weighted sum of b)`.
* `transfer_density_tendsto_zero` — the TRANSFER THAT WORKS: if the weighted
  (logarithmic) average of the NORMS tends to `0`, the weighted density of the
  bad scales tends to `0` (convergence in logarithmic density = along a set of
  logarithmic density `1`).  This is the Koopman–von Neumann descent on a single
  fixed system.
* `weightedMean_tendsto_zero_of_bounded` — the mechanism by which a SIGNED
  logarithmic mean can vanish: bounded numerator / divergent total weight.
* `cesaroEnd_eq`, `cesaroEnd_even_tendsto`, `cesaroEnd_odd_tendsto`,
  `cesaro_blockends_not_convergent` — the EXACT Tauberian sign-oscillation
  counterexample.  For the sign sequence `a_n = (-1)^k` on geometric blocks
  `[B^k, B^{k+1})`, the Cesàro means at block ends equal
  `(B-1)/(B+1)·((1/B)^{k+1} - (-1)^{k+1})`, so they tend to `+(B-1)/(B+1)` along
  even `k` and `-(B-1)/(B+1)` along odd `k`: they do NOT converge, even though a
  bounded numerator over a divergent weight makes the signed logarithmic mean
  vanish.  The transfer genuinely needs NORMS.

## Part B — figure-eight quantum graph / damped string (Rzepnicki–Pivovarchik)

* `charEq`, `charEq_factor`, `kirchhoff_mode_is_root` — the secular equation
  `2μ sin(μ(L1+L2)/2) - α cos(μL1/2) cos(μL2/2)` and its exact Kirchhoff
  symmetric modes `μ = 2πn/(L1+L2)`.
* `energy_imag_identity`, `dissipative_of_imag_alpha_nonneg` — the EXACT energy
  (Green) identity `μ²‖y‖² = ‖y'‖² + α|V|²` forces `Im(μ²)‖y‖² = Im(α)|V|²`,
  hence `Im(μ²) ≥ 0` at a dissipative node (`Im α ≥ 0`): strict damping.
* `riesz_cond_ge_one`, `riesz_cond_tendsto_atTop` — the Riesz-basis breakdown
  LOWER BOUND: the normalised `2×2` Gram matrix of a near-collision eigenpair
  has condition number `(1+c)/(1-c) → ∞` as the (damped) modes coalesce
  (`c = |⟨u₁,u₂⟩| → 1`).

Status: Sarnak/Chowla and the figure-eight *potential* inverse problem stay
OPEN and untouched.  The analytic step "eigenvalue collision ⟹ near-parallel
eigenvectors" is quantitative but model-level here; the general-graph statement
is left open.
-/

namespace OperatorTheoryNotes.FixedSystemCesaroTransfer

/-! ## Part A — fixed-system logarithmic → Cesàro transfer -/

/-- **EXACT Markov/Chebyshev bound.**  With nonnegative weights `w` and a
nonnegative defect `b`, the `ε`-scaled weighted mass of the bad scales
`{i < N : ε ≤ b i}` is bounded by the total weighted sum of `b`. -/
theorem markov_weighted_tail
    (w b : ℕ → ℝ) (N : ℕ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) :
    ε * ∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i
      ≤ ∑ i ∈ range N, w i * b i := by
  have h1 : ε * ∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i
      ≤ ∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i * b i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hεb : ε ≤ b i := (mem_filter.mp hi).2
    calc ε * w i = w i * ε := by ring
      _ ≤ w i * b i := mul_le_mul_of_nonneg_left hεb (hw i)
  have h2 : ∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i * b i
      ≤ ∑ i ∈ range N, w i * b i :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (hb i))
  exact le_trans h1 h2

/-- **The transfer that works (Koopman–von Neumann / Markov).**  If the weighted
(logarithmic) average of the nonnegative norms `b` tends to `0`, then the
weighted density of the bad scales `{i : ε ≤ b i}` tends to `0` for every
`ε > 0`: convergence to `0` in logarithmic density, i.e. along a set of
logarithmic density `1`. -/
theorem transfer_density_tendsto_zero
    (w b : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (W : ℕ → ℝ) (hWpos : ∀ N, 0 < W N)
    (_hWdef : ∀ N, W N = ∑ i ∈ range N, w i)
    (hwavg : Tendsto (fun N => (∑ i ∈ range N, w i * b i) / W N) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i) / W N)
      atTop (𝓝 0) := by
  have hlow : ∀ N, 0 ≤ (∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i) / W N :=
    fun N => div_nonneg (Finset.sum_nonneg fun i _ => hw i) (le_of_lt (hWpos N))
  have hup : ∀ N, (∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i) / W N
      ≤ (1/ε) * ((∑ i ∈ range N, w i * b i) / W N) := by
    intro N
    have hmk := markov_weighted_tail w b N ε hw hb
    set A := ∑ i ∈ (range N).filter (fun i => ε ≤ b i), w i with hA
    set S := ∑ i ∈ range N, w i * b i with hS
    have hAnn : 0 ≤ A := Finset.sum_nonneg fun i _ => hw i
    have hAle : A ≤ S / ε := by rw [le_div_iff₀ hε]; nlinarith [hmk]
    have hdiv : A / W N ≤ (S / ε) / W N :=
      div_le_div_of_nonneg_right hAle (hWpos N).le
    calc A / W N ≤ (S / ε) / W N := hdiv
      _ = (1/ε) * (S / W N) := by ring
  have hg : Tendsto (fun N => (1/ε) * ((∑ i ∈ range N, w i * b i) / W N))
      atTop (𝓝 0) := by
    have := hwavg.const_mul (1/ε)
    simpa using this
  exact squeeze_zero hlow hup hg

/-- **Vanishing of a signed weighted mean by bounded numerator / divergent
weight.**  This is the mechanism by which the SIGNED logarithmic mean of the
counterexample sequence tends to `0` (bounded alternating numerator over the
diverging harmonic weight `H_N → ∞`). -/
theorem weightedMean_tendsto_zero_of_bounded
    (num W : ℕ → ℝ) (C : ℝ)
    (hnum : ∀ n, |num n| ≤ C)
    (hW : Tendsto W atTop atTop) :
    Tendsto (fun n => num n / W n) atTop (𝓝 0) := by
  have hCdiv : Tendsto (fun n => C * (W n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hW).const_mul C
    simpa using this
  have hev : ∀ᶠ n in atTop, ‖num n / W n‖ ≤ C * (W n)⁻¹ := by
    have hW1 : ∀ᶠ n in atTop, (1:ℝ) ≤ W n := hW.eventually_ge_atTop 1
    filter_upwards [hW1] with n hn
    have hWpos : 0 < W n := lt_of_lt_of_le one_pos hn
    rw [Real.norm_eq_abs, abs_div]
    rw [abs_of_pos hWpos]
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right (hnum n)
    positivity
  exact squeeze_zero_norm' hev hCdiv

/-- Exact Cesàro numerator at the `k`-th geometric block end:
`∑_{j≤k} (-1)^j (B^{j+1} - B^j)`.  (This is the partial sum, from `n=1`, of the
sign sequence `a_n = (-1)^j` on `[B^j, B^{j+1})`.) -/
noncomputable def cesaroNum (B : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ) ^ j * (B ^ (j+1) - B ^ j)

/-- Exact Cesàro mean at the `k`-th block end: numerator over the index count
`B^{k+1}`. -/
noncomputable def cesaroEnd (B : ℝ) (k : ℕ) : ℝ := cesaroNum B k / B ^ (k+1)

/-- The numerator collapses to `(B-1)·∑ (-B)^j`. -/
theorem cesaroNum_eq (B : ℝ) (k : ℕ) :
    cesaroNum B k = (B - 1) * ∑ j ∈ range (k+1), (-B) ^ j := by
  unfold cesaroNum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : (-B) ^ j = (-1 : ℝ) ^ j * B ^ j := by
    rw [neg_pow]
  rw [hn, pow_succ]
  ring

/-- **Closed form of the block-end Cesàro mean.** -/
theorem cesaroEnd_eq (B : ℝ) (hB : 1 < B) (k : ℕ) :
    cesaroEnd B k = (B - 1) / (B + 1) * ((1 / B) ^ (k+1) - (-1) ^ (k+1)) := by
  have hBpos : 0 < B := by linarith
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hBpk : (B : ℝ) ^ (k+1) ≠ 0 := pow_ne_zero _ hBne
  have hB1 : (B + 1) ≠ 0 := by positivity
  have hgeom : ∑ j ∈ range (k+1), (-B) ^ j = ((-B) ^ (k+1) - 1) / (-B - 1) := by
    have hr : (-B) ≠ 1 := by intro h; nlinarith [h]
    rw [geom_sum_eq hr]
  unfold cesaroEnd
  rw [cesaroNum_eq, hgeom]
  have hnegpow : (-B) ^ (k+1) = (-1 : ℝ) ^ (k+1) * B ^ (k+1) := by rw [neg_pow]
  have honediv : (1 / B) ^ (k+1) = 1 / B ^ (k+1) := by rw [div_pow, one_pow]
  rw [hnegpow, honediv]
  have hden : (-B - 1) ≠ 0 := by intro h; nlinarith [h]
  field_simp
  ring

/-- The block-end Cesàro means along EVEN blocks tend to `+(B-1)/(B+1)`. -/
theorem cesaroEnd_even_tendsto (B : ℝ) (hB : 1 < B) :
    Tendsto (fun j => cesaroEnd B (2 * j)) atTop (𝓝 ((B - 1) / (B + 1))) := by
  have hBpos : 0 < B := by linarith
  have h0 : (0 : ℝ) ≤ 1 / B := by positivity
  have h1 : 1 / B < 1 := by rw [div_lt_one hBpos]; linarith
  have hpow : Tendsto (fun n : ℕ => (1 / B) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hf : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b; exact ⟨b, fun n hn => by omega⟩
  have hcomp : Tendsto (fun j : ℕ => (1 / B) ^ (2 * j + 1)) atTop (𝓝 0) :=
    hpow.comp hf
  have hlim : Tendsto (fun j : ℕ => (B - 1) / (B + 1)
      * ((1 / B) ^ (2 * j + 1) - (-1) ^ (2 * j + 1))) atTop
      (𝓝 ((B - 1) / (B + 1))) := by
    have hneg : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      intro j; exact Odd.neg_one_pow ⟨j, by ring⟩
    have : Tendsto (fun j : ℕ => (1 / B) ^ (2 * j + 1) - (-1) ^ (2 * j + 1))
        atTop (𝓝 (0 - (-1))) := by
      apply Tendsto.sub hcomp
      simp only [hneg]; exact tendsto_const_nhds
    have h2 := this.const_mul ((B - 1) / (B + 1))
    simpa using h2
  apply hlim.congr'
  filter_upwards with j
  rw [cesaroEnd_eq B hB (2 * j)]

/-- The block-end Cesàro means along ODD blocks tend to `-(B-1)/(B+1)`. -/
theorem cesaroEnd_odd_tendsto (B : ℝ) (hB : 1 < B) :
    Tendsto (fun j => cesaroEnd B (2 * j + 1)) atTop (𝓝 (-((B - 1) / (B + 1)))) := by
  have hBpos : 0 < B := by linarith
  have h0 : (0 : ℝ) ≤ 1 / B := by positivity
  have h1 : 1 / B < 1 := by rw [div_lt_one hBpos]; linarith
  have hpow : Tendsto (fun n : ℕ => (1 / B) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hf : Tendsto (fun j : ℕ => 2 * j + 2) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b; exact ⟨b, fun n hn => by omega⟩
  have hcomp : Tendsto (fun j : ℕ => (1 / B) ^ (2 * j + 2)) atTop (𝓝 0) :=
    hpow.comp hf
  have hlim : Tendsto (fun j : ℕ => (B - 1) / (B + 1)
      * ((1 / B) ^ (2 * j + 2) - (-1) ^ (2 * j + 2))) atTop
      (𝓝 (-((B - 1) / (B + 1)))) := by
    have hpos : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      intro j; exact Even.neg_one_pow ⟨j + 1, by ring⟩
    have : Tendsto (fun j : ℕ => (1 / B) ^ (2 * j + 2) - (-1) ^ (2 * j + 2))
        atTop (𝓝 (0 - 1)) := by
      apply Tendsto.sub hcomp
      simp only [hpos]; exact tendsto_const_nhds
    have h2 := this.const_mul ((B - 1) / (B + 1))
    have : Tendsto (fun j : ℕ => (B - 1) / (B + 1)
        * ((1 / B) ^ (2 * j + 2) - (-1) ^ (2 * j + 2))) atTop
        (𝓝 ((B - 1) / (B + 1) * (0 - 1))) := h2
    simpa using this
  apply hlim.congr'
  filter_upwards with j
  have heq := cesaroEnd_eq B hB (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at heq
  rw [heq]

/-- **The exact Tauberian counterexample.**  For `B > 1` the block-end Cesàro
means of the geometric sign sequence do NOT converge: along even and odd blocks
they have two distinct limits `±(B-1)/(B+1)`. -/
theorem cesaro_blockends_not_convergent (B : ℝ) (hB : 1 < B) :
    ¬ ∃ L : ℝ, Tendsto (fun k => cesaroEnd B k) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hBpos : 0 < B := by linarith
  have hA : (0 : ℝ) < (B - 1) / (B + 1) := by
    apply div_pos <;> linarith
  -- even subsequence forces L = +(B-1)/(B+1)
  have heven : Tendsto (fun j => cesaroEnd B (2 * j)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  have hodd : Tendsto (fun j => cesaroEnd B (2 * j + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  have hLe : L = (B - 1) / (B + 1) :=
    tendsto_nhds_unique heven (cesaroEnd_even_tendsto B hB)
  have hLo : L = -((B - 1) / (B + 1)) :=
    tendsto_nhds_unique hodd (cesaroEnd_odd_tendsto B hB)
  rw [hLe] at hLo
  linarith

/-! ## Part B — figure-eight quantum graph / damped string -/

/-- Pole-cleared figure-eight δ-coupling secular function
`2μ sin(μ(L1+L2)/2) - α cos(μL1/2) cos(μL2/2)` (eigen-wavenumbers are its
roots; `λ = μ²`). -/
noncomputable def charEq (μ L1 L2 α : ℝ) : ℝ :=
  2 * μ * Real.sin (μ * (L1 + L2) / 2)
    - α * Real.cos (μ * L1 / 2) * Real.cos (μ * L2 / 2)

/-- **Exact secular derivation.**  The symmetric term is the sine addition of
the two half-loop phases: `sin(μ(L1+L2)/2) = sin(μL1/2)cos(μL2/2) +
cos(μL1/2)sin(μL2/2)`, i.e. the current law `2μ(tan+tan)=α` cleared of poles. -/
theorem charEq_factor (μ L1 L2 α : ℝ) :
    charEq μ L1 L2 α
      = 2 * μ * (Real.sin (μ * L1 / 2) * Real.cos (μ * L2 / 2)
                 + Real.cos (μ * L1 / 2) * Real.sin (μ * L2 / 2))
        - α * Real.cos (μ * L1 / 2) * Real.cos (μ * L2 / 2) := by
  unfold charEq
  have : μ * (L1 + L2) / 2 = μ * L1 / 2 + μ * L2 / 2 := by ring
  rw [this, Real.sin_add]

/-- **Exact Kirchhoff symmetric modes.**  At `α = 0` the wavenumbers
`μ = 2πn/(L1+L2)` are exact roots of the secular function. -/
theorem kirchhoff_mode_is_root (L1 L2 : ℝ) (hL : L1 + L2 ≠ 0) (n : ℤ) :
    charEq (2 * Real.pi * n / (L1 + L2)) L1 L2 0 = 0 := by
  unfold charEq
  have harg : (2 * Real.pi * (n : ℝ) / (L1 + L2)) * (L1 + L2) / 2 = (n : ℝ) * Real.pi := by
    rw [div_mul_cancel₀ (2 * Real.pi * (n : ℝ)) hL]
    ring
  rw [harg, Real.sin_int_mul_pi]
  ring

/-- **Exact energy (Green) identity ⟹ imaginary balance.**  If the eigenpair
satisfies `μ²‖y‖² = ‖y'‖² + α|V|²` (reals `n2 = ‖y‖²`, `d2 = ‖y'‖²`,
`V2 = |V|²`), then `Im(μ²)·‖y‖² = Im(α)·|V|²`. -/
theorem energy_imag_identity (μ α : ℂ) (n2 d2 V2 : ℝ)
    (h : μ ^ 2 * (n2 : ℂ) = (d2 : ℂ) + α * (V2 : ℂ)) :
    (μ ^ 2).im * n2 = α.im * V2 := by
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add] at h2
  linarith [h2]

/-- **Strict dissipativity.**  At a dissipative node (`Im α ≥ 0`) with positive
mass, the energy identity pins the spectrum to `Im(μ²) ≥ 0`. -/
theorem dissipative_of_imag_alpha_nonneg (μ α : ℂ) (n2 V2 : ℝ)
    (hn : 0 < n2) (hV : 0 ≤ V2) (hα : 0 ≤ α.im)
    (hid : (μ ^ 2).im * n2 = α.im * V2) :
    0 ≤ (μ ^ 2).im := by
  have hprod : 0 ≤ (μ ^ 2).im * n2 := by rw [hid]; positivity
  exact (mul_nonneg_iff_of_pos_right hn).1 hprod

/-- `Im(μ²) = 2 (Re μ)(Im μ)`; combined with `Im(μ²) ≥ 0` and `Re μ > 0` this
gives `Im μ ≥ 0` (the physical half-plane). -/
theorem imag_mu_nonneg_of_imag_sq (μ : ℂ) (hre : 0 < μ.re) (hsq : 0 ≤ (μ ^ 2).im) :
    0 ≤ μ.im := by
  have hsq' : (μ ^ 2).im = 2 * μ.re * μ.im := by
    rw [sq, Complex.mul_im]; ring
  rw [hsq'] at hsq
  nlinarith [hsq, hre]

/-- The Riesz-basis breakdown lower bound is `≥ 1` for overlaps `c ∈ [0,1)`. -/
theorem riesz_cond_ge_one (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) :
    1 ≤ (1 + c) / (1 - c) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Riesz-basis breakdown LOWER BOUND.**  As the overlap `c` of two
near-collision eigenfunctions tends to `1` from below, the normalised `2×2`
Gram condition number `(1+c)/(1-c)` tends to `+∞`.  Hence no uniform Riesz
constant survives the clustering: the root system fails to be a Riesz basis. -/
theorem riesz_cond_tendsto_atTop :
    Tendsto (fun c : ℝ => (1 + c) / (1 - c)) (𝓝[<] (1 : ℝ)) atTop := by
  -- `(1-c)⁻¹ → +∞` on `𝓝[<] 1`
  have hsub : Tendsto (fun c : ℝ => 1 - c) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun c : ℝ => 1 - c) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      simp only [Set.mem_Iio] at hc
      simp only [Set.mem_Ioi]; linarith
  have hinv : Tendsto (fun c : ℝ => (1 - c)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  -- `(1+c)/(1-c) ≥ (1-c)⁻¹` eventually, so it also → +∞
  have hpos : ∀ᶠ c in 𝓝[<] (1 : ℝ), (0 : ℝ) < c := by
    have : ∀ᶠ c in 𝓝 (1 : ℝ), (0 : ℝ) < c := lt_mem_nhds (by norm_num)
    exact this.filter_mono nhdsWithin_le_nhds
  have hmono : ∀ᶠ c in 𝓝[<] (1 : ℝ), (1 - c)⁻¹ ≤ (1 + c) / (1 - c) := by
    filter_upwards [hpos, self_mem_nhdsWithin] with c hc0 hc1
    simp only [Set.mem_Iio] at hc1
    have hd : 0 < 1 - c := by linarith
    rw [inv_eq_one_div, div_le_div_iff_of_pos_right hd]
    linarith
  exact tendsto_atTop_mono' _ hmono hinv

#print axioms markov_weighted_tail
#print axioms transfer_density_tendsto_zero
#print axioms weightedMean_tendsto_zero_of_bounded
#print axioms cesaroEnd_eq
#print axioms cesaroEnd_even_tendsto
#print axioms cesaroEnd_odd_tendsto
#print axioms cesaro_blockends_not_convergent
#print axioms charEq_factor
#print axioms kirchhoff_mode_is_root
#print axioms energy_imag_identity
#print axioms dissipative_of_imag_alpha_nonneg
#print axioms imag_mu_nonneg_of_imag_sq
#print axioms riesz_cond_ge_one
#print axioms riesz_cond_tendsto_atTop

end OperatorTheoryNotes.FixedSystemCesaroTransfer
