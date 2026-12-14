import Mathlib

/-!
# Square-zero operators: complete Crouzeix bound; Cauchy-circle resolvent bound

## Part 1. Square-zero operators on a complex Hilbert space

Let `N` be a bounded operator on a complex Hilbert space with `N ^ 2 = 0`.

* `numRadius_eq_half_norm_of_sq_eq_zero`: the numerical radius of `N` equals `‖N‖ / 2`.
* `norm_add_mul_le_of_sq_eq_zero`: an abstract two-term estimate
  `‖X + Y N‖ ≤ α + β`, where `β` is a column bound for `(X, r Y)` and `α` a column bound
  for `(X†, r Y†)`, under `‖N‖ ≤ 2 r`, `Y N = N Y`, `X N† = N† X`.
* `norm_sum_mul_pow_le_two_mul_of_sq_eq_zero` (complete matrix Crouzeix bound for square-zero
  operators): if the coefficients `C m` commute with `N` and `N†`, `‖N‖ ≤ 2 r`, and
  `‖∑_{m<D} z ^ m • C m‖ ≤ M` on the circle `|z| = r`, then `‖∑_{m<D} C m N ^ m‖ ≤ 2 M`.
  Taking the Hilbert space `ℂ^k ⊗ H`, `C m = c_m ⊗ I` and `N = I ⊗ A` this is the bound
  `‖F(A)‖ ≤ 2 sup_{|z| = ‖A‖/2} ‖F(z)‖` for every `k × k` matrix polynomial `F`
  (the identification `‖c ⊗ I‖ = ‖c‖` is not formalized here). Only the values of `F` at the
  `D`-th roots of unity (scaled by `r`) are used, via a discrete Parseval identity.
* `norm_aeval_le_two_mul_of_sq_eq_zero`: the scalar case `‖p(N)‖ ≤ 2 sup_{|z| = ‖N‖/2} |p(z)|`,
  and `aeval_X_two_sharp`: the constant `2` is attained by `p(z) = z`.

Since `W(N)` is the disc of radius `w(N) = ‖N‖/2` (closed or open), this is the
complete-matrix Crouzeix inequality with constant `2` for square-zero operators; the constant is
sharp already for scalar polynomials. This is a known fact (it also follows from the similarity
`S⁻¹ N S = N / 2` with `S = 2 P_{ker N} + P_{(ker N)^⊥}`, `‖S‖ ‖S⁻¹‖ = 2`, and the matrix von
Neumann inequality); the proof here is direct and avoids dilation theory. General quadratic
operators `(A - λ₁)(A - λ₂) = 0` with `λ₁ ≠ λ₂` are not treated here.

## Part 2. Cauchy-circle bound under a Kreiss-type resolvent condition

In a complex Banach algebra, if `‖(z - A)⁻¹‖ ≤ K / (|z| - 1)` for `|z| > 1`, then
`‖p(A)‖ ≤ e (N + 1) K sup_{|z| ≤ 1} |p(z)|` for every polynomial of degree `≤ N`, `N ≥ 1`
(`norm_aeval_le_exp_one_mul_of_kreiss`). This is the classical Cauchy-integral argument on the
circle `|z| = 1 + 1/N` combined with the Bernstein-Walsh inequality; it is not Spijker's sharp
dimension-dependent constant `e N` (Spijker 1991), which is a different theorem.
-/

set_option linter.style.header false
set_option linter.style.longLine false

namespace OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix

open scoped InnerProductSpace ComplexConjugate Real
open Complex Finset

section SquareZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Orthogonal decomposition along the kernel of a bounded operator. -/
theorem exists_decomp_ker (N : E →L[ℂ] E) (v : E) :
    ∃ y ∈ N.ker, ∃ z ∈ (N.ker)ᗮ, v = y + z := by
  have : CompleteSpace N.ker := N.isClosed_ker.completeSpace_coe
  exact Submodule.exists_add_mem_mem_orthogonal (K := N.ker) v

omit [CompleteSpace E] in
theorem sq_zero_apply_mem_ker {N : E →L[ℂ] E} (hN : N * N = 0) (v : E) :
    N v ∈ N.ker := by
  change (N * N) v = 0
  rw [hN]; rfl

/-- For a square-zero operator, `|⟪x, N x⟫| ≤ (‖N‖ / 2) ‖x‖²`. -/
theorem norm_inner_apply_self_le_of_sq_eq_zero {N : E →L[ℂ] E} (hN : N * N = 0) (x : E) :
    ‖⟪x, N x⟫_ℂ‖ ≤ ‖N‖ / 2 * ‖x‖ ^ 2 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_decomp_ker N x
  have hNy : N y = 0 := hy
  have hu : N z ∈ N.ker := sq_zero_apply_mem_ker hN z
  have h1 : ⟪z, N z⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hu hz
  have hyz : ⟪y, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hy hz
  have hpy : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z hyz]
  rw [map_add, hNy, zero_add, inner_add_left, h1, add_zero, hpy]
  calc ‖⟪y, N z⟫_ℂ‖ ≤ ‖y‖ * ‖N z‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖N‖ * ‖z‖) := by gcongr; exact N.le_opNorm z
    _ ≤ ‖N‖ / 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
        have := norm_nonneg N
        nlinarith [sq_nonneg (‖y‖ - ‖z‖), mul_nonneg this (sq_nonneg (‖y‖ - ‖z‖))]

/-- Numerical radius `w(T) = sup_{‖x‖ = 1} |⟪x, T x⟫|`. -/
noncomputable def numRadius (T : E →L[ℂ] E) : ℝ :=
  ⨆ x : Metric.sphere (0 : E) 1, ‖⟪(x : E), T x⟫_ℂ‖

omit [CompleteSpace E] in
theorem norm_inner_apply_self_le_norm (T : E →L[ℂ] E) (x : Metric.sphere (0 : E) 1) :
    ‖⟪(x : E), T x⟫_ℂ‖ ≤ ‖T‖ := by
  have hx : ‖(x : E)‖ = 1 := by simp
  calc ‖⟪(x : E), T x⟫_ℂ‖ ≤ ‖(x : E)‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖(x : E)‖ * (‖T‖ * ‖(x : E)‖) := by gcongr; exact T.le_opNorm _
    _ = ‖T‖ := by rw [hx]; ring

omit [CompleteSpace E] in
theorem bddAbove_numRadius (T : E →L[ℂ] E) :
    BddAbove (Set.range fun x : Metric.sphere (0 : E) 1 => ‖⟪(x : E), T x⟫_ℂ‖) :=
  ⟨‖T‖, by rintro _ ⟨x, rfl⟩; exact norm_inner_apply_self_le_norm T x⟩

omit [CompleteSpace E] in
/-- Homogeneity: `|⟪x, T x⟫| ≤ w(T) ‖x‖²`. -/
theorem norm_inner_apply_self_le_numRadius (T : E →L[ℂ] E) (x : E) :
    ‖⟪x, T x⟫_ℂ‖ ≤ numRadius T * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  have hmem : c • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
  have hle := le_ciSup (bddAbove_numRadius T) ⟨c • x, hmem⟩
  have hcalc : ⟪c • x, T (c • x)⟫_ℂ = ((‖x‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪x, T x⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [c]; push_cast; ring
  simp only at hle
  rw [hcalc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  unfold numRadius
  have h2 : 0 < ‖x‖ ^ 2 := by positivity
  calc ‖⟪x, T x⟫_ℂ‖ = (‖x‖⁻¹ ^ 2 * ‖⟪x, T x⟫_ℂ‖) * ‖x‖ ^ 2 := by
        field_simp
    _ ≤ _ := by gcongr

/-- **Numerical radius of a square-zero operator**: `w(N) = ‖N‖ / 2`. -/
theorem numRadius_eq_half_norm_of_sq_eq_zero [Nontrivial E] {N : E →L[ℂ] E} (hN : N * N = 0) :
    numRadius N = ‖N‖ / 2 := by
  have : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  apply le_antisymm
  · apply ciSup_le
    intro x
    have hx : ‖(x : E)‖ = 1 := by simp
    have := norm_inner_apply_self_le_of_sq_eq_zero hN (x : E)
    rw [hx] at this; linarith
  · have hw0 : 0 ≤ numRadius N := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (Metric.sphere (0 : E) 1))
      exact (norm_nonneg _).trans (le_ciSup (bddAbove_numRadius N) x)
    suffices h : ‖N‖ ≤ 2 * numRadius N by linarith
    refine N.opNorm_le_bound (by positivity) fun v => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_decomp_ker N v
    have hNy : N y = 0 := hy
    obtain ⟨u, hu_def⟩ : ∃ u, u = N z := ⟨_, rfl⟩
    have hu : u ∈ N.ker := hu_def ▸ sq_zero_apply_mem_ker hN z
    have hNu : N u = 0 := hu
    have hzu : ⟪z, u⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hu hz
    have hyz : ⟪y, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hy hz
    have hpy : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z hyz]
    have hzle : ‖z‖ ≤ ‖y + z‖ := by
      have : ‖z‖ ^ 2 ≤ ‖y + z‖ ^ 2 := by rw [hpy]; nlinarith [sq_nonneg ‖y‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
    rw [map_add, hNy, zero_add, ← hu_def]
    -- test vector
    obtain ⟨x, hx_def⟩ : ∃ x : E, x = ((‖u‖ : ℝ) : ℂ) • z + ((‖z‖ : ℝ) : ℂ) • u := ⟨_, rfl⟩
    have hNx : N x = ((‖u‖ : ℝ) : ℂ) • u := by
      rw [hx_def, map_add, map_smul, map_smul, ← hu_def, hNu, smul_zero, add_zero]
    have hinner : ⟪x, N x⟫_ℂ = ((‖u‖ ^ 3 * ‖z‖ : ℝ) : ℂ) := by
      have huu : ⟪u, u⟫_ℂ = ((‖u‖ : ℝ) : ℂ) ^ 2 := by
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
      rw [hNx]
      simp only [hx_def, inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hzu,
        huu]
      push_cast
      ring1
    have hxn : ‖x‖ ^ 2 = 2 * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
      have horth : ⟪((‖u‖ : ℝ) : ℂ) • z, ((‖z‖ : ℝ) : ℂ) • u⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hzu]; simp
      rw [hx_def, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      ring
    have key := norm_inner_apply_self_le_numRadius N x
    rw [hinner, hxn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at key
    -- ‖u‖³‖z‖ ≤ w · 2 ‖u‖² ‖z‖²
    rcases (norm_nonneg u).eq_or_lt with hu0 | hu0
    · rw [← hu0]; positivity
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz0
    · exfalso
      have : z = 0 := norm_eq_zero.mp hz0.symm
      rw [hu_def, this, map_zero, norm_zero] at hu0
      exact lt_irrefl _ hu0
    have h3 : ‖u‖ ≤ 2 * numRadius N * ‖z‖ := by
      have hpos : 0 < ‖u‖ ^ 2 * ‖z‖ := by positivity
      have : ‖u‖ * (‖u‖ ^ 2 * ‖z‖) ≤ (2 * numRadius N * ‖z‖) * (‖u‖ ^ 2 * ‖z‖) := by
        nlinarith
      exact le_of_mul_le_mul_right this hpos
    calc ‖u‖ ≤ 2 * numRadius N * ‖z‖ := h3
      _ ≤ 2 * numRadius N * ‖y + z‖ := by gcongr

/-- Elementary Cauchy-Schwarz step used twice below. -/
theorem le_mul_of_sq_le_add {p a b c d A B : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : p ^ 2 ≤ a * b + c * d) (h1 : a ^ 2 + c ^ 2 ≤ A ^ 2) (h2 : b ^ 2 + d ^ 2 ≤ B ^ 2 * p ^ 2) :
    p ≤ A * B := by
  have hcs : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rcases hp.eq_or_lt with rfl | hp'
  · positivity
  have hsq : p ^ 2 * p ^ 2 ≤ (A * B) ^ 2 * p ^ 2 := by
    have h0 : 0 ≤ p ^ 2 := by positivity
    have : (p ^ 2) ^ 2 ≤ (a * b + c * d) ^ 2 := pow_le_pow_left₀ h0 h 2
    have hb : 0 ≤ b ^ 2 + d ^ 2 := by positivity
    nlinarith [mul_le_mul h1 h2 hb (sq_nonneg A)]
  have hp2 : 0 < p ^ 2 := by positivity
  have : p ^ 2 ≤ (A * B) ^ 2 := le_of_mul_le_mul_right hsq hp2
  exact (pow_le_pow_iff_left₀ hp (mul_nonneg hA hB) two_ne_zero).mp this

local notation T "†" => ContinuousLinearMap.adjoint T

/-- **Two-term estimate for square-zero operators.** Let `N ^ 2 = 0` with `‖N‖ ≤ 2 r`, and let
`Y N = N Y`, `N X† = X† N`. If `‖X w‖² + r² ‖Y w‖² ≤ β² ‖w‖²` and
`‖X† y‖² + r² ‖Y† y‖² ≤ α² ‖y‖²` for all vectors, then `‖X + Y N‖ ≤ α + β`. -/
theorem norm_add_mul_le_of_sq_eq_zero {N X Y : E →L[ℂ] E} (hN : N * N = 0) {r α β : ℝ}
    (hNr : ‖N‖ ≤ 2 * r) (hYN : Y * N = N * Y) (hXN : N * (X†) = (X†) * N)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ y, ‖(X†) y‖ ^ 2 + r ^ 2 * ‖(Y†) y‖ ^ 2 ≤ α ^ 2 * ‖y‖ ^ 2)
    (hβ : ∀ w, ‖X w‖ ^ 2 + r ^ 2 * ‖Y w‖ ^ 2 ≤ β ^ 2 * ‖w‖ ^ 2) :
    ‖X + Y * N‖ ≤ α + β := by
  refine (X + Y * N).opNorm_le_bound (by positivity) fun v => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_decomp_ker N v
  have hNy : N y = 0 := hy
  have hyz : ⟪y, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hy hz
  have hpy : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z hyz]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hNz : ‖(1 / 2 : ℂ) • N z‖ ≤ r * ‖z‖ := by
    rw [norm_smul, hhalf]
    have := N.le_opNorm z
    nlinarith [norm_nonneg z]
  obtain ⟨s, hs⟩ : ∃ s : E, s = X y + Y ((1 / 2 : ℂ) • N z) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : E, t = X z + (1 / 2 : ℂ) • N (Y z) := ⟨_, rfl⟩
  have hYNz : Y (N z) = N (Y z) := by
    change (Y * N) z = (N * Y) z
    rw [hYN]
  have hsplit : (X + Y * N) (y + z) = s + t := by
    change X (y + z) + Y (N (y + z)) = s + t
    rw [hs, ht, map_add, map_add, hNy, zero_add, map_smul, hYNz]
    module
  -- bound for `s`
  have hs_le : ‖s‖ ≤ ‖y + z‖ * α := by
    have h1 : ‖s‖ ^ 2 ≤ ‖y‖ * ‖(X†) s‖ + ‖z‖ * (r * ‖(Y†) s‖) := by
      have hre : ‖s‖ ^ 2 = RCLike.re ⟪s, s⟫_ℂ := norm_sq_eq_re_inner s
      have hexp : ⟪s, s⟫_ℂ = ⟪y, (X†) s⟫_ℂ + ⟪(1 / 2 : ℂ) • N z, (Y†) s⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        nth_rewrite 1 [hs]
        rw [inner_add_left]
      rw [hre, hexp, map_add]
      have ha := (RCLike.re_le_norm ⟪y, (X†) s⟫_ℂ).trans (norm_inner_le_norm _ _)
      have hb := (RCLike.re_le_norm ⟪(1 / 2 : ℂ) • N z, (Y†) s⟫_ℂ).trans (norm_inner_le_norm _ _)
      have hb' : ‖(1 / 2 : ℂ) • N z‖ * ‖(Y†) s‖ ≤ ‖z‖ * (r * ‖(Y†) s‖) := by
        have := mul_le_mul_of_nonneg_right hNz (norm_nonneg ((Y†) s))
        linarith
      linarith
    refine le_mul_of_sq_le_add (norm_nonneg _) (norm_nonneg _) hα0 h1 ?_ ?_
    · rw [hpy]
    · have := hα s
      nlinarith
  -- bound for `t`
  have ht_le : ‖t‖ ≤ β * ‖y + z‖ := by
    have hwker : (1 / 2 : ℂ) • N (Y z) ∈ N.ker := N.ker.smul_mem _ (sq_zero_apply_mem_ker hN _)
    have hXw : (X†) ((1 / 2 : ℂ) • N (Y z)) ∈ N.ker := by
      change N ((X†) _) = 0
      have hw0 : N ((1 / 2 : ℂ) • N (Y z)) = 0 := hwker
      change (N * (X†)) _ = 0
      rw [hXN]
      change (X†) (N _) = 0
      rw [hw0, map_zero]
    have horth : ⟪X z, (1 / 2 : ℂ) • N (Y z)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact Submodule.inner_left_of_mem_orthogonal hXw hz
    have hw : ‖(1 / 2 : ℂ) • N (Y z)‖ ≤ r * ‖Y z‖ := by
      rw [norm_smul, hhalf]
      have := N.le_opNorm (Y z)
      nlinarith [norm_nonneg (Y z)]
    have hsq : ‖t‖ ^ 2 ≤ (β * ‖y + z‖) ^ 2 := by
      rw [ht, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      have h1 := hβ z
      have h2 : ‖(1 / 2 : ℂ) • N (Y z)‖ * ‖(1 / 2 : ℂ) • N (Y z)‖ ≤ r ^ 2 * ‖Y z‖ ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hw
        nlinarith
      have h3 : ‖z‖ ^ 2 ≤ ‖y + z‖ ^ 2 := by rw [hpy]; nlinarith [sq_nonneg ‖y‖]
      have h4 : β ^ 2 * ‖z‖ ^ 2 ≤ β ^ 2 * ‖y + z‖ ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg β)
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  rw [hsplit]
  calc ‖s + t‖ ≤ ‖s‖ + ‖t‖ := norm_add_le _ _
    _ ≤ ‖y + z‖ * α + β * ‖y + z‖ := add_le_add hs_le ht_le
    _ = (α + β) * ‖y + z‖ := by ring

end SquareZero

section Parseval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Orthogonality of the characters of a cyclic group of order `n`. -/
theorem sum_conj_pow_mul_pow_pow {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (h1 : ‖ζ‖ = 1)
    {m l : ℕ} (hm : m < n) (hl : l < n) :
    ∑ j ∈ range n, (conj ζ ^ m * ζ ^ l) ^ j = if m = l then (n : ℂ) else 0 := by
  have hcz : conj ζ * ζ = 1 := by
    rw [Complex.conj_mul', h1]; norm_num
  split_ifs with hml
  · subst hml
    rw [← mul_pow, hcz, one_pow]
    simp
  · set q := conj ζ ^ m * ζ ^ l with hq
    have hqn : q ^ n = 1 := by
      rw [hq, mul_pow, ← pow_mul, ← pow_mul, mul_comm m n, mul_comm l n, pow_mul, pow_mul,
        ← map_pow, hζ.pow_eq_one, map_one, one_pow, one_pow, one_mul]
    have hq1 : q ≠ 1 := by
      intro hq1
      apply hml
      apply hζ.pow_inj hm hl
      calc ζ ^ m = ζ ^ m * q := by rw [hq1, mul_one]
        _ = (conj ζ * ζ) ^ m * ζ ^ l := by rw [hq]; ring
        _ = ζ ^ l := by rw [hcz, one_pow, one_mul]
    have hg := geom_sum_mul q n
    rw [hqn, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hq1)

/-- **Discrete Parseval identity** for vector-valued polynomials sampled at the scaled
`n`-th roots of unity (`D ≤ n`). -/
theorem sum_norm_sq_sum_pow_smul {ζ : ℂ} {n D : ℕ} (hζ : IsPrimitiveRoot ζ n) (h1 : ‖ζ‖ = 1)
    (hD : D ≤ n) (r : ℝ) (v : ℕ → V) :
    ∑ j ∈ range n, ‖∑ m ∈ range D, ((r : ℂ) * ζ ^ j) ^ m • v m‖ ^ 2
      = n * ∑ m ∈ range D, r ^ (2 * m) * ‖v m‖ ^ 2 := by
  have key : ∀ x : V, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    push_cast
    exact this
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← key]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
  have hterm : ∀ j l m : ℕ, ((r : ℂ) * ζ ^ j) ^ l * (conj (((r : ℂ) * ζ ^ j) ^ m) * ⟪v m, v l⟫_ℂ)
      = ((r : ℂ) ^ (m + l) * ⟪v m, v l⟫_ℂ) * (conj ζ ^ m * ζ ^ l) ^ j := by
    intro j l m
    simp only [map_pow, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ l ∈ range D, ∑ j ∈ range n, ∑ m ∈ range D,
      ((r : ℂ) ^ (m + l) * ⟪v m, v l⟫_ℂ) * (conj ζ ^ m * ζ ^ l) ^ j
      = (n : ℂ) * (((r ^ (2 * l) * ‖v l‖ ^ 2 : ℝ)) : ℂ) := by
    intro l hl
    rw [Finset.sum_comm]
    have hl' : l < n := lt_of_lt_of_le (mem_range.mp hl) hD
    have : ∀ m ∈ range D, ∑ j ∈ range n, ((r : ℂ) ^ (m + l) * ⟪v m, v l⟫_ℂ) * (conj ζ ^ m * ζ ^ l) ^ j
        = if m = l then ((r : ℂ) ^ (m + l) * ⟪v m, v l⟫_ℂ) * n else 0 := by
      intro m hm
      rw [← mul_sum, sum_conj_pow_mul_pow_pow hζ h1 (lt_of_lt_of_le (mem_range.mp hm) hD) hl']
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq']
    simp only [hl, ↓reduceIte]
    rw [key]
    push_cast
    ring
  rw [sum_congr rfl hinner]
  push_cast
  rfl

end Parseval

section CompleteCrouzeix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation T "†" => ContinuousLinearMap.adjoint T

omit [CompleteSpace E] in
/-- Coefficient (column) bound: if `‖∑_{m<D} z ^ m • C m‖ ≤ M` on `|z| = r` (`D ≥ 2`), then
`‖C 0 w‖² + r² ‖C 1 w‖² ≤ M² ‖w‖²`. Only the points `r ζ ^ j`, `ζ = e^{2πi/D}`, are used. -/
theorem column_bound_of_circle {C : ℕ → E →L[ℂ] E} {D : ℕ} (hD : 2 ≤ D) {r M : ℝ} (hr : 0 ≤ r)
    (hF : ∀ z : ℂ, ‖z‖ = r → ‖∑ m ∈ range D, z ^ m • C m‖ ≤ M) (w : E) :
    ‖C 0 w‖ ^ 2 + r ^ 2 * ‖C 1 w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by
  have hD0 : D ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp D hD0
  set ζ := Complex.exp (2 * Real.pi * I / D)
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hD0
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF (r : ℂ) (by simp [abs_of_nonneg hr]))
  have hpar := sum_norm_sq_sum_pow_smul hζ h1 le_rfl r (fun m => C m w)
  have hle : ∀ j ∈ range D, ‖∑ m ∈ range D, ((r : ℂ) * ζ ^ j) ^ m • C m w‖ ^ 2
      ≤ (M * ‖w‖) ^ 2 := by
    intro j _
    have hz : ‖(r : ℂ) * ζ ^ j‖ = r := by
      rw [norm_mul, norm_pow, h1, one_pow, mul_one]; simp [abs_of_nonneg hr]
    have heq : ∑ m ∈ range D, ((r : ℂ) * ζ ^ j) ^ m • C m w
        = (∑ m ∈ range D, ((r : ℂ) * ζ ^ j) ^ m • C m) w := by
      simp
    rw [heq]
    have := ((∑ m ∈ range D, ((r : ℂ) * ζ ^ j) ^ m • C m).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hF _ hz) (norm_nonneg w))
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hsum := sum_le_sum hle
  rw [hpar, sum_const, card_range, nsmul_eq_mul] at hsum
  have hsub : ∑ m ∈ ({0, 1} : Finset ℕ), r ^ (2 * m) * ‖C m w‖ ^ 2
      ≤ ∑ m ∈ range D, r ^ (2 * m) * ‖C m w‖ ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]; omega
    · intro m _ _; positivity
  rw [sum_pair (by norm_num)] at hsub
  simp only [mul_zero, pow_zero, one_mul, mul_one] at hsub
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have : ‖C 0 w‖ ^ 2 + r ^ 2 * ‖C 1 w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    have h2 : (D : ℝ) * (‖C 0 w‖ ^ 2 + r ^ 2 * ‖C 1 w‖ ^ 2) ≤ D * (M * ‖w‖) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hDpos
  linarith [mul_pow M ‖w‖ 2]

/-- **Complete (matrix-amplified) Crouzeix bound with constant `2` for square-zero operators.**
Let `N ^ 2 = 0`, `‖N‖ ≤ 2 r`, and let `C 0, …, C (D-1)` (`D ≥ 2`) commute with `N`, with their
adjoints commuting with `N` as well. If `‖∑_{m<D} z ^ m • C m‖ ≤ M` for all `|z| = r`, then
`‖∑_{m<D} C m * N ^ m‖ ≤ 2 M`. With `C m = c_m ⊗ I_H`, `N = I_k ⊗ A` on `ℂ^k ⊗ H` this is
`‖F(A)‖ ≤ 2 sup_{|z| = r} ‖F(z)‖` for every `k × k` matrix polynomial `F`. -/
theorem norm_sum_mul_pow_le_two_mul_of_sq_eq_zero {N : E →L[ℂ] E} (hN : N * N = 0) {r M : ℝ}
    (hr : 0 ≤ r) (hNr : ‖N‖ ≤ 2 * r) {C : ℕ → E →L[ℂ] E} {D : ℕ} (hD : 2 ≤ D)
    (hCN : ∀ m, C m * N = N * C m) (hCN' : ∀ m, N * (C m)† = (C m)† * N)
    (hF : ∀ z : ℂ, ‖z‖ = r → ‖∑ m ∈ range D, z ^ m • C m‖ ≤ M) :
    ‖∑ m ∈ range D, C m * N ^ m‖ ≤ 2 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF (r : ℂ) (by simp [abs_of_nonneg hr]))
  have hsum : ∑ m ∈ range D, C m * N ^ m = C 0 + C 1 * N := by
    rw [← sum_range_add_sum_Ico _ hD]
    have hz : ∑ m ∈ Ico 2 D, C m * N ^ m = 0 := by
      apply sum_eq_zero
      intro m hm
      have h2 : N ^ 2 = 0 := by rw [sq, hN]
      rw [pow_eq_zero_of_le (mem_Ico.mp hm).1 h2, mul_zero]
    rw [hz, add_zero, sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add]
  rw [hsum, two_mul]
  have hF' : ∀ z : ℂ, ‖z‖ = r → ‖∑ m ∈ range D, z ^ m • (C m)†‖ ≤ M := by
    intro z hz
    have : ∑ m ∈ range D, z ^ m • (C m)† = (∑ m ∈ range D, (conj z) ^ m • C m)† := by
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_smulₛₗ, map_pow, Complex.conj_conj]
    rw [this, LinearIsometryEquiv.norm_map]
    exact hF _ (by rw [Complex.norm_conj, hz])
  have hβ : ∀ w, ‖C 0 w‖ ^ 2 + r ^ 2 * ‖C 1 w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 :=
    column_bound_of_circle hD hr hF
  have hα : ∀ y, ‖ContinuousLinearMap.adjoint (C 0) y‖ ^ 2 + r ^ 2 * ‖ContinuousLinearMap.adjoint (C 1) y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 :=
    column_bound_of_circle (C := fun m => (C m)†) hD hr hF'
  exact norm_add_mul_le_of_sq_eq_zero hN hNr (hCN 1) (hCN' 0) hM hM hα hβ

/-- **Scalar case.** For `N ^ 2 = 0` and any polynomial `p`,
`‖p(N)‖ ≤ 2 sup_{|z| = ‖N‖/2} |p(z)|`. -/
theorem norm_aeval_le_two_mul_of_sq_eq_zero {N : E →L[ℂ] E} (hN : N * N = 0) (p : Polynomial ℂ)
    {M : ℝ} (hF : ∀ z : ℂ, ‖z‖ = ‖N‖ / 2 → ‖p.eval z‖ ≤ M) :
    ‖Polynomial.aeval N p‖ ≤ 2 * M := by
  have hD : p.natDegree < p.natDegree + 2 := by omega
  have haeval : Polynomial.aeval N p
      = ∑ m ∈ range (p.natDegree + 2), (p.coeff m • (1 : E →L[ℂ] E)) * N ^ m := by
    rw [Polynomial.aeval_eq_sum_range' hD]
    simp
  rw [haeval]
  refine norm_sum_mul_pow_le_two_mul_of_sq_eq_zero (r := ‖N‖ / 2) (M := M) hN (by positivity)
    (by linarith) (by omega)
    (fun m => by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    (fun m => by
      rw [map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint, star_one, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]) ?_
  intro z hz
  have : ∑ m ∈ range (p.natDegree + 2), z ^ m • p.coeff m • (1 : E →L[ℂ] E)
      = p.eval z • (1 : E →L[ℂ] E) := by
    rw [Polynomial.eval_eq_sum_range' hD, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    rw [smul_smul, mul_comm]
  rw [this, norm_smul]
  calc ‖p.eval z‖ * ‖(1 : E →L[ℂ] E)‖ ≤ ‖p.eval z‖ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ ≤ M := by rw [mul_one]; exact hF z hz

omit [CompleteSpace E] in
/-- The constant `2` is attained by `p(z) = z`: `‖N‖ = 2 · (‖N‖ / 2)`, while `|z| = ‖N‖ / 2`
on the circle. -/
theorem norm_aeval_X_eq_two_mul (N : E →L[ℂ] E) :
    ‖Polynomial.aeval N (Polynomial.X : Polynomial ℂ)‖ = 2 * (‖N‖ / 2) ∧
      ∀ z : ℂ, ‖z‖ = ‖N‖ / 2 → ‖(Polynomial.X : Polynomial ℂ).eval z‖ = ‖N‖ / 2 := by
  refine ⟨by simp; ring, fun z hz => by simpa using hz⟩

end CompleteCrouzeix

section Kreiss

open Metric Polynomial

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- Kreiss-type resolvent condition outside the closed unit disc:
`‖(z - A)⁻¹‖ ≤ K / (|z| - 1)` for `|z| > 1`. -/
def KreissOutside (A : 𝔸) (K : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ K / (‖z‖ - 1)

omit [CompleteSpace 𝔸] in
theorem KreissOutside.nonneg {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) : 0 ≤ K := by
  have h := (hK 2 (by norm_num)).2
  have : ‖(2 : ℂ)‖ - 1 = 1 := by norm_num
  rw [this, div_one] at h
  exact (norm_nonneg _).trans h

theorem KreissOutside.differentiableAt {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {z : ℂ}
    (hz : 1 < ‖z‖) : DifferentiableAt ℂ (resolvent A) z :=
  (spectrum.hasDerivAt_resolvent_const_left (hK z hz).1).differentiableAt

theorem KreissOutside.continuousOn_sphere {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {R : ℝ}
    (hR : 1 < R) : ContinuousOn (resolvent A) (sphere (0 : ℂ) R) := fun z hz =>
  (hK.differentiableAt (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hR)).continuousAt.continuousWithinAt

omit [CompleteSpace 𝔸] in
/-- `R(z) = z⁻¹ + z⁻¹ A R(z)` on the resolvent set, `z ≠ 0`. -/
theorem resolvent_eq_inv_smul_add (A : 𝔸) {z : ℂ} (hz : z ∈ resolventSet ℂ A) (hz0 : z ≠ 0) :
    resolvent A z = z⁻¹ • (1 : 𝔸) + z⁻¹ • (A * resolvent A z) := by
  have hu : IsUnit (algebraMap ℂ 𝔸 z - A) := spectrum.mem_resolventSet_iff.mp hz
  have h1 : (algebraMap ℂ 𝔸 z - A) * resolvent A z = 1 := Ring.mul_inverse_cancel _ hu
  rw [sub_mul, ← Algebra.smul_def] at h1
  have h2 : z • resolvent A z = 1 + A * resolvent A z := by rw [← h1]; abel
  rw [← smul_add, ← h2, smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- Left multiplication by a constant commutes with the circle integral. -/
theorem circleIntegral_const_mul (a : 𝔸) {f : ℂ → 𝔸} {R : ℝ} (hf : CircleIntegrable f 0 R) :
    (∮ z in C(0, R), a * f z) = a * ∮ z in C(0, R), f z := by
  simp only [circleIntegral]
  have := (ContinuousLinearMap.mul ℂ 𝔸 a).intervalIntegral_comp_comm hf.out
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [← this]
  congr 1
  ext θ
  rw [mul_smul_comm]

/-- **Contour integral of the resolvent.** Under the Kreiss-type condition,
`∮_{|z| = ρ} (z - A)⁻¹ dz = 2πi` for every `ρ > 1`. -/
theorem circleIntegral_resolvent {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {ρ : ℝ} (hρ : 1 < ρ) :
    (∮ z in C(0, ρ), resolvent A z) = (2 * π * I : ℂ) • (1 : 𝔸) := by
  have hK0 := hK.nonneg
  have heq : ∀ R, ρ ≤ R → (∮ z in C(0, R), resolvent A z) = ∮ z in C(0, ρ), resolvent A z := by
    intro R hR
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) hR
      Set.countable_empty ?_ ?_
    · intro z hz
      have : ρ ≤ ‖z‖ := by
        have := hz.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
      exact (hK.differentiableAt (by linarith)).continuousAt.continuousWithinAt
    · intro z hz
      have : ρ < ‖z‖ := by
        have := hz.1.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
      exact hK.differentiableAt (by linarith)
  have hbound : ∀ R, ρ ≤ R → 2 ≤ R →
      ‖(∮ z in C(0, R), resolvent A z) - (2 * π * I : ℂ) • (1 : 𝔸)‖
        ≤ 2 * π * ‖A‖ * K / (R - 1) := by
    intro R hρR h2R
    have hR1 : 1 < R := by linarith
    have hR0 : 0 < R := by linarith
    have hcont := hK.continuousOn_sphere hR1
    have hinv : ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) R) := fun z hz =>
      (continuousAt_inv₀ (by
        intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith)).continuousWithinAt
    have hcongr : (∮ z in C(0, R), resolvent A z)
        = ∮ z in C(0, R), (z⁻¹ • (1 : 𝔸) + z⁻¹ • (A * resolvent A z)) := by
      apply circleIntegral.integral_congr hR0.le
      intro z hz
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith
      exact resolvent_eq_inv_smul_add A (hK z (by linarith)).1 hz0
    have hi1 : CircleIntegrable (fun z : ℂ => z⁻¹ • (1 : 𝔸)) 0 R :=
      (hinv.smul continuousOn_const).circleIntegrable hR0.le
    have hi2 : CircleIntegrable (fun z : ℂ => z⁻¹ • (A * resolvent A z)) 0 R :=
      (hinv.smul (continuousOn_const.mul hcont)).circleIntegrable hR0.le
    rw [hcongr, circleIntegral.integral_add hi1 hi2, circleIntegral.integral_smul_const]
    have hc : (∮ z in C(0, R), z⁻¹) = 2 * π * I := by
      have := circleIntegral.integral_sub_center_inv (0 : ℂ) hR0.ne'
      simpa using this
    rw [hc, add_sub_cancel_left]
    have hle : ∀ z ∈ sphere (0 : ℂ) R, ‖z⁻¹ • (A * resolvent A z)‖ ≤ R⁻¹ * (‖A‖ * (K / (R - 1))) := by
      intro z hz
      have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      rw [norm_smul, norm_inv, hzn]
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      have := (hK z (by linarith)).2
      rwa [hzn] at this
    refine (circleIntegral.norm_integral_le_of_norm_le_const hR0.le hle).trans (le_of_eq ?_)
    field_simp
  -- conclude
  set δ := ‖(∮ z in C(0, ρ), resolvent A z) - (2 * π * I : ℂ) • (1 : 𝔸)‖ with hδ
  have hδ0 : δ ≤ 0 := by
    by_contra hpos
    replace hpos : 0 < δ := lt_of_not_ge hpos
    set c := 2 * π * ‖A‖ * K with hc
    have hc0 : 0 ≤ c := by positivity
    set R := max ρ 2 + c / δ + 1 with hR
    have hρR : ρ ≤ R := by
      have := le_max_left ρ 2; have : 0 ≤ c / δ := by positivity
      linarith
    have h2R : 2 ≤ R := by
      have := le_max_right ρ 2; have : 0 ≤ c / δ := by positivity
      linarith
    have hb := hbound R hρR h2R
    rw [heq R hρR] at hb
    have hR1 : 0 < R - 1 := by linarith
    have : c / (R - 1) < δ := by
      rw [div_lt_iff₀ hR1]
      have : c / δ < R - 1 := by rw [hR]; have := le_max_right ρ 2; linarith
      have := (div_lt_iff₀ hpos).mp this
      linarith
    linarith
  have : δ = 0 := le_antisymm hδ0 (norm_nonneg _)
  rw [hδ] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- The polynomial remainder `(p(z) - p(A)) (z - A)⁻¹`, written as an entire function of `z`. -/
noncomputable def polyRemainder (A : 𝔸) (p : ℂ[X]) (z : ℂ) : 𝔸 :=
  ∑ m ∈ range (p.natDegree + 1), p.coeff m • ∑ i ∈ range m, z ^ i • A ^ (m - 1 - i)

omit [CompleteSpace 𝔸] in
theorem differentiable_polyRemainder (A : 𝔸) (p : ℂ[X]) :
    Differentiable ℂ (polyRemainder A p) := by
  unfold polyRemainder
  fun_prop

omit [CompleteSpace 𝔸] in
theorem eval_smul_resolvent_eq (A : 𝔸) (p : ℂ[X]) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    p.eval z • resolvent A z = aeval A p * resolvent A z + polyRemainder A p z := by
  have hu : IsUnit (algebraMap ℂ 𝔸 z - A) := spectrum.mem_resolventSet_iff.mp hz
  have h1 : (algebraMap ℂ 𝔸 z - A) * resolvent A z = 1 := Ring.mul_inverse_cancel _ hu
  have hgeom : ∀ m : ℕ, (algebraMap ℂ 𝔸 z) ^ m - A ^ m
      = (∑ i ∈ range m, z ^ i • A ^ (m - 1 - i)) * (algebraMap ℂ 𝔸 z - A) := by
    intro m
    rw [← (Algebra.commute_algebraMap_left z A).geom_sum₂_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← map_pow, Algebra.smul_def]
  have hev : p.eval z • (1 : 𝔸) = aeval (algebraMap ℂ 𝔸 z) p := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one]
  have hdiff : p.eval z • (1 : 𝔸) - aeval A p
      = (polyRemainder A p z) * (algebraMap ℂ 𝔸 z - A) := by
    rw [hev, aeval_eq_sum_range, aeval_eq_sum_range, ← sum_sub_distrib, polyRemainder, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [← smul_sub, hgeom, smul_mul_assoc]
  have : p.eval z • resolvent A z - aeval A p * resolvent A z = polyRemainder A p z := by
    have e1 : p.eval z • resolvent A z = (p.eval z • (1 : 𝔸)) * resolvent A z := by
      rw [smul_mul_assoc, one_mul]
    rw [e1, ← sub_mul, hdiff, mul_assoc, h1, mul_one]
  rw [← this]; abel

/-- **Cauchy integral formula for polynomials of `A`** under the Kreiss-type condition:
`∮_{|z| = ρ} p(z) (z - A)⁻¹ dz = 2πi p(A)` for `ρ > 1`. -/
theorem circleIntegral_eval_smul_resolvent {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) (p : ℂ[X])
    {ρ : ℝ} (hρ : 1 < ρ) :
    (∮ z in C(0, ρ), p.eval z • resolvent A z) = (2 * π * I : ℂ) • aeval A p := by
  have hρ0 : 0 < ρ := by linarith
  have hcont := hK.continuousOn_sphere hρ
  have hcongr : (∮ z in C(0, ρ), p.eval z • resolvent A z)
      = ∮ z in C(0, ρ), (aeval A p * resolvent A z + polyRemainder A p z) := by
    apply circleIntegral.integral_congr hρ0.le
    intro z hz
    have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    exact eval_smul_resolvent_eq A p (hK z (by linarith)).1
  have hi1 : CircleIntegrable (fun z => aeval A p * resolvent A z) 0 ρ :=
    (continuousOn_const.mul hcont).circleIntegrable hρ0.le
  have hQ := differentiable_polyRemainder A p
  have hi2 : CircleIntegrable (polyRemainder A p) 0 ρ :=
    hQ.continuous.continuousOn.circleIntegrable hρ0.le
  rw [hcongr, circleIntegral.integral_add hi1 hi2,
    circleIntegral_const_mul _ (hcont.circleIntegrable hρ0.le), circleIntegral_resolvent hK hρ,
    circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0.le Set.countable_empty
      hQ.continuous.continuousOn (fun z _ => hQ z), add_zero, mul_smul_comm, mul_one]

/-- **Cauchy-circle estimate.** Under the Kreiss-type condition, for `ρ > 1` and
`|p| ≤ M_ρ` on `|z| = ρ`, `‖p(A)‖ ≤ ρ M_ρ K / (ρ - 1)`. -/
theorem norm_aeval_le_of_kreiss {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) (p : ℂ[X]) {ρ Mρ : ℝ}
    (hρ : 1 < ρ) (hp : ∀ z : ℂ, ‖z‖ = ρ → ‖p.eval z‖ ≤ Mρ) :
    ‖aeval A p‖ ≤ ρ * Mρ * K / (ρ - 1) := by
  have hρ0 : 0 < ρ := by linarith
  have hK0 := hK.nonneg
  have hM0 : 0 ≤ Mρ := (norm_nonneg _).trans (hp (ρ : ℂ) (by simp [abs_of_pos hρ0]))
  have hle : ∀ z ∈ sphere (0 : ℂ) ρ, ‖p.eval z • resolvent A z‖ ≤ Mρ * (K / (ρ - 1)) := by
    intro z hz
    have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
    rw [norm_smul]
    have h2 := (hK z (by linarith)).2
    rw [hzn] at h2
    exact mul_le_mul (hp z hzn) h2 (norm_nonneg _) hM0
  have h := circleIntegral.norm_integral_le_of_norm_le_const hρ0.le hle
  rw [circleIntegral_eval_smul_resolvent hK p hρ, norm_smul] at h
  have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2pi] at h
  have hpi : 0 < 2 * π := by positivity
  have : ‖aeval A p‖ ≤ ρ * (Mρ * (K / (ρ - 1))) := by
    have h' : 2 * π * ‖aeval A p‖ ≤ 2 * π * (ρ * (Mρ * (K / (ρ - 1)))) := by linarith
    exact le_of_mul_le_mul_left h' hpi
  calc ‖aeval A p‖ ≤ ρ * (Mρ * (K / (ρ - 1))) := this
    _ = ρ * Mρ * K / (ρ - 1) := by ring

/-- **Bernstein-Walsh inequality** for complex polynomials: if `deg p ≤ N` and `|p| ≤ M` on the
closed unit disc, then `|p(z)| ≤ |z| ^ N M` for `|z| ≥ 1`. -/
theorem norm_eval_le_pow_mul (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) {M : ℝ}
    (hp : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖p.eval w‖ ≤ M) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ ≤ ‖z‖ ^ N * M := by
  set q := reflect N p
  have hid : ∀ x : ℂ, x ≠ 0 → q.eval x⁻¹ * x ^ N = p.eval x := by
    intro x hx
    have := invertibleOfNonzero hx
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) x N p hN
    rw [invOf_eq_inv] at this
    exact this
  have hcircle : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖q.eval w‖ ≤ M := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
    have := hid w⁻¹ (inv_ne_zero hw0)
    rw [inv_inv] at this
    have hn : ‖q.eval w‖ * ‖w⁻¹‖ ^ N = ‖p.eval w⁻¹‖ := by rw [← norm_pow, ← norm_mul, this]
    rw [norm_inv, hw, inv_one, one_pow, mul_one] at hn
    rw [hn]
    exact hp _ (by rw [norm_inv, hw, inv_one])
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hmem : z⁻¹ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (q.differentiable.diffContOnCl) hcircle hmem
  rw [← hid z hz0, norm_mul, norm_pow]
  have : 0 ≤ ‖z‖ ^ N := by positivity
  nlinarith

/-- **Polynomial bound under the Kreiss-type resolvent condition.** In a complex Banach algebra,
if `‖(z - A)⁻¹‖ ≤ K / (|z| - 1)` for `|z| > 1`, then for every polynomial of degree `≤ N`
(`N ≥ 1`), `‖p(A)‖ ≤ e (N + 1) K sup_{|w| ≤ 1} |p(w)|`. (Cauchy integral on `|z| = 1 + 1/N`.) -/
theorem norm_aeval_le_exp_one_mul_of_kreiss {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) (p : ℂ[X])
    {N : ℕ} (hN1 : 1 ≤ N) (hN : p.natDegree ≤ N) {M : ℝ}
    (hp : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖p.eval w‖ ≤ M) :
    ‖aeval A p‖ ≤ Real.exp 1 * (N + 1) * K * M := by
  have hK0 := hK.nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hp 0 (by simp))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set ρ : ℝ := 1 + 1 / N with hρ
  have hρ1 : 1 < ρ := by rw [hρ]; have : 0 < 1 / (N : ℝ) := by positivity
                         linarith
  have hρ0 : 0 < ρ := by linarith
  have hbd := norm_aeval_le_of_kreiss hK p (Mρ := ρ ^ N * M) hρ1 (fun z hz => by
    have := norm_eval_le_pow_mul p hN hp (z := z) (by rw [hz]; exact hρ1.le)
    rwa [hz] at this)
  have hcalc : ρ * (ρ ^ N * M) * K / (ρ - 1) = ρ ^ N * ((N : ℝ) + 1) * K * M := by
    rw [hρ]; field_simp; ring
  rw [hcalc] at hbd
  have hexp : ρ ^ N ≤ Real.exp 1 := by
    have h1 : ρ ≤ Real.exp (1 / N) := by
      rw [hρ, add_comm]; exact Real.add_one_le_exp _
    calc ρ ^ N ≤ Real.exp (1 / N) ^ N := pow_le_pow_left₀ hρ0.le h1 N
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  calc ‖aeval A p‖ ≤ ρ ^ N * ((N : ℝ) + 1) * K * M := hbd
    _ ≤ Real.exp 1 * ((N : ℝ) + 1) * K * M := by gcongr

/-- **Power bound** (Kreiss-type condition): `‖A ^ n‖ ≤ e (n + 1) K` for `n ≥ 1`. -/
theorem norm_pow_le_exp_one_mul_of_kreiss {A : 𝔸} {K : ℝ} (hK : KreissOutside A K) {n : ℕ}
    (hn : 1 ≤ n) : ‖A ^ n‖ ≤ Real.exp 1 * (n + 1) * K := by
  have := norm_aeval_le_exp_one_mul_of_kreiss hK (X ^ n) hn (by simp) (M := 1) (fun w hw => by
    simp only [eval_pow, eval_X, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw)
  simpa using this

end Kreiss


end OperatorTheoryNotes.SpijkerResolventAndQuadraticCrouzeix
