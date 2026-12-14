import Mathlib

/-!
# Hyponormal operators, Halmos's third problem, and strong limits of nilpotents

This module collects exactly provable statements around three questions that remain
after the proposed counterexample to the invariant subspace problem.

## Hyponormal operators

An operator `T` on a complex Hilbert space is *hyponormal* if `‖T† x‖ ≤ ‖T x‖` for all `x`
(equivalently `T†T - TT† ≥ 0`). We prove:

* normal operators are hyponormal (`IsStarNormal.isHyponormal`);
* hyponormality is invariant under `T ↦ T - λ`;
* `ker T ⊆ ker T†`, and `T x = λ x` implies `T† x = conj λ • x`;
* eigenvectors for distinct eigenvalues are orthogonal;
* paranormality `‖T x‖² ≤ ‖T² x‖ ‖x‖` and the power inequality
  `‖T x‖ⁿ ‖x‖ ≤ ‖Tⁿ x‖ ‖x‖ⁿ`;
* `‖Tⁿ‖ = ‖T‖ⁿ`, the spectral radius equals `‖T‖`, and a quasinilpotent (in particular
  a nilpotent) hyponormal operator is zero.

Consequently a quasinilpotent operator can never be a nonzero hyponormal operator. Whether every
hyponormal operator has a nontrivial closed invariant subspace is **OPEN** and is not
addressed here.

## Halmos's third problem

Is the inverse of an invertible intransitive operator intransitive? This is **OPEN** in general;
see Ji–Jiang–Wang, arXiv:2610.12857 (Theorems 3.6, 4.1), and Fang–Hou–Jiang–Zhang,
arXiv:2506.15270 and arXiv:2610.11202.
We formalize elementary reductions:

* if `S` is a strong (pointwise) limit of polynomials in `T`, every closed `T`-invariant
  subspace is `S`-invariant (norm limits are a special case);
* if `T M = M` then `T⁻¹ M = M`;
* for an idempotent `p` with `p t p = t p` and `t` a unit with inverse `s`, the identity
  `p = t p s p + p t (1 - p) s p`; hence `p t (1 - p) = 0` forces `(1 - p) s p = 0`, and the
  range of `p` lies in `t(range p) + range (p t (1 - p))` (codimension at most the rank
  of the corner);
* the compressions are one-sided invertible (Fang–Hou–Jiang–Zhang, arXiv:2610.11202,
  Lemma `lrinv`), and `T(⋂ₙ range Tⁿ) = ⋂ₙ range Tⁿ` for injective `T`;
* the block identity behind the bilateral-shift type example of arXiv:2610.11202:
  if `b a = 1` then `!![a, 1; 0, b]` is invertible with inverse `!![b, -1; 1 - a b, a]`.

Theorem D of arXiv:2610.11202 (rank-one corner implies intransitive inverse) is proved in the
source via Cowen–Douglas theory and a rationality criterion. An elementary proof of a stronger
version (arbitrary idempotent, explicit invariant subspace) is formalized in
`HalmosThirdProblemRankOne.exists_closed_inv_invariant_of_rank_one_corner`.

## Strong versus norm limits of nilpotent operators

On `ℓ²(ℕ, ℂ)` the truncated backward shifts `S_N` (`S_N e_{k+1} = e_k` for `k + 1 < N`,
all other basis vectors to `0`) satisfy `S_N ^ N = 0`, `‖S_N‖ ≤ 1`, `S_N → S` strongly,
`‖S_N - S‖ ≥ 1` for `N ≥ 1` (no norm convergence), while the strong limit `S` (backward shift)
has every `λ` with `‖λ‖ < 1` as an eigenvalue and spectral radius `1`.
-/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology ContinuousLinearMap

namespace OperatorTheoryNotes.HyponormalAndHalmosInvariance

section Hyponormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator is hyponormal if `‖T† x‖ ≤ ‖T x‖` for every vector `x`. -/
def IsHyponormal (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, ‖adjoint T x‖ ≤ ‖T x‖

/-- Hyponormality in quadratic-form form: `⟪TT† x, x⟫ ≤ ⟪T†T x, x⟫`. -/
theorem isHyponormal_iff_re_inner (T : H →L[ℂ] H) :
    IsHyponormal T ↔ ∀ x : H,
      RCLike.re ⟪(T ∘L adjoint T) x, x⟫_ℂ ≤ RCLike.re ⟪(adjoint T ∘L T) x, x⟫_ℂ := by
  have h1 : ∀ x, ‖adjoint T x‖ ^ 2 = RCLike.re ⟪(T ∘L adjoint T) x, x⟫_ℂ := fun x => by
    have := apply_norm_sq_eq_inner_adjoint_left (adjoint T) x
    rwa [adjoint_adjoint] at this
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · rw [← h1, ← apply_norm_sq_eq_inner_adjoint_left]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  · have := h x
    rw [← h1, ← apply_norm_sq_eq_inner_adjoint_left] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- Normal operators are hyponormal (with equality `‖T† x‖ = ‖T x‖`). -/
theorem norm_adjoint_apply_of_isStarNormal (T : H →L[ℂ] H) [IsStarNormal T] (x : H) :
    ‖adjoint T x‖ = ‖T x‖ := by
  have hc : adjoint T * T = T * adjoint T := by
    rw [← star_eq_adjoint]; exact (star_comm_self' T)
  have h1 := apply_norm_sq_eq_inner_adjoint_left (adjoint T) x
  have h2 := apply_norm_sq_eq_inner_adjoint_left T x
  rw [adjoint_adjoint] at h1
  have : ‖adjoint T x‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [h1, h2]
    have : (T ∘L adjoint T) = (adjoint T ∘L T) := by
      change T * adjoint T = adjoint T * T; exact hc.symm
    rw [this]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem IsStarNormal.isHyponormal (T : H →L[ℂ] H) [IsStarNormal T] : IsHyponormal T :=
  fun x => (norm_adjoint_apply_of_isStarNormal T x).le

/-- Translation identity for hyponormality: `‖T† x - conj λ x‖ ≤ ‖T x - λ x‖`. -/
theorem IsHyponormal.norm_adjoint_sub_le {T : H →L[ℂ] H} (hT : IsHyponormal T) (c : ℂ)
    (x : H) : ‖adjoint T x - (starRingEnd ℂ c) • x‖ ≤ ‖T x - c • x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (hT x) 2
  have hcross : RCLike.re ⟪adjoint T x, (starRingEnd ℂ c) • x⟫_ℂ =
      RCLike.re ⟪T x, c • x⟫_ℂ := by
    rw [inner_smul_right, inner_smul_right, adjoint_inner_left, ← inner_conj_symm x (T x)]
    rw [← map_mul, RCLike.conj_re]
  have hn : ‖(starRingEnd ℂ c) • x‖ = ‖c • x‖ := by
    rw [norm_smul, norm_smul, Complex.norm_conj]
  rw [hcross, hn]
  linarith

theorem IsHyponormal.sub_smul_one {T : H →L[ℂ] H} (hT : IsHyponormal T) (c : ℂ) :
    IsHyponormal (T - c • (1 : H →L[ℂ] H)) := by
  intro x
  have hadj : adjoint (T - c • (1 : H →L[ℂ] H)) =
      adjoint T - (starRingEnd ℂ c) • (1 : H →L[ℂ] H) := by
    rw [← star_eq_adjoint, ← star_eq_adjoint, star_sub, star_smul, star_one]
    rfl
  rw [hadj]
  simpa using hT.norm_adjoint_sub_le c x

theorem IsHyponormal.ker_le_ker_adjoint {T : H →L[ℂ] H} (hT : IsHyponormal T) {x : H}
    (hx : T x = 0) : adjoint T x = 0 := by
  have := hT x
  rw [hx, norm_zero] at this
  exact norm_le_zero_iff.1 this

/-- An eigenvector of a hyponormal operator is an eigenvector of the adjoint, with the
conjugate eigenvalue. -/
theorem IsHyponormal.adjoint_apply_of_eigen {T : H →L[ℂ] H} (hT : IsHyponormal T) {c : ℂ}
    {x : H} (hx : T x = c • x) : adjoint T x = (starRingEnd ℂ c) • x := by
  have := hT.norm_adjoint_sub_le c x
  rw [hx, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Eigenvectors of a hyponormal operator for distinct eigenvalues are orthogonal. -/
theorem IsHyponormal.inner_eq_zero_of_eigen {T : H →L[ℂ] H} (hT : IsHyponormal T)
    {c d : ℂ} {x y : H} (hx : T x = c • x) (hy : T y = d • y) (hcd : c ≠ d) :
    ⟪x, y⟫_ℂ = 0 := by
  have hy' := hT.adjoint_apply_of_eigen hy
  have key : ⟪T x, y⟫_ℂ = ⟪x, adjoint T y⟫_ℂ := (adjoint_inner_right T x y).symm
  rw [hx, hy', inner_smul_left, inner_smul_right] at key
  have : (starRingEnd ℂ c - starRingEnd ℂ d) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, key, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd ((starRingEnd ℂ).injective (sub_eq_zero.1 h)) hcd
  · exact h

/-- Paranormality of hyponormal operators: `‖T x‖² ≤ ‖T (T x)‖ ‖x‖`. -/
theorem IsHyponormal.norm_sq_le {T : H →L[ℂ] H} (hT : IsHyponormal T) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖T (T x)‖ * ‖x‖ := by
  rw [apply_norm_sq_eq_inner_adjoint_left]
  calc RCLike.re ⟪(adjoint T ∘L T) x, x⟫_ℂ ≤ ‖adjoint T (T x)‖ * ‖x‖ :=
        re_inner_le_norm _ _
    _ ≤ ‖T (T x)‖ * ‖x‖ := mul_le_mul_of_nonneg_right (hT (T x)) (norm_nonneg _)

/-- Monotonicity of the ratios `‖T^{n+1} x‖ / ‖T^n x‖`, in multiplicative form. -/
theorem IsHyponormal.norm_mul_norm_pow_le {T : H →L[ℂ] H} (hT : IsHyponormal T) (x : H) :
    ∀ n : ℕ, ‖T x‖ * ‖(T ^ n) x‖ ≤ ‖(T ^ (n + 1)) x‖ * ‖x‖
  | 0 => by simp [mul_comm]
  | n + 1 => by
    have ih := hT.norm_mul_norm_pow_le x n
    have hp := hT.norm_sq_le ((T ^ n) x)
    have e1 : T ((T ^ n) x) = (T ^ (n + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
    have e2 : T ((T ^ (n + 1)) x) = (T ^ (n + 2)) x := by rw [pow_succ' T (n + 1), mul_apply_eq_comp]
    rw [e1, e2] at hp
    set a := ‖T x‖
    set b := ‖(T ^ n) x‖
    set c := ‖(T ^ (n + 1)) x‖
    set d := ‖(T ^ (n + 2)) x‖
    set e := ‖x‖
    have ha : 0 ≤ a := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    rcases (show (0:ℝ) ≤ c from norm_nonneg _).eq_or_lt with hc | hc
    · rw [← hc, mul_zero]; exact mul_nonneg hd (norm_nonneg _)
    · have : a * c * c ≤ d * e * c := by
        calc a * c * c = a * c ^ 2 := by ring
          _ ≤ a * (d * b) := mul_le_mul_of_nonneg_left hp ha
          _ = d * (a * b) := by ring
          _ ≤ d * (c * e) := mul_le_mul_of_nonneg_left ih hd
          _ = d * e * c := by ring
      exact le_of_mul_le_mul_right this hc

/-- Power inequality: `‖T x‖ⁿ ‖x‖ ≤ ‖Tⁿ x‖ ‖x‖ⁿ`. -/
theorem IsHyponormal.norm_pow_mul_le {T : H →L[ℂ] H} (hT : IsHyponormal T) (x : H) :
    ∀ n : ℕ, ‖T x‖ ^ n * ‖x‖ ≤ ‖(T ^ n) x‖ * ‖x‖ ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := hT.norm_pow_mul_le x n
    have hm := hT.norm_mul_norm_pow_le x n
    calc ‖T x‖ ^ (n + 1) * ‖x‖ = ‖T x‖ * (‖T x‖ ^ n * ‖x‖) := by ring
      _ ≤ ‖T x‖ * (‖(T ^ n) x‖ * ‖x‖ ^ n) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = (‖T x‖ * ‖(T ^ n) x‖) * ‖x‖ ^ n := by ring
      _ ≤ (‖(T ^ (n + 1)) x‖ * ‖x‖) * ‖x‖ ^ n :=
          mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg _) _)
      _ = ‖(T ^ (n + 1)) x‖ * ‖x‖ ^ (n + 1) := by ring

/-- Hyponormal operators are normaloid: `‖Tⁿ‖ = ‖T‖ⁿ` for `n ≥ 1`. -/
theorem IsHyponormal.norm_pow {T : H →L[ℂ] H} (hT : IsHyponormal T) {n : ℕ} (hn : 0 < n) :
    ‖T ^ n‖ = ‖T‖ ^ n := by
  refine le_antisymm (norm_pow_le' T hn) ?_
  set C := ‖T ^ n‖ ^ (n⁻¹ : ℝ) with hC
  have hC0 : 0 ≤ C := Real.rpow_nonneg (norm_nonneg _) _
  have hCn : C ^ n = ‖T ^ n‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'
  have hb : ‖T‖ ≤ C := by
    refine opNorm_le_bound _ hC0 fun x => ?_
    rcases (norm_nonneg x).eq_or_lt with hx | hx
    · have : x = 0 := norm_eq_zero.1 hx.symm
      simp [this]
    · have h1 := hT.norm_pow_mul_le x n
      have h2 : ‖(T ^ n) x‖ ≤ ‖T ^ n‖ * ‖x‖ := le_opNorm _ _
      have h3 : ‖T x‖ ^ n * ‖x‖ ≤ (C * ‖x‖) ^ n * ‖x‖ := by
        calc ‖T x‖ ^ n * ‖x‖ ≤ ‖(T ^ n) x‖ * ‖x‖ ^ n := h1
          _ ≤ ‖T ^ n‖ * ‖x‖ * ‖x‖ ^ n :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
          _ = (C * ‖x‖) ^ n * ‖x‖ := by
              rw [mul_pow, hCn, mul_assoc, mul_assoc, ← pow_succ', pow_succ]
      have h4 := le_of_mul_le_mul_right h3 hx
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC0 hx.le) hn.ne').1 h4
  calc ‖T‖ ^ n ≤ C ^ n := pow_le_pow_left₀ (norm_nonneg _) hb n
    _ = ‖T ^ n‖ := hCn

/-- The spectral radius of a hyponormal operator equals its norm. -/
theorem IsHyponormal.spectralRadius_eq_nnnorm {T : H →L[ℂ] H} (hT : IsHyponormal T) :
    spectralRadius ℂ T = ‖T‖₊ := by
  refine tendsto_nhds_unique (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnn : ‖T ^ n‖₊ = ‖T‖₊ ^ n := by
    ext; simp [hT.norm_pow hn]
  rw [hnn, ENNReal.coe_pow, one_div, ENNReal.pow_rpow_inv_natCast hn.ne']

/-- A quasinilpotent hyponormal operator is zero. -/
theorem IsHyponormal.eq_zero_of_spectralRadius_eq_zero {T : H →L[ℂ] H} (hT : IsHyponormal T)
    (h : spectralRadius ℂ T = 0) : T = 0 := by
  rw [hT.spectralRadius_eq_nnnorm, ENNReal.coe_eq_zero] at h
  exact nnNorm_eq_zero.1 h

/-- Gelfand-limit form: if `‖Tⁿ‖^{1/n} → 0` and `T` is hyponormal, then `T = 0`. -/
theorem IsHyponormal.eq_zero_of_tendsto {T : H →L[ℂ] H} (hT : IsHyponormal T)
    (h : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)) : T = 0 := by
  have hc : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖T‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hT.norm_pow hn, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']
  exact norm_eq_zero.1 (tendsto_nhds_unique hc h)

/-- A nilpotent hyponormal operator is zero. -/
theorem IsHyponormal.eq_zero_of_pow_eq_zero {T : H →L[ℂ] H} (hT : IsHyponormal T) {n : ℕ}
    (h : T ^ n = 0) : T = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `T ^ 0 = 1 = 0` forces the space to be trivial
    have h1 : (1 : H →L[ℂ] H) = 0 := by simpa using h
    ext x
    have := congrArg (fun A : H →L[ℂ] H => A (T x)) h1
    exact this
  · have := hT.norm_pow hn
    rw [h, norm_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff hn.ne' |>.1 this.symm)

end Hyponormal

section Halmos

/-- Strong limits of polynomials: if `S x = lim Aₙ x` for every `x`, with every `Aₙ` in the
algebra generated by `T`, then every closed `T`-invariant subspace is `S`-invariant.
Norm limits are a special case. -/
theorem mapsTo_of_tendsto_adjoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T S : E →L[ℂ] E) (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (hTM : ∀ x ∈ M, T x ∈ M) (A : ℕ → E →L[ℂ] E)
    (hA : ∀ n, A n ∈ Algebra.adjoin ℂ ({T} : Set (E →L[ℂ] E)))
    (hlim : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (S x))) :
    ∀ x ∈ M, S x ∈ M := by
  let inv : Subalgebra ℂ (E →L[ℂ] E) :=
    { carrier := {B | ∀ x ∈ M, B x ∈ M}
      mul_mem' := fun {B C} hB hC x hx => hB _ (hC x hx)
      add_mem' := fun {B C} hB hC x hx => M.add_mem (hB x hx) (hC x hx)
      algebraMap_mem' := fun r x hx => by
        simp only [Algebra.algebraMap_eq_smul_one, smul_apply]
        exact M.smul_mem r hx }
  have hle : Algebra.adjoin ℂ ({T} : Set (E →L[ℂ] E)) ≤ inv :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hTM)
  intro x hx
  exact hM.mem_of_tendsto (hlim x) (Eventually.of_forall fun n => hle (hA n) x hx)

/-- Norm-closure version. -/
theorem mapsTo_of_mem_closure_adjoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T S : E →L[ℂ] E) (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (hTM : ∀ x ∈ M, T x ∈ M)
    (hS : S ∈ closure (Algebra.adjoin ℂ ({T} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E))) :
    ∀ x ∈ M, S x ∈ M := by
  obtain ⟨A, hA, hlim⟩ := mem_closure_iff_seq_limit.1 hS
  refine mapsTo_of_tendsto_adjoin T S M hM hTM A hA fun x => ?_
  exact ((apply ℂ E x).continuous.tendsto S).comp hlim

/-- If `T M = M` and `s` is a two-sided inverse of `t`, then `s M = M`. -/
theorem image_inv_eq_of_image_eq {X : Type*} (t s : X → X) (hst : ∀ x, s (t x) = x)
    (M : Set X) (hM : t '' M = M) : s '' M = M := by
  conv_lhs => rw [← hM]
  rw [Set.image_image]
  simp [hst]

/-- The algebraic decomposition `p = t p s p + p t (1 - p) s p` for an idempotent `p`
with `p t p = t p` and `t s = 1`. -/
theorem idempotent_decomposition {R : Type*} [Ring R] {p t s : R} (hpt : p * t * p = t * p)
    (hts : t * s = 1) (hp : p * p = p) :
    p = t * p * s * p + p * t * (1 - p) * s * p := by
  have : t * p * s * p + p * t * (1 - p) * s * p = p * t * s * p := by
    simp only [mul_sub, sub_mul, mul_one]
    rw [hpt]; noncomm_ring
  rw [this, mul_assoc p t s, hts, mul_one, hp]

/-- If the corner `p t (1 - p)` vanishes, the range of `p` is invariant under `t⁻¹`. -/
theorem corner_eq_zero_imp {R : Type*} [Ring R] {p t s : R} (hpt : p * t * p = t * p)
    (hts : t * s = 1) (hst : s * t = 1) (hp : p * p = p) (h0 : p * t * (1 - p) = 0) :
    (1 - p) * s * p = 0 := by
  have hdec := idempotent_decomposition hpt hts hp
  rw [h0, zero_mul, zero_mul, add_zero] at hdec
  -- `s p = s t p s p = p s p`
  have : s * p = p * s * p := by
    calc s * p = s * (t * p * s * p) := by rw [← hdec]
      _ = (s * t) * p * s * p := by noncomm_ring
      _ = p * s * p := by rw [hst, one_mul]
  rw [sub_mul, sub_mul, one_mul, this, sub_self]

/-- Compressions of an invertible upper-triangular operator: `p t p` has the left inverse
`p s p` on the range of `p`, and `(1 - p) t (1 - p)` has the right inverse `(1 - p) s (1 - p)`
on the range of `1 - p`. -/
theorem compression_left_inverse {R : Type*} [Ring R] {p t s : R} (hpt : p * t * p = t * p)
    (hst : s * t = 1) (hp : p * p = p) :
    (p * s * p) * (p * t * p) = p := by
  calc (p * s * p) * (p * t * p) = p * s * (p * t * p) := by
        rw [show p * s * p * (p * t * p) = p * s * (p * p) * t * p by noncomm_ring, hp]
        noncomm_ring
    _ = p * s * (t * p) := by rw [hpt]
    _ = p * (s * t) * p := by noncomm_ring
    _ = p := by rw [hst, mul_one, hp]

theorem compression_right_inverse {R : Type*} [Ring R] {p t s : R} (hpt : p * t * p = t * p)
    (hts : t * s = 1) (hp : p * p = p) :
    ((1 - p) * t * (1 - p)) * ((1 - p) * s * (1 - p)) = 1 - p := by
  have hq : (1 - p) * (1 - p) = 1 - p := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hp, sub_self, sub_zero]
  have h1 : (1 - p) * t * p = 0 := by
    rw [sub_mul, sub_mul, one_mul, hpt, sub_self]
  have h2 : (1 - p) * t * (1 - p) = (1 - p) * t := by
    rw [mul_sub, mul_one, h1, sub_zero]
  rw [h2]
  calc (1 - p) * t * ((1 - p) * s * (1 - p)) = ((1 - p) * t * (1 - p)) * s * (1 - p) := by
        noncomm_ring
    _ = (1 - p) * t * s * (1 - p) := by rw [h2]
    _ = (1 - p) * (t * s) * (1 - p) := by noncomm_ring
    _ = 1 - p := by rw [hts, mul_one, hq]

/-- Range form of the decomposition: every vector of `range P` is `T x + P T (1 - P) z` with
`x ∈ range P`. Hence the codimension of `T (range P)` in `range P` is at most the rank of
the corner `P T (1 - P)`. -/
theorem range_le_image_add_corner {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P T S : E →ₗ[ℂ] E) (hpt : P ∘ₗ T ∘ₗ P = T ∘ₗ P) (hts : T ∘ₗ S = LinearMap.id)
    (hp : P ∘ₗ P = P) (y : E) (hy : y ∈ LinearMap.range P) :
    ∃ x ∈ LinearMap.range P, ∃ z : E,
      y = T x + (P ∘ₗ T ∘ₗ (LinearMap.id - P)) z := by
  obtain ⟨w, rfl⟩ := hy
  refine ⟨P (S (P w)), ⟨_, rfl⟩, S (P w), ?_⟩
  have h := congrArg (fun A : E →ₗ[ℂ] E => A w)
    (idempotent_decomposition (R := Module.End ℂ E) hpt hts hp)
  simpa [mul_apply_eq_comp, LinearMap.comp_apply] using h

/-- Rank-one corner: if `range (P T (1 - P)) ⊆ ℂ e`, then `range P ⊆ T (range P) + ℂ e`. -/
theorem range_le_image_add_span_of_rank_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P T S : E →ₗ[ℂ] E) (hpt : P ∘ₗ T ∘ₗ P = T ∘ₗ P) (hts : T ∘ₗ S = LinearMap.id)
    (hp : P ∘ₗ P = P) (e : E)
    (he : ∀ z, ∃ c : ℂ, (P ∘ₗ T ∘ₗ (LinearMap.id - P)) z = c • e)
    (y : E) (hy : y ∈ LinearMap.range P) :
    ∃ x ∈ LinearMap.range P, ∃ c : ℂ, y = T x + c • e := by
  obtain ⟨x, hx, z, hz⟩ := range_le_image_add_corner P T S hpt hts hp y hy
  obtain ⟨c, hc⟩ := he z
  exact ⟨x, hx, c, by rw [hz, hc]⟩

/-- For injective `T`, the intersection `ℛ = ⋂ₙ range Tⁿ` satisfies `T ℛ = ℛ`
(arXiv:2610.11202, Lemma `L:the cap of T^nH`). -/
theorem image_iInter_range_iterate {X : Type*} (f : X → X) (hf : Function.Injective f) :
    f '' (⋂ n : ℕ, Set.range f^[n + 1]) = ⋂ n : ℕ, Set.range f^[n + 1] := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iInter.2 fun n => ?_
    obtain ⟨u, hu⟩ := Set.mem_iInter.1 hx n
    exact ⟨f u, by rw [← Function.iterate_succ_apply f (n + 1) u,
      Function.iterate_succ_apply' f (n + 1) u, hu]⟩
  · intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iInter.1 hy 0
    simp only [zero_add, Function.iterate_one] at hx
    refine ⟨x, Set.mem_iInter.2 fun n => ?_, hx⟩
    obtain ⟨u, hu⟩ := Set.mem_iInter.1 hy (n + 1)
    refine ⟨u, hf ?_⟩
    rw [← Function.iterate_succ_apply' f (n + 1) u]
    exact hu.trans hx.symm

/-- Block identity for the bilateral-shift type example of arXiv:2610.11202: if `b a = 1`,
then `!![a, 1; 0, b]` is a unit of `Matrix (Fin 2) (Fin 2) R` with inverse
`!![b, -1; 1 - a b, a]`. For `a` the unilateral shift and `b = a†`, `1 - a b` is the
rank-one projection onto `e₀`. -/
theorem block_inverse_of_left_inverse {R : Type*} [Ring R] {a b : R} (hba : b * a = 1) :
    !![a, 1; 0, b] * !![b, -1; 1 - a * b, a] = 1 ∧
      !![b, -1; 1 - a * b, a] * !![a, 1; 0, b] = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, ← mul_assoc, hba]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sub_mul, mul_assoc, hba]

end Halmos

section StrongLimits

/-- `ℓ²(ℕ, ℂ)`. -/
local notation "L2" => lp (fun _ : ℕ => ℂ) 2

lemma two_toReal_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma memℓp_shift (x : L2) : Memℓp (fun k => x (k + 1)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos']
  exact (summable_nat_add_iff 1).2 ((lp.memℓp x).summable two_toReal_pos')

lemma memℓp_trunc (N : ℕ) (x : L2) : Memℓp (fun k => if k < N then x k else 0) 2 :=
  (lp.memℓp x).mono' fun k => by split_ifs <;> simp

/-- The backward shift on `ℓ²(ℕ, ℂ)` as a linear map. -/
noncomputable def backwardShiftLinear : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨fun k => x (k + 1), memℓp_shift x⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

lemma norm_backwardShiftLinear_le (x : L2) : ‖backwardShiftLinear x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le two_toReal_pos' (norm_nonneg _) fun s => ?_
  calc ∑ i ∈ s, ‖(backwardShiftLinear x) i‖ ^ (2 : ℝ≥0∞).toReal
      = ∑ j ∈ s.map (addRightEmbedding 1), ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.sum_map]; rfl
    _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow two_toReal_pos' x _

/-- The backward shift `S`, `(S x)_k = x_{k+1}`. -/
noncomputable def backwardShift : L2 →L[ℂ] L2 :=
  backwardShiftLinear.mkContinuous 1 norm_backwardShiftLinear_le

@[simp] lemma backwardShift_apply (x : L2) (k : ℕ) : backwardShift x k = x (k + 1) := rfl

lemma norm_backwardShift_le : ‖backwardShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Truncation to the first `N` coordinates as a linear map. -/
noncomputable def truncLinear (N : ℕ) : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨fun k => if k < N then x k else 0, memℓp_trunc N x⟩
  map_add' x y := lp.ext (funext fun k => by
    change (if k < N then x k + y k else 0) = (if k < N then x k else 0) + (if k < N then y k else 0)
    split_ifs <;> simp)
  map_smul' c x := lp.ext (funext fun k => by
    change (if k < N then c * x k else 0) = c * (if k < N then x k else 0)
    split_ifs <;> simp)

lemma norm_truncLinear_le (N : ℕ) (x : L2) : ‖truncLinear N x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine lp.norm_mono (by norm_num) fun k => ?_
  change ‖if k < N then x k else 0‖ ≤ ‖x k‖
  split_ifs <;> simp

/-- The orthogonal projection onto `span {e₀, …, e_{N-1}}`. -/
noncomputable def trunc (N : ℕ) : L2 →L[ℂ] L2 :=
  (truncLinear N).mkContinuous 1 (norm_truncLinear_le N)

@[simp] lemma trunc_apply (N : ℕ) (x : L2) (k : ℕ) :
    trunc N x k = if k < N then x k else 0 := rfl

/-- The truncated backward shift `S_N = S ∘ P_N`: `S_N e_{k+1} = e_k` for `k + 1 < N`, and
`S_N e_k = 0` otherwise. -/
noncomputable def truncShift (N : ℕ) : L2 →L[ℂ] L2 := backwardShift ∘L trunc N

lemma truncShift_apply (N : ℕ) (x : L2) (k : ℕ) :
    truncShift N x k = if k + 1 < N then x (k + 1) else 0 := rfl

lemma truncShift_single_succ (N k : ℕ) (hk : k + 1 < N) :
    truncShift N (lp.single 2 (k + 1) (1 : ℂ)) = lp.single 2 k (1 : ℂ) := by
  refine lp.ext (funext fun j => ?_)
  rw [truncShift_apply]
  by_cases hj : j = k
  · subst hj; simp [hk]
  · split_ifs <;> simp [hj]

lemma truncShift_single_of_le (N k : ℕ) (hk : N ≤ k) :
    truncShift N (lp.single 2 k (1 : ℂ)) = 0 := by
  refine lp.ext (funext fun j => ?_)
  rw [truncShift_apply]
  split_ifs with h
  · have : j + 1 ≠ k := by omega
    simp [this]
  · rfl

lemma truncShift_single_zero (N : ℕ) : truncShift N (lp.single 2 0 (1 : ℂ)) = 0 := by
  refine lp.ext (funext fun j => ?_)
  rw [truncShift_apply]
  split_ifs <;> simp

lemma truncShift_pow_apply (N j : ℕ) (x : L2) (k : ℕ) :
    (truncShift N ^ (j + 1)) x k = if k + j + 1 < N then x (k + j + 1) else 0 := by
  induction j generalizing k with
  | zero => simp [truncShift_apply]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, truncShift_apply, ih]
    split_ifs <;> (try rfl) <;> (try (exfalso; omega))
    rw [show k + 1 + j + 1 = k + (j + 1) + 1 by omega]

/-- `S_N` is nilpotent: `S_N ^ N = 0` for `N ≥ 1` (for `N = 0`, `S_0 = 0` but `S_0 ^ 0 = 1`). -/
theorem truncShift_pow_self (N : ℕ) (hN : 1 ≤ N) : truncShift N ^ N = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  ext x k
  rw [truncShift_pow_apply]
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

theorem isNilpotent_truncShift (N : ℕ) : IsNilpotent (truncShift N) := by
  refine ⟨N + 1, ?_⟩
  rw [pow_succ]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext x k
    simp [truncShift_apply]
  · rw [truncShift_pow_self N hN, zero_mul]

theorem norm_truncShift_le (N : ℕ) : ‖truncShift N‖ ≤ 1 :=
  (opNorm_comp_le _ _).trans (by
    have h1 := norm_backwardShift_le
    have h2 : ‖trunc N‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    nlinarith [norm_nonneg backwardShift, norm_nonneg (trunc N)])

/-- Each `S_N` is quasinilpotent. -/
theorem spectralRadius_truncShift (N : ℕ) : spectralRadius ℂ (truncShift N) = 0 := by
  obtain ⟨n, hn⟩ := isNilpotent_truncShift N
  refine tendsto_nhds_unique
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (truncShift N)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  have : truncShift N ^ m = 0 := by
    rw [show m = n + (m - n) by omega, pow_add, hn, zero_mul]
  rw [this, nnNorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos]
  have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  positivity

lemma trunc_eq_sum (N : ℕ) (x : L2) :
    trunc N x = ∑ i ∈ Finset.range N, lp.single 2 i (x i) := by
  refine lp.ext (funext fun k => ?_)
  rw [trunc_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma tendsto_trunc (x : L2) : Tendsto (fun N => trunc N x) atTop (𝓝 x) := by
  have h := (lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) x).tendsto_sum_nat
  simpa only [trunc_eq_sum] using h

/-- Strong convergence `S_N → S`. -/
theorem tendsto_truncShift (x : L2) :
    Tendsto (fun N => truncShift N x) atTop (𝓝 (backwardShift x)) :=
  (backwardShift.continuous.tendsto x).comp (tendsto_trunc x)

/-- No norm convergence: `‖S_N - S‖ ≥ 1` for every `N ≥ 1`. -/
theorem one_le_norm_truncShift_sub (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ ‖truncShift N - backwardShift‖ := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  set e : L2 := lp.single 2 (j + 1) (1 : ℂ)
  have he : ‖e‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  have himg : (truncShift (j + 1) - backwardShift) e = - lp.single 2 j (1 : ℂ) := by
    refine lp.ext (funext fun k => ?_)
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, truncShift_apply, backwardShift_apply]
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, hk]
  have := le_opNorm (truncShift (j + 1) - backwardShift) e
  rw [himg, norm_neg, lp.norm_single (by norm_num), he, mul_one] at this
  simpa using this

lemma memℓp_geom (c : ℂ) (hc : ‖c‖ < 1) : Memℓp (fun k : ℕ => c ^ k) 2 := by
  rw [memℓp_gen_iff two_toReal_pos']
  have : (fun k : ℕ => ‖c ^ k‖ ^ (2 : ℝ≥0∞).toReal) = fun k => (‖c‖ ^ 2) ^ k := by
    funext k
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
      ← pow_mul, ← pow_mul, mul_comm]
  rw [this]
  exact summable_geometric_of_lt_one (by positivity)
    (by nlinarith [norm_nonneg c])

/-- The geometric vector `v_c = (1, c, c², …)`. -/
noncomputable def geom (c : ℂ) (hc : ‖c‖ < 1) : L2 := ⟨fun k => c ^ k, memℓp_geom c hc⟩

lemma geom_ne_zero (c : ℂ) (hc : ‖c‖ < 1) : geom c hc ≠ 0 := by
  intro h
  have := congrArg (fun v : L2 => v 0) h
  simp [geom] at this

/-- Every `c` in the open unit disc is an eigenvalue of the backward shift. -/
theorem backwardShift_geom (c : ℂ) (hc : ‖c‖ < 1) :
    backwardShift (geom c hc) = c • geom c hc := by
  refine lp.ext (funext fun k => ?_)
  simp [geom, pow_succ']

theorem mem_spectrum_backwardShift (c : ℂ) (hc : ‖c‖ < 1) : c ∈ spectrum ℂ backwardShift := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : (u : L2 →L[ℂ] L2) (geom c hc) = 0 := by
    rw [hu, sub_apply, backwardShift_geom, Algebra.algebraMap_eq_smul_one, smul_apply]
    exact sub_self _
  have : geom c hc = 0 := by
    calc geom c hc = ((u⁻¹ * u : (L2 →L[ℂ] L2)ˣ) : L2 →L[ℂ] L2) (geom c hc) := by simp
      _ = (↑u⁻¹ : L2 →L[ℂ] L2) ((u : L2 →L[ℂ] L2) (geom c hc)) := rfl
      _ = 0 := by rw [h0, map_zero]
  exact geom_ne_zero c hc this

/-- The strong limit `S` of the nilpotent operators `S_N` has spectral radius `1`. -/
theorem spectralRadius_backwardShift : spectralRadius ℂ backwardShift = 1 := by
  refine le_antisymm ?_ ?_
  · refine (spectralRadius_le_nnNorm (𝕜 := ℂ) backwardShift).trans ?_
    rw [ENNReal.coe_le_one_iff]
    exact norm_backwardShift_le
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hr2' : r < 1 := by exact_mod_cast hr2
    have hmem := mem_spectrum_backwardShift (r : ℂ) (by simpa using hr2')
    have : ((‖(r : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) ≤ spectralRadius ℂ backwardShift := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ backwardShift) => (‖k‖₊ : ℝ≥0∞))
        (r : ℂ) hmem
    have hn : ‖(r : ℂ)‖₊ = r := by ext; simp
    rw [hn] at this
    exact absurd hr1 (not_lt.2 this)

/-- Summary of the strong-versus-norm discrepancy: the nilpotent contractions `S_N` converge
strongly to `S`, do not converge in norm, and `r(S) = 1 = sup_N ‖S_N‖` although `r(S_N) = 0`. -/
theorem strong_limit_of_nilpotents_not_quasinilpotent :
    (∀ N, IsNilpotent (truncShift N) ∧ ‖truncShift N‖ ≤ 1 ∧
        spectralRadius ℂ (truncShift N) = 0) ∧
      (∀ x, Tendsto (fun N => truncShift N x) atTop (𝓝 (backwardShift x))) ∧
      (∀ N, 1 ≤ N → 1 ≤ ‖truncShift N - backwardShift‖) ∧
      (∀ c : ℂ, ‖c‖ < 1 → ∃ v : L2, v ≠ 0 ∧ backwardShift v = c • v) ∧
      spectralRadius ℂ backwardShift = 1 :=
  ⟨fun N => ⟨isNilpotent_truncShift N, norm_truncShift_le N, spectralRadius_truncShift N⟩,
    tendsto_truncShift, one_le_norm_truncShift_sub,
    fun c hc => ⟨geom c hc, geom_ne_zero c hc, backwardShift_geom c hc⟩,
    spectralRadius_backwardShift⟩

end StrongLimits

end OperatorTheoryNotes.HyponormalAndHalmosInvariance
