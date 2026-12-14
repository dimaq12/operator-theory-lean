import Mathlib
import OperatorTheoryNotes.JordanPoissonDilationKernel

/-!
# Matrix-amplified kernel bounds and gauge freedom for discrete dilation kernels

Let `K : Ω → L(H)` be a finite family of Hermitian operators which reproduces the monomials
`T^β`, `β ∈ S`, of a commuting tuple on the grid `Ω = (μ_M)^d`:
`M^{-d} ∑_ω ω^β K(ω) = T^β`.

* Matrix amplification.  If `F : Ω → M_ι(ℂ)` with `‖F(ω)‖_{ℓ² → ℓ²} ≤ C`, then the operator
  `∑_ω F(ω) ⊗ K(ω)` on `H^ι` (with the `ℓ²` norm) has norm at most `C ‖∑_ω (K₊ + K₋)(ω)‖`
  for any splitting `K = K₊ - K₋`, `K_± ≥ 0` (`sum_norm_sq_ampApply_sub_le`).  The proof is
  the usual Cauchy–Schwarz argument: `K₊ = S* S`, and `F ⊗ 1` has norm `≤ ‖F‖` on `H^ι`
  because `C² - F* F = R* R` (`sum_norm_sq_matrix_smul_le`).
  Consequently, for a matrix polynomial `P ∈ M_ι(ℂ[z₁,…,z_d])` supported in `S`,
  `‖P(T)‖_{L(H^ι)} ≤ ‖M^{-d} ∑_ω (K₊ + K₋)(ω)‖ · sup_{𝕋^d} ‖P‖`
  (`sum_norm_sq_matrixPolyEval_le_of_decomposition`), and with the Jordan decomposition
  `K₊ + K₋ = |K|` (`sum_norm_sq_matrixPolyEval_le_of_abs`).
* Gauge freedom.  Reproduction is linear in the kernel: adding `Ψ` with
  `∑_ω ω^β Ψ(ω) = 0` for `β ∈ S` preserves it (`ReproducesOn.add_annihilator`), and any two
  reproducing kernels differ by such a `Ψ` (`ReproducesOn.sub`).  Hence, for Hermitian `Ψ`,
  `‖P(T)‖ ≤ ‖M^{-d} ∑_ω |K_JP(ω) + Ψ(ω)|‖ · sup_{𝕋^d} ‖P‖` (`gauge_calibrated_cb_bound`),
  and one may minimize the constant over `Ψ`.
* Diagonal pair.  For the pair `(T, T)`, `T` a nilpotent contraction, the kernel
  `K̃(ω₁, ω₂) = δ_{ω₁ ω₂} M P(ω₁, T) ≥ 0` reproduces all monomials of total degree
  `β₁ + β₂ ≤ M - L` (`reproducesOn_diagKernel`), differs from `K_JP` by an annihilator
  (`diagKernel_sub_jpKernel_annihilates`), and has average exactly `1`
  (`avg_diagKernel_eq_one`).  This gives the cb von Neumann inequality for `(T, T)` with
  constant `1` (`diagonal_pair_cb_bound`).  The inequality itself is classical (it follows
  from von Neumann's inequality for the single contraction `T`); the point is that it is
  attained inside the kernel class.

All of this is classical in substance (Cauchy–Schwarz / Stinespring–Arveson–Paulsen type
arguments); the bounds depend on the tuple and say nothing about a universal constant for
three or more commuting contractions (OPEN).  Here `H^ι` is modelled by `ι → E` with the
`ℓ²` sum of squares; operators on it are expressed through their action `ampApply`.
-/

namespace OperatorTheoryNotes.GaugeCalibratedDilationTheory

open Finset Matrix OperatorTheoryNotes.JordanPoissonDilationKernel
open scoped MatrixOrder ComplexOrder

section MatrixAmplification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


/-- A positive semidefinite matrix factors as `Rᴴ R`. -/
theorem exists_eq_conjTranspose_mul_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ}
    (h : N.PosSemidef) : ∃ R : Matrix ι ι ℂ, N = Rᴴ * R := by
  refine ⟨CFC.sqrt N, ?_⟩
  have h0 : 0 ≤ N := h.nonneg
  rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg N).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self N h0]

/-- `∑_i ‖∑_j A_{ij} ξ_j‖² = ∑_{j,l} (A* A)_{jl} ⟨ξ_j, ξ_l⟩`. -/
theorem sum_norm_sq_matrix_smul_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ξ : ι → E) :
    ((∑ i, ‖∑ j, A i j • ξ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ l, (Aᴴ * A) j l * inner ℂ (ξ j) (ξ l) := by
  have h : ∀ v : E, ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := fun v => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [Complex.ofReal_sum]
  simp_rw [h, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  simp [mul_assoc]
/-- Amplification: if `‖F‖_{ℓ²→ℓ²} ≤ C` then `F ⊗ 1` has norm `≤ C` on `E^ι`. -/
theorem sum_norm_sq_matrix_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℂ) {C : ℝ}
    (hF : ∀ a : ι → ℂ, ∑ i, ‖∑ j, F i j * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2) (ξ : ι → E) :
    ∑ i, ‖∑ j, F i j • ξ j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖ξ j‖ ^ 2 := by
  set N : Matrix ι ι ℂ := ((C ^ 2 : ℝ) : ℂ) • 1 - Fᴴ * F with hNdef
  have hN : N.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, hNdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      simp
    · have hx := sum_norm_sq_matrix_smul_eq (E := ℂ) F x
      have h1 : star x ⬝ᵥ (N *ᵥ x) =
          (((C ^ 2 * ∑ j, ‖x j‖ ^ 2) - ∑ i, ‖∑ j, F i j * x j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [smul_eq_mul] at hx
        rw [Complex.ofReal_sub, hx, hNdef, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
        simp only [dotProduct, Matrix.mulVec, mul_sum, Pi.star_apply, smul_eq_mul]
        push_cast
        congr 1
        · refine sum_congr rfl fun j _ => ?_
          rw [← Complex.conj_mul']
          rfl
        · refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
          simp only [RCLike.inner_apply, Complex.star_def]
          ring
      rw [h1]
      exact Complex.zero_le_real.2 (sub_nonneg.2 (hF x))
  obtain ⟨R, hR⟩ := exists_eq_conjTranspose_mul_of_posSemidef hN
  have hsum : Fᴴ * F + Rᴴ * R = ((C ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← hR, hNdef]; abel
  have key : ((∑ i, ‖∑ j, F i j • ξ j‖ ^ 2 + ∑ i, ‖∑ j, R i j • ξ j‖ ^ 2 : ℝ) : ℂ) =
      ((C ^ 2 * ∑ j, ‖ξ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, sum_norm_sq_matrix_smul_eq, sum_norm_sq_matrix_smul_eq, ← sum_add_distrib]
    simp_rw [← sum_add_distrib, ← add_mul, ← Matrix.add_apply, hsum]
    have h : ∀ v : E, ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := fun v => by
      rw [inner_self_eq_norm_sq_to_K]; simp
    simp [Matrix.smul_apply, Matrix.one_apply, mul_sum, h]
  have key' := Complex.ofReal_injective key
  have hR0 : 0 ≤ ∑ i, ‖∑ j, R i j • ξ j‖ ^ 2 := by positivity
  linarith

variable [CompleteSpace E]

/-- Matrix-amplified Cauchy–Schwarz for a positive family, in bilinear form:
`|⟨v, ∑_x (F x ⊗ K x) u⟩| ≤ C ‖∑ K x‖ ‖v‖ ‖u‖`. -/
theorem norm_sum_matrix_inner_le_of_nonneg {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] (F : X → Matrix ι ι ℂ) (K : X → E →L[ℂ] E) (hK : ∀ x, 0 ≤ K x)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x, ∀ a : ι → ℂ, ∑ i, ‖∑ j, F x i j * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u v : ι → E) :
    ‖∑ x, ∑ i, ∑ j, F x i j * inner ℂ (v i) (K x (u j))‖ ≤
      C * ‖∑ x, K x‖ * √(∑ i, ‖v i‖ ^ 2) * √(∑ j, ‖u j‖ ^ 2) := by
  choose S hS using fun x => CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (hK x)
  set G := ∑ x, K x with hG
  have hinner : ∀ x w z, inner ℂ w (K x z) = inner ℂ (S x w) (S x z) := by
    intro x w z
    rw [hS x, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hQ1 : ∀ w, ∑ x, ‖S x w‖ ^ 2 ≤ ‖G‖ * ‖w‖ ^ 2 := by
    intro w
    have h1 : ∑ x, ‖S x w‖ ^ 2 = RCLike.re (inner ℂ w (G w)) := by
      rw [hG, sum_apply, inner_sum, map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hinner, inner_self_eq_norm_sq]
    rw [h1]
    calc RCLike.re (inner ℂ w (G w)) ≤ ‖w‖ * ‖G w‖ := re_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖G‖ * ‖w‖) := by gcongr; exact G.le_opNorm w
      _ = ‖G‖ * ‖w‖ ^ 2 := by ring
  have hQ : ∀ w : ι → E, ∑ x, ∑ i, ‖S x (w i)‖ ^ 2 ≤ ‖G‖ * ∑ i, ‖w i‖ ^ 2 := by
    intro w
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun i _ => hQ1 (w i)
  set a : X → ℝ := fun x => √(∑ i, ‖S x (v i)‖ ^ 2) with ha
  set b : X → ℝ := fun x => √(∑ j, ‖S x (u j)‖ ^ 2) with hb
  have hrw : ∑ x, ∑ i, ∑ j, F x i j * inner ℂ (v i) (K x (u j)) =
      ∑ x, ∑ i, inner ℂ (S x (v i)) (∑ j, F x i j • S x (u j)) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, hinner]
  have hx : ∀ x, ‖∑ i, inner ℂ (S x (v i)) (∑ j, F x i j • S x (u j))‖ ≤ a x * (C * b x) := by
    intro x
    calc ‖∑ i, inner ℂ (S x (v i)) (∑ j, F x i j • S x (u j))‖
        ≤ ∑ i, ‖S x (v i)‖ * ‖∑ j, F x i j • S x (u j)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_inner_le_norm _ _)
      _ ≤ √(∑ i, ‖S x (v i)‖ ^ 2) * √(∑ i, ‖∑ j, F x i j • S x (u j)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ a x * (C * b x) := by
          gcongr
          calc √(∑ i, ‖∑ j, F x i j • S x (u j)‖ ^ 2)
              ≤ √(C ^ 2 * ∑ j, ‖S x (u j)‖ ^ 2) :=
                Real.sqrt_le_sqrt (sum_norm_sq_matrix_smul_le (F x) (hF x) _)
            _ = C * b x := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
  have ha2 : ∑ x, a x ^ 2 = ∑ x, ∑ i, ‖S x (v i)‖ ^ 2 :=
    sum_congr rfl fun x _ => Real.sq_sqrt (by positivity)
  have hb2 : ∑ x, b x ^ 2 = ∑ x, ∑ j, ‖S x (u j)‖ ^ 2 :=
    sum_congr rfl fun x _ => Real.sq_sqrt (by positivity)
  rw [hrw]
  calc ‖∑ x, ∑ i, inner ℂ (S x (v i)) (∑ j, F x i j • S x (u j))‖
      ≤ ∑ x, a x * (C * b x) := (norm_sum_le _ _).trans (sum_le_sum fun x _ => hx x)
    _ = C * ∑ x, a x * b x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ C * (√(∑ x, a x ^ 2) * √(∑ x, b x ^ 2)) := by
        gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ C * (√(‖G‖ * ∑ i, ‖v i‖ ^ 2) * √(‖G‖ * ∑ j, ‖u j‖ ^ 2)) := by
        rw [ha2, hb2]
        gcongr
        · exact hQ v
        · exact hQ u
    _ = C * ‖G‖ * √(∑ i, ‖v i‖ ^ 2) * √(∑ j, ‖u j‖ ^ 2) := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul (norm_nonneg _)]
        have := Real.mul_self_sqrt (norm_nonneg G)
        calc C * (√‖G‖ * √(∑ i, ‖v i‖ ^ 2) * (√‖G‖ * √(∑ j, ‖u j‖ ^ 2)))
            = C * (√‖G‖ * √‖G‖) * √(∑ i, ‖v i‖ ^ 2) * √(∑ j, ‖u j‖ ^ 2) := by ring
          _ = _ := by rw [this]

/-- The action of the amplified operator `∑_x F(x) ⊗ K(x)` on `u ∈ E^ι`. -/
def ampApply {X ι : Type*} [Fintype X] [Fintype ι] (F : X → Matrix ι ι ℂ)
    (K : X → E →L[ℂ] E) (u : ι → E) (i : ι) : E :=
  ∑ x, ∑ j, F x i j • K x (u j)

/-- Operator form: `‖∑_x F x ⊗ K x‖_{L(E^ι)} ≤ C ‖∑_x K x‖` for `K x ≥ 0`. -/
theorem sum_norm_sq_ampApply_le_of_nonneg {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq ι] (F : X → Matrix ι ι ℂ) (K : X → E →L[ℂ] E) (hK : ∀ x, 0 ≤ K x)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x, ∀ a : ι → ℂ, ∑ i, ‖∑ j, F x i j * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u : ι → E) :
    ∑ i, ‖ampApply F K u i‖ ^ 2 ≤ (C * ‖∑ x, K x‖) ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  set v := ampApply F K u with hv
  set D := C * ‖∑ x, K x‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have h := norm_sum_matrix_inner_le_of_nonneg F K hK hC hF u v
  have hs : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ i, ∑ j, F x i j * inner ℂ (v i) (K x (u j)) := by
    rw [Complex.ofReal_sum]
    have hvi : ∀ i, ((‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ j, F x i j * inner ℂ (v i) (K x (u j)) := by
      intro i
      have : ((‖v i‖ ^ 2 : ℝ) : ℂ) = inner ℂ (v i) (v i) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [this]
      show inner ℂ (v i) (ampApply F K u i) = _
      rw [ampApply, inner_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [inner_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
    simp_rw [hvi]
    rw [sum_comm]
  rw [← hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  set s := ∑ i, ‖v i‖ ^ 2
  set U := ∑ j, ‖u j‖ ^ 2
  have hs0 : 0 ≤ s := by positivity
  have hU0 : 0 ≤ U := by positivity
  have h' : √s * √s ≤ D * √s * √U := by rw [Real.mul_self_sqrt hs0]; exact h
  have h2 : √s ≤ D * √U := by
    rcases (Real.sqrt_nonneg s).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  calc s = √s ^ 2 := (Real.sq_sqrt hs0).symm
    _ ≤ (D * √U) ^ 2 := by gcongr
    _ = D ^ 2 * U := by rw [mul_pow, Real.sq_sqrt hU0]

/-- Splitting `K = K₊ - K₋`: `‖∑_x F x ⊗ (K₊ x - K₋ x)‖ ≤ C ‖∑_x (K₊ x + K₋ x)‖`. -/
theorem sum_norm_sq_ampApply_sub_le {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (F : X → Matrix ι ι ℂ) (Kp Km : X → E →L[ℂ] E) (hp : ∀ x, 0 ≤ Kp x)
    (hm : ∀ x, 0 ≤ Km x) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x, ∀ a : ι → ℂ, ∑ i, ‖∑ j, F x i j * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u : ι → E) :
    ∑ i, ‖ampApply F (fun x => Kp x - Km x) u i‖ ^ 2 ≤
      (C * ‖∑ x, (Kp x + Km x)‖) ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have h := sum_norm_sq_ampApply_le_of_nonneg (X := X ⊕ X) (Sum.elim F fun x => -F x)
    (Sum.elim Kp Km) (by rintro (x | x) <;> simp [hp, hm]) hC
    (by
      rintro (x | x) a
      · exact hF x a
      · simpa [neg_mul, sum_neg_distrib, norm_neg] using hF x a) u
  have e1 : ampApply (Sum.elim F fun x => -F x) (Sum.elim Kp Km) u =
      ampApply F (fun x => Kp x - Km x) u := by
    funext i
    simp only [ampApply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.neg_apply, neg_smul, sum_neg_distrib, sub_eq_add_neg]
    simp only [add_apply, neg_apply, smul_add, smul_neg,
      sum_add_distrib, sum_neg_distrib]
  have e2 : ∑ x, Sum.elim Kp Km x = ∑ x, (Kp x + Km x) := by
    simp [Fintype.sum_sum_type, sum_add_distrib]
  rwa [e1, e2] at h

end MatrixAmplification

section Reproduction

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {d M : ℕ}

/-- `K` reproduces the monomials `T^β`, `β ∈ S`, on the grid `(μ_M)^d`:
`∑_x ω_x^β K x = M^d T^β`. -/
def ReproducesOn (ζ : ℂ) (T : Fin d → A) (K : (Fin d → Fin M) → A)
    (S : Set (Fin d → ℕ)) : Prop :=
  ∀ β ∈ S, ∑ x, (∏ i, rootGrid ζ x i ^ β i) • K x = (M : ℂ) ^ d • tupleMonomial T β

/-- `Ψ` is orthogonal to the monomials `ω^β`, `β ∈ S`, on the grid: `∑_x ω_x^β Ψ x = 0`. -/
def AnnihilatesOn (ζ : ℂ) (Ψ : (Fin d → Fin M) → A) (S : Set (Fin d → ℕ)) : Prop :=
  ∀ β ∈ S, ∑ x, (∏ i, rootGrid ζ x i ^ β i) • Ψ x = 0

/-- The Jordan–Poisson kernel reproduces all monomials with `β_i + L ≤ M`. -/
theorem reproducesOn_jpKernel {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L)
    {T : Fin d → A} (hT : ∀ i, T i ^ L = 0) (hc : ∀ i j, Commute (T i) (T j)) :
    ReproducesOn ζ T (fun x : Fin d → Fin M => jpKernel L T (rootGrid ζ x))
      {β | ∀ i, β i + L ≤ M} :=
  fun _ hβ => sum_monomial_smul_jpKernel hζ hL hT hc hβ

omit [StarRing A] [StarModule ℂ A] in
/-- Gauge invariance: adding an annihilator preserves reproduction. -/
theorem ReproducesOn.add_annihilator {ζ : ℂ} {T : Fin d → A} {K Ψ : (Fin d → Fin M) → A}
    {S : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S) (hΨ : AnnihilatesOn ζ Ψ S) :
    ReproducesOn ζ T (fun x => K x + Ψ x) S := by
  intro β hβ
  simp only [smul_add, sum_add_distrib, hK β hβ, hΨ β hβ, add_zero]

omit [StarRing A] [StarModule ℂ A] in
/-- Two reproducing kernels differ by an annihilator, so the gauge class of a reproducing
kernel is exactly the set of all reproducing kernels. -/
theorem ReproducesOn.sub {ζ : ℂ} {T : Fin d → A} {K K' : (Fin d → Fin M) → A}
    {S : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S) (hK' : ReproducesOn ζ T K' S) :
    AnnihilatesOn ζ (fun x => K x - K' x) S := by
  intro β hβ
  simp only [smul_sub, sum_sub_distrib, hK β hβ, hK' β hβ, sub_self]

omit [StarRing A] [StarModule ℂ A] in
theorem ReproducesOn.mono {ζ : ℂ} {T : Fin d → A} {K : (Fin d → Fin M) → A}
    {S S' : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S) (h : S' ⊆ S) :
    ReproducesOn ζ T K S' :=
  fun β hβ => hK β (h hβ)

omit [StarRing A] [StarModule ℂ A] in
/-- Polynomial reproduction: `∑_x p(ω_x) K x = M^d p(T)` for `p` supported in `S`. -/
theorem ReproducesOn.sum_eval_smul {ζ : ℂ} {T : Fin d → A} {K : (Fin d → Fin M) → A}
    {S : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S) {p : MvPolynomial (Fin d) ℂ}
    (hp : ∀ β ∈ p.support, (β : Fin d → ℕ) ∈ S) :
    ∑ x, MvPolynomial.eval (rootGrid ζ x) p • K x = (M : ℂ) ^ d • tupleEval T p := by
  simp only [MvPolynomial.eval_eq', sum_smul, tupleEval, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β hβ => ?_
  simp only [mul_smul, ← smul_sum]
  rw [hK β (hp β hβ), smul_comm]

end Reproduction

section MatrixPolynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {d M : ℕ}

/-- The action of a matrix polynomial `P(T) = (P_{ij}(T))` on `u ∈ E^ι`. -/
def matrixPolyEval {ι : Type*} [Fintype ι] (T : Fin d → E →L[ℂ] E)
    (P : ι → ι → MvPolynomial (Fin d) ℂ) (u : ι → E) (i : ι) : E :=
  ∑ j, tupleEval T (P i j) (u j)

/-- Matrix-amplified kernel bound: if `K` reproduces on `S`, `K = K₊ - K₋` with `K_± ≥ 0`,
and `P` is supported in `S` with `‖P(z)‖_{ℓ²→ℓ²} ≤ C` on `𝕋^d`, then
`‖P(T)‖_{L(E^ι)} ≤ C ‖M^{-d} ∑ (K₊ + K₋)‖`. -/
theorem sum_norm_sq_matrixPolyEval_le_of_decomposition {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) {T : Fin d → E →L[ℂ] E}
    {K : (Fin d → Fin M) → E →L[ℂ] E} {S : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S)
    {P : ι → ι → MvPolynomial (Fin d) ℂ} (hP : ∀ i j, ∀ β ∈ (P i j).support, (β : Fin d → ℕ) ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ∀ a : ι → ℂ,
      ∑ i, ‖∑ j, MvPolynomial.eval z (P i j) * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (Kp Km : (Fin d → Fin M) → E →L[ℂ] E) (hKp : ∀ x, 0 ≤ Kp x) (hKm : ∀ x, 0 ≤ Km x)
    (hdec : ∀ x, K x = Kp x - Km x) (u : ι → E) :
    ∑ i, ‖matrixPolyEval T P u i‖ ^ 2 ≤
      (C * ‖((M : ℂ) ^ d)⁻¹ • ∑ x, (Kp x + Km x)‖) ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have hMd : (M : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM.ne')
  set c : ℂ := ((M : ℂ) ^ d)⁻¹ with hc
  set F : (Fin d → Fin M) → Matrix ι ι ℂ :=
    fun x i j => MvPolynomial.eval (rootGrid ζ x) (P i j) with hFdef
  have htup : ∀ i j, tupleEval T (P i j) =
      c • ∑ x, MvPolynomial.eval (rootGrid ζ x) (P i j) • (Kp x - Km x) := by
    intro i j
    simp only [← hdec]
    rw [hK.sum_eval_smul (hP i j), hc, smul_smul, inv_mul_cancel₀ hMd, one_smul]
  have hrep : ∀ i, matrixPolyEval T P u i = c • ampApply F (fun x => Kp x - Km x) u i := by
    intro i
    simp only [matrixPolyEval, ampApply]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [htup, smul_apply, sum_apply]
    simp [hFdef]
  have hb := sum_norm_sq_ampApply_sub_le F Kp Km hKp hKm hC
    (fun x => hF _ (norm_rootGrid hζ hM x)) u
  simp only [hrep, norm_smul, mul_pow]
  rw [← mul_sum]
  calc ‖c‖ ^ 2 * ∑ i, ‖ampApply F (fun x => Kp x - Km x) u i‖ ^ 2
      ≤ ‖c‖ ^ 2 * ((C * ‖∑ x, (Kp x + Km x)‖) ^ 2 * ∑ j, ‖u j‖ ^ 2) := by gcongr
    _ = C ^ 2 * (‖c‖ ^ 2 * ‖∑ x, (Kp x + Km x)‖ ^ 2) * ∑ j, ‖u j‖ ^ 2 := by ring

/-- The same bound with the Jordan decomposition: for a Hermitian reproducing kernel,
`‖P(T)‖_{L(E^ι)} ≤ C ‖M^{-d} ∑ |K|‖`. -/
theorem sum_norm_sq_matrixPolyEval_le_of_abs {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) {T : Fin d → E →L[ℂ] E}
    {K : (Fin d → Fin M) → E →L[ℂ] E} {S : Set (Fin d → ℕ)} (hK : ReproducesOn ζ T K S)
    (hsa : ∀ x, IsSelfAdjoint (K x))
    {P : ι → ι → MvPolynomial (Fin d) ℂ} (hP : ∀ i j, ∀ β ∈ (P i j).support, (β : Fin d → ℕ) ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ∀ a : ι → ℂ,
      ∑ i, ‖∑ j, MvPolynomial.eval z (P i j) * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u : ι → E) :
    ∑ i, ‖matrixPolyEval T P u i‖ ^ 2 ≤
      (C * ‖((M : ℂ) ^ d)⁻¹ • ∑ x, CFC.abs (K x)‖) ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have h := sum_norm_sq_matrixPolyEval_le_of_decomposition hζ hM hK hP hC hF
    (fun x => (K x)⁺) (fun x => (K x)⁻) (fun x => CFC.posPart_nonneg _)
    (fun x => CFC.negPart_nonneg _) (fun x => (CFC.posPart_sub_negPart (K x) (hsa x)).symm) u
  simpa only [CFC.posPart_add_negPart _ (hsa _)] using h

/-- Gauge-calibrated cb bound: for a commuting nilpotent tuple, any Hermitian `Ψ` orthogonal
to the monomials `ω^β` (`β_i + L ≤ M`) on the grid, and any matrix polynomial `P` of degree
`≤ M - L` in each variable,
`‖P(T)‖_{L(E^ι)} ≤ ‖M^{-d} ∑_ω |K_JP(ω) + Ψ(ω)|‖ · sup_{𝕋^d} ‖P‖_{ℓ²→ℓ²}`. -/
theorem gauge_calibrated_cb_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L) (hLM : L ≤ M) {T : Fin d → E →L[ℂ] E}
    (hT : ∀ i, T i ^ L = 0) (hc : ∀ i j, Commute (T i) (T j))
    {Ψ : (Fin d → Fin M) → E →L[ℂ] E} (hΨ : AnnihilatesOn ζ Ψ {β | ∀ i, β i + L ≤ M})
    (hΨsa : ∀ x, IsSelfAdjoint (Ψ x))
    {P : ι → ι → MvPolynomial (Fin d) ℂ} (hP : ∀ i j, ∀ β ∈ (P i j).support, ∀ k, β k + L ≤ M)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ∀ a : ι → ℂ,
      ∑ i, ‖∑ j, MvPolynomial.eval z (P i j) * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u : ι → E) :
    ∑ i, ‖matrixPolyEval T P u i‖ ^ 2 ≤
      (C * ‖((M : ℂ) ^ d)⁻¹ •
        ∑ x, CFC.abs (jpKernel L T (rootGrid ζ x) + Ψ x)‖) ^ 2 * ∑ j, ‖u j‖ ^ 2 :=
  sum_norm_sq_matrixPolyEval_le_of_abs hζ (lt_of_lt_of_le hL hLM)
    ((reproducesOn_jpKernel hζ hL hT hc).add_annihilator hΨ)
    (fun x => (isSelfAdjoint_jpKernel L T _).add (hΨsa x)) hP hC hF u

end MatrixPolynomial

section DiagonalPair

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {M : ℕ}

/-- The diagonal kernel for the pair `(T, T)` on `(μ_M)²`:
`K̃(ω_a, ω_b) = δ_{ab} M P(ω_a, T)`. -/
def diagKernel (M L : ℕ) (ζ : ℂ) (T : A) (x : Fin 2 → Fin M) : A :=
  if x 0 = x 1 then (M : ℂ) • poissonKernel L (ζ ^ (x 0 : ℕ)) T else 0

omit [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
theorem tupleMonomial_pair (T : A) (β : Fin 2 → ℕ) :
    tupleMonomial ![T, T] β = T ^ (β 0 + β 1) := by
  simp [tupleMonomial, List.ofFn_succ, pow_add]

/-- The diagonal kernel reproduces every monomial of total degree `β₀ + β₁ ≤ M - L`
for the pair `(T, T)`. -/
theorem reproducesOn_diagKernel {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L)
    {T : A} (hT : T ^ L = 0) :
    ReproducesOn ζ ![T, T] (diagKernel M L ζ T) {β | β 0 + β 1 + L ≤ M} := by
  intro β hβ
  have hβ' : β 0 + β 1 + L ≤ M := hβ
  rw [tupleMonomial_pair, ← Equiv.sum_comp (piFinTwoEquiv fun _ => Fin M).symm,
    Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin M,
      (∏ i, rootGrid ζ ((piFinTwoEquiv fun _ => Fin M).symm (a, b)) i ^ β i) •
        diagKernel M L ζ T ((piFinTwoEquiv fun _ => Fin M).symm (a, b)) =
      if a = b then (M : ℂ) • ((ζ ^ (a : ℕ)) ^ (β 0 + β 1) •
        poissonKernel L (ζ ^ (a : ℕ)) T) else 0 := by
    intro a b
    simp only [diagKernel, piFinTwoEquiv_symm_apply, Fin.prod_univ_two, rootGrid,
      Fin.cons_zero, Fin.cons_one]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_comm, pow_add]
    · simp [h]
  simp only [h1, sum_ite_eq, mem_univ, ite_true]
  rw [← smul_sum, Fin.sum_univ_eq_sum_range
    (fun k => (ζ ^ k) ^ (β 0 + β 1) • poissonKernel L (ζ ^ k) T),
    sum_pow_smul_poissonKernel hζ hL hT hβ', smul_smul, ← pow_two]

/-- The difference `K̃ - K_JP` is a gauge field: it annihilates all monomials of total degree
`≤ M - L`.  It is Hermitian, since both kernels are. -/
theorem diagKernel_sub_jpKernel_annihilates {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) {T : A} (hT : T ^ L = 0) :
    AnnihilatesOn ζ (fun x => diagKernel M L ζ T x - jpKernel L ![T, T] (rootGrid ζ x))
      {β | β 0 + β 1 + L ≤ M} := by
  refine (reproducesOn_diagKernel hζ hL hT).sub ?_
  refine (reproducesOn_jpKernel hζ hL (T := ![T, T]) (fun i => by fin_cases i <;> simpa)
    (fun i j => by fin_cases i <;> fin_cases j <;> exact Commute.refl T)).mono ?_
  intro β hβ i
  have hβ' : β 0 + β 1 + L ≤ M := hβ
  fin_cases i <;> simp <;> omega

/-- The diagonal kernel has average exactly `1`: `M^{-2} ∑_ω K̃(ω) = 1`. -/
theorem avg_diagKernel_eq_one {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L)
    (hLM : L ≤ M) {T : A} (hT : T ^ L = 0) :
    ((M : ℂ) ^ 2)⁻¹ • ∑ x, diagKernel M L ζ T x = 1 := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have h := reproducesOn_diagKernel hζ hL hT (fun _ => 0) (by simpa using hLM)
  simp only [pow_zero, prod_const_one, one_smul, tupleMonomial_pair, add_zero] at h
  rw [h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hM.ne')), one_smul]

end DiagonalPair

section DiagonalPairHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {M : ℕ}

theorem diagKernel_nonneg {L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    {T : E →L[ℂ] E} (hT : T ^ L = 0) (hT1 : ‖T‖ ≤ 1) (x : Fin 2 → Fin M) :
    0 ≤ diagKernel M L ζ T x := by
  unfold diagKernel
  split_ifs
  · rw [Nat.cast_smul_eq_nsmul ℂ]
    refine nsmul_nonneg (poissonKernel_nonneg hT (mul_star_le_one_of_norm_le_one hT1) ?_) _
    rw [norm_pow, hζ.norm'_eq_one hM.ne', one_pow]
  · exact le_rfl

/-- Diagonal-pair gauge collapse: for a nilpotent contraction `T` and a matrix polynomial `P`
of total degree `≤ M - L` with `‖P(z)‖ ≤ C` on `𝕋²`, the gauge-calibrated kernel
`K_JP + (K̃ - K_JP) = K̃ ≥ 0` has average `1`, whence `‖P(T, T)‖_{L(E^ι)} ≤ C`. -/
theorem diagonal_pair_cb_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L) (hLM : L ≤ M) {T : E →L[ℂ] E}
    (hT : T ^ L = 0) (hT1 : ‖T‖ ≤ 1)
    {P : ι → ι → MvPolynomial (Fin 2) ℂ} (hP : ∀ i j, ∀ β ∈ (P i j).support, β 0 + β 1 + L ≤ M)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ = 1) → ∀ a : ι → ℂ,
      ∑ i, ‖∑ j, MvPolynomial.eval z (P i j) * a j‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖a j‖ ^ 2)
    (u : ι → E) :
    ∑ i, ‖matrixPolyEval ![T, T] P u i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have h := sum_norm_sq_matrixPolyEval_le_of_decomposition hζ hM
    (reproducesOn_diagKernel hζ hL hT) hP hC hF (diagKernel M L ζ T) (fun _ => 0)
    (diagKernel_nonneg hζ hM hT hT1) (fun _ => le_rfl) (fun x => by simp) u
  simp only [add_zero] at h
  rw [avg_diagKernel_eq_one hζ hL hLM hT] at h
  refine h.trans ?_
  gcongr
  calc C * ‖(1 : E →L[ℂ] E)‖ ≤ C * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = C := mul_one C

end DiagonalPairHilbert

end OperatorTheoryNotes.GaugeCalibratedDilationTheory
