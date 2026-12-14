import Mathlib

/-!
# Operator Poisson kernels and the Hermitian Jordan–Poisson product kernel

For a contraction `T` and `z ∈ 𝕋` the operator Poisson kernel is
`P(z, T) = (1 - z̄ T)⁻¹ + (1 - z T*)⁻¹ - 1`.

* `poisson_factorization`: if `R (1 - z̄ T) = 1` and `z̄ z = 1`, then
  `R + R* - 1 = R (1 - T T*) R*`; in particular `P(z, T) ≥ 0` when `T T* ≤ 1`
  (`poisson_nonneg`, `poisson_nonneg_of_norm_le_one`).  Note the order: the defect operator
  is `1 - T T*`, sandwiched as `R (·) R*` with `R = (1 - z̄ T)⁻¹`.
* For nilpotent `T` (`T ^ L = 0`) the resolvent is the finite sum `∑_{m<L} (z̄ T)^m`
  (`nilResolvent`), and the Poisson kernel `poissonKernel L z T` reproduces powers on the
  `M`-th roots of unity: `∑_k ζ^{kb} P(ζ^k, T) = M T^b` whenever `b + L ≤ M`
  (`sum_pow_smul_poissonKernel`).
* Separated variables: the ordered product kernel `P(z₀,T₀) ⋯ P(z_{d-1},T_{d-1})` reproduces
  `T₀^{β₀} ⋯ T_{d-1}^{β_{d-1}}` on the grid `(μ_M)^d` (`sum_monomial_smul_poissonProd`); the
  reversed product reproduces the reversed monomial, hence for commuting tuples the Hermitian
  kernel `K_JP = ½ (P₀ ⋯ P_{d-1} + P_{d-1} ⋯ P₀)` reproduces every analytic polynomial
  (`sum_eval_smul_jpKernel`).
* `norm_sum_smul_le_of_nonneg`: for positive operators `K_x` on a Hilbert space and scalars
  `|c_x| ≤ C`, `‖∑ c_x K_x‖ ≤ C ‖∑ K_x‖` (Cauchy–Schwarz).  Consequently, if
  `K_JP = K₊ - K₋` with `K_± ≥ 0` on the grid, `‖p(T)‖ ≤ ‖avg (K₊ + K₋)‖ · sup_{𝕋^d} |p|`
  (`norm_tupleEval_le_of_decomposition`).
* Doubly commuting nilpotent contractions: `K_JP ≥ 0` and `‖p(T)‖ ≤ sup_{𝕋^d} |p|`
  (`norm_tupleEval_le_of_doublyCommuting`).  This is the classical von Neumann inequality for
  doubly commuting contractions (they have regular unitary dilations, Sz.-Nagy–Foiaș).

The kernel method itself is classical; the bound for non doubly commuting tuples depends on
the tuple, and gives no information about the universal constant `C(3)` (OPEN whether finite).
The completely bounded (matrix-valued) version and the continuous-torus version for strict
contractions are not formalized here.
-/

namespace OperatorTheoryNotes.JordanPoissonDilationKernel

open Finset

section Algebraic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Factorization of the operator Poisson kernel: if `R` is a left inverse of `1 - z̄ T` and
`|z| = 1`, then `R + R* - 1 = R (1 - T T*) R*`. -/
theorem poisson_factorization {R T : A} {z : ℂ} (hz : star z * z = 1)
    (hR : R * (1 - star z • T) = 1) :
    R + star R - 1 = R * (1 - T * star T) * star R := by
  have hR' : (1 - z • star T) * star R = 1 := by
    have h := congrArg star hR
    simpa [star_mul, star_sub, star_smul] using h
  have hXY : (star z • T) * (z • star T) = T * star T := by
    rw [smul_mul_smul_comm, hz, one_smul]
  have key : (1 : A) - T * star T =
      (1 - star z • T) + (1 - z • star T) - (1 - star z • T) * (1 - z • star T) := by
    rw [← hXY]
    generalize star z • T = a
    generalize z • star T = b
    noncomm_ring
  rw [key]
  have : R * ((1 - star z • T) + (1 - z • star T) - (1 - star z • T) * (1 - z • star T)) *
      star R = (R * (1 - star z • T)) * star R + R * ((1 - z • star T) * star R) -
      (R * (1 - star z • T)) * ((1 - z • star T) * star R) := by noncomm_ring
  rw [this, hR, hR']
  noncomm_ring

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- `R + R* - 1` is self-adjoint. -/
theorem isSelfAdjoint_add_star_sub_one (R : A) : IsSelfAdjoint (R + star R - 1) := by
  simp [IsSelfAdjoint, star_sub, star_add, add_comm]

/-- Positivity of the operator Poisson kernel under `T T* ≤ 1`. -/
theorem poisson_nonneg [PartialOrder A] [StarOrderedRing A] {R T : A} {z : ℂ}
    (hz : star z * z = 1) (hR : R * (1 - star z • T) = 1) (hT : T * star T ≤ 1) :
    0 ≤ R + star R - 1 := by
  rw [poisson_factorization hz hR]
  exact star_right_conjugate_nonneg (sub_nonneg.2 hT) R

end Algebraic

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a C⋆-algebra, `‖T‖ ≤ 1` gives `T T* ≤ 1`. -/
theorem mul_star_le_one_of_norm_le_one {T : A} (hT : ‖T‖ ≤ 1) : T * star T ≤ 1 := by
  refine (CStarAlgebra.mul_star_le_algebraMap_norm_sq T).trans ?_
  have h1 : (1 : A) = algebraMap ℝ A 1 := (map_one _).symm
  rw [h1, ← sub_nonneg, ← map_sub, Algebra.algebraMap_eq_smul_one]
  have : 0 ≤ 1 - ‖T‖ ^ 2 := by nlinarith [norm_nonneg T]
  exact smul_nonneg this zero_le_one

/-- The Poisson kernel of a contraction in a C⋆-algebra, with `1 - z̄ T` invertible
(automatic when `‖T‖ < 1`), is positive. -/
theorem poisson_nonneg_of_norm_le_one {T : A} {z : ℂ} (hz : ‖z‖ = 1) (hT : ‖T‖ ≤ 1)
    (hu : IsUnit (1 - star z • T)) :
    0 ≤ Ring.inverse (1 - star z • T) + star (Ring.inverse (1 - star z • T)) - 1 := by
  refine poisson_nonneg ?_ (Ring.inverse_mul_cancel _ hu) (mul_star_le_one_of_norm_le_one hT)
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

end CStar


section Nilpotent

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The finite Neumann series `∑_{m<L} w^m T^m`, the inverse of `1 - w T` when `T^L = 0`. -/
def nilResolvent (L : ℕ) (w : ℂ) (T : A) : A := ∑ m ∈ range L, w ^ m • T ^ m

/-- The operator Poisson kernel of a nilpotent `T`:
`P(z, T) = ∑_{m<L} z̄^m T^m + ∑_{m<L} z^m T*^m - 1`. -/
def poissonKernel (L : ℕ) (z : ℂ) (T : A) : A :=
  nilResolvent L (star z) T + star (nilResolvent L (star z) T) - 1

omit [StarRing A] [StarModule ℂ A] in
theorem nilResolvent_mul {L : ℕ} {T : A} (hT : T ^ L = 0) (w : ℂ) :
    nilResolvent L w T * (1 - w • T) = 1 := by
  have h := geom_sum_mul_neg (w • T) L
  rw [smul_pow, hT, smul_zero, sub_zero] at h
  simpa [nilResolvent, smul_pow] using h

theorem star_nilResolvent (L : ℕ) (w : ℂ) (T : A) :
    star (nilResolvent L w T) = ∑ m ∈ range L, star w ^ m • star T ^ m := by
  simp [nilResolvent, star_sum, star_smul, star_pow]

theorem star_mul_self_eq_one_of_norm {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Factorization of the nilpotent Poisson kernel:
`P(z, T) = R (1 - T T*) R*` with `R = (1 - z̄ T)⁻¹`. -/
theorem poissonKernel_eq_conj {L : ℕ} {T : A} (hT : T ^ L = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    poissonKernel L z T =
      nilResolvent L (star z) T * (1 - T * star T) * star (nilResolvent L (star z) T) :=
  poisson_factorization (star_mul_self_eq_one_of_norm hz) (nilResolvent_mul hT _)

omit [StarModule ℂ A] in
theorem isSelfAdjoint_poissonKernel (L : ℕ) (z : ℂ) (T : A) :
    IsSelfAdjoint (poissonKernel L z T) :=
  isSelfAdjoint_add_star_sub_one _

theorem poissonKernel_nonneg [PartialOrder A] [StarOrderedRing A] {L : ℕ} {T : A}
    (hT : T ^ L = 0) (hc : T * star T ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ poissonKernel L z T :=
  poisson_nonneg (star_mul_self_eq_one_of_norm hz) (nilResolvent_mul hT _) hc

/-- Orthogonality of characters on the `M`-th roots of unity. -/
theorem sum_range_zpow_pow {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ M) (j : ℤ) :
    ∑ k ∈ range M, (ζ ^ j) ^ k = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  split_ifs with h
  · rw [(hζ.zpow_eq_one_iff_dvd j).2 h]; simp
  · have hne : ζ ^ j ≠ 1 := fun h' => h ((hζ.zpow_eq_one_iff_dvd j).1 h')
    have hpow : (ζ ^ j) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
        one_zpow]
    have h2 := geom_sum_mul (ζ ^ j) M
    rw [hpow, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne)

/-- One-variable reproduction on the roots of unity:
`∑_{k<M} (ζ^k)^b P(ζ^k, T) = M T^b` for `T^L = 0`, `0 < L` and `b + L ≤ M`. -/
theorem sum_pow_smul_poissonKernel {ζ : ℂ} {M L : ℕ} (hζ : IsPrimitiveRoot ζ M) (hL : 0 < L)
    {T : A} (hT : T ^ L = 0) {b : ℕ} (hb : b + L ≤ M) :
    ∑ k ∈ range M, (ζ ^ k) ^ b • poissonKernel L (ζ ^ k) T = (M : ℂ) • T ^ b := by
  have hM : 0 < M := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have hstar : star ζ = ζ ^ (-1 : ℤ) := by
    rw [zpow_neg_one, Complex.inv_eq_conj (hζ.norm'_eq_one hM.ne')]; rfl
  have e1 : ∀ k m : ℕ, (ζ ^ (b : ℤ)) ^ k * (star (ζ ^ k)) ^ m = (ζ ^ ((b : ℤ) - m)) ^ k := by
    intro k m
    rw [star_pow, hstar]
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
    congr 1; ring
  have e2 : ∀ k m : ℕ, (ζ ^ (b : ℤ)) ^ k * (ζ ^ k) ^ m = (ζ ^ ((b : ℤ) + m)) ^ k := by
    intro k m
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
    congr 1; ring
  have e3 : ∀ k : ℕ, (ζ ^ k) ^ b = (ζ ^ (b : ℤ)) ^ k := by
    intro k; simp only [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have expand : ∀ k : ℕ, (ζ ^ k) ^ b • poissonKernel L (ζ ^ k) T =
      ∑ m ∈ range L, (ζ ^ ((b : ℤ) - m)) ^ k • T ^ m +
        ∑ m ∈ range L, (ζ ^ ((b : ℤ) + m)) ^ k • star T ^ m - (ζ ^ (b : ℤ)) ^ k • 1 := by
    intro k
    rw [poissonKernel, star_nilResolvent, nilResolvent, smul_sub, smul_add, smul_sum, smul_sum,
      e3]
    simp only [smul_smul, star_star, e1, e2]
  simp only [expand, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm, sum_comm (s := range M)]
  simp only [← sum_smul, sum_range_zpow_pow hζ]
  have h1 : ∑ m ∈ range L, (if (M : ℤ) ∣ ((b : ℤ) - m) then (M : ℂ) else 0) • T ^ m =
      (M : ℂ) • T ^ b := by
    rw [sum_eq_single b]
    · simp
    · intro m hm hmb
      have hm' := mem_range.1 hm
      have : ¬ (M : ℤ) ∣ ((b : ℤ) - m) := by
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      simp [this]
    · intro hb'
      rw [pow_eq_zero_of_le (by simpa using hb') hT]; simp
  have h2 : ∑ m ∈ range L, (if (M : ℤ) ∣ ((b : ℤ) + m) then (M : ℂ) else 0) • star T ^ m =
      (if (M : ℤ) ∣ (b : ℤ) then (M : ℂ) else 0) • 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro m hm hm0
      have hm' := mem_range.1 hm
      have : ¬ (M : ℤ) ∣ ((b : ℤ) + m) := by
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      simp [this]
    · intro h0; exact absurd (mem_range.2 hL) h0
  rw [h1, h2, add_sub_cancel_right]

/-- Poisson kernels of doubly commuting elements commute. -/
theorem commute_poissonKernel {a b : A} (h1 : Commute a b) (h2 : Commute a (star b))
    (L : ℕ) (z w : ℂ) : Commute (poissonKernel L z a) (poissonKernel L w b) := by
  have h3 : Commute (star a) b := by simpa using h2.star_star
  have h4 : Commute (star a) (star b) := h1.star_star
  have gen : ∀ x y : A, Commute x y → ∀ u v : ℂ,
      Commute (∑ m ∈ range L, u ^ m • x ^ m) (∑ n ∈ range L, v ^ n • y ^ n) :=
    fun x y h u v => Commute.sum_left _ _ _ fun m _ => Commute.sum_right _ _ _ fun n _ =>
      ((h.pow_pow m n).smul_left _).smul_right _
  rw [poissonKernel, poissonKernel, star_nilResolvent, star_nilResolvent, nilResolvent,
    nilResolvent]
  exact ((((gen a b h1 _ _).add_right (gen a (star b) h2 _ _)).sub_right
    (Commute.one_right _)).add_left (((gen _ _ h3 _ _).add_right (gen _ _ h4 _ _)).sub_right
    (Commute.one_right _))).sub_left (Commute.one_left _)

end Nilpotent


section Product

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarRing A] [StarModule ℂ A] in
/-- Scalars pull out of an ordered product. -/
theorem ofFn_smul_prod : ∀ {d : ℕ} (c : Fin d → ℂ) (a : Fin d → A),
    (List.ofFn fun i => c i • a i).prod = (∏ i, c i) • (List.ofFn a).prod
  | 0, c, a => by simp
  | d + 1, c, a => by
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [ofFn_smul_prod (fun i => c i.succ) (fun i => a i.succ), smul_mul_smul_comm]

omit [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
/-- Discrete Fubini for separated ordered products. -/
theorem sum_ofFn_prod {M : ℕ} : ∀ {d : ℕ} (f : Fin d → Fin M → A),
    ∑ x : Fin d → Fin M, (List.ofFn fun i => f i (x i)).prod =
      (List.ofFn fun i => ∑ k, f i k).prod
  | 0, f => by simp
  | d + 1, f => by
    rw [← (Fin.consEquiv fun _ => Fin M).sum_comp, Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ]
    rw [← sum_ofFn_prod (fun i => f i.succ), Finset.sum_mul_sum]

/-- The points `(ζ^{x₀}, …, ζ^{x_{d-1}})` of the grid `(μ_M)^d`. -/
def rootGrid {d M : ℕ} (ζ : ℂ) (x : Fin d → Fin M) : Fin d → ℂ := fun i => ζ ^ (x i : ℕ)

/-- `T^β = T₀^{β₀} ⋯ T_{d-1}^{β_{d-1}}` (ordered product). -/
def tupleMonomial {d : ℕ} (T : Fin d → A) (β : Fin d → ℕ) : A :=
  (List.ofFn fun i => T i ^ β i).prod

/-- The ordered product `P(z₀, T₀) ⋯ P(z_{d-1}, T_{d-1})`. -/
def poissonProd {d : ℕ} (L : ℕ) (T : Fin d → A) (z : Fin d → ℂ) : A :=
  (List.ofFn fun i => poissonKernel L (z i) (T i)).prod

/-- The reversed product `P(z_{d-1}, T_{d-1}) ⋯ P(z₀, T₀)`. -/
def poissonProdRev {d : ℕ} (L : ℕ) (T : Fin d → A) (z : Fin d → ℂ) : A :=
  (List.ofFn fun i => poissonKernel L (z (Fin.rev i)) (T (Fin.rev i))).prod

/-- The Hermitian Jordan–Poisson kernel `½ (P₀ ⋯ P_{d-1} + P_{d-1} ⋯ P₀)`. -/
noncomputable def jpKernel {d : ℕ} (L : ℕ) (T : Fin d → A) (z : Fin d → ℂ) : A :=
  (1 / 2 : ℂ) • (poissonProd L T z + poissonProdRev L T z)

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem star_list_prod_eq : ∀ l : List A, star l.prod = (l.reverse.map star).prod
  | [] => by simp
  | a :: l => by
    rw [List.prod_cons, star_mul, star_list_prod_eq l]
    simp

theorem reverse_ofFn_eq {α : Type*} {d : ℕ} (f : Fin d → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext; simp [Fin.rev]; omega

omit [StarModule ℂ A] in
/-- The reversed product is the adjoint of the ordered product. -/
theorem star_poissonProd {d : ℕ} (L : ℕ) (T : Fin d → A) (z : Fin d → ℂ) :
    star (poissonProd L T z) = poissonProdRev L T z := by
  rw [poissonProd, poissonProdRev, star_list_prod_eq, reverse_ofFn_eq, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact (isSelfAdjoint_poissonKernel L _ _).star_eq

/-- `K_JP` is Hermitian. -/
theorem isSelfAdjoint_jpKernel {d : ℕ} (L : ℕ) (T : Fin d → A) (z : Fin d → ℂ) :
    IsSelfAdjoint (jpKernel L T z) := by
  rw [IsSelfAdjoint, jpKernel, ← star_poissonProd, star_smul, star_add, star_star]
  congr 1
  · simp
  · abel

/-- Separated-variable reproduction of the ordered product kernel on `(μ_M)^d`
(no commutativity needed). -/
theorem sum_monomial_smul_poissonProd {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) {T : Fin d → A} (hT : ∀ i, T i ^ L = 0) {β : Fin d → ℕ}
    (hβ : ∀ i, β i + L ≤ M) :
    ∑ x : Fin d → Fin M, (∏ i, (rootGrid ζ x i) ^ β i) • poissonProd L T (rootGrid ζ x) =
      (M : ℂ) ^ d • tupleMonomial T β := by
  simp only [poissonProd, rootGrid, ← ofFn_smul_prod]
  rw [sum_ofFn_prod (fun i (k : Fin M) => (ζ ^ (k : ℕ)) ^ β i • poissonKernel L (ζ ^ (k : ℕ)) (T i))]
  have h : ∀ i, ∑ k : Fin M, (ζ ^ (k : ℕ)) ^ β i • poissonKernel L (ζ ^ (k : ℕ)) (T i) =
      (M : ℂ) • T i ^ β i := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ k) ^ β i • poissonKernel L (ζ ^ k) (T i))]
    exact sum_pow_smul_poissonKernel hζ hL (hT i) (hβ i)
  simp only [h, ofFn_smul_prod, prod_const, card_univ, Fintype.card_fin, tupleMonomial]


omit [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
/-- For a commuting tuple the order of the factors in `T^β` is irrelevant. -/
theorem tupleMonomial_rev {d : ℕ} {T : Fin d → A} (hc : ∀ i j, Commute (T i) (T j))
    (β : Fin d → ℕ) :
    tupleMonomial (fun i => T i.rev) (fun i => β i.rev) = tupleMonomial T β := by
  rw [tupleMonomial, tupleMonomial]
  have hp := Equiv.Perm.ofFn_comp_perm Fin.revPerm (fun i => T i ^ β i)
  refine hp.prod_eq' ?_
  rw [List.pairwise_ofFn]
  intro i j _
  exact (hc _ _).pow_pow _ _

/-- Reproduction by the reversed product kernel, for commuting tuples. -/
theorem sum_monomial_smul_poissonProdRev {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) {T : Fin d → A} (hT : ∀ i, T i ^ L = 0) (hc : ∀ i j, Commute (T i) (T j))
    {β : Fin d → ℕ} (hβ : ∀ i, β i + L ≤ M) :
    ∑ x : Fin d → Fin M, (∏ i, (rootGrid ζ x i) ^ β i) • poissonProdRev L T (rootGrid ζ x) =
      (M : ℂ) ^ d • tupleMonomial T β := by
  have h := sum_monomial_smul_poissonProd hζ hL (T := fun i => T i.rev) (fun i => hT _)
    (β := fun i => β i.rev) (fun i => hβ _)
  rw [tupleMonomial_rev hc] at h
  rw [← h]
  let e : (Fin d → Fin M) ≃ (Fin d → Fin M) :=
    { toFun := fun x i => x i.rev, invFun := fun x i => x i.rev,
      left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  · exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp [rootGrid, e])
  · simp [poissonProd, poissonProdRev, rootGrid, e]

/-- Reproduction of monomials by the Hermitian Jordan–Poisson kernel on `(μ_M)^d`:
`M^{-d} ∑_{z ∈ (μ_M)^d} z^β K_JP(z) = T^β` for commuting nilpotent tuples. -/
theorem sum_monomial_smul_jpKernel {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) {T : Fin d → A} (hT : ∀ i, T i ^ L = 0) (hc : ∀ i j, Commute (T i) (T j))
    {β : Fin d → ℕ} (hβ : ∀ i, β i + L ≤ M) :
    ∑ x : Fin d → Fin M, (∏ i, (rootGrid ζ x i) ^ β i) • jpKernel L T (rootGrid ζ x) =
      (M : ℂ) ^ d • tupleMonomial T β := by
  have h : ∀ x : Fin d → Fin M, (∏ i, (rootGrid ζ x i) ^ β i) • jpKernel L T (rootGrid ζ x) =
      (1 / 2 : ℂ) • ((∏ i, (rootGrid ζ x i) ^ β i) • poissonProd L T (rootGrid ζ x) +
        (∏ i, (rootGrid ζ x i) ^ β i) • poissonProdRev L T (rootGrid ζ x)) := fun x => by
    rw [jpKernel, smul_comm, smul_add]
  simp only [h]
  rw [← smul_sum, sum_add_distrib, sum_monomial_smul_poissonProd hζ hL hT hβ,
    sum_monomial_smul_poissonProdRev hζ hL hT hc hβ, ← two_smul ℂ, smul_smul]
  norm_num

/-- Evaluation of a polynomial at a tuple: `p(T) = ∑_β p_β T^β`. -/
def tupleEval {d : ℕ} (T : Fin d → A) (p : MvPolynomial (Fin d) ℂ) : A :=
  ∑ β ∈ p.support, p.coeff β • tupleMonomial T β

/-- Polynomial reproduction: `M^d p(T) = ∑_{z ∈ (μ_M)^d} p(z) K_JP(z)` whenever every
exponent satisfies `β_i + L ≤ M`. -/
theorem sum_eval_smul_jpKernel {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) {T : Fin d → A} (hT : ∀ i, T i ^ L = 0) (hc : ∀ i j, Commute (T i) (T j))
    {p : MvPolynomial (Fin d) ℂ} (hp : ∀ β ∈ p.support, ∀ i, β i + L ≤ M) :
    ∑ x : Fin d → Fin M, MvPolynomial.eval (rootGrid ζ x) p • jpKernel L T (rootGrid ζ x) =
      (M : ℂ) ^ d • tupleEval T p := by
  simp only [MvPolynomial.eval_eq', sum_smul, tupleEval, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β hβ => ?_
  simp only [mul_smul, ← smul_sum]
  rw [sum_monomial_smul_jpKernel hζ hL hT hc (hp β hβ), smul_comm]

end Product


section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Cauchy–Schwarz bound for positive operator families: if `K_x ≥ 0` and `‖c_x‖ ≤ C`, then
`‖∑ c_x K_x‖ ≤ C ‖∑ K_x‖`. -/
theorem norm_sum_smul_le_of_nonneg {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (K : ι → E →L[ℂ] E) (hK : ∀ x, 0 ≤ K x) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, ‖c x‖ ≤ C) :
    ‖∑ x, c x • K x‖ ≤ C * ‖∑ x, K x‖ := by
  choose S hS using fun x => CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (hK x)
  set G := ∑ x, K x with hG
  set B := ∑ x, c x • K x with hB
  have hinner : ∀ x u v, inner ℂ v (K x u) = inner ℂ (S x v) (S x u) := by
    intro x u v
    rw [hS x, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hQ : ∀ w, ∑ x, ‖S x w‖ ^ 2 ≤ ‖G‖ * ‖w‖ ^ 2 := by
    intro w
    have h1 : ∑ x, ‖S x w‖ ^ 2 = RCLike.re (inner ℂ w (G w)) := by
      rw [hG, sum_apply, inner_sum, map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hinner, inner_self_eq_norm_sq]
    rw [h1]
    calc RCLike.re (inner ℂ w (G w)) ≤ ‖w‖ * ‖G w‖ := re_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖G‖ * ‖w‖) := by gcongr; exact G.le_opNorm w
      _ = ‖G‖ * ‖w‖ ^ 2 := by ring
  have hsqrt : ∀ w, √(∑ x, ‖S x w‖ ^ 2) ≤ √‖G‖ * ‖w‖ := by
    intro w
    calc √(∑ x, ‖S x w‖ ^ 2) ≤ √(‖G‖ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt (hQ w)
      _ = √‖G‖ * ‖w‖ := by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hBin : ∀ u v, ‖inner ℂ v (B u)‖ ≤ C * (√‖G‖ * ‖v‖) * (√‖G‖ * ‖u‖) := by
    intro u v
    have h1 : inner ℂ v (B u) = ∑ x, c x * inner ℂ (S x v) (S x u) := by
      rw [hB, sum_apply, inner_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [smul_apply, inner_smul_right, hinner]
    rw [h1]
    calc ‖∑ x, c x * inner ℂ (S x v) (S x u)‖
        ≤ ∑ x, ‖c x * inner ℂ (S x v) (S x u)‖ := norm_sum_le _ _
      _ ≤ ∑ x, C * (‖S x v‖ * ‖S x u‖) := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hc x) (norm_inner_le_norm _ _) (norm_nonneg _) hC
      _ = C * ∑ x, ‖S x v‖ * ‖S x u‖ := by rw [mul_sum]
      _ ≤ C * (√(∑ x, ‖S x v‖ ^ 2) * √(∑ x, ‖S x u‖ ^ 2)) := by
          gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ C * ((√‖G‖ * ‖v‖) * (√‖G‖ * ‖u‖)) := by
          gcongr
          · exact hsqrt v
          · exact hsqrt u
      _ = C * (√‖G‖ * ‖v‖) * (√‖G‖ * ‖u‖) := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hGs : √‖G‖ * √‖G‖ = ‖G‖ := Real.mul_self_sqrt (norm_nonneg _)
  have key : ‖B u‖ ^ 2 ≤ C * ‖G‖ * ‖u‖ * ‖B u‖ := by
    have h := hBin u (B u)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
    calc ‖B u‖ ^ 2 ≤ C * (√‖G‖ * ‖B u‖) * (√‖G‖ * ‖u‖) := h
      _ = C * (√‖G‖ * √‖G‖) * ‖u‖ * ‖B u‖ := by ring
      _ = C * ‖G‖ * ‖u‖ * ‖B u‖ := by rw [hGs]
  rcases (norm_nonneg (B u)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- Krein-type bound for a Hermitian kernel decomposed as `K₊ - K₋`:
`‖∑ c_x (K₊ x - K₋ x)‖ ≤ C ‖∑ (K₊ x + K₋ x)‖` when `‖c_x‖ ≤ C`. -/
theorem norm_sum_smul_sub_le {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Kp Km : ι → E →L[ℂ] E) (hp : ∀ x, 0 ≤ Kp x) (hm : ∀ x, 0 ≤ Km x) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x, ‖c x‖ ≤ C) :
    ‖∑ x, c x • (Kp x - Km x)‖ ≤ C * ‖∑ x, (Kp x + Km x)‖ := by
  have h := norm_sum_smul_le_of_nonneg (ι := ι ⊕ ι) (Sum.elim c fun x => -c x)
    (Sum.elim Kp Km) (by rintro (x | x) <;> simp [hp, hm]) hC
    (by rintro (x | x) <;> simp [hc])
  simpa [Fintype.sum_sum_type, smul_sub, sum_sub_distrib, sum_add_distrib, neg_smul,
    sub_eq_add_neg] using h


theorem norm_rootGrid {d M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M)
    (x : Fin d → Fin M) (i : Fin d) : ‖rootGrid ζ x i‖ = 1 := by
  rw [rootGrid, norm_pow, hζ.norm'_eq_one hM.ne', one_pow]

/-- Kernel bound on the grid: if `K_JP = K₊ - K₋` with `K_± ≥ 0` on `(μ_M)^d`, then
`‖p(T)‖ ≤ ‖M^{-d} ∑ (K₊ + K₋)‖ · sup_{𝕋^d} |p|`. -/
theorem norm_tupleEval_le_of_decomposition {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) (hLM : L ≤ M) {T : Fin d → E →L[ℂ] E} (hT : ∀ i, T i ^ L = 0)
    (hc : ∀ i j, Commute (T i) (T j)) {p : MvPolynomial (Fin d) ℂ}
    (hp : ∀ β ∈ p.support, ∀ i, β i + L ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hpC : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖MvPolynomial.eval z p‖ ≤ C)
    (Kp Km : (Fin d → Fin M) → E →L[ℂ] E) (hKp : ∀ x, 0 ≤ Kp x) (hKm : ∀ x, 0 ≤ Km x)
    (hdec : ∀ x, jpKernel L T (rootGrid ζ x) = Kp x - Km x) :
    ‖tupleEval T p‖ ≤ C * ‖((M : ℂ) ^ d)⁻¹ • ∑ x, (Kp x + Km x)‖ := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have hMd : (M : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM.ne')
  have hrep : tupleEval T p = ((M : ℂ) ^ d)⁻¹ •
      ∑ x : Fin d → Fin M, MvPolynomial.eval (rootGrid ζ x) p • (Kp x - Km x) := by
    simp only [← hdec]
    rw [sum_eval_smul_jpKernel hζ hL hT hc hp, smul_smul, inv_mul_cancel₀ hMd, one_smul]
  have hg := norm_sum_smul_sub_le (fun x => MvPolynomial.eval (rootGrid ζ x) p) Kp Km hKp hKm hC
    (fun x => hpC _ (norm_rootGrid hζ hM x))
  rw [hrep, norm_smul, norm_smul]
  calc ‖((M : ℂ) ^ d)⁻¹‖ * ‖∑ x, MvPolynomial.eval (rootGrid ζ x) p • (Kp x - Km x)‖
      ≤ ‖((M : ℂ) ^ d)⁻¹‖ * (C * ‖∑ x, (Kp x + Km x)‖) := by gcongr
    _ = C * (‖((M : ℂ) ^ d)⁻¹‖ * ‖∑ x, (Kp x + Km x)‖) := by ring

theorem list_prod_nonneg_of_commute :
    ∀ l : List (E →L[ℂ] E), (∀ a ∈ l, 0 ≤ a) → l.Pairwise Commute → 0 ≤ l.prod
  | [], _, _ => by simp
  | a :: l, h, hp => by
    rw [List.prod_cons]
    rw [List.pairwise_cons] at hp
    exact Commute.mul_nonneg (h a (by simp))
      (list_prod_nonneg_of_commute l (fun b hb => h b (by simp [hb])) hp.2)
      (Commute.list_prod_right _ _ fun b hb => hp.1 b hb)

/-- For doubly commuting nilpotent contractions the Jordan–Poisson kernel equals the
ordered product of the Poisson kernels and is positive. -/
theorem jpKernel_nonneg_of_doublyCommuting {d L : ℕ} {T : Fin d → E →L[ℂ] E}
    (hT : ∀ i, T i ^ L = 0) (hnorm : ∀ i, ‖T i‖ ≤ 1)
    (hc : ∀ i j, i ≠ j → Commute (T i) (T j))
    (hdc : ∀ i j, i ≠ j → Commute (T i) (star (T j))) {z : Fin d → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) : 0 ≤ jpKernel L T z := by
  have hcomm : ∀ i j, i ≠ j →
      Commute (poissonKernel L (z i) (T i)) (poissonKernel L (z j) (T j)) :=
    fun i j h => commute_poissonKernel (hc i j h) (hdc i j h) L _ _
  have hrev : poissonProdRev L T z = poissonProd L T z := by
    rw [poissonProd, poissonProdRev]
    have hperm := Equiv.Perm.ofFn_comp_perm Fin.revPerm
      (fun i => poissonKernel L (z i) (T i))
    refine hperm.prod_eq' ?_
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hcomm _ _ (fun h => hij.ne (Fin.rev_injective h))
  have hpos : 0 ≤ poissonProd L T z := by
    refine list_prod_nonneg_of_commute _ ?_ ?_
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact poissonKernel_nonneg (hT i) (mul_star_le_one_of_norm_le_one (hnorm i)) (hz i)
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact hcomm i j hij.ne
  have : jpKernel L T z = poissonProd L T z := by
    rw [jpKernel, hrev, ← two_smul ℂ, smul_smul]; norm_num
  rw [this]; exact hpos

/-- Von Neumann inequality for doubly commuting nilpotent contractions, via the positive
Jordan–Poisson kernel: `‖p(T)‖ ≤ sup_{𝕋^d} |p|`. -/
theorem norm_tupleEval_le_of_doublyCommuting {d M L : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M)
    (hL : 0 < L) (hLM : L ≤ M) {T : Fin d → E →L[ℂ] E} (hT : ∀ i, T i ^ L = 0)
    (hnorm : ∀ i, ‖T i‖ ≤ 1) (hc : ∀ i j, Commute (T i) (T j))
    (hdc : ∀ i j, i ≠ j → Commute (T i) (star (T j))) {p : MvPolynomial (Fin d) ℂ}
    (hp : ∀ β ∈ p.support, ∀ i, β i + L ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (hpC : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖MvPolynomial.eval z p‖ ≤ C) :
    ‖tupleEval T p‖ ≤ C := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have hMd : (M : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM.ne')
  have h := norm_tupleEval_le_of_decomposition hζ hL hLM hT hc hp hC hpC
    (fun x => jpKernel L T (rootGrid ζ x)) (fun _ => 0)
    (fun x => jpKernel_nonneg_of_doublyCommuting hT hnorm (fun i j _ => hc i j) hdc
      (norm_rootGrid hζ hM x))
    (fun _ => le_rfl) (fun x => by simp)
  have hsum : ∑ x : Fin d → Fin M, jpKernel L T (rootGrid ζ x) = (M : ℂ) ^ d • 1 := by
    have h0 := sum_monomial_smul_jpKernel hζ hL hT hc (β := fun _ => 0) (fun _ => by omega)
    simpa [tupleMonomial] using h0
  simp only [add_zero] at h
  rw [hsum, smul_smul, inv_mul_cancel₀ hMd, one_smul] at h
  calc ‖tupleEval T p‖ ≤ C * ‖(1 : E →L[ℂ] E)‖ := h
    _ ≤ C * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = C := mul_one C

end Hilbert

end OperatorTheoryNotes.JordanPoissonDilationKernel
