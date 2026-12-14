import Mathlib

/-!
# Inverse-invariant subspaces from a rank-one corner

Halmos's third problem (P. R. Halmos, *Ten problems in Hilbert space*, Bull. Amer. Math. Soc.
76(5) (1970) 887–934) asks: if `T` is an invertible operator on a Hilbert
space with a nontrivial closed invariant subspace, does `T⁻¹` also have one? It is OPEN in
general. For the current frontier see Ji–Jiang–Wang, arXiv:2610.12857 (Theorem 3.6:
bundle-preserving case; Theorem 4.1: subexponential growth), and Fang–Hou–Jiang–Zhang,
arXiv:2506.15270 (part I) and arXiv:2610.11202 (part II).

Fang–Hou–Jiang–Zhang (arXiv:2610.11202, Theorem D) prove, on a separable Hilbert space,
via a reduction to Cowen–Douglas operators: if `T` is invertible, `P` is a nontrivial
projection with `P T P = T P` and `P T (1 - P)` has rank one, then `T⁻¹` is intransitive.

This file records an elementary linear-algebra argument giving the same conclusion for an
arbitrary idempotent `P` on an arbitrary vector space (in particular for a bounded idempotent
on any normed space), with an explicit invariant subspace: either `range P` or `ker P` is
`T⁻¹`-invariant. Writing `B y = (1 - P) T y` on `ker P`:

* if `B` is injective on `ker P`, then `range P` is `T⁻¹`-invariant;
* otherwise, a nonzero `f₀ ∈ ker P` with `B f₀ = 0` satisfies `T f₀ = P T f₀ ≠ 0`, hence
  `T f₀` spans the range of the rank-one corner, and this allows one to correct any
  preimage so that `ker P` is `T⁻¹`-invariant.

Both alternatives occur: a `2 × 2` Jordan block gives the first with `ker P` not
`T⁻¹`-invariant, and the bilateral shift on `ℓ²(ℤ)` with `P` the projection onto
`ℓ²(ℤ_{≥0})` gives the second with `range P` not `T⁻¹`-invariant.

We also record the subspace `⋂_{n ≥ 1} Tⁿ M` of a `T`-invariant subspace `M` (used in the
source, Lemma `intersection`): it is closed (for a continuous linear equivalence), contained
in `M`, and invariant under both `T` and `T⁻¹`. Whether it is nonzero is not decided here.

The general Halmos third problem remains OPEN; nothing here addresses operators without a
finite-rank corner of this kind.
-/

namespace OperatorTheoryNotes.HalmosThirdProblemRankOne

section Algebraic

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Rank-at-most-one corner: for an invertible `T` and an idempotent `P` with
`(1 - P) T P = 0` and `range (P T (1 - P)) ⊆ K ∙ e`, either `range P` or `ker P` is
`T⁻¹`-invariant. -/
theorem inv_invariant_range_or_ker (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) (e : E)
    (hrank : ∀ x, P (T (x - P x)) ∈ K ∙ e) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ∨ (∀ x, P x = 0 → P (T.symm x) = 0) := by
  by_cases h : ∃ f₀, P f₀ = 0 ∧ f₀ ≠ 0 ∧ P (T f₀) = T f₀
  · right
    obtain ⟨f₀, hf₀P, hf₀, hf₀T⟩ := h
    -- `T f₀` lies in `K ∙ e` and is nonzero
    have hTf₀ : T f₀ ∈ K ∙ e := by
      have := hrank f₀
      rwa [hf₀P, sub_zero, hf₀T] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hTf₀
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hf₀ (T.injective (by rw [← ha, map_zero]))
    intro w hw
    set z := T.symm w with hz
    set y₀ := z - P z with hy₀
    have hPy₀ : P y₀ = 0 := by rw [hy₀, map_sub, hP, sub_self]
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hrank z)
    rw [← hy₀] at hb
    set y := y₀ - (b / a) • f₀ with hy
    have hPy : P y = 0 := by rw [hy, map_sub, map_smul, hPy₀, hf₀P, smul_zero, sub_zero]
    -- `P (T y) = 0`
    have hPTy : P (T y) = 0 := by
      rw [hy, map_sub, map_smul, map_sub, map_smul, ← hb, hf₀T, ← ha, smul_smul,
        div_mul_cancel₀ b ha0, sub_self]
    -- `(1 - P) (T y) = w`
    have hTz : T z = w := by rw [hz, LinearEquiv.apply_symm_apply]
    have hTy : T y = w := by
      have h1 : T y = T y - P (T y) := by rw [hPTy, sub_zero]
      rw [h1, hy, map_sub, map_smul, hy₀, map_sub, map_sub, map_sub, map_smul]
      simp only [hf₀T, hTP, hTz, hw]
      module
    have hzy : z = y := T.injective (by rw [hTz, hTy])
    show P z = 0
    rw [hzy, hPy]
  · left
    push Not at h
    intro z hz
    set x := T.symm z with hx
    have hTx : T x = z := by rw [hx, LinearEquiv.apply_symm_apply]
    have hu : x - P x = 0 := by
      by_contra hne
      refine h (x - P x) (by rw [map_sub, hP, sub_self]) hne ?_
      rw [map_sub, map_sub, hTx, hz, hTP]
    have : x = P x := sub_eq_zero.1 hu
    rw [← this]

/-- Version with the rank hypothesis phrased as `Module.rank ≤ 1`. -/
theorem inv_invariant_range_or_ker_of_rank_le_one (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    (hrank : Module.rank K (LinearMap.range (P ∘ₗ (T : E →ₗ[K] E) ∘ₗ (LinearMap.id - P))) ≤ 1) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ∨ (∀ x, P x = 0 → P (T.symm x) = 0) := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 hrank
  refine inv_invariant_range_or_ker T P hP hTP (v₀ : E) fun x => ?_
  obtain ⟨r, hr⟩ := hv₀ ⟨P (T (x - P x)), x, by simp⟩
  exact Submodule.mem_span_singleton.2 ⟨r, by simpa using congrArg Subtype.val hr⟩

/-- Membership in `range P` for an idempotent. -/
theorem mem_range_iff_of_idem (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x) (x : E) :
    x ∈ LinearMap.range P ↔ P x = x :=
  ⟨fun ⟨y, hy⟩ => by rw [← hy, hP], fun h => ⟨x, h⟩⟩

/-- Submodule form: `range P` or `ker P` is mapped into itself by `T⁻¹`. -/
theorem map_symm_range_or_ker_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) (e : E)
    (hrank : ∀ x, P (T (x - P x)) ∈ K ∙ e) :
    (LinearMap.range P).map (T.symm : E →ₗ[K] E) ≤ LinearMap.range P ∨
      (LinearMap.ker P).map (T.symm : E →ₗ[K] E) ≤ LinearMap.ker P := by
  rcases inv_invariant_range_or_ker T P hP hTP e hrank with h | h
  · left
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_range_iff_of_idem P hP] at hx
    exact (mem_range_iff_of_idem P hP _).2 (h x hx)
  · right
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Nontriviality of `range P` and `ker P` for an idempotent `P ≠ 0, 1`. -/
theorem range_ker_nontrivial (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x) (h0 : P ≠ 0)
    (h1 : P ≠ LinearMap.id) :
    LinearMap.range P ≠ ⊥ ∧ LinearMap.range P ≠ ⊤ ∧ LinearMap.ker P ≠ ⊥ ∧
      LinearMap.ker P ≠ ⊤ := by
  refine ⟨fun h => h0 ?_, fun h => h1 ?_, fun h => h1 ?_, fun h => h0 ?_⟩
  · ext x
    have : P x ∈ LinearMap.range P := ⟨x, rfl⟩
    rw [h] at this
    simpa using this
  · ext x
    have : x ∈ LinearMap.range P := by rw [h]; trivial
    exact (mem_range_iff_of_idem P hP x).1 this
  · ext x
    have : x - P x ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hP, sub_self]
    rw [h, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  · ext x
    have : x ∈ LinearMap.ker P := by rw [h]; trivial
    simpa using this

end Algebraic

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Normed-space form of the rank-one corner criterion: for a continuous linear
equivalence `T` and a bounded idempotent `P ≠ 0, 1` with `(1 - P) T P = 0` and
`range (P T (1 - P)) ⊆ 𝕜 ∙ e`, there is a closed subspace, other than `⊥` and `⊤`,
invariant under `T⁻¹`; it can be taken to be `range P` or `ker P`. -/
theorem exists_closed_inv_invariant_of_rank_one_corner (T : E ≃L[𝕜] E) (P : E →L[𝕜] E)
    (hP : ∀ x, P (P x) = P x) (h0 : P ≠ 0) (h1 : P ≠ ContinuousLinearMap.id 𝕜 E)
    (hTP : ∀ x, P (T (P x)) = T (P x)) (e : E)
    (hrank : ∀ x, P (T (x - P x)) ∈ 𝕜 ∙ e) :
    ∃ M : Submodule 𝕜 E, (M = LinearMap.range (P : E →ₗ[𝕜] E) ∨ M = LinearMap.ker (P : E →ₗ[𝕜] E)) ∧
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T.symm x ∈ M := by
  have h0' : (P : E →ₗ[𝕜] E) ≠ 0 := fun h => h0 (by ext x; exact LinearMap.congr_fun h x)
  have h1' : (P : E →ₗ[𝕜] E) ≠ LinearMap.id := fun h =>
    h1 (by ext x; exact LinearMap.congr_fun h x)
  obtain ⟨hr0, hr1, hk0, hk1⟩ := range_ker_nontrivial (P : E →ₗ[𝕜] E) hP h0' h1'
  rcases inv_invariant_range_or_ker (T : E ≃ₗ[𝕜] E) (P : E →ₗ[𝕜] E) hP hTP e hrank with h | h
  · refine ⟨LinearMap.range (P : E →ₗ[𝕜] E), Or.inl rfl, ?_, hr0, hr1, fun x hx => ?_⟩
    · have : (LinearMap.range (P : E →ₗ[𝕜] E) : Set E) = {x | P x = x} := by
        ext x
        exact mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP x
      rw [this]
      exact isClosed_eq P.continuous continuous_id
    · rw [mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP] at hx ⊢
      exact h x hx
  · refine ⟨LinearMap.ker (P : E →ₗ[𝕜] E), Or.inr rfl, ?_, hk0, hk1, fun x hx => h x hx⟩
    exact P.isClosed_ker

end Normed

section IteratedImage

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- `⋂_{n ≥ 1} Tⁿ M`, written as `{x | ∀ n, T⁻ⁿ⁻¹ x ∈ M}`. -/
def iterImage (T : E ≃ₗ[K] E) (M : Submodule K E) : Submodule K E :=
  ⨅ n : ℕ, M.comap ((T.symm : E →ₗ[K] E) ^ (n + 1))

theorem mem_iterImage (T : E ≃ₗ[K] E) (M : Submodule K E) (x : E) :
    x ∈ iterImage T M ↔ ∀ n : ℕ, (T.symm : E → E)^[n + 1] x ∈ M := by
  simp only [iterImage, Submodule.mem_iInf, Submodule.mem_comap, FunLike.coe_pow_eq_iterate]
  rfl

theorem mem_iterImage_iff (T : E ≃ₗ[K] E) (M : Submodule K E) (x : E) :
    x ∈ iterImage T M ↔ ∀ n : ℕ, ∃ m ∈ M, (T : E → E)^[n + 1] m = x := by
  have key : ∀ (k : ℕ) (y : E), (T : E → E)^[k] ((T.symm : E → E)^[k] y) = y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
        LinearEquiv.apply_symm_apply]
  have key' : ∀ (k : ℕ) (y : E), (T.symm : E → E)^[k] ((T : E → E)^[k] y) = y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
        LinearEquiv.symm_apply_apply]
  rw [mem_iterImage]
  constructor
  · intro hx n
    exact ⟨_, hx n, key (n + 1) x⟩
  · intro hx n
    obtain ⟨m, hm, hmx⟩ := hx n
    rw [← hmx, key']
    exact hm

/-- `⋂_{n ≥ 1} Tⁿ M ≤ M` when `M` is `T`-invariant. -/
theorem iterImage_le (T : E ≃ₗ[K] E) (M : Submodule K E) (hM : ∀ x ∈ M, T x ∈ M) :
    iterImage T M ≤ M := by
  intro x hx
  have := hM _ ((mem_iterImage T M x).1 hx 0)
  simpa using this

/-- `⋂_{n ≥ 1} Tⁿ M` is `T⁻¹`-invariant (no hypothesis on `M` needed). -/
theorem inter_pow_image_invariant_inv (T : E ≃ₗ[K] E) (M : Submodule K E) :
    ∀ x ∈ iterImage T M, T.symm x ∈ iterImage T M := by
  intro x hx
  rw [mem_iterImage] at hx ⊢
  intro n
  have := hx (n + 1)
  rwa [Function.iterate_succ_apply] at this

/-- `⋂_{n ≥ 1} Tⁿ M` is `T`-invariant when `M` is. -/
theorem inter_pow_image_invariant (T : E ≃ₗ[K] E) (M : Submodule K E)
    (hM : ∀ x ∈ M, T x ∈ M) : ∀ x ∈ iterImage T M, T x ∈ iterImage T M := by
  intro x hx
  have hx' := (mem_iterImage T M x).1 hx
  rw [mem_iterImage]
  intro n
  rw [Function.iterate_succ_apply, LinearEquiv.symm_apply_apply]
  cases n with
  | zero => exact iterImage_le T M hM hx
  | succ n => exact hx' n

end IteratedImage

section IteratedImageNormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For a continuous linear equivalence and a closed `M`, `⋂_{n ≥ 1} Tⁿ M` is closed. -/
theorem isClosed_iterImage (T : E ≃L[𝕜] E) (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E)) :
    IsClosed (iterImage (T : E ≃ₗ[𝕜] E) M : Set E) := by
  have : (iterImage (T : E ≃ₗ[𝕜] E) M : Set E) =
      ⋂ n : ℕ, ((T.symm : E → E)^[n + 1]) ⁻¹' (M : Set E) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, mem_iterImage]
    rfl
  rw [this]
  exact isClosed_iInter fun n => hM.preimage (T.symm.continuous.iterate (n + 1))

end IteratedImageNormed

section Examples

/-- First alternative, finite-dimensional: the Jordan block `!![1, 1; 0, 1]` on `K²` with
`P = diag(1, 0)`. Here `ker P` is not `T⁻¹`-invariant (so the disjunction cannot be replaced
by the `ker P` alternative alone). -/
def jordanTwo (K : Type*) [Field K] : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v := ![v 0 + v 1, v 1]
  invFun v := ![v 0 - v 1, v 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The coordinate projection `diag(1, 0)` on `K²`. -/
def firstCoord (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := ![v 0, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem jordanTwo_hypotheses (K : Type*) [Field K] :
    (∀ x, firstCoord K (firstCoord K x) = firstCoord K x) ∧
    (∀ x, firstCoord K (jordanTwo K (firstCoord K x)) = jordanTwo K (firstCoord K x)) ∧
    (∀ x, firstCoord K (jordanTwo K (x - firstCoord K x)) ∈ K ∙ ![(1 : K), 0]) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · ext i; fin_cases i <;> simp [firstCoord]
  · ext i; fin_cases i <;> simp [firstCoord, jordanTwo]
  · refine Submodule.mem_span_singleton.2 ⟨x 1, ?_⟩
    ext i; fin_cases i <;> simp [firstCoord, jordanTwo, Matrix.vecHead, Matrix.vecTail]

theorem jordanTwo_ker_not_inv_invariant (K : Type*) [Field K] :
    ∃ x, firstCoord K x = 0 ∧ firstCoord K ((jordanTwo K).symm x) ≠ 0 := by
  refine ⟨![0, 1], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [firstCoord]
  · intro h
    have := congrFun h 0
    simp [firstCoord, jordanTwo] at this

end Examples

section BilateralShift

open scoped ENNReal

/-- `ℓ²(ℤ, ℂ)`. -/
local notation "L2Z" => lp (fun _ : ℤ => ℂ) 2

lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma memℓp_translate (c : ℤ) (x : L2Z) : Memℓp (fun k => x (k + c)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  exact (Equiv.addRight c).summable_iff.2 ((lp.memℓp x).summable two_toReal_pos)

/-- Translation `(τ_c x)_k = x_{k + c}` as a linear map. -/
noncomputable def translateLinear (c : ℤ) : L2Z →ₗ[ℂ] L2Z where
  toFun x := ⟨fun k => x (k + c), memℓp_translate c x⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

lemma norm_translateLinear_le (c : ℤ) (x : L2Z) : ‖translateLinear c x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg _) fun s => ?_
  calc ∑ i ∈ s, ‖(translateLinear c x) i‖ ^ (2 : ℝ≥0∞).toReal
      = ∑ j ∈ s.map (addRightEmbedding c), ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.sum_map]; rfl
    _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow two_toReal_pos x _

/-- Translation as a bounded operator. -/
noncomputable def translate (c : ℤ) : L2Z →L[ℂ] L2Z :=
  (translateLinear c).mkContinuous 1 (norm_translateLinear_le c)

@[simp] lemma translate_apply (c : ℤ) (x : L2Z) (k : ℤ) : translate c x k = x (k + c) := rfl

/-- The bilateral shift `(S x)_k = x_{k-1}` on `ℓ²(ℤ)`, a continuous linear equivalence. -/
noncomputable def bilateralShift : L2Z ≃L[ℂ] L2Z :=
  ContinuousLinearEquiv.equivOfInverse (translate (-1)) (translate 1)
    (fun x => lp.ext (funext fun k => by simp))
    (fun x => lp.ext (funext fun k => by simp))

@[simp] lemma bilateralShift_apply (x : L2Z) (k : ℤ) : bilateralShift x k = x (k + -1) := rfl

@[simp] lemma bilateralShift_symm_apply (x : L2Z) (k : ℤ) :
    bilateralShift.symm x k = x (k + 1) := rfl

lemma memℓp_restrict (x : L2Z) : Memℓp (fun k => if 0 ≤ k then x k else 0) 2 :=
  (lp.memℓp x).mono' fun k => by split_ifs <;> simp

/-- Restriction to nonnegative indices, as a linear map. -/
noncomputable def nonnegLinear : L2Z →ₗ[ℂ] L2Z where
  toFun x := ⟨fun k => if 0 ≤ k then x k else 0, memℓp_restrict x⟩
  map_add' x y := lp.ext (funext fun k => by
    change (if 0 ≤ k then x k + y k else 0) =
      (if 0 ≤ k then x k else 0) + (if 0 ≤ k then y k else 0)
    split_ifs <;> simp)
  map_smul' c x := lp.ext (funext fun k => by
    change (if 0 ≤ k then c * x k else 0) = c * (if 0 ≤ k then x k else 0)
    split_ifs <;> simp)

lemma norm_nonnegLinear_le (x : L2Z) : ‖nonnegLinear x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine lp.norm_mono (by norm_num) fun k => ?_
  change ‖if 0 ≤ k then x k else 0‖ ≤ ‖x k‖
  split_ifs <;> simp

/-- The idempotent `P` onto `ℓ²(ℤ_{≥0})`. -/
noncomputable def nonnegProj : L2Z →L[ℂ] L2Z :=
  nonnegLinear.mkContinuous 1 norm_nonnegLinear_le

@[simp] lemma nonnegProj_apply (x : L2Z) (k : ℤ) :
    nonnegProj x k = if 0 ≤ k then x k else 0 := rfl

/-- The bilateral shift with `P` the projection onto `ℓ²(ℤ_{≥0})` satisfies the hypotheses
of the rank-one corner criterion, with corner `x ↦ x_{-1} e₀`. -/
theorem bilateralShift_hypotheses :
    (∀ x, nonnegProj (nonnegProj x) = nonnegProj x) ∧
    (∀ x, nonnegProj (bilateralShift (nonnegProj x)) = bilateralShift (nonnegProj x)) ∧
    (∀ x, nonnegProj (bilateralShift (x - nonnegProj x)) ∈
      ℂ ∙ (lp.single 2 (0 : ℤ) (1 : ℂ) : L2Z)) := by
  refine ⟨fun x => lp.ext (funext fun k => ?_), fun x => lp.ext (funext fun k => ?_),
    fun x => Submodule.mem_span_singleton.2 ⟨x (-1), lp.ext (funext fun k => ?_)⟩⟩
  · simp only [nonnegProj_apply]; split_ifs <;> rfl
  · simp only [nonnegProj_apply, bilateralShift_apply]
    split_ifs <;> first | rfl | omega
  · change x (-1) * (lp.single 2 (0 : ℤ) (1 : ℂ) : L2Z) k = _
    rw [lp.single_apply]
    simp only [nonnegProj_apply, bilateralShift_apply, lp.coeFn_sub, Pi.sub_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Pi.single_eq_of_ne hk, mul_zero]
      split_ifs <;> first | omega | simp

/-- For the bilateral shift, `range P = ℓ²(ℤ_{≥0})` is not `S⁻¹`-invariant: `S⁻¹ e₀ = e₋₁`.
Hence the second alternative (`ker P`) is the one that holds. -/
theorem bilateralShift_range_not_inv_invariant :
    ∃ x, nonnegProj x = x ∧ nonnegProj (bilateralShift.symm x) ≠ bilateralShift.symm x := by
  refine ⟨lp.single 2 (0 : ℤ) (1 : ℂ), lp.ext (funext fun k => ?_), fun h => ?_⟩
  · simp only [nonnegProj_apply]
    split_ifs with hk
    · rfl
    · rw [lp.single_apply, Pi.single_eq_of_ne (by omega)]
  · have := congrArg (fun y : L2Z => y (-1)) h
    simp only [nonnegProj_apply, bilateralShift_symm_apply, lp.single_apply] at this
    norm_num at this

/-- For the bilateral shift, `ker P = ℓ²(ℤ_{<0})` is `S⁻¹`-invariant, as predicted by
`inv_invariant_range_or_ker`. -/
theorem bilateralShift_ker_inv_invariant :
    ∀ x, nonnegProj x = 0 → nonnegProj (bilateralShift.symm x) = 0 := by
  obtain ⟨hP, hTP, hrank⟩ := bilateralShift_hypotheses
  rcases inv_invariant_range_or_ker (bilateralShift : L2Z ≃ₗ[ℂ] L2Z)
    (nonnegProj : L2Z →ₗ[ℂ] L2Z) hP hTP _ hrank with h | h
  · exfalso
    obtain ⟨x, hx, hne⟩ := bilateralShift_range_not_inv_invariant
    exact hne (h x hx)
  · exact h

end BilateralShift

end OperatorTheoryNotes.HalmosThirdProblemRankOne
