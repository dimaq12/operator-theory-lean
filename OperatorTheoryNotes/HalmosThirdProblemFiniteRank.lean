import Mathlib
import OperatorTheoryNotes.HalmosThirdProblemRankOne

/-!
# Inverse-invariant subspaces from a finite-rank corner

Halmos's third problem asks whether `T⁻¹` has a nontrivial closed invariant subspace whenever
the invertible operator `T` has one. It is OPEN in general (for recent progress see
Ji–Jiang–Wang, arXiv:2610.12857, Theorems 3.6 and 4.1, and Fang–Hou–Jiang–Zhang,
arXiv:2506.15270). Fang–Hou–Jiang–Zhang (arXiv:2610.11202,
Theorem D) settle the case where some nontrivial projection `P` with `P T P = T P` has a corner
`P T (1 - P)` of rank one; the file `HalmosThirdProblemRankOne` gives an elementary proof
(`range P` or `ker P` is `T⁻¹`-invariant). The source treats only rank one.

This file studies a finite-rank corner. Write `R = range P`, `N = ker P`, and

  `K = {f ∈ N | T f ∈ R}` (`cornerKer`), the kernel of `(1 - P) T` on `N`.

For an arbitrary vector space and an arbitrary idempotent `P` we prove:

* `range_inv_invariant_iff`: `R` is `T⁻¹`-invariant iff `K = 0`;
* `ker_inv_invariant_iff`: `N` is `T⁻¹`-invariant iff `range (P T (1 - P)) ⊆ T K`;
* `map_cornerKer_le_range_corner`, `finrank_cornerKer_le`: `T K ⊆ range (P T (1 - P))`, hence
  `dim K ≤ rank (P T (1 - P))`;
* `map_symm_range_eq_sup`: `T⁻¹ R = R ⊕ K` (`disjoint_range_cornerKer`), so `T⁻¹ R` is again a
  `T`-invariant subspace, and `range_eq_map_sup_map`, `disjoint_map_range_map_cornerKer`:
  `R = T R ⊕ T K`, so `dim (R / T R) = dim K ≤ rank (P T (1 - P))`;
* `inv_invariant_range_or_ker_of_finrank`: if the corner has finite rank and either `K = 0` or
  `rank (P T (1 - P)) ≤ dim K` (a *saturated* corner), then `R` or `N` is `T⁻¹`-invariant.
  For rank `≤ 1` the hypothesis is automatic, which recovers Theorem D.

The normed version `exists_closed_inv_invariant_of_saturated_corner` produces a closed
nontrivial `T⁻¹`-invariant subspace on any normed space.

The saturation hypothesis cannot be dropped from the dichotomy: on `ℓ²(ℤ)` the operator
`T = S (1 + e₀ ⊗ δ₋₂)` (`S` the bilateral shift, so `T e₋₂ = e₋₁ + e₁`) and `P` the projection
onto `ℓ²(ℤ_{≥0})` have a rank-two corner, `dim K = 1`, and neither `range P` nor `ker P` is
`T⁻¹`-invariant (`shearShift_range_not_inv_invariant`, `shearShift_ker_not_inv_invariant`).
For this operator `ℓ²(ℤ_{≤-2})` is `T⁻¹`-invariant (`shearShift_inv_invariant_closed`); it is the
kernel of the projection onto `T⁻¹ (range P) = ℓ²(ℤ_{≥ -1})`, whose corner has rank one.

OPEN: whether `T⁻¹` always has a nontrivial closed invariant subspace when the corner has
finite rank `k ≥ 2` and `1 ≤ dim K < rank (P T (1 - P))`. Nothing here settles this case.
-/

namespace OperatorTheoryNotes.HalmosThirdProblemFiniteRank

open OperatorTheoryNotes.HalmosThirdProblemRankOne

section Algebraic

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The corner `P T (1 - P)`. -/
def corner (T : E →ₗ[K] E) (P : E →ₗ[K] E) : E →ₗ[K] E :=
  P ∘ₗ T ∘ₗ (LinearMap.id - P)

@[simp] lemma corner_apply (T P : E →ₗ[K] E) (x : E) : corner T P x = P (T (x - P x)) := rfl

/-- `K = {f ∈ ker P | T f ∈ range P}`, the kernel of `(1 - P) T` restricted to `ker P`. -/
def cornerKer (T : E →ₗ[K] E) (P : E →ₗ[K] E) : Submodule K E :=
  LinearMap.ker P ⊓ (LinearMap.range P).comap T

lemma mem_cornerKer_iff (T P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x) (f : E) :
    f ∈ cornerKer T P ↔ P f = 0 ∧ P (T f) = T f := by
  simp only [cornerKer, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap]
  rw [mem_range_iff_of_idem P hP]

lemma mem_map_symm_iff (T : E ≃ₗ[K] E) (p : Submodule K E) (x : E) :
    x ∈ p.map (T.symm : E →ₗ[K] E) ↔ T x ∈ p := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨T x, h, by simp⟩

/-- Elements of `ker P` whose image stays in `range P`: decomposition of `T⁻¹ (range P)`. -/
lemma sub_mem_cornerKer_of_symm (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) (x : E) (hx : P x = x) :
    T.symm x - P (T.symm x) ∈ cornerKer T P := by
  rw [mem_cornerKer_iff (T : E →ₗ[K] E) P hP]
  refine ⟨by rw [map_sub, hP, sub_self], ?_⟩
  simp only [LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, hx, hTP]

/-- `T K ⊆ range (P T (1 - P))`. -/
theorem map_cornerKer_le_range_corner (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) :
    (cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E) ≤
      LinearMap.range (corner (T : E →ₗ[K] E) P) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, mem_cornerKer_iff _ P hP] at hf
  refine ⟨f, ?_⟩
  simp only [corner_apply, hf.1, sub_zero]
  exact hf.2

/-- `dim K ≤ rank (P T (1 - P))` for a finite-rank corner. -/
theorem finrank_cornerKer_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))] :
    Module.finrank K (cornerKer (T : E →ₗ[K] E) P) ≤
      Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) := by
  rw [← LinearEquiv.finrank_map_eq T]
  exact Submodule.finrank_mono (map_cornerKer_le_range_corner T P hP)

/-- `range P` is `T⁻¹`-invariant iff `K = 0`. -/
theorem range_inv_invariant_iff (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ↔ cornerKer (T : E →ₗ[K] E) P = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro f hf
    rw [mem_cornerKer_iff _ P hP] at hf
    have := h (T f) hf.2
    rw [LinearEquiv.symm_apply_apply, hf.1] at this
    rw [Submodule.mem_bot, ← this]
  · intro h x hx
    have hu := sub_mem_cornerKer_of_symm T P hP hTP x hx
    rw [h, Submodule.mem_bot, sub_eq_zero] at hu
    exact hu.symm

/-- `ker P` is `T⁻¹`-invariant iff `range (P T (1 - P)) ⊆ T K`. -/
theorem ker_inv_invariant_iff (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    (∀ x, P x = 0 → P (T.symm x) = 0) ↔
      LinearMap.range (corner (T : E →ₗ[K] E) P) ≤
        (cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E) := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    set n := x - P x with hn
    have hPn : P n = 0 := by rw [hn, map_sub, hP, sub_self]
    set w := T n - P (T n) with hw
    have hPw : P w = 0 := by rw [hw, map_sub, hP, sub_self]
    refine ⟨n - T.symm w, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_cornerKer_iff _ P hP]
      have hTf : (T : E →ₗ[K] E) (n - T.symm w) = P (T n) := by
        simp only [LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, hw]
        abel
      refine ⟨by rw [map_sub, hPn, h w hPw, sub_zero], ?_⟩
      rw [hTf, hP]
    · simp only [LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, hw, corner_apply,
        ← hn]
      abel
  · intro h x hx
    set z := T.symm x with hz
    set y₀ := z - P z with hy₀
    obtain ⟨f, hf, hTf⟩ := h ⟨z, rfl⟩
    rw [SetLike.mem_coe, mem_cornerKer_iff _ P hP] at hf
    simp only [LinearEquiv.coe_coe, corner_apply, ← hy₀] at hTf
    have hTz : T z = x := by rw [hz, LinearEquiv.apply_symm_apply]
    have hsplit : T (P z) + T y₀ = x := by rw [← map_add, hy₀, add_sub_cancel, hTz]
    have h0 : T (P z) + T f = 0 := by
      have := congrArg P hsplit
      rw [map_add, hTP, hx, ← hTf] at this
      exact this
    have hz0 : P z + f = 0 := T.injective (by rw [map_add, h0, map_zero])
    have : P (P z + f) = 0 := by rw [hz0, map_zero]
    rwa [map_add, hP, hf.1, add_zero] at this

/-- `T⁻¹ (range P) = range P ⊔ K`. -/
theorem map_symm_range_eq_sup (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    (LinearMap.range P).map (T.symm : E →ₗ[K] E) =
      LinearMap.range P ⊔ cornerKer (T : E →ₗ[K] E) P := by
  apply le_antisymm
  · intro z hz
    rw [mem_map_symm_iff, mem_range_iff_of_idem P hP] at hz
    have hk := sub_mem_cornerKer_of_symm T P hP hTP (T z) hz
    rw [LinearEquiv.symm_apply_apply] at hk
    rw [show z = P z + (z - P z) by abel]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ hk
  · refine sup_le (fun y hy => ?_) (fun f hf => ?_)
    · rw [mem_map_symm_iff, mem_range_iff_of_idem P hP]
      rw [mem_range_iff_of_idem P hP] at hy
      conv_lhs => rw [← hy]
      rw [hTP, hy]
    · rw [mem_map_symm_iff, mem_range_iff_of_idem P hP]
      exact ((mem_cornerKer_iff _ P hP f).1 hf).2

/-- `range P` and `K` are independent, so `T⁻¹ (range P) = range P ⊕ K`. -/
theorem disjoint_range_cornerKer (T : E →ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x) :
    Disjoint (LinearMap.range P) (cornerKer T P) := by
  rw [Submodule.disjoint_def]
  intro x hx hk
  rw [mem_range_iff_of_idem P hP] at hx
  rw [mem_cornerKer_iff T P hP] at hk
  rw [← hx, hk.1]

/-- `T⁻¹ (range P)` is `T`-invariant. -/
theorem map_symm_range_T_invariant (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    ∀ x ∈ (LinearMap.range P).map (T.symm : E →ₗ[K] E),
      T x ∈ (LinearMap.range P).map (T.symm : E →ₗ[K] E) := by
  intro x hx
  rw [mem_map_symm_iff] at hx ⊢
  rw [mem_range_iff_of_idem P hP] at hx ⊢
  conv_lhs => rw [← hx]
  rw [hTP, hx]

/-- `range P = T (range P) ⊔ T K`. -/
theorem range_eq_map_sup_map (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    (LinearMap.range P).map (T : E →ₗ[K] E) ⊔ (cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E) =
      LinearMap.range P := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_range_iff_of_idem P hP] at hy
      rw [mem_range_iff_of_idem P hP]
      simp only [LinearEquiv.coe_coe]
      conv_lhs => rw [← hy]
      rw [hTP, hy]
    · rintro _ ⟨f, hf, rfl⟩
      rw [mem_range_iff_of_idem P hP]
      exact ((mem_cornerKer_iff _ P hP f).1 hf).2
  · intro r hr
    have : T.symm r ∈ (LinearMap.range P).map (T.symm : E →ₗ[K] E) := ⟨r, hr, rfl⟩
    rw [map_symm_range_eq_sup T P hP hTP, Submodule.mem_sup] at this
    obtain ⟨a, ha, b, hb, hab⟩ := this
    rw [Submodule.mem_sup]
    refine ⟨T a, ⟨a, ha, rfl⟩, T b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_add, hab, LinearEquiv.apply_symm_apply]

/-- `T (range P)` and `T K` are independent: `range P = T (range P) ⊕ T K`, so the codimension
of `T (range P)` in `range P` equals `dim K`. -/
theorem disjoint_map_range_map_cornerKer (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) :
    Disjoint ((LinearMap.range P).map (T : E →ₗ[K] E))
      ((cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have hd := Submodule.disjoint_def.1 (disjoint_range_cornerKer (T : E →ₗ[K] E) P hP)
  have : a = b := T.injective (by simpa using hab.symm)
  subst this
  simp [hd a ha hb]

/-- Saturated finite-rank corner: if `rank (P T (1 - P)) ≤ dim K`, then `ker P` is
`T⁻¹`-invariant. -/
theorem ker_inv_invariant_of_finrank_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))]
    (h : Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) ≤
      Module.finrank K (cornerKer (T : E →ₗ[K] E) P)) :
    ∀ x, P x = 0 → P (T.symm x) = 0 := by
  rw [ker_inv_invariant_iff T P hP hTP]
  have hle := map_cornerKer_le_range_corner T P hP
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rwa [LinearEquiv.finrank_map_eq T])
  exact heq.ge

/-- Finite-rank corner dichotomy: if the corner has finite rank and either `K = 0` or
`rank (P T (1 - P)) ≤ dim K`, then `range P` or `ker P` is `T⁻¹`-invariant. -/
theorem inv_invariant_range_or_ker_of_finrank (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))]
    (h : cornerKer (T : E →ₗ[K] E) P = ⊥ ∨
      Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) ≤
        Module.finrank K (cornerKer (T : E →ₗ[K] E) P)) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ∨ (∀ x, P x = 0 → P (T.symm x) = 0) := by
  rcases h with h | h
  · exact Or.inl ((range_inv_invariant_iff T P hP hTP).2 h)
  · exact Or.inr (ker_inv_invariant_of_finrank_le T P hP hTP h)

/-- Rank `≤ k` version: if `rank (P T (1 - P)) ≤ k` and either `K = 0` or `dim K ≥ k`. -/
theorem inv_invariant_range_or_ker_of_rank_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x)) (k : ℕ)
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))]
    (hk : Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) ≤ k)
    (h : cornerKer (T : E →ₗ[K] E) P = ⊥ ∨ k ≤ Module.finrank K (cornerKer (T : E →ₗ[K] E) P)) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ∨ (∀ x, P x = 0 → P (T.symm x) = 0) :=
  inv_invariant_range_or_ker_of_finrank T P hP hTP (h.imp_right fun h' => hk.trans h')

/-- Rank one is automatically saturated: this recovers the rank-one dichotomy. -/
theorem inv_invariant_range_or_ker_of_finrank_le_one (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))]
    (hk : Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) ≤ 1) :
    (∀ x, P x = x → P (T.symm x) = T.symm x) ∨ (∀ x, P x = 0 → P (T.symm x) = 0) := by
  refine inv_invariant_range_or_ker_of_rank_le T P hP hTP 1 hk ?_
  by_cases h : cornerKer (T : E →ₗ[K] E) P = ⊥
  · exact Or.inl h
  · right
    have : FiniteDimensional K (cornerKer (T : E →ₗ[K] E) P) := by
      have := map_cornerKer_le_range_corner T P hP
      have : FiniteDimensional K ((cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E)) :=
        Submodule.finiteDimensional_of_le this
      exact LinearEquiv.finiteDimensional (T.submoduleMap _).symm
    exact Nat.one_le_iff_ne_zero.2 fun h0 => h (Submodule.finrank_eq_zero.1 h0)

end Algebraic

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Normed form of the saturated finite-rank criterion: a closed subspace other than `⊥`, `⊤`,
invariant under `T⁻¹`, equal to `range P` or `ker P`. -/
theorem exists_closed_inv_invariant_of_saturated_corner (T : E ≃L[𝕜] E) (P : E →L[𝕜] E)
    (hP : ∀ x, P (P x) = P x) (h0 : P ≠ 0) (h1 : P ≠ ContinuousLinearMap.id 𝕜 E)
    (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional 𝕜 (LinearMap.range
      (corner ((T : E ≃ₗ[𝕜] E) : E →ₗ[𝕜] E) (P : E →ₗ[𝕜] E)))]
    (h : cornerKer ((T : E ≃ₗ[𝕜] E) : E →ₗ[𝕜] E) (P : E →ₗ[𝕜] E) = ⊥ ∨
      Module.finrank 𝕜 (LinearMap.range
          (corner ((T : E ≃ₗ[𝕜] E) : E →ₗ[𝕜] E) (P : E →ₗ[𝕜] E))) ≤
        Module.finrank 𝕜 (cornerKer ((T : E ≃ₗ[𝕜] E) : E →ₗ[𝕜] E) (P : E →ₗ[𝕜] E))) :
    ∃ M : Submodule 𝕜 E,
      (M = LinearMap.range (P : E →ₗ[𝕜] E) ∨ M = LinearMap.ker (P : E →ₗ[𝕜] E)) ∧
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T.symm x ∈ M := by
  have h0' : (P : E →ₗ[𝕜] E) ≠ 0 := fun h => h0 (by ext x; exact LinearMap.congr_fun h x)
  have h1' : (P : E →ₗ[𝕜] E) ≠ LinearMap.id := fun h =>
    h1 (by ext x; exact LinearMap.congr_fun h x)
  obtain ⟨hr0, hr1, hk0, hk1⟩ := range_ker_nontrivial (P : E →ₗ[𝕜] E) hP h0' h1'
  rcases inv_invariant_range_or_ker_of_finrank (T : E ≃ₗ[𝕜] E) (P : E →ₗ[𝕜] E) hP hTP h with
    h | h
  · refine ⟨LinearMap.range (P : E →ₗ[𝕜] E), Or.inl rfl, ?_, hr0, hr1, fun x hx => ?_⟩
    · have : (LinearMap.range (P : E →ₗ[𝕜] E) : Set E) = {x | P x = x} := by
        ext x
        exact mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP x
      rw [this]
      exact isClosed_eq P.continuous continuous_id
    · rw [mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP] at hx ⊢
      exact h x hx
  · exact ⟨LinearMap.ker (P : E →ₗ[𝕜] E), Or.inr rfl, P.isClosed_ker, hk0, hk1,
      fun x hx => h x hx⟩

/-- `T⁻¹ (range P) = range P ⊕ K` is a closed `T`-invariant subspace other than `⊥`, `⊤`
(the first step of the chain `range P ⊆ T⁻¹ range P ⊆ T⁻² range P ⊆ ⋯`). -/
theorem symm_range_closed_T_invariant (T : E ≃L[𝕜] E) (P : E →L[𝕜] E)
    (hP : ∀ x, P (P x) = P x) (h0 : P ≠ 0) (h1 : P ≠ ContinuousLinearMap.id 𝕜 E)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    let M := (LinearMap.range (P : E →ₗ[𝕜] E)).map ((T : E ≃ₗ[𝕜] E).symm : E →ₗ[𝕜] E)
    IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ x ∈ M, T x ∈ M) ∧
      LinearMap.range (P : E →ₗ[𝕜] E) ≤ M := by
  intro M
  have h0' : (P : E →ₗ[𝕜] E) ≠ 0 := fun h => h0 (by ext x; exact LinearMap.congr_fun h x)
  have h1' : (P : E →ₗ[𝕜] E) ≠ LinearMap.id := fun h =>
    h1 (by ext x; exact LinearMap.congr_fun h x)
  obtain ⟨hr0, hr1, -, -⟩ := range_ker_nontrivial (P : E →ₗ[𝕜] E) hP h0' h1'
  have hmem : ∀ x, x ∈ M ↔ P (T x) = T x := fun x => by
    simp only [M]
    rw [mem_map_symm_iff, mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP]
    rfl
  have hle : LinearMap.range (P : E →ₗ[𝕜] E) ≤ M := by
    simp only [M]
    rw [map_symm_range_eq_sup (T : E ≃ₗ[𝕜] E) (P : E →ₗ[𝕜] E) hP hTP]
    exact le_sup_left
  refine ⟨?_, fun h => hr0 (eq_bot_iff.2 (h ▸ hle)), fun h => hr1 ?_, ?_, hle⟩
  · have : (M : Set E) = {x | P (T x) = T x} := by ext x; exact hmem x
    rw [this]
    exact isClosed_eq (P.continuous.comp T.continuous) T.continuous
  · rw [eq_top_iff]
    intro y _
    have : T.symm y ∈ M := by rw [h]; trivial
    rw [hmem, ContinuousLinearEquiv.apply_symm_apply] at this
    exact ⟨y, this⟩
  · intro x hx
    rw [hmem] at hx ⊢
    have := map_symm_range_T_invariant (T : E ≃ₗ[𝕜] E) (P : E →ₗ[𝕜] E) hP hTP x
    simp only [mem_map_symm_iff, mem_range_iff_of_idem (P : E →ₗ[𝕜] E) hP] at this
    exact this hx

end Normed

section Example

open scoped ENNReal

local notation "L2Z" => lp (fun _ : ℤ => ℂ) 2

/-- `e_j` in `ℓ²(ℤ)`. -/
noncomputable abbrev ev (j : ℤ) : L2Z := lp.single 2 j (1 : ℂ)

lemma ev_apply (j k : ℤ) : ev j k = if k = j then 1 else 0 := by
  simp only [ev, lp.single_apply, Pi.single_apply]

/-- The shear map. -/
noncomputable def shearFun (c : ℂ) (x : L2Z) : L2Z := x + lp.single 2 (0 : ℤ) (c * x (-2))

lemma shearFun_apply (c : ℂ) (x : L2Z) (k : ℤ) :
    shearFun c x k = x k + if k = 0 then c * x (-2) else 0 := by
  simp only [shearFun, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]

/-- The shear `x ↦ x + c x₋₂ e₀` as a linear map. -/
noncomputable def shearLinear (c : ℂ) : L2Z →ₗ[ℂ] L2Z where
  toFun x := shearFun c x
  map_add' x y := lp.ext (funext fun k => by
    simp only [shearFun_apply, lp.coeFn_add, Pi.add_apply]
    split_ifs <;> ring)
  map_smul' a x := lp.ext (funext fun k => by
    simp only [shearFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring)

@[simp] lemma shearLinear_apply (c : ℂ) (x : L2Z) (k : ℤ) :
    shearLinear c x k = x k + if k = 0 then c * x (-2) else 0 := by
  exact shearFun_apply c x k

lemma norm_shearLinear_le (c : ℂ) (x : L2Z) : ‖shearLinear c x‖ ≤ (1 + ‖c‖) * ‖x‖ := by
  change ‖shearFun c x‖ ≤ _
  calc ‖shearFun c x‖
      ≤ ‖x‖ + ‖(lp.single 2 (0 : ℤ) (c * x (-2)) : L2Z)‖ := norm_add_le _ _
    _ = ‖x‖ + ‖c‖ * ‖x (-2)‖ := by rw [lp.norm_single (by norm_num), norm_mul]
    _ ≤ ‖x‖ + ‖c‖ * ‖x‖ := by
        gcongr
        exact lp.norm_apply_le_norm (by norm_num) x (-2)
    _ = (1 + ‖c‖) * ‖x‖ := by ring

/-- The shear as a bounded operator. -/
noncomputable def shear (c : ℂ) : L2Z →L[ℂ] L2Z :=
  (shearLinear c).mkContinuous (1 + ‖c‖) (norm_shearLinear_le c)

@[simp] lemma shear_apply (c : ℂ) (x : L2Z) (k : ℤ) :
    shear c x k = x k + if k = 0 then c * x (-2) else 0 := shearLinear_apply c x k

lemma shear_neg_shear (c : ℂ) (x : L2Z) : shear (-c) (shear c x) = x := by
  refine lp.ext (funext fun k => ?_)
  simp only [shear_apply]
  split_ifs with hk <;> simp_all

/-- The shear `1 + e₀ ⊗ δ₋₂` as a continuous linear equivalence. -/
noncomputable def shearEquiv : L2Z ≃L[ℂ] L2Z :=
  ContinuousLinearEquiv.equivOfInverse (shear 1) (shear (-1))
    (fun x => by simpa using shear_neg_shear 1 x)
    (fun x => by simpa using shear_neg_shear (-1) x)

/-- `T = S (1 + e₀ ⊗ δ₋₂)`: `T e₋₂ = e₋₁ + e₁`, `T e_j = e_{j+1}` otherwise. -/
noncomputable def shearShift : L2Z ≃L[ℂ] L2Z := shearEquiv.trans bilateralShift

@[simp] lemma shearShift_apply (x : L2Z) (k : ℤ) :
    shearShift x k = x (k + -1) + if k + -1 = 0 then x (-2) else 0 := by
  change bilateralShift (shear 1 x) k = _
  rw [bilateralShift_apply, shear_apply, one_mul]

@[simp] lemma shearShift_symm_apply (x : L2Z) (k : ℤ) :
    shearShift.symm x k = x (k + 1) + if k = 0 then -x (-2 + 1) else 0 := by
  change shear (-1) (bilateralShift.symm x) k = _
  rw [shear_apply, bilateralShift_symm_apply, bilateralShift_symm_apply]
  split_ifs <;> ring

/-- Hypotheses: `P` idempotent, `P T P = T P`, corner range inside `span {e₀, e₁}`
(rank `≤ 2`). -/
theorem shearShift_hypotheses :
    (∀ x, nonnegProj (nonnegProj x) = nonnegProj x) ∧
    (∀ x, nonnegProj (shearShift (nonnegProj x)) = shearShift (nonnegProj x)) ∧
    (∀ x, nonnegProj (shearShift (x - nonnegProj x)) = x (-1) • ev 0 + x (-2) • ev 1) := by
  refine ⟨(bilateralShift_hypotheses).1, fun x => lp.ext (funext fun k => ?_),
    fun x => lp.ext (funext fun k => ?_)⟩
  · simp only [nonnegProj_apply, shearShift_apply]
    split_ifs <;> first | rfl | omega | simp
  · simp only [nonnegProj_apply, shearShift_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add,
      Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ev_apply, smul_eq_mul]
    by_cases h0 : k = 0
    · subst h0; norm_num
    by_cases h1 : k = 1
    · subst h1; norm_num
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right h0, ite_eq_right h1]
      simp
    · rw [ite_eq_right hk, ite_eq_right h0, ite_eq_right h1]
      simp

theorem shearShift_corner_range_le :
    LinearMap.range (corner ((shearShift : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
      (nonnegProj : L2Z →ₗ[ℂ] L2Z)) ≤ Submodule.span ℂ {ev 0, ev 1} := by
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_span_pair]
  exact ⟨x (-1), x (-2), ((shearShift_hypotheses).2.2 x).symm⟩

/-- `range P` is not `T⁻¹`-invariant: `T⁻¹ e₀ = e₋₁`. -/
theorem shearShift_range_not_inv_invariant :
    ¬ ∀ x, nonnegProj x = x → nonnegProj (shearShift.symm x) = shearShift.symm x := by
  intro h
  have hx : nonnegProj (ev 0) = ev 0 := lp.ext (funext fun k => by
    simp only [nonnegProj_apply, ev_apply]; split_ifs <;> first | rfl | omega)
  have := congrArg (fun y : L2Z => y (-1)) (h _ hx)
  simp only [nonnegProj_apply, shearShift_symm_apply, ev_apply] at this
  norm_num at this

/-- `ker P` is not `T⁻¹`-invariant: `T⁻¹ e₋₁ = e₋₂ - e₀`. -/
theorem shearShift_ker_not_inv_invariant :
    ¬ ∀ x, nonnegProj x = 0 → nonnegProj (shearShift.symm x) = 0 := by
  intro h
  have hx : nonnegProj (ev (-1)) = 0 := lp.ext (funext fun k => by
    simp only [nonnegProj_apply, ev_apply]; split_ifs <;> first | rfl | omega)
  have := congrArg (fun y : L2Z => y 0) (h _ hx)
  simp only [nonnegProj_apply, shearShift_symm_apply, ev_apply] at this
  norm_num at this

/-- The rank-`≤ 2` corner of `shearShift` violates the dichotomy, so the saturation hypothesis of
`inv_invariant_range_or_ker_of_finrank` cannot be removed. -/
theorem not_range_or_ker_shearShift :
    ¬ ((∀ x, nonnegProj x = x → nonnegProj (shearShift.symm x) = shearShift.symm x) ∨
      (∀ x, nonnegProj x = 0 → nonnegProj (shearShift.symm x) = 0)) := by
  rintro (h | h)
  · exact shearShift_range_not_inv_invariant h
  · exact shearShift_ker_not_inv_invariant h

/-- `ℓ²(ℤ_{≤ -2})`, the kernel of `x ↦ P (S x)`. -/
noncomputable def lowTail : Submodule ℂ L2Z :=
  LinearMap.ker ((nonnegProj.comp (bilateralShift : L2Z →L[ℂ] L2Z) : L2Z →L[ℂ] L2Z) :
    L2Z →ₗ[ℂ] L2Z)

lemma mem_lowTail_iff (x : L2Z) : x ∈ lowTail ↔ ∀ k, -1 ≤ k → x k = 0 := by
  simp only [lowTail, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  constructor
  · intro h k hk
    have := congrArg (fun y : L2Z => y (k + 1)) h
    simp only [nonnegProj_apply] at this
    rw [ite_eq_left (by omega)] at this
    simpa using this
  · intro h
    refine lp.ext (funext fun k => ?_)
    simp only [nonnegProj_apply]
    split_ifs with hk
    · exact h _ (by omega)
    · rfl

/-- `ℓ²(ℤ_{≤ -2})` is a closed `T⁻¹`-invariant subspace other than `⊥`, `⊤`. -/
theorem shearShift_inv_invariant_closed :
    IsClosed (lowTail : Set L2Z) ∧ lowTail ≠ ⊥ ∧ lowTail ≠ ⊤ ∧
      ∀ x ∈ lowTail, shearShift.symm x ∈ lowTail := by
  refine ⟨ContinuousLinearMap.isClosed_ker _, fun h => ?_, fun h => ?_, fun x hx => ?_⟩
  · have : ev (-2) ∈ lowTail := by
      rw [mem_lowTail_iff]
      intro k hk
      rw [ev_apply, ite_eq_right (by omega)]
    rw [h, Submodule.mem_bot] at this
    have := congrArg (fun y : L2Z => y (-2)) this
    simp at this
  · have : ev 0 ∈ lowTail := by rw [h]; trivial
    have := (mem_lowTail_iff _).1 this 0 (by norm_num)
    simp at this
  · rw [mem_lowTail_iff] at hx ⊢
    intro k hk
    rw [shearShift_symm_apply, hx (k + 1) (by omega)]
    split_ifs with h0
    · rw [hx _ (by norm_num)]; simp
    · simp

end Example

end OperatorTheoryNotes.HalmosThirdProblemFiniteRank
