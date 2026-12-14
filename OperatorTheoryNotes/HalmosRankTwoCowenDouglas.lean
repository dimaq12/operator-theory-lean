import Mathlib
import OperatorTheoryNotes.HalmosThirdProblemFiniteRank

/-!
# Inverse-invariant subspaces for finite-rank perturbations of an invertible operator

Note on the module name: no Cowen–Douglas theory (Cowen–Douglas, Acta Math. 141 (1978)
187–261) is used in this file.

Halmos's third problem asks whether `T⁻¹` has a nontrivial closed invariant subspace whenever
the invertible operator `T` has one; it is OPEN. Let `P` be an idempotent with `P T P = T P`,
`Y = P T (1 - P)` the corner and `K = {f ∈ ker P | T f ∈ range P}` (`cornerKer`). The file
`HalmosThirdProblemFiniteRank` settles the saturated case `K = 0` or `rank Y ≤ dim K`; the first
case not covered there is `rank Y = 2`, `dim K = 1`.

## Block form of the inverse

`range_inv_corner_le`, `finrank_inv_corner_add_finrank_cornerKer_le`: the corner of `T⁻¹`
satisfies `rank (P T⁻¹ (1 - P)) + dim K ≤ rank (P T (1 - P))`, and
`range_lower_inv_le_cornerKer`: `(1 - P) T⁻¹ P` has range in `K`. In the case `rank Y = 2`,
`dim K = 1` both off-diagonal blocks of `T⁻¹` therefore have rank at most one
(`finrank_inv_corner_le_one_of_gap`); for rank one this gives `P T⁻¹ (1 - P) = 0`, the
rank-one theorem of Fang–Hou–Jiang–Zhang (arXiv:2610.11202, Theorem D, Corollary C).

## Unobservable subspaces of a perturbation

For `T = V + F` with `V` invertible and `F` arbitrary, the subspace

  `unobs V⁻¹ F = {x | F (V⁻ⁿ x) = 0 for all n ≥ 1}`

satisfies `T⁻¹ x = V⁻¹ x` on it and is `T⁻¹`-invariant (`symm_eq_of_mem_unobs`,
`symm_mem_unobs`); dually the closed span of `V⁻ⁿ (range F)`, `n ≥ 1`, is `T⁻¹`-invariant
(`symm_mem_closure_obsSpan`). It is closed and different from the whole space as soon as
`F ≠ 0`; it is nonzero iff some nonzero vector is unobservable for the pair `(V⁻¹, F)`.

## The model `T = S + u ⊗ g` on `ℓ²(ℤ)`

With `S` the bilateral shift, `u` supported on `ℤ_{≥0}` and `g` on `ℤ_{<0}`, the operator
`T x = S x + ⟪g, x⟫ u` (`rankOneShift`, built by `rankOnePert`, invertible when
`1 + ⟪g, S⁻¹ u⟫ ≠ 0`) has `range P = ℓ²(ℤ_{≥0})` invariant (`rankOneShift_hTP`), `K = ℂ e₋₁`
(`cornerKer_rankOneShift`), corner range inside `span {e₀, u}`; `range P` is never
`T⁻¹`-invariant (`rankOneShift_range_not_inv_invariant`), `ker P` is not `T⁻¹`-invariant when
`u` charges an index `≥ 1` and `g` an index `≤ -2` (`rankOneShift_ker_not_inv_invariant`), and then
the corner has rank exactly two (`finrank_corner_rankOneShift_eq_two`), so the model lies outside
the saturated case. For this model `T⁻¹` is a rank-one perturbation of the unitary `S⁻¹`
(Sherman–Morrison). Intransitivity of `T⁻¹` for all `u`, `g` therefore follows from
Guo–Jiang–Wang–Zhu, arXiv:2611.28933, Theorems 1.3–1.4 (not formalized here).

* `exists_closed_inv_invariant_rankOneShift_of_witness`: any nonzero `x₀` with
  `⟪g, S⁻ⁿ x₀⟫ = 0` (`n ≥ 1`) lies in a closed `T⁻¹`-invariant subspace other than `⊥`, `⊤`.
* `exists_closed_inv_invariant_rankOneShift_of_geometric`: if `g` has a geometric tail
  (`g (k - 1) = μ g k` for `k ≤ a - 1`; e.g. a kernel vector of the backward shift, or `g`
  finitely supported to the left), the witness `e_{a-1} - μ̄ e_a` works, for every `u`.
* `geometric_model_inv_invariant`: for `u = Σ νᵐ eₘ`, `g = Σ μᵐ e₋ₘ` (`0 < |μ|, |ν| < 1`), both
  of infinite support, all of the above hold at once: `dim K = 1`, rank two, neither `range P`
  nor `ker P` is `T⁻¹`-invariant, and `T⁻¹` has a closed invariant subspace other than `⊥`, `⊤`.
* `exists_closed_inv_invariant_rankOneShift_of_szego`: the same for every `g` supported on
  `ℤ_{<0}`, under `SzegoNonCyclicity`, the classical statement that for nonzero `g ∈ ℓ²(ℤ_{<0})`
  the vectors `Sⁿ g`, `n ≥ 1`, are not complete in `ℓ²(ℤ)` (Szegő: `log |h| ∈ L¹` for
  `0 ≠ h ∈ H²`, with the Beurling–Helson description of shift-invariant subspaces of `L²`). This
  analytic input is not in Mathlib and is taken as an explicit hypothesis. For this model the
  hypothesis is not needed in view of Guo–Jiang–Wang–Zhu (arXiv:2611.28933, Theorems 1.3–1.4);
  that result is not formalized here.

Not settled here: the general case `rank Y = 2`, `dim K = 1` outside such models. For the current
state of Halmos's third problem see Ji–Jiang–Wang, arXiv:2610.12857 (Theorems 3.6 and 4.1), and
Fang–Hou–Jiang–Zhang, arXiv:2506.15270.
-/

namespace OperatorTheoryNotes.HalmosRankTwoCowenDouglas

open OperatorTheoryNotes.HalmosThirdProblemRankOne OperatorTheoryNotes.HalmosThirdProblemFiniteRank

section Corner

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- `T (range (P T⁻¹ (1 - P))) ⊆ range (P T (1 - P)) ⊓ T (range P)`. -/
theorem range_inv_corner_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E) (hP : ∀ x, P (P x) = P x)
    (hTP : ∀ x, P (T (P x)) = T (P x)) :
    (LinearMap.range (corner (T.symm : E →ₗ[K] E) P)).map (T : E →ₗ[K] E) ≤
      LinearMap.range (corner (T : E →ₗ[K] E) P) ⊓
        (LinearMap.range P).map (T : E →ₗ[K] E) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  set n := x - P x with hn
  have hPn : P n = 0 := by rw [hn, map_sub, hP, sub_self]
  set y := T.symm n with hy
  set m := y - P y with hm
  have hPm : P m = 0 := by rw [hm, map_sub, hP, sub_self]
  have hTy : T (P y) + T m = n := by
    rw [← map_add, hm, add_sub_cancel, hy, LinearEquiv.apply_symm_apply]
  have hkey : T (P y) = - P (T m) := by
    have := congrArg P hTy
    rw [map_add, hTP, hPn] at this
    exact eq_neg_of_add_eq_zero_left this
  have hc : corner (T.symm : E →ₗ[K] E) P x = P y := by
    simp only [corner_apply, LinearEquiv.coe_coe, ← hn, hy]
  refine ⟨⟨-m, ?_⟩, ⟨P y, ⟨y, rfl⟩, ?_⟩⟩
  · simp only [corner_apply, LinearEquiv.coe_coe, map_neg, hPm, sub_zero, hc, hkey]
  · simp only [LinearEquiv.coe_coe, hc]

/-- The lower-left block `(1 - P) T⁻¹ P` has range in `K`. -/
theorem range_lower_inv_le_cornerKer (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x)) (x : E) :
    T.symm (P x) - P (T.symm (P x)) ∈ cornerKer (T : E →ₗ[K] E) P :=
  sub_mem_cornerKer_of_symm T P hP hTP (P x) (hP x)

/-- `rank (P T⁻¹ (1 - P)) + dim K ≤ rank (P T (1 - P))`. -/
theorem finrank_inv_corner_add_finrank_cornerKer_le (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))] :
    Module.finrank K (LinearMap.range (corner (T.symm : E →ₗ[K] E) P)) +
        Module.finrank K (cornerKer (T : E →ₗ[K] E) P) ≤
      Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) := by
  set A := (LinearMap.range (corner (T.symm : E →ₗ[K] E) P)).map (T : E →ₗ[K] E)
  set B := (cornerKer (T : E →ₗ[K] E) P).map (T : E →ₗ[K] E)
  set Y := LinearMap.range (corner (T : E →ₗ[K] E) P)
  have hA : A ≤ Y ⊓ (LinearMap.range P).map (T : E →ₗ[K] E) := range_inv_corner_le T P hP hTP
  have hB : B ≤ Y := map_cornerKer_le_range_corner T P hP
  have hAY : A ≤ Y := hA.trans inf_le_left
  have : FiniteDimensional K A := Submodule.finiteDimensional_of_le hAY
  have : FiniteDimensional K B := Submodule.finiteDimensional_of_le hB
  have hdisj : A ⊓ B = ⊥ := by
    rw [← disjoint_iff]
    exact (disjoint_map_range_map_cornerKer T P hP).mono_left (hA.trans inf_le_right)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 : Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K Y :=
    Submodule.finrank_mono (sup_le hAY hB)
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq] at h1
  omega

/-- In the first unsaturated case (`rank Y ≤ 2`, `dim K ≥ 1`) the corner `P T⁻¹ (1 - P)` of the
inverse has rank at most one. -/
theorem finrank_inv_corner_le_one_of_gap (T : E ≃ₗ[K] E) (P : E →ₗ[K] E)
    (hP : ∀ x, P (P x) = P x) (hTP : ∀ x, P (T (P x)) = T (P x))
    [FiniteDimensional K (LinearMap.range (corner (T : E →ₗ[K] E) P))]
    (h2 : Module.finrank K (LinearMap.range (corner (T : E →ₗ[K] E) P)) ≤ 2)
    (h1 : 1 ≤ Module.finrank K (cornerKer (T : E →ₗ[K] E) P)) :
    Module.finrank K (LinearMap.range (corner (T.symm : E →ₗ[K] E) P)) ≤ 1 := by
  have := finrank_inv_corner_add_finrank_cornerKer_le T P hP hTP
  omega

end Corner

section Unobservable

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The unobservable subspace `{x | F (Wⁿ⁺¹ x) = 0 for all n}` of the pair `(W, F)`. -/
def unobs (W F : E →ₗ[K] E) : Submodule K E :=
  ⨅ n : ℕ, LinearMap.ker (F ∘ₗ W ^ (n + 1))

lemma mem_unobs_iff (W F : E →ₗ[K] E) (x : E) :
    x ∈ unobs W F ↔ ∀ n : ℕ, F ((W ^ (n + 1)) x) = 0 := by
  simp only [unobs, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

lemma pow_succ_apply' (W : E →ₗ[K] E) (n : ℕ) (x : E) : (W ^ (n + 1)) x = (W ^ n) (W x) := by
  rw [pow_succ, mul_apply_eq_comp]

lemma apply_mem_unobs (W F : E →ₗ[K] E) (x : E) (hx : x ∈ unobs W F) : W x ∈ unobs W F := by
  rw [mem_unobs_iff] at hx ⊢
  intro n
  rw [← pow_succ_apply']
  exact hx (n + 1)

/-- On the unobservable subspace `T⁻¹ = V⁻¹` when `T = V + F`. -/
theorem symm_eq_of_mem_unobs (T V : E ≃ₗ[K] E) (F : E →ₗ[K] E) (hT : ∀ x, T x = V x + F x)
    (x : E) (hx : x ∈ unobs (V.symm : E →ₗ[K] E) F) : T.symm x = V.symm x := by
  set y := T.symm x with hy
  have hxy : x = V y + F y := by rw [← hT, hy, LinearEquiv.apply_symm_apply]
  have h0 : F (V.symm x) = 0 := by
    have := (mem_unobs_iff _ F x).1 hx 0
    simpa using this
  have h1 : V.symm x = y + V.symm (F y) := by
    conv_lhs => rw [hxy]
    rw [map_add, LinearEquiv.symm_apply_apply]
  have h2 : T (V.symm (F y)) = 0 := by
    rw [hT, LinearEquiv.apply_symm_apply, ← map_add, ← h1, h0]
  have h3 : V.symm (F y) = 0 := T.injective (by rw [h2, map_zero])
  have h4 : F y = 0 := V.symm.injective (by rw [h3, map_zero])
  rw [h1, h4, map_zero, add_zero]

/-- The unobservable subspace of `(V⁻¹, F)` is `T⁻¹`-invariant for `T = V + F`. -/
theorem symm_mem_unobs (T V : E ≃ₗ[K] E) (F : E →ₗ[K] E) (hT : ∀ x, T x = V x + F x)
    (x : E) (hx : x ∈ unobs (V.symm : E →ₗ[K] E) F) :
    T.symm x ∈ unobs (V.symm : E →ₗ[K] E) F := by
  rw [symm_eq_of_mem_unobs T V F hT x hx]
  exact apply_mem_unobs _ F x hx

lemma unobs_ne_top (V : E ≃ₗ[K] E) (F : E →ₗ[K] E) (hF : F ≠ 0) :
    unobs (V.symm : E →ₗ[K] E) F ≠ ⊤ := by
  intro h
  apply hF
  ext z
  have : V z ∈ unobs (V.symm : E →ₗ[K] E) F := by rw [h]; trivial
  have := (mem_unobs_iff _ F _).1 this 0
  simpa using this

/-- The span of `Wⁿ⁺¹ (range F)`, `n ≥ 0`. -/
def obsSpan (W F : E →ₗ[K] E) : Submodule K E :=
  ⨆ n : ℕ, LinearMap.range ((W ^ (n + 1)) ∘ₗ F)

lemma pow_mem_obsSpan (W F : E →ₗ[K] E) (n : ℕ) (z : E) : (W ^ (n + 1)) (F z) ∈ obsSpan W F :=
  Submodule.mem_iSup_of_mem n ⟨z, rfl⟩

lemma apply_mem_obsSpan (W F : E →ₗ[K] E) (x : E) (hx : x ∈ obsSpan W F) : W x ∈ obsSpan W F := by
  have : obsSpan W F ≤ (obsSpan W F).comap W := by
    refine iSup_le fun n => ?_
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, ← mul_apply_eq_comp, ← pow_succ']
    exact pow_mem_obsSpan W F (n + 1) z
  exact this hx

/-- `T⁻¹ x = V⁻¹ x - V⁻¹ F T⁻¹ x` for `T = V + F`. -/
lemma symm_eq_sub (T V : E ≃ₗ[K] E) (F : E →ₗ[K] E) (hT : ∀ x, T x = V x + F x) (x : E) :
    T.symm x = V.symm x - V.symm (F (T.symm x)) := by
  have h := hT (T.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  have h2 : V.symm x = T.symm x + V.symm (F (T.symm x)) := by
    conv_lhs => rw [h]
    rw [map_add, LinearEquiv.symm_apply_apply]
  rw [h2, add_sub_cancel_right]

/-- The span of `V⁻ⁿ (range F)`, `n ≥ 1`, is `T⁻¹`-invariant for `T = V + F`. -/
theorem symm_mem_obsSpan (T V : E ≃ₗ[K] E) (F : E →ₗ[K] E) (hT : ∀ x, T x = V x + F x)
    (x : E) (hx : x ∈ obsSpan (V.symm : E →ₗ[K] E) F) :
    T.symm x ∈ obsSpan (V.symm : E →ₗ[K] E) F := by
  rw [symm_eq_sub T V F hT]
  refine Submodule.sub_mem _ (apply_mem_obsSpan _ F x hx) ?_
  have := pow_mem_obsSpan (V.symm : E →ₗ[K] E) F 0 (T.symm x)
  simpa using this

end Unobservable

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

lemma continuous_pow_coe (W : E →L[𝕜] E) (n : ℕ) :
    Continuous ⇑((W : E →ₗ[𝕜] E) ^ n) := by
  induction n with
  | zero => simpa using continuous_id
  | succ n ih =>
    have : ⇑((W : E →ₗ[𝕜] E) ^ (n + 1)) = ⇑((W : E →ₗ[𝕜] E) ^ n) ∘ ⇑W := by
      funext x; rw [pow_succ_apply']; rfl
    rw [this]
    exact ih.comp W.continuous

lemma isClosed_unobs (W F : E →L[𝕜] E) :
    IsClosed (unobs (W : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E) : Set E) := by
  have : (unobs (W : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E) : Set E) =
      ⋂ n : ℕ, {x | F (((W : E →ₗ[𝕜] E) ^ (n + 1)) x) = 0} := by
    ext x
    simp only [SetLike.mem_coe, mem_unobs_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      ContinuousLinearMap.coe_coe]
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_eq (F.continuous.comp (continuous_pow_coe W (n + 1))) continuous_const

/-- Invertible `T = V + F`, `F ≠ 0`, with a nonzero vector `x₀` such that
`F (V⁻ⁿ x₀) = 0` for all `n ≥ 1`: then `T⁻¹` has a closed invariant subspace other than `⊥`,
`⊤`, on which `T⁻¹ = V⁻¹`. -/
theorem exists_closed_inv_invariant_of_unobs (T V : E ≃L[𝕜] E) (F : E →L[𝕜] E)
    (hT : ∀ x, T x = V x + F x) (hF : F ≠ 0) (x₀ : E) (hx₀ : x₀ ≠ 0)
    (hobs : ∀ n : ℕ, F ((((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ (n + 1)) x₀) = 0) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T.symm x ∈ M ∧ T.symm x = V.symm x := by
  have hW : (((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E)) = ((V : E ≃ₗ[𝕜] E).symm : E →ₗ[𝕜] E) := rfl
  refine ⟨unobs ((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E), isClosed_unobs _ _,
    ?_, ?_, fun x hx => ?_⟩
  · intro h
    have : x₀ ∈ unobs ((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E) :=
      (mem_unobs_iff _ _ _).2 hobs
    rw [h, Submodule.mem_bot] at this
    exact hx₀ this
  · rw [hW]
    refine unobs_ne_top (V : E ≃ₗ[𝕜] E) (F : E →ₗ[𝕜] E) fun h => hF ?_
    ext z
    exact LinearMap.congr_fun h z
  · rw [hW] at hx ⊢
    exact ⟨symm_mem_unobs (T : E ≃ₗ[𝕜] E) (V : E ≃ₗ[𝕜] E) (F : E →ₗ[𝕜] E) hT x hx,
      symm_eq_of_mem_unobs (T : E ≃ₗ[𝕜] E) (V : E ≃ₗ[𝕜] E) (F : E →ₗ[𝕜] E) hT x hx⟩

/-- Dual form: if the closed span of `V⁻ⁿ (range F)`, `n ≥ 1`, is not the whole space and
`F ≠ 0`, it is a closed `T⁻¹`-invariant subspace other than `⊥`, `⊤`. -/
theorem exists_closed_inv_invariant_of_obsSpan (T V : E ≃L[𝕜] E) (F : E →L[𝕜] E)
    (hT : ∀ x, T x = V x + F x) (hF : F ≠ 0)
    (hne : (obsSpan ((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E)).topologicalClosure ≠ ⊤) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T.symm x ∈ M := by
  set S := obsSpan ((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E)
  have hW : (((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E)) = ((V : E ≃ₗ[𝕜] E).symm : E →ₗ[𝕜] E) := rfl
  refine ⟨S.topologicalClosure, S.isClosed_topologicalClosure, ?_, hne, fun x hx => ?_⟩
  · intro h
    obtain ⟨z, hz⟩ : ∃ z, F z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hF (ContinuousLinearMap.ext hc)
    have hmem : V.symm (F z) ∈ S := by
      have := pow_mem_obsSpan ((V.symm : E →L[𝕜] E) : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E) 0 z
      rw [zero_add, pow_one] at this
      exact this
    have := S.le_topologicalClosure hmem
    rw [h, Submodule.mem_bot] at this
    exact hz (by simpa using this)
  · rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    refine map_mem_closure T.symm.continuous hx fun y hy => ?_
    have : T.symm y ∈ S := by
      have hy' : y ∈ obsSpan ((V : E ≃ₗ[𝕜] E).symm : E →ₗ[𝕜] E) (F : E →ₗ[𝕜] E) := by
        rw [← hW]; exact hy
      have := symm_mem_obsSpan (T : E ≃ₗ[𝕜] E) (V : E ≃ₗ[𝕜] E) (F : E →ₗ[𝕜] E) hT y hy'
      rw [← hW] at this
      exact this
    exact this

/-- The rank-one perturbation `x ↦ V x + φ x • u`, invertible when `1 + φ (V⁻¹ u) ≠ 0`
(Sherman–Morrison). -/
noncomputable def rankOnePert (V : E ≃L[𝕜] E) (u : E) (φ : E →L[𝕜] 𝕜)
    (h : 1 + φ (V.symm u) ≠ 0) : E ≃L[𝕜] E :=
  ContinuousLinearEquiv.equivOfInverse ((V : E →L[𝕜] E) + φ.smulRight u)
    ((V.symm : E →L[𝕜] E) - (1 + φ (V.symm u))⁻¹ • (φ.comp (V.symm : E →L[𝕜] E)).smulRight
      (V.symm u))
    (fun x => by
      change V.symm (V x + φ x • u) - (1 + φ (V.symm u))⁻¹ •
        (φ (V.symm (V x + φ x • u)) • V.symm u) = x
      rw [smul_smul]
      have key : (1 + φ (V.symm u))⁻¹ * (φ x + φ x * φ (V.symm u)) = φ x := by
        rw [show φ x + φ x * φ (V.symm u) = (1 + φ (V.symm u)) * φ x by ring, ← mul_assoc,
          inv_mul_cancel₀ h, one_mul]
      rw [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply, map_add, map_smul,
        smul_eq_mul, key]
      abel)
    (fun x => by
      change V (V.symm x - (1 + φ (V.symm u))⁻¹ • (φ (V.symm x) • V.symm u)) +
        φ (V.symm x - (1 + φ (V.symm u))⁻¹ • (φ (V.symm x) • V.symm u)) • u = x
      rw [smul_smul]
      have key : φ (V.symm x) - (1 + φ (V.symm u))⁻¹ * φ (V.symm x) * φ (V.symm u) =
          (1 + φ (V.symm u))⁻¹ * φ (V.symm x) := by
        have : (1 + φ (V.symm u))⁻¹ * (1 + φ (V.symm u)) = 1 := inv_mul_cancel₀ h
        linear_combination (-φ (V.symm x)) * this
      rw [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, map_sub, map_smul, smul_eq_mul, key]
      abel)

@[simp] lemma rankOnePert_apply (V : E ≃L[𝕜] E) (u : E) (φ : E →L[𝕜] 𝕜)
    (h : 1 + φ (V.symm u) ≠ 0) (x : E) : rankOnePert V u φ h x = V x + φ x • u := rfl

lemma rankOnePert_symm_apply (V : E ≃L[𝕜] E) (u : E) (φ : E →L[𝕜] 𝕜)
    (h : 1 + φ (V.symm u) ≠ 0) (x : E) :
    (rankOnePert V u φ h).symm x =
      V.symm x - (1 + φ (V.symm u))⁻¹ • (φ (V.symm x) • V.symm u) := rfl

end Normed

section Shift

open scoped InnerProductSpace ENNReal

local notation "L2Z" => lp (fun _ : ℤ => ℂ) 2

/-- `S⁻¹` as a linear map. -/
noncomputable abbrev shiftInv : L2Z →ₗ[ℂ] L2Z :=
  ((bilateralShift.symm : L2Z →L[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)

lemma shiftInv_pow_apply (m : ℕ) (x : L2Z) (k : ℤ) : (shiftInv ^ m) x k = x (k + m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ_apply', ih]
    change bilateralShift.symm x (k + m) = _
    rw [bilateralShift_symm_apply]
    push_cast
    ring

lemma shiftInv_pow_ev (m : ℕ) (j : ℤ) : (shiftInv ^ m) (ev j) = ev (j - m) := by
  refine lp.ext (funext fun k => ?_)
  rw [shiftInv_pow_apply, ev_apply, ev_apply]
  split_ifs <;> first | rfl | omega

lemma bilateralShift_symm_ev (j : ℤ) : bilateralShift.symm (ev j) = ev (j - 1) := by
  refine lp.ext (funext fun k => ?_)
  rw [bilateralShift_symm_apply, ev_apply, ev_apply]
  split_ifs <;> first | rfl | omega

lemma inner_ev (g : L2Z) (j : ℤ) : ⟪g, ev j⟫_ℂ = starRingEnd ℂ (g j) := by
  rw [lp.inner_single_right, RCLike.inner_apply', mul_one]

lemma inner_eq_zero_of_disjoint (g x : L2Z) (h : ∀ k, g k = 0 ∨ x k = 0) : ⟪g, x⟫_ℂ = 0 := by
  refine (lp.hasSum_inner g x).unique ?_
  convert hasSum_zero with k
  rcases h k with h | h <;> simp [h]

/-- A two-term recurrence `g (k - 1) = μ g k` for `k ≤ a - 1` makes `e_{a-1} - μ̄ e_a`
orthogonal to every `Sⁿ g`, `n ≥ 1`. -/
theorem inner_shiftInv_pow_geometric (g : L2Z) (μ : ℂ) (a : ℤ)
    (hrec : ∀ k ≤ a - 1, g (k - 1) = μ * g k) (n : ℕ) :
    ⟪g, (shiftInv ^ (n + 1)) (ev (a - 1) - starRingEnd ℂ μ • ev a)⟫_ℂ = 0 := by
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right, shiftInv_pow_ev, shiftInv_pow_ev,
    inner_ev, inner_ev]
  have := hrec (a - ((n + 1 : ℕ) : ℤ)) (by push_cast; omega)
  rw [show a - 1 - ((n + 1 : ℕ) : ℤ) = a - ((n + 1 : ℕ) : ℤ) - 1 by ring, this, map_mul]
  ring

lemma geometric_witness_ne_zero (μ : ℂ) (a : ℤ) : ev (a - 1) - starRingEnd ℂ μ • ev a ≠ 0 := by
  intro h
  have := congrArg (fun y : L2Z => y (a - 1)) h
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, ev_apply,
    smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at this
  have hne : a - 1 ≠ a := by omega
  simp [hne] at this

/-- `T x = S x + ⟪g, x⟫ u`, invertible when `1 + ⟪g, S⁻¹ u⟫ ≠ 0`. -/
noncomputable abbrev rankOneShift (u g : L2Z) (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0) :
    L2Z ≃L[ℂ] L2Z :=
  rankOnePert bilateralShift u (innerSL ℂ g) hd

lemma rankOneShift_apply (u g : L2Z) (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0)
    (x : L2Z) : rankOneShift u g hd x = bilateralShift x + ⟪g, x⟫_ℂ • u := by
  rw [rankOneShift, rankOnePert_apply, innerSL_apply_apply]

/-- If some nonzero `x₀` satisfies `⟪g, S⁻ⁿ x₀⟫ = 0` for all `n ≥ 1`, then `T⁻¹` has a closed
invariant subspace other than `⊥`, `⊤`, containing `x₀`, on which `T⁻¹ = S⁻¹`. -/
theorem exists_closed_inv_invariant_rankOneShift_of_witness (u g : L2Z) (hu : u ≠ 0)
    (hg : g ≠ 0) (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0) (x₀ : L2Z) (hx₀ : x₀ ≠ 0)
    (hobs : ∀ n : ℕ, ⟪g, (shiftInv ^ (n + 1)) x₀⟫_ℂ = 0) :
    ∃ M : Submodule ℂ L2Z, IsClosed (M : Set L2Z) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ x₀ ∈ M ∧
      ∀ x ∈ M, (rankOneShift u g hd).symm x ∈ M ∧
        (rankOneShift u g hd).symm x = bilateralShift.symm x := by
  set F : L2Z →L[ℂ] L2Z := (innerSL ℂ g).smulRight u
  have hF : F ≠ 0 := by
    intro h
    have := congrArg (fun f : L2Z →L[ℂ] L2Z => f g) h
    simp only [F, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      zero_apply] at this
    exact hu ((smul_eq_zero.1 this).resolve_left (inner_self_ne_zero.2 hg))
  have hT : ∀ x, rankOneShift u g hd x = bilateralShift x + F x := fun x => rfl
  have hW : (((bilateralShift.symm : L2Z →L[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)) =
      ((bilateralShift : L2Z ≃ₗ[ℂ] L2Z).symm : L2Z →ₗ[ℂ] L2Z) := rfl
  have hx₀M : x₀ ∈ unobs shiftInv (F : L2Z →ₗ[ℂ] L2Z) := by
    rw [mem_unobs_iff]
    intro n
    change ⟪g, (shiftInv ^ (n + 1)) x₀⟫_ℂ • u = 0
    rw [hobs n, zero_smul]
  refine ⟨unobs shiftInv (F : L2Z →ₗ[ℂ] L2Z), isClosed_unobs _ _, ?_, ?_, hx₀M,
    fun x hx => ?_⟩
  · intro h
    rw [h, Submodule.mem_bot] at hx₀M
    exact hx₀ hx₀M
  · rw [shiftInv, hW]
    refine unobs_ne_top (bilateralShift : L2Z ≃ₗ[ℂ] L2Z) (F : L2Z →ₗ[ℂ] L2Z) fun h => hF ?_
    exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun h z
  · rw [shiftInv, hW] at hx ⊢
    exact ⟨symm_mem_unobs (rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z)
        (bilateralShift : L2Z ≃ₗ[ℂ] L2Z) (F : L2Z →ₗ[ℂ] L2Z) hT x hx,
      symm_eq_of_mem_unobs (rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z)
        (bilateralShift : L2Z ≃ₗ[ℂ] L2Z) (F : L2Z →ₗ[ℂ] L2Z) hT x hx⟩

/-- `T = S + u ⊗ g` with `g` having a geometric tail (`g (k - 1) = μ g k` for `k ≤ a - 1`):
`T⁻¹` has a closed invariant subspace other than `⊥`, `⊤`, containing `e_{a-1} - μ̄ e_a`.
This covers `g` finitely supported to the left (`μ = 0`) and `g` a kernel vector of the
backward shift on `ℓ²(ℤ_{<0})`, for every `u`. -/
theorem exists_closed_inv_invariant_rankOneShift_of_geometric (u g : L2Z) (hu : u ≠ 0)
    (hg : g ≠ 0) (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0) (μ : ℂ) (a : ℤ)
    (hrec : ∀ k ≤ a - 1, g (k - 1) = μ * g k) :
    ∃ M : Submodule ℂ L2Z, IsClosed (M : Set L2Z) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ev (a - 1) - starRingEnd ℂ μ • ev a ∈ M ∧
      ∀ x ∈ M, (rankOneShift u g hd).symm x ∈ M :=
  let ⟨M, h1, h2, h3, h4, h5⟩ := exists_closed_inv_invariant_rankOneShift_of_witness u g hu hg hd
    _ (geometric_witness_ne_zero μ a) (inner_shiftInv_pow_geometric g μ a hrec)
  ⟨M, h1, h2, h3, h4, fun x hx => (h5 x hx).1⟩

/-- Non-cyclicity of `ℓ²(ℤ_{<0})`-vectors for the bilateral shift: for `0 ≠ g` supported on
`ℤ_{<0}` there is `x ≠ 0` with `⟪Sⁿ g, x⟫ = ⟪g, S⁻ⁿ x⟫ = 0` for all `n ≥ 1`. This is a classical
theorem (Szegő: `log |h| ∈ L¹(𝕋)` for `0 ≠ h ∈ H²`; Beurling–Helson: the `z`-invariant subspace of
`L²(𝕋)` generated by such a function is `q H²` with `|q| = 1`), not available in Mathlib; it is used
only as a named hypothesis. For the model `T = S + u ⊗ g` the conclusion it yields also follows
from Guo–Jiang–Wang–Zhu, arXiv:2611.28933, Theorems 1.3–1.4 (not formalized). -/
def SzegoNonCyclicity : Prop :=
  ∀ g : L2Z, g ≠ 0 → (∀ k : ℤ, 0 ≤ k → g k = 0) →
    ∃ x : L2Z, x ≠ 0 ∧ ∀ n : ℕ, ⟪g, (shiftInv ^ (n + 1)) x⟫_ℂ = 0

/-- Under `SzegoNonCyclicity`: for every `u` and every `0 ≠ g` supported on `ℤ_{<0}` with
`T = S + u ⊗ g` invertible, `T⁻¹` has a closed invariant subspace other than `⊥`, `⊤`. -/
theorem exists_closed_inv_invariant_rankOneShift_of_szego (hS : SzegoNonCyclicity) (u g : L2Z)
    (hu : u ≠ 0) (hg : g ≠ 0) (hgs : ∀ k : ℤ, 0 ≤ k → g k = 0)
    (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0) :
    ∃ M : Submodule ℂ L2Z, IsClosed (M : Set L2Z) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, (rankOneShift u g hd).symm x ∈ M := by
  obtain ⟨x₀, hx₀, hobs⟩ := hS g hg hgs
  obtain ⟨M, h1, h2, h3, -, h5⟩ :=
    exists_closed_inv_invariant_rankOneShift_of_witness u g hu hg hd x₀ hx₀ hobs
  exact ⟨M, h1, h2, h3, fun x hx => (h5 x hx).1⟩

section Corner

variable (u g : L2Z) (hus : ∀ k : ℤ, k < 0 → u k = 0) (hgs : ∀ k : ℤ, 0 ≤ k → g k = 0)
  (hd : 1 + innerSL ℂ g (bilateralShift.symm u) ≠ 0)
include hus hgs

omit hus in
lemma inner_nonnegProj_eq_zero (x : L2Z) : ⟪g, nonnegProj x⟫_ℂ = 0 :=
  inner_eq_zero_of_disjoint _ _ fun k => by
    by_cases hk : 0 ≤ k
    · exact Or.inl (hgs k hk)
    · right; simp [nonnegProj_apply, hk]

omit hus in
/-- `range P = ℓ²(ℤ_{≥0})` is `T`-invariant (for every `u`). -/
theorem rankOneShift_hTP (x : L2Z) :
    nonnegProj (rankOneShift u g hd (nonnegProj x)) = rankOneShift u g hd (nonnegProj x) := by
  rw [rankOneShift_apply, inner_nonnegProj_eq_zero g hgs, zero_smul, add_zero]
  refine lp.ext (funext fun k => ?_)
  simp only [nonnegProj_apply, bilateralShift_apply]
  split_ifs <;> first | rfl | omega

omit hgs in
/-- `e₋₁ ∈ K`: `T e₋₁ = e₀ + ⟪g, e₋₁⟫ u ∈ range P`. -/
theorem ev_neg_one_mem_cornerKer :
    ev (-1) ∈ cornerKer ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
      (nonnegProj : L2Z →ₗ[ℂ] L2Z) := by
  rw [mem_cornerKer_iff _ _ (bilateralShift_hypotheses).1]
  refine ⟨lp.ext (funext fun k => ?_), lp.ext (funext fun k => ?_)⟩
  · simp only [ContinuousLinearMap.coe_coe, nonnegProj_apply, ev_apply, lp.coeFn_zero,
      Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, nonnegProj_apply]
    rw [rankOneShift_apply]
    split_ifs with hk
    · rfl
    · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        bilateralShift_apply, ev_apply, smul_eq_mul, hus k (by omega), mul_zero, add_zero]
      rw [ite_eq_right (by omega)]

omit hgs in
/-- `K = ℂ e₋₁` (for every `g`). -/
theorem cornerKer_rankOneShift :
    cornerKer ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
      (nonnegProj : L2Z →ₗ[ℂ] L2Z) = ℂ ∙ ev (-1) := by
  apply le_antisymm
  · intro f hf
    rw [mem_cornerKer_iff _ _ (bilateralShift_hypotheses).1] at hf
    obtain ⟨h1, h2⟩ := hf
    rw [Submodule.mem_span_singleton]
    refine ⟨f (-1), lp.ext (funext fun j => ?_)⟩
    simp only [lp.coeFn_smul, Pi.smul_apply, ev_apply, smul_eq_mul]
    by_cases hj : j = -1
    · subst hj; simp
    · rw [ite_eq_right hj, mul_zero]
      by_cases hj0 : 0 ≤ j
      · have := congrArg (fun y : L2Z => y j) h1
        simp only [ContinuousLinearMap.coe_coe, nonnegProj_apply, ite_eq_left hj0] at this
        simpa using this.symm
      · have := congrArg (fun y : L2Z => y (j + 1)) h2
        simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearMap.coe_coe, nonnegProj_apply] at this
        rw [ite_eq_right (by omega), rankOneShift_apply] at this
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          bilateralShift_apply, smul_eq_mul, hus (j + 1) (by omega), mul_zero, add_zero] at this
        rw [show j + 1 + -1 = j by ring] at this
        exact this
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ev_neg_one_mem_cornerKer u g hus hd

omit hgs in
/-- `dim K = 1`. -/
theorem finrank_cornerKer_rankOneShift :
    Module.finrank ℂ (cornerKer ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
      (nonnegProj : L2Z →ₗ[ℂ] L2Z)) = 1 := by
  rw [cornerKer_rankOneShift u g hus hd]
  refine finrank_span_singleton fun h => ?_
  have := congrArg (fun y : L2Z => y (-1)) h
  simp at this

omit hgs in
/-- The corner `P T (1 - P) x = x₋₁ e₀ + ⟪g, x⟫ u` has range in `span {e₀, u}`. -/
theorem rankOneShift_corner_range_le :
    LinearMap.range (corner ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
      (nonnegProj : L2Z →ₗ[ℂ] L2Z)) ≤ Submodule.span ℂ {ev 0, u} := by
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_span_pair]
  refine ⟨x (-1), ⟪g, x - nonnegProj x⟫_ℂ, lp.ext (funext fun k => ?_)⟩
  simp only [corner_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]
  rw [rankOneShift_apply]
  simp only [nonnegProj_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, bilateralShift_apply, nonnegProj_apply, ev_apply, smul_eq_mul]
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_right hk0, ite_eq_left (by omega)]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk0, hus k (by omega)]
      ring

/-- `range P` is never `T⁻¹`-invariant in this model (`K ≠ 0`). -/
theorem rankOneShift_range_not_inv_invariant :
    ¬ ∀ x, nonnegProj x = x →
      nonnegProj ((rankOneShift u g hd).symm x) = (rankOneShift u g hd).symm x := by
  intro h
  have hK := (range_inv_invariant_iff (rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z)
    (nonnegProj : L2Z →ₗ[ℂ] L2Z) (bilateralShift_hypotheses).1
    (rankOneShift_hTP u g hgs hd)).1 h
  have := finrank_cornerKer_rankOneShift u g hus hd
  rw [hK, finrank_bot] at this
  exact zero_ne_one this

omit hus hgs in
/-- `ker P = ℓ²(ℤ_{<0})` is not `T⁻¹`-invariant as soon as `u` has a nonzero coordinate of
index `≥ 1` and `g` one of index `≤ -2`: `P T⁻¹ e_{j+1} = -c ḡ_j P S⁻¹ u ≠ 0`. -/
theorem rankOneShift_ker_not_inv_invariant (m j : ℤ) (hm : 1 ≤ m) (hum : u m ≠ 0)
    (hj : j ≤ -2) (hgj : g j ≠ 0) :
    ¬ ∀ x, nonnegProj x = 0 → nonnegProj ((rankOneShift u g hd).symm x) = 0 := by
  intro h
  have hx : nonnegProj (ev (j + 1)) = 0 := lp.ext (funext fun k => by
    simp only [nonnegProj_apply, ev_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega)
  have := congrArg (fun y : L2Z => y (m - 1)) (h _ hx)
  dsimp only at this
  rw [rankOneShift, rankOnePert_symm_apply, bilateralShift_symm_ev] at this
  simp only [innerSL_apply_apply, inner_ev] at this
  simp only [nonnegProj_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, bilateralShift_symm_apply, ev_apply, lp.coeFn_zero, Pi.zero_apply] at this
  rw [ite_eq_left (by omega : (0 : ℤ) ≤ m - 1), ite_eq_right (by omega : ¬ m - 1 = j + 1 - 1),
    show j + 1 - 1 = j by ring, show m - 1 + 1 = m by ring] at this
  have hc : (1 + innerSL ℂ g (bilateralShift.symm u))⁻¹ ≠ 0 := inv_ne_zero hd
  have hg' : starRingEnd ℂ (g j) ≠ 0 := by simpa using hgj
  simp only [zero_sub, neg_eq_zero, mul_eq_zero] at this
  rcases this with h1 | h1 | h1
  · exact hc h1
  · exact hg' h1
  · exact hum h1

/-- Under the nondegeneracy of `rankOneShift_ker_not_inv_invariant` the corner has rank exactly
two: the model lies in the unsaturated case `rank (P T (1 - P)) = 2`, `dim K = 1`. -/
theorem finrank_corner_rankOneShift_eq_two (m j : ℤ) (hm : 1 ≤ m) (hum : u m ≠ 0)
    (hj : j ≤ -2) (hgj : g j ≠ 0) :
    Module.finrank ℂ (LinearMap.range (corner
      ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z) (nonnegProj : L2Z →ₗ[ℂ] L2Z))) = 2 := by
  classical
  have hle := rankOneShift_corner_range_le u g hus hd
  have hspan : Submodule.span ℂ ({ev 0, u} : Set L2Z) =
      Submodule.span ℂ ((({ev 0, u} : Finset L2Z)) : Set L2Z) := by
    rw [Finset.coe_insert, Finset.coe_singleton]
  rw [hspan] at hle
  have : FiniteDimensional ℂ (LinearMap.range (corner
      ((rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z) (nonnegProj : L2Z →ₗ[ℂ] L2Z))) :=
    Submodule.finiteDimensional_of_le hle
  have h2 := (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card ({ev 0, u} : Finset L2Z)).trans Finset.card_le_two)
  by_contra hne
  rcases inv_invariant_range_or_ker_of_finrank_le_one
      (rankOneShift u g hd : L2Z ≃ₗ[ℂ] L2Z) (nonnegProj : L2Z →ₗ[ℂ] L2Z)
      (bilateralShift_hypotheses).1 (rankOneShift_hTP u g hgs hd) (by omega) with h | h
  · exact rankOneShift_range_not_inv_invariant u g hus hgs hd h
  · exact rankOneShift_ker_not_inv_invariant u g hd m j hm hum hj hgj h

end Corner

section Geometric

lemma memℓp_geomNeg (μ : ℂ) (hμ : ‖μ‖ < 1) :
    Memℓp (fun k : ℤ => if k < 0 then μ ^ (-k).toNat else 0) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · convert (summable_zero : Summable fun _ : ℕ => (0 : ℝ)) using 1
    funext n
    rw [ite_eq_right (by omega)]
    simp
  · have hq : ‖μ‖ ^ 2 < 1 := by
      have := norm_nonneg μ
      nlinarith
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) hq)
    rw [ite_eq_left (by omega), show (-(-((n : ℤ) + 1))).toNat = n + 1 by omega, norm_pow, ← pow_mul,
      ← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hμ.le (by omega)

lemma memℓp_geomPos (ν : ℂ) (hν : ‖ν‖ < 1) :
    Memℓp (fun k : ℤ => if 0 ≤ k then ν ^ k.toNat else 0) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have hq : ‖ν‖ ^ 2 < 1 := by
      have := norm_nonneg ν
      nlinarith
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) hq)
    rw [ite_eq_left (by omega), show ((n : ℤ)).toNat = n by omega, norm_pow, ← pow_mul, ← pow_mul,
      mul_comm]
  · convert (summable_zero : Summable fun _ : ℕ => (0 : ℝ)) using 1
    funext n
    rw [ite_eq_right (by omega)]
    simp

/-- `g = Σ_{m ≥ 1} μᵐ e₋ₘ`, a kernel vector of the backward shift on `ℓ²(ℤ_{<0})`. -/
noncomputable def geomNeg (μ : ℂ) (hμ : ‖μ‖ < 1) : L2Z := ⟨_, memℓp_geomNeg μ hμ⟩

/-- `u = Σ_{m ≥ 0} νᵐ eₘ`. -/
noncomputable def geomPos (ν : ℂ) (hν : ‖ν‖ < 1) : L2Z := ⟨_, memℓp_geomPos ν hν⟩

lemma geomNeg_apply (μ : ℂ) (hμ : ‖μ‖ < 1) (k : ℤ) :
    geomNeg μ hμ k = if k < 0 then μ ^ (-k).toNat else 0 := rfl

lemma geomPos_apply (ν : ℂ) (hν : ‖ν‖ < 1) (k : ℤ) :
    geomPos ν hν k = if 0 ≤ k then ν ^ k.toNat else 0 := rfl

lemma inner_geomNeg_shift_geomPos (μ ν : ℂ) (hμ : ‖μ‖ < 1) (hν : ‖ν‖ < 1) :
    innerSL ℂ (geomNeg μ hμ) (bilateralShift.symm (geomPos ν hν)) = starRingEnd ℂ μ := by
  rw [innerSL_apply_apply]
  refine (lp.hasSum_inner _ _).unique ?_
  convert hasSum_single (-1 : ℤ) (fun k hk => ?_) using 1
  · simp [geomNeg_apply, geomPos_apply]
  · simp only [geomNeg_apply, geomPos_apply, bilateralShift_symm_apply, RCLike.inner_apply']
    by_cases h1 : k < 0
    · rw [ite_eq_right (by omega : ¬ 0 ≤ k + 1), mul_zero]
    · rw [ite_eq_right h1, map_zero, zero_mul]

lemma one_add_conj_ne_zero (μ : ℂ) (hμ : ‖μ‖ < 1) : 1 + starRingEnd ℂ μ ≠ 0 := by
  intro h
  have : starRingEnd ℂ μ = -1 := eq_neg_of_add_eq_zero_right h
  have h' := congrArg norm this
  rw [Complex.norm_conj, norm_neg, norm_one] at h'
  exact absurd h' hμ.ne

/-- The geometric model `T = S + u ⊗ g`, `u = Σ νᵐ eₘ`, `g = Σ μᵐ e₋ₘ` (`0 < |μ|, |ν| < 1`):
`P T P = T P` for `P` the projection onto `ℓ²(ℤ_{≥0})`, `dim K = 1`, the corner has rank two
and range in `span {e₀, u}`, neither `range P` nor `ker P` is `T⁻¹`-invariant (so the saturated criterion does
not apply), and `T⁻¹` has a closed invariant subspace other than `⊥`, `⊤`, containing
`e₋₁ - μ̄ e₀`. Both `u` and `g` have infinite support. -/
theorem geometric_model_inv_invariant (μ ν : ℂ) (hμ0 : μ ≠ 0) (hμ : ‖μ‖ < 1) (hν0 : ν ≠ 0)
    (hν : ‖ν‖ < 1) :
    ∃ hd : 1 + innerSL ℂ (geomNeg μ hμ) (bilateralShift.symm (geomPos ν hν)) ≠ 0,
      (∀ x, nonnegProj (rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd (nonnegProj x)) =
        rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd (nonnegProj x)) ∧
      Module.finrank ℂ (cornerKer
        ((rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
        (nonnegProj : L2Z →ₗ[ℂ] L2Z)) = 1 ∧
      Module.finrank ℂ (LinearMap.range (corner
        ((rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
        (nonnegProj : L2Z →ₗ[ℂ] L2Z))) = 2 ∧
      LinearMap.range (corner
        ((rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd : L2Z ≃ₗ[ℂ] L2Z) : L2Z →ₗ[ℂ] L2Z)
        (nonnegProj : L2Z →ₗ[ℂ] L2Z)) ≤ Submodule.span ℂ {ev 0, geomPos ν hν} ∧
      (¬ ∀ x, nonnegProj x = x →
        nonnegProj ((rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd).symm x) =
          (rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd).symm x) ∧
      (¬ ∀ x, nonnegProj x = 0 →
        nonnegProj ((rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd).symm x) = 0) ∧
      ∃ M : Submodule ℂ L2Z, IsClosed (M : Set L2Z) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ev (-1) - starRingEnd ℂ μ • ev 0 ∈ M ∧
        ∀ x ∈ M, (rankOneShift (geomPos ν hν) (geomNeg μ hμ) hd).symm x ∈ M := by
  have hd : 1 + innerSL ℂ (geomNeg μ hμ) (bilateralShift.symm (geomPos ν hν)) ≠ 0 := by
    rw [inner_geomNeg_shift_geomPos]
    exact one_add_conj_ne_zero μ hμ
  have hus : ∀ k : ℤ, k < 0 → geomPos ν hν k = 0 := fun k hk => by
    rw [geomPos_apply, ite_eq_right (by omega)]
  have hgs : ∀ k : ℤ, 0 ≤ k → geomNeg μ hμ k = 0 := fun k hk => by
    rw [geomNeg_apply, ite_eq_right (by omega)]
  have hu : geomPos ν hν ≠ 0 := fun h => by
    have := congrArg (fun y : L2Z => y 0) h
    simp [geomPos_apply] at this
  have hg : geomNeg μ hμ ≠ 0 := fun h => by
    have := congrArg (fun y : L2Z => y (-1)) h
    simp [geomNeg_apply, hμ0] at this
  have hrec : ∀ k ≤ (0 : ℤ) - 1, geomNeg μ hμ (k - 1) = μ * geomNeg μ hμ k := fun k hk => by
    rw [geomNeg_apply, geomNeg_apply, ite_eq_left (by omega), ite_eq_left (by omega),
      show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ']
  have hu1 : geomPos ν hν 1 ≠ 0 := by simp [geomPos_apply, hν0]
  have hg2 : geomNeg μ hμ (-2) ≠ 0 := by simp [geomNeg_apply, hμ0]
  refine ⟨hd, rankOneShift_hTP _ _ hgs hd, finrank_cornerKer_rankOneShift _ _ hus hd,
    finrank_corner_rankOneShift_eq_two _ _ hus hgs hd 1 (-2) le_rfl hu1 (by norm_num) hg2,
    rankOneShift_corner_range_le _ _ hus hd, rankOneShift_range_not_inv_invariant _ _ hus hgs hd,
    rankOneShift_ker_not_inv_invariant _ _ hd 1 (-2) le_rfl hu1 (by norm_num) hg2, ?_⟩
  obtain ⟨M, h1, h2, h3, h4, h5⟩ :=
    exists_closed_inv_invariant_rankOneShift_of_geometric _ _ hu hg hd μ 0 hrec
  exact ⟨M, h1, h2, h3, by simpa using h4, h5⟩

end Geometric

end Shift

end OperatorTheoryNotes.HalmosRankTwoCowenDouglas
