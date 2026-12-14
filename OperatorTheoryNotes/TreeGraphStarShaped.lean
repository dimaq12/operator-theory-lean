import Mathlib
import OperatorTheoryNotes.LpSpatialNumericalRange
import OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped
import OperatorTheoryNotes.UnequalDiagonalStarShaped

/-!
# Star-shapedness and convexity of `W_p(T)` via the support digraph

Let `1 < p < ∞` and let `T` act on `ℓ_p(ι)`. The *support digraph* of `T` has an arc `j → k`
whenever `j ≠ k` and `T j k ≠ 0`. A vertex `i₀` is a

* *source* if no arc enters it: `T j i₀ = 0` for all `j ≠ i₀`, i.e. `T e_{i₀} = T i₀ i₀ • e_{i₀}`
  (the coordinate vector `e_{i₀}` is an eigenvector);
* *sink* if no arc leaves it: `T i₀ k = 0` for all `k ≠ i₀`, i.e. `(T x)_{i₀} = T i₀ i₀ x_{i₀}`.

**Theorem A (sources and sinks).** If `i₀` is a source or a sink, then the spatial numerical
range `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}` is star-shaped with respect to `T i₀ i₀` (no closure).
No condition is imposed on the complementary block of `T`. Finite matrices:
`starConvex_spatialRangeN_of_isSource`, `starConvex_spatialRangeN_of_isSink`; bounded operators on
`ℓ_p(ι)` (any index type, e.g. `ℕ`): `starConvex_lpSpatialRange_of_source`,
`starConvex_lpSpatialRange_of_sink`. Consequences: acyclic support (any orientation of a forest,
out- and in-arborescences, triangular matrices) has star-centres at every minimal and maximal vertex
(`starConvex_spatialRangeN_of_rank_min/max`, `exists_diag_starConvex_spatialRangeN_of_rank`,
`starConvex_spatialRangeN_upperTriangular_fin_zero/last`); a row hub plus a column hub, two row
hubs and two column hubs (`starConvex_spatialRangeN_of_row_col_hubs`, `..._of_two_rowHubs`,
`..._of_two_colHubs`).

**Theorem B (oriented forests are convex).** For `t` in the simplex put
`c(t) = ∑ tⱼ Tⱼⱼ` and `R(t) = ∑_{j ≠ k} |Tⱼₖ| tⱼ^{1/q} tₖ^{1/p}`, and let the *disk hull* be
`K = {z : ∃ t, |z - c(t)| ≤ R(t)}`. Always `W(T) ⊆ K` (`spatialRangeN_subset_diskHull`), and `K`
is convex since `R` is concave (`convex_diskHull`). If the off-diagonal terms of the pairing can be
given a common argument (`PhaseAligned`), then `W(T) = K` (`spatialRangeN_eq_diskHull`; IVT along
a segment of the simplex towards a vertex, where `R = 0`), hence `W(T)` is convex. This holds when
the support is an *oriented forest*: the undirected support graph is a forest and no edge carries
both `T j k` and `T k j` (`phaseAligned_of_forest`, `convex_spatialRangeN_of_forest`,
`starConvex_spatialRangeN_of_forest`). Special cases: hubs and arrowheads with one-directional
spokes (`convex_spatialRangeN_of_rowHub`, `..._of_colHub`, `..._of_arrowhead`; this strengthens the
star-shapedness of `UnequalDiagonalStarShaped` to convexity) and tridiagonal matrices with
one-directional coupling on each edge, e.g. bidiagonal (`convex_spatialRangeN_of_tridiagonal_oneway`).
In these cases every point of `W(T)`, in particular every diagonal entry, is a star-centre.

Mechanism of Theorem A (as for hubs). Write a unit vector as `x = x_{i₀} e_{i₀} + y`,
`y_{i₀} = 0`. For a source, along the family `α e_{i₀} + β y` the pairing is
`d₀ |α|^p + β S J(α) + β^p E` (`S = (T y)_{i₀}`, `E = ⟨T y, J y⟩`), for a sink it is
`d₀ |α|^p + α β^{p-1} B + β^p E`: in both cases a convex teardrop containing `d₀ = T i₀ i₀`,
whatever `E` is.

Scope (NUMERICAL, computed outside this library, not proved here):
* both orientations on one edge destroy the diagonal centres: for `T = [[-4, 2], [2, 6]]` on
  `ℓ_4^2` neither `-4` nor `6` is a star-centre (`W(T)` still appears star-shaped about `1`); the
  same happens for the matrix of arXiv:2606.22693, Proposition 2.10, on `ℓ_3^2` at both diagonal
  entries, and for bidirected tridiagonal `4 × 4` matrices at an end vertex;
* acyclic support that is not a forest (e.g. full upper triangular `3 × 3`) can have non-convex
  `W(T)`, and it can also destroy the star-centre at the middle diagonal entry: the
  `3 × 3` transitive tournament recorded in the scope note of `AcyclicStarShaped` (on `ℓ_10^3`)
  has `W(T)` not star-shaped about its middle entry `0`. That example is numerical as well; what
  `AcyclicStarShaped` proves is the reduction of every such failure to a `3 × 3` upper triangular
  compression (`exists_upperTriangular_compression`) and the positive cut-vertex theorem
  (`starConvex_spatialRangeN_of_cut`).
Whether `W(T)` is always star-shaped on `ℓ_p^n`, `p ≠ 2`, remains open.
-/

open Real Complex Set

namespace OperatorTheoryNotes.TreeGraphStarShaped

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.UnequalDiagonalStarShaped

noncomputable section

/-! ### Sources and sinks -/

section Defs

variable {ι : Type}

/-- `i₀` is a source of the support digraph of `T`: column `i₀` vanishes off the diagonal. -/
def IsSource (T : Matrix ι ι ℂ) (i₀ : ι) : Prop := ∀ j, j ≠ i₀ → T j i₀ = 0

/-- `i₀` is a sink of the support digraph of `T`: row `i₀` vanishes off the diagonal. -/
def IsSink (T : Matrix ι ι ℂ) (i₀ : ι) : Prop := ∀ k, k ≠ i₀ → T i₀ k = 0

theorem isSource_transpose_iff (T : Matrix ι ι ℂ) (i₀ : ι) :
    IsSource T.transpose i₀ ↔ IsSink T i₀ := Iff.rfl

/-- A row hub at `i₀` (all off-diagonal entries in row `i₀`) has `i₀` as a source. -/
theorem isSource_of_rowHub {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → j ≠ i₀ → T j k = 0) : IsSource T i₀ :=
  fun j hj => hT j i₀ hj hj

/-- In a row hub at `i₀` every other vertex is a sink. -/
theorem isSink_of_rowHub {T : Matrix ι ι ℂ} {i₀ j : ι}
    (hT : ∀ j k, j ≠ k → j ≠ i₀ → T j k = 0) (hj : j ≠ i₀) : IsSink T j :=
  fun k hk => hT j k (Ne.symm hk) hj

/-- A column hub at `i₀` has `i₀` as a sink. -/
theorem isSink_of_colHub {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → k ≠ i₀ → T j k = 0) : IsSink T i₀ :=
  fun k hk => hT i₀ k (Ne.symm hk) hk

/-- In a column hub at `i₀` every other vertex is a source. -/
theorem isSource_of_colHub {T : Matrix ι ι ℂ} {i₀ j : ι}
    (hT : ∀ j k, j ≠ k → k ≠ i₀ → T j k = 0) (hj : j ≠ i₀) : IsSource T j :=
  fun k hk => hT k j hk hj

/-- Acyclic support with a strict rank function: a vertex of minimal rank is a source. -/
theorem isSource_of_rank_min {α : Type} [Preorder α] {T : Matrix ι ι ℂ} {r : ι → α}
    (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) {i₀ : ι} (hmin : ∀ j, r i₀ ≤ r j) :
    IsSource T i₀ := by
  intro j hj
  by_contra h
  exact lt_irrefl _ ((hr j i₀ hj h).trans_le (hmin j))

/-- Acyclic support with a strict rank function: a vertex of maximal rank is a sink. -/
theorem isSink_of_rank_max {α : Type} [Preorder α] {T : Matrix ι ι ℂ} {r : ι → α}
    (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) {i₀ : ι} (hmax : ∀ j, r j ≤ r i₀) :
    IsSink T i₀ := by
  intro k hk
  by_contra h
  exact lt_irrefl _ ((hr i₀ k (Ne.symm hk) h).trans_le (hmax k))

/-- Upper triangular matrices: the least index is a source. -/
theorem isSource_of_blockTriangular_bot [LinearOrder ι] {T : Matrix ι ι ℂ}
    (hT : T.BlockTriangular id) {i₀ : ι} (hmin : ∀ j, i₀ ≤ j) : IsSource T i₀ :=
  fun j hj => hT (lt_of_le_of_ne (hmin j) (Ne.symm hj))

/-- Upper triangular matrices: the greatest index is a sink. -/
theorem isSink_of_blockTriangular_top [LinearOrder ι] {T : Matrix ι ι ℂ}
    (hT : T.BlockTriangular id) {i₀ : ι} (hmax : ∀ j, j ≤ i₀) : IsSink T i₀ :=
  fun k hk => hT (lt_of_le_of_ne (hmax k) hk)

/-- A row hub at `i₀` and a column hub at `i₁ ≠ i₀` (off-diagonal support in row `i₀` or column
`i₁`): `i₀` is a source. -/
theorem isSource_of_row_col_hubs {T : Matrix ι ι ℂ} {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    (hT : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ k = i₁) : IsSource T i₀ := by
  intro j hj
  by_contra h
  rcases hT j i₀ hj h with h' | h'
  · exact hj h'
  · exact h01 h'

/-- A row hub at `i₀` and a column hub at `i₁ ≠ i₀`: `i₁` is a sink. -/
theorem isSink_of_row_col_hubs {T : Matrix ι ι ℂ} {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    (hT : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ k = i₁) : IsSink T i₁ := by
  intro k hk
  by_contra h
  rcases hT i₁ k (Ne.symm hk) h with h' | h'
  · exact h01 h'.symm
  · exact hk h'

/-- Two row hubs at `i₀, i₁`: every third vertex is a sink. -/
theorem isSink_of_two_rowHubs {T : Matrix ι ι ℂ} {i₀ i₁ j : ι}
    (hT : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ j = i₁) (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) :
    IsSink T j := by
  intro k hk
  by_contra h
  rcases hT j k (Ne.symm hk) h with h' | h'
  · exact hj₀ h'
  · exact hj₁ h'

/-- Two column hubs at `i₀, i₁`: every third vertex is a source. -/
theorem isSource_of_two_colHubs {T : Matrix ι ι ℂ} {i₀ i₁ j : ι}
    (hT : ∀ j k, j ≠ k → T j k ≠ 0 → k = i₀ ∨ k = i₁) (hj₀ : j ≠ i₀) (hj₁ : j ≠ i₁) :
    IsSource T j := by
  intro k hk
  by_contra h
  rcases hT k j hk h with h' | h'
  · exact hj₀ h'
  · exact hj₁ h'

end Defs

/-! ### Finite index types: `ℓ_p^n` -/

section Finite

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Sources on `ℓ_p^n`.** If column `i₀` of `T` vanishes off the diagonal (`T e_{i₀}` is a
multiple of `e_{i₀}`), then `W(T)` is star-shaped with respect to `T i₀ i₀`; the complementary
block of `T` is arbitrary. -/
theorem starConvex_spatialRangeN_of_isSource {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : IsSource T i₀) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) := by
  have hp0 : 0 < p := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, rfl⟩
  set y : ι → ℂ := fun j => if j = i₀ then 0 else x j with hydef
  have hy0 : y i₀ = 0 := by simp [hydef]
  let vec : ℂ → ℝ → ι → ℂ := fun α β j => if j = i₀ then α else (β : ℂ) * y j
  have hxeq : vec (x i₀) 1 = x := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [vec]
    · simp [vec, hydef, hj]
  have hpair : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → pairingN p T (vec α β) =
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * (T *ᵥ y) i₀ * dualC p α
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y := by
    intro α β hβ
    have hTi : (T *ᵥ vec α β) i₀ = α * T i₀ i₀ + (β : ℂ) * (T *ᵥ y) i₀ := by
      rw [mulVec_slice T i₀ α β hy0]; ring
    have hTj : ∀ j, j ≠ i₀ → (T *ᵥ vec α β) j = (β : ℂ) * (T *ᵥ y) j := by
      intro j hj
      rw [mulVec_slice T i₀ α β hy0, hT j hj, zero_mul, zero_add]
    unfold pairingN
    rw [Finset.sum_congr rfl (fun j _ => rowTerm hp0 hβ (fun _ => rfl) hy0 hTi hTj j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hmass : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      ∑ j, ‖vec α β j‖ ^ p = ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p :=
    fun α β hβ => mass_slice hp0 hy0 α hβ
  have hxm : ‖x i₀‖ ^ p + ∑ j, ‖y j‖ ^ p = 1 := by
    have h := hmass (x i₀) 1 zero_le_one
    rw [hxeq, hx, Real.one_rpow, one_mul] at h
    exact h.symm
  have hw : pairingN p T x = T i₀ i₀ * ((‖x i₀‖ ^ p : ℝ) : ℂ) + (T *ᵥ y) i₀ * dualC p (x i₀)
      + pairingN p T y := by
    have h := hpair (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [h]; simp
  have hdeg : ∑ j, ‖y j‖ ^ p = 0 → (T *ᵥ y) i₀ = 0 ∧ pairingN p T y = 0 := by
    intro h0
    have hy' := eq_zero_of_mass_eq_zero hp0 h0
    rw [hy']
    exact ⟨by simp, by simp [pairingN]⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p = 1 →
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + (β : ℂ) * (T *ᵥ y) i₀ * dualC p α
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y ∈ spatialRangeN p T :=
    fun α β hβ h1 => ⟨vec α β, by rw [hmass α β hβ, h1], (hpair α β hβ).symm⟩
  rw [hw]
  exact rowHub_slice hp (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (y j)) p)
    hxm hdeg hW

/-- **Sinks on `ℓ_p^n`.** If row `i₀` of `T` vanishes off the diagonal (`(T x)_{i₀} = T i₀ i₀ x_{i₀}`),
then `W(T)` is star-shaped with respect to `T i₀ i₀`; the complementary block of `T` is arbitrary. -/
theorem starConvex_spatialRangeN_of_isSink {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : IsSink T i₀) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) := by
  have hp0 : 0 < p := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, rfl⟩
  set y : ι → ℂ := fun j => if j = i₀ then 0 else x j with hydef
  have hy0 : y i₀ = 0 := by simp [hydef]
  let vec : ℂ → ℝ → ι → ℂ := fun α β j => if j = i₀ then α else (β : ℂ) * y j
  have hxeq : vec (x i₀) 1 = x := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [vec]
    · simp [vec, hydef, hj]
  have hTy : (T *ᵥ y) i₀ = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i₀
    · rw [hk, hy0, mul_zero]
    · rw [hT k hk, zero_mul]
  set B : ℂ := ∑ j, T j i₀ * starRingEnd ℂ (y j) * ((‖y j‖ ^ (p - 2) : ℝ) : ℂ) with hB
  have hpair : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → pairingN p T (vec α β) =
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y := by
    intro α β hβ
    have hTi : (T *ᵥ vec α β) i₀ = α * T i₀ i₀ := by
      rw [mulVec_slice T i₀ α β hy0, hTy]; ring
    have hTj : ∀ j, j ≠ i₀ → (T *ᵥ vec α β) j = α * T j i₀ + (β : ℂ) * (T *ᵥ y) j := by
      intro j _
      rw [mulVec_slice T i₀ α β hy0]; ring
    unfold pairingN
    rw [Finset.sum_congr rfl (fun j _ => colTerm hp hβ (b := fun j => T j i₀) (fun _ => rfl) hy0
      hTi hTj j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum, hB]
  have hmass : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      ∑ j, ‖vec α β j‖ ^ p = ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p :=
    fun α β hβ => mass_slice hp0 hy0 α hβ
  have hxm : ‖x i₀‖ ^ p + ∑ j, ‖y j‖ ^ p = 1 := by
    have h := hmass (x i₀) 1 zero_le_one
    rw [hxeq, hx, Real.one_rpow, one_mul] at h
    exact h.symm
  have hw : pairingN p T x = T i₀ i₀ * ((‖x i₀‖ ^ p : ℝ) : ℂ) + x i₀ * B + pairingN p T y := by
    have h := hpair (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [h]; simp
  have hdeg : ∑ j, ‖y j‖ ^ p = 0 → B = 0 ∧ pairingN p T y = 0 := by
    intro h0
    have hy' := eq_zero_of_mass_eq_zero hp0 h0
    rw [hB, hy']
    exact ⟨by simp, by simp [pairingN]⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p + β ^ p * ∑ j, ‖y j‖ ^ p = 1 →
      T i₀ i₀ * ((‖α‖ ^ p : ℝ) : ℂ) + α * ((β ^ (p - 1) : ℝ) : ℂ) * B
        + ((β ^ p : ℝ) : ℂ) * pairingN p T y ∈ spatialRangeN p T :=
    fun α β hβ h1 => ⟨vec α β, by rw [hmass α β hβ, h1], (hpair α β hβ).symm⟩
  rw [hw]
  exact colHub_slice hp (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg (y j)) p)
    hxm hdeg hW

/-- Source or sink: `W(T)` is star-shaped with respect to `T i₀ i₀`. -/
theorem starConvex_spatialRangeN_of_isSource_or_isSink {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    {i₀ : ι} (hT : IsSource T i₀ ∨ IsSink T i₀) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) :=
  hT.elim (starConvex_spatialRangeN_of_isSource hp) (starConvex_spatialRangeN_of_isSink hp)

/-- **Acyclic support, minimal rank.** If the support digraph has a strict rank function `r`
(`T j k ≠ 0`, `j ≠ k` ⇒ `r j < r k`; e.g. any orientation of a forest, any out-arborescence with
`r` = depth), then `W(T)` is star-shaped with respect to `T i₀ i₀` for every `i₀` of minimal
rank. -/
theorem starConvex_spatialRangeN_of_rank_min {α : Type} [Preorder α] {p : ℝ} (hp : 1 < p)
    {T : Matrix ι ι ℂ} {r : ι → α} (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) {i₀ : ι}
    (hmin : ∀ j, r i₀ ≤ r j) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSource hp (isSource_of_rank_min hr hmin)

/-- **Acyclic support, maximal rank** (e.g. the leaves of an out-arborescence). -/
theorem starConvex_spatialRangeN_of_rank_max {α : Type} [Preorder α] {p : ℝ} (hp : 1 < p)
    {T : Matrix ι ι ℂ} {r : ι → α} (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) {i₀ : ι}
    (hmax : ∀ j, r j ≤ r i₀) : StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSink hp (isSink_of_rank_max hr hmax)

/-- **Acyclic support on `ℓ_p^n`.** A nonempty finite support digraph with a strict rank function
has a star-centre among the diagonal entries (indeed a source and a sink). -/
theorem exists_diag_starConvex_spatialRangeN_of_rank [Nonempty ι] {α : Type} [LinearOrder α]
    {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {r : ι → α}
    (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) :
    (∃ i₀, IsSource T i₀ ∧ StarConvex ℝ (T i₀ i₀) (spatialRangeN p T)) ∧
      ∃ i₁, IsSink T i₁ ∧ StarConvex ℝ (T i₁ i₁) (spatialRangeN p T) := by
  obtain ⟨i₀, -, h₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨i₁, -, h₁⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hs := isSource_of_rank_min hr (fun j => h₀ j (Finset.mem_univ j))
  have ht := isSink_of_rank_max hr (fun j => h₁ j (Finset.mem_univ j))
  exact ⟨⟨i₀, hs, starConvex_spatialRangeN_of_isSource hp hs⟩,
    ⟨i₁, ht, starConvex_spatialRangeN_of_isSink hp ht⟩⟩

/-- **Upper triangular matrices, least index.** -/
theorem starConvex_spatialRangeN_of_upperTriangular_bot [LinearOrder ι] {p : ℝ} (hp : 1 < p)
    {T : Matrix ι ι ℂ} (hT : T.BlockTriangular id) {i₀ : ι} (hmin : ∀ j, i₀ ≤ j) :
    StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSource hp (isSource_of_blockTriangular_bot hT hmin)

/-- **Upper triangular matrices, greatest index.** -/
theorem starConvex_spatialRangeN_of_upperTriangular_top [LinearOrder ι] {p : ℝ} (hp : 1 < p)
    {T : Matrix ι ι ℂ} (hT : T.BlockTriangular id) {i₀ : ι} (hmax : ∀ j, j ≤ i₀) :
    StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSink hp (isSink_of_blockTriangular_top hT hmax)

/-- Upper triangular `(n+1) × (n+1)` matrices: star-shaped with respect to `T 0 0`. -/
theorem starConvex_spatialRangeN_upperTriangular_fin_zero {n : ℕ} {p : ℝ} (hp : 1 < p)
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.BlockTriangular id) :
    StarConvex ℝ (T 0 0) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_upperTriangular_bot hp hT (fun j => Fin.zero_le j)

/-- Upper triangular `(n+1) × (n+1)` matrices: star-shaped with respect to `T n n`. -/
theorem starConvex_spatialRangeN_upperTriangular_fin_last {n : ℕ} {p : ℝ} (hp : 1 < p)
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hT : T.BlockTriangular id) :
    StarConvex ℝ (T (Fin.last n) (Fin.last n)) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_upperTriangular_top hp hT (fun j => Fin.le_last j)

/-- **Row hub plus column hub.** If every off-diagonal entry lies in row `i₀` or in column
`i₁ ≠ i₀`, then `W(T)` is star-shaped with respect to `T i₀ i₀` and with respect to `T i₁ i₁`. -/
theorem starConvex_spatialRangeN_of_row_col_hubs {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) (hT : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ k = i₁) :
    StarConvex ℝ (T i₀ i₀) (spatialRangeN p T) ∧ StarConvex ℝ (T i₁ i₁) (spatialRangeN p T) :=
  ⟨starConvex_spatialRangeN_of_isSource hp (isSource_of_row_col_hubs h01 hT),
    starConvex_spatialRangeN_of_isSink hp (isSink_of_row_col_hubs h01 hT)⟩

/-- **Two row hubs.** If every off-diagonal entry lies in row `i₀` or row `i₁`, then `W(T)` is
star-shaped with respect to `T j j` for every `j ∉ {i₀, i₁}` (so as soon as `n ≥ 3`). -/
theorem starConvex_spatialRangeN_of_two_rowHubs {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    {i₀ i₁ j : ι} (hT : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ j = i₁) (hj₀ : j ≠ i₀)
    (hj₁ : j ≠ i₁) : StarConvex ℝ (T j j) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSink hp (isSink_of_two_rowHubs hT hj₀ hj₁)

/-- **Two column hubs.** Centres `T j j`, `j ∉ {i₀, i₁}`. -/
theorem starConvex_spatialRangeN_of_two_colHubs {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    {i₀ i₁ j : ι} (hT : ∀ j k, j ≠ k → T j k ≠ 0 → k = i₀ ∨ k = i₁) (hj₀ : j ≠ i₀)
    (hj₁ : j ≠ i₁) : StarConvex ℝ (T j j) (spatialRangeN p T) :=
  starConvex_spatialRangeN_of_isSource hp (isSource_of_two_colHubs hT hj₀ hj₁)

end Finite

/-! ### Oriented forests: `W_p(T)` is convex -/

section Forest

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The standard simplex `Δ = {t : tⱼ ≥ 0, ∑ tⱼ = 1}`. -/
def simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1}

omit [DecidableEq ι] in
lemma convex_simplex : Convex ℝ (simplex ι) := by
  rintro t ⟨h0, h1⟩ s ⟨g0, g1⟩ μ ν hμ hν hμν
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hμ (h0 j)) (mul_nonneg hν (g0 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, g1, mul_one, hμν]

lemma single_mem_simplex (i : ι) : (Pi.single i 1 : ι → ℝ) ∈ simplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Centre path `c(t) = ∑ⱼ tⱼ Tⱼⱼ`. -/
def diagMean (T : Matrix ι ι ℂ) (t : ι → ℝ) : ℂ := ∑ j, (t j : ℂ) * T j j

/-- Radius `R(t) = ∑_{j ≠ k} |Tⱼₖ| tⱼ^{1/q} tₖ^{1/p}`. -/
def offRadius (p : ℝ) (T : Matrix ι ι ℂ) (t : ι → ℝ) : ℝ :=
  ∑ j, ∑ k, if j = k then 0 else ‖T j k‖ * (t j ^ (1 - 1 / p) * t k ^ (1 / p))

/-- The disk hull `K_p(T) = {z : ∃ t ∈ Δ, |z - c(t)| ≤ R(t)}`. -/
def diskHull (p : ℝ) (T : Matrix ι ι ℂ) : Set ℂ :=
  {z | ∃ t ∈ simplex ι, ‖z - diagMean T t‖ ≤ offRadius p T t}

/-- `T` is *phase-alignable* if for every unimodular `ω` there are unimodular `uⱼ` with
`Tⱼₖ uₖ ūⱼ = |Tⱼₖ| ω` for all `j ≠ k`, i.e. all off-diagonal terms of the pairing can be given a
common argument. -/
def PhaseAligned (T : Matrix ι ι ℂ) : Prop :=
  ∀ ω : ℂ, ‖ω‖ = 1 → ∃ u : ι → ℂ, (∀ j, ‖u j‖ = 1) ∧
    ∀ j k, j ≠ k → T j k * u k * starRingEnd ℂ (u j) = ((‖T j k‖ : ℝ) : ℂ) * ω

omit [Fintype ι] [DecidableEq ι] in
lemma mul_conj_phase (z : ℂ) : z * starRingEnd ℂ (phase z) = ((‖z‖ : ℝ) : ℂ) := by
  nth_rewrite 1 [← norm_mul_phase z]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma mul_conj_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : u * starRingEnd ℂ u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

/-- The pairing splits into the diagonal part and the off-diagonal part. -/
lemma pairingN_eq_diag_add_off {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) (x : ι → ℂ) :
    pairingN p T x = (∑ j, ((‖x j‖ ^ p : ℝ) : ℂ) * T j j)
      + ∑ j, ∑ k, if j = k then 0 else T j k * x k * dualC p (x j) := by
  unfold pairingN
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (T *ᵥ x) j * starRingEnd ℂ (x j) * ((‖x j‖ ^ (p - 2) : ℝ) : ℂ)
      = ∑ k, T j k * x k * dualC p (x j) := by
    simp only [Matrix.mulVec, dotProduct, dualC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ k, T j k * x k * dualC p (x j) =
      (if j = k then ((‖x j‖ ^ p : ℝ) : ℂ) * T j j else 0)
        + (if j = k then 0 else T j k * x k * dualC p (x j)) := by
    intro k
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos rfl, add_zero, mul_assoc, mul_dualC hp, mul_comm]
    · simp only [if_neg hjk, zero_add]
  rw [h1, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma norm_dualC {p : ℝ} (hp : 1 < p) (z : ℂ) : ‖dualC p z‖ = ‖z‖ ^ (p - 1) := by
  unfold dualC
  rw [norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    rpow_mul_self_sub_two hp (norm_nonneg _)]

/-- **Upper bound (any `T`).** Every point of `W(T)` lies in the disk hull. -/
theorem spatialRangeN_subset_diskHull {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) :
    spatialRangeN p T ⊆ diskHull p T := by
  have hp0 : 0 < p := by linarith
  rintro z ⟨x, hx, rfl⟩
  refine ⟨fun j => ‖x j‖ ^ p, ⟨fun j => Real.rpow_nonneg (norm_nonneg _) _, hx⟩, ?_⟩
  rw [pairingN_eq_diag_add_off hp0]
  unfold diagMean offRadius
  simp only [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs with hjk
  · simp
  · rw [norm_mul, norm_mul, norm_dualC hp, rpow_pow_conj hp0 (norm_nonneg _),
      rpow_pow_inv hp0 (norm_nonneg _)]
    nlinarith [norm_nonneg (T j k), norm_nonneg (x k),
      Real.rpow_nonneg (norm_nonneg (x j)) (p - 1)]

/-- **Realisation.** For a phase-alignable `T`, every point `c(t) + R(t) ω` (`t ∈ Δ`, `|ω| = 1`)
is attained by `xⱼ = tⱼ^{1/p} uⱼ`. -/
theorem mem_spatialRangeN_of_aligned {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {t : ι → ℝ}
    (ht : t ∈ simplex ι) {ω : ℂ} {u : ι → ℂ} (hu : ∀ j, ‖u j‖ = 1)
    (hal : ∀ j k, j ≠ k → T j k * u k * starRingEnd ℂ (u j) = ((‖T j k‖ : ℝ) : ℂ) * ω) :
    diagMean T t + (offRadius p T t : ℂ) * ω ∈ spatialRangeN p T := by
  have hp0 : 0 < p := by linarith
  set x : ι → ℂ := fun j => ((t j ^ (1 / p) : ℝ) : ℂ) * u j with hxdef
  have hnx : ∀ j, ‖x j‖ = t j ^ (1 / p) := by
    intro j
    rw [hxdef, norm_mul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (ht.1 j) _)]
  have hnxp : ∀ j, ‖x j‖ ^ p = t j := by
    intro j; rw [hnx, rpow_rpow_inv' hp0 (ht.1 j)]
  refine ⟨x, by simp only [hnxp]; exact ht.2, ?_⟩
  rw [pairingN_eq_diag_add_off hp0]
  unfold diagMean offRadius
  simp only [hnxp]
  congr 1
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · simp
  · have hd : dualC p (x j) = starRingEnd ℂ (u j) * ((t j ^ (1 - 1 / p) : ℝ) : ℂ) := by
      unfold dualC
      rw [hnx, hxdef, map_mul, Complex.conj_ofReal]
      have : t j ^ (1 / p) * (t j ^ (1 / p)) ^ (p - 2) = t j ^ (1 - 1 / p) := by
        rw [rpow_mul_self_sub_two hp (Real.rpow_nonneg (ht.1 j) _),
          rpow_inv_pow_sub_one hp0 (ht.1 j)]
      rw [← this]
      push_cast
      ring
    rw [hd, hxdef]
    have h := hal j k hjk
    push_cast
    linear_combination (-(((t j ^ (1 - 1 / p) : ℝ) : ℂ) * ((t k ^ (1 / p) : ℝ) : ℂ))) * h

/-- **Lower bound.** For a phase-alignable `T` the disk hull is contained in `W(T)`
(intermediate value theorem along the segment from `t` to a vertex of the simplex). -/
theorem diskHull_subset_spatialRangeN {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    (hT : PhaseAligned T) : diskHull p T ⊆ spatialRangeN p T := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have hp1 : 0 < 1 / p := by positivity
  rintro z ⟨t, ht, hz⟩
  obtain ⟨i, -⟩ : ∃ i, i ∈ (Finset.univ : Finset ι) := by
    by_contra h
    push_neg at h
    have : (Finset.univ : Finset ι) = ∅ := Finset.eq_empty_of_forall_notMem h
    have h2 := ht.2
    rw [this, Finset.sum_empty] at h2
    exact zero_ne_one h2
  set e : ι → ℝ := Pi.single i 1 with he
  have he_mem : e ∈ simplex ι := single_mem_simplex i
  set γ : ℝ → ι → ℝ := fun s => (1 - s) • t + s • e with hγ
  have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ simplex ι := by
    rintro s ⟨hs0, hs1⟩
    exact convex_simplex ht he_mem (by linarith) hs0 (by ring)
  set F : ℝ → ℝ := fun s => ‖z - diagMean T (γ s)‖ - offRadius p T (γ s) with hF
  have hγc : ∀ j, Continuous fun s => γ s j := by
    intro j
    simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hcont : ContinuousOn F (Icc 0 1) := by
    have h1 : Continuous fun s => diagMean T (γ s) := by
      unfold diagMean
      refine continuous_finsetSum _ fun j _ => ?_
      exact (Complex.continuous_ofReal.comp (hγc j)).mul continuous_const
    refine ((continuous_const.sub h1).norm.continuousOn).sub ?_
    unfold offRadius
    refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuousOn_const
    · refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · exact ((Real.continuous_rpow_const hq0.le).comp (hγc j)).continuousOn
      · exact ((Real.continuous_rpow_const hp1.le).comp (hγc k)).continuousOn
  have hF0 : F 0 ≤ 0 := by
    simp only [hF, hγ, sub_zero, one_smul, zero_smul, add_zero]
    linarith
  have hF1 : 0 ≤ F 1 := by
    have hγ1 : γ 1 = e := by simp [hγ]
    have hR : offRadius p T e = 0 := by
      unfold offRadius
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hjk
      · rfl
      · by_cases hj : j = i
        · have hk : k ≠ i := fun h => hjk (hj.trans h.symm)
          have he0 : e k = 0 := by simp [he, hk]
          rw [he0, Real.zero_rpow hp1.ne']
          simp
        · have he0 : e j = 0 := by simp [he, hj]
          rw [he0, Real.zero_rpow hq0.ne']
          simp
    simp only [hF, hγ1, hR, sub_zero]
    exact norm_nonneg _
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont ⟨hF0, hF1⟩
  have hts := hγmem s hs
  set c := diagMean T (γ s)
  set R := offRadius p T (γ s)
  have hzR : ‖z - c‖ = R := by
    have : ‖z - c‖ - R = 0 := hFs
    linarith
  set ω : ℂ := if R = 0 then 1 else (z - c) / (R : ℂ) with hω
  have hω1 : ‖ω‖ = 1 := by
    rw [hω]
    split_ifs with hR0
    · simp
    · rw [norm_div, hzR, Complex.norm_real, Real.norm_of_nonneg (hzR ▸ norm_nonneg _),
        div_self hR0]
  have hzω : z = c + (R : ℂ) * ω := by
    rw [hω]
    split_ifs with hR0
    · rw [hR0] at hzR
      rw [hR0, Complex.ofReal_zero, zero_mul, add_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzR)
    · have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0
      field_simp
      ring
  obtain ⟨u, hu, hal⟩ := hT ω hω1
  rw [hzω]
  exact mem_spatialRangeN_of_aligned hp hts hu hal

/-- For a phase-alignable `T`, `W(T)` equals the disk hull. -/
theorem spatialRangeN_eq_diskHull {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    (hT : PhaseAligned T) : spatialRangeN p T = diskHull p T :=
  (spatialRangeN_subset_diskHull hp T).antisymm (diskHull_subset_spatialRangeN hp hT)

/-- Concavity (indeed superadditivity and homogeneity) of the radius on the nonnegative orthant. -/
theorem offRadius_concave {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {t s : ι → ℝ}
    (ht : ∀ j, 0 ≤ t j) (hs : ∀ j, 0 ≤ s j) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ * offRadius p T t + ν * offRadius p T s ≤ offRadius p T (μ • t + ν • s) := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have ha1 : 1 - 1 / p < 1 := by have : 0 < 1 / p := by positivity
                                 linarith
  have hb : 1 / p = 1 - (1 - 1 / p) := by ring
  have hsplit : ∀ c u v : ℝ, 0 ≤ c → 0 ≤ u → 0 ≤ v →
      c * (u ^ (1 - 1 / p) * v ^ (1 / p)) = (c * u) ^ (1 - 1 / p) * (c * v) ^ (1 / p) := by
    intro c u v hc hu hv
    rw [Real.mul_rpow hc hu, Real.mul_rpow hc hv]
    have hc' : c = c ^ (1 - 1 / p) * c ^ (1 / p) := by
      rw [← Real.rpow_add' hc (by ring_nf; norm_num), show 1 - 1 / p + 1 / p = 1 by ring,
        Real.rpow_one]
    nth_rewrite 1 [hc']
    ring
  unfold offRadius
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with hjk
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := geom_superadd ha0 ha1 (mul_nonneg hμ (ht j)) (mul_nonneg hμ (ht k))
      (mul_nonneg hν (hs j)) (mul_nonneg hν (hs k))
    rw [← hb, ← hsplit μ _ _ hμ (ht j) (ht k), ← hsplit ν _ _ hν (hs j) (hs k)] at h
    nlinarith [norm_nonneg (T j k)]

/-- The disk hull is convex (union of disks with affine centre and concave radius). -/
theorem convex_diskHull {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) : Convex ℝ (diskHull p T) := by
  rintro z₁ ⟨t₁, ht₁, hz₁⟩ z₂ ⟨t₂, ht₂, hz₂⟩ μ ν hμ hν hμν
  refine ⟨μ • t₁ + ν • t₂, convex_simplex ht₁ ht₂ hμ hν hμν, ?_⟩
  have hc : diagMean T (μ • t₁ + ν • t₂) = μ • diagMean T t₁ + ν • diagMean T t₂ := by
    unfold diagMean
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Complex.real_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hc]
  have h1 : μ • z₁ + ν • z₂ - (μ • diagMean T t₁ + ν • diagMean T t₂)
      = μ • (z₁ - diagMean T t₁) + ν • (z₂ - diagMean T t₂) := by
    simp only [smul_sub]; abel
  rw [h1]
  calc ‖μ • (z₁ - diagMean T t₁) + ν • (z₂ - diagMean T t₂)‖
      ≤ μ * ‖z₁ - diagMean T t₁‖ + ν * ‖z₂ - diagMean T t₂‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ, Real.norm_of_nonneg hν]
    _ ≤ μ * offRadius p T t₁ + ν * offRadius p T t₂ := by gcongr
    _ ≤ _ := offRadius_concave hp T ht₁.1 ht₂.1 hμ hν

/-- **Convexity for phase-alignable matrices.** -/
theorem convex_spatialRangeN_of_aligned {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    (hT : PhaseAligned T) : Convex ℝ (spatialRangeN p T) := by
  rw [spatialRangeN_eq_diskHull hp hT]
  exact convex_diskHull hp T

omit [Fintype ι] [DecidableEq ι] in
/-- **Rooted oriented forests are phase-alignable.** Let `parent : ι → ι` and `depth : ι → ℕ`
with `depth (parent k) + 1 = depth k` for non-roots (`depth k ≠ 0`). Suppose every arc of the
support digraph joins a vertex to its parent, in one direction only: if `j ≠ k` and `T j k ≠ 0`
then either `j = parent k` or `k = parent j`, and `T k j = 0`. Then `T` is phase-alignable. -/
theorem phaseAligned_of_forest {T : Matrix ι ι ℂ} (parent : ι → ι) (depth : ι → ℕ)
    (hdepth : ∀ k, depth k ≠ 0 → depth (parent k) + 1 = depth k)
    (hsupp : ∀ j k, j ≠ k → T j k ≠ 0 →
      (depth k ≠ 0 ∧ j = parent k ∧ T k j = 0) ∨ (depth j ≠ 0 ∧ k = parent j ∧ T k j = 0)) :
    PhaseAligned T := by
  intro ω hω
  set f : ι → ℂ := fun k => if T (parent k) k ≠ 0 then ω * starRingEnd ℂ (phase (T (parent k) k))
    else starRingEnd ℂ ω * phase (T k (parent k)) with hf
  have hf1 : ∀ k, ‖f k‖ = 1 := by
    intro k
    simp only [hf]
    split_ifs <;> simp [hω, norm_phase]
  set u : ι → ℂ := fun k => ∏ m ∈ Finset.range (depth k), f (parent^[m] k) with hu
  have hu1 : ∀ k, ‖u k‖ = 1 := by
    intro k
    simp only [hu, norm_prod, hf1, Finset.prod_const_one]
  have hrec : ∀ k, depth k ≠ 0 → u k = f k * u (parent k) := by
    intro k hk
    have h := hdepth k hk
    simp only [hu]
    rw [← h, Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm]
    congr 1
  refine ⟨u, hu1, fun j k hjk => ?_⟩
  by_cases hT0 : T j k = 0
  · simp [hT0]
  rcases hsupp j k hjk hT0 with ⟨hk, rfl, -⟩ | ⟨hj, rfl, hkj⟩
  · rw [hrec k hk]
    have hfk : f k = ω * starRingEnd ℂ (phase (T (parent k) k)) := by
      simp only [hf, if_pos hT0]
    rw [hfk]
    have h1 := mul_conj_phase (T (parent k) k)
    have h2 := mul_conj_of_norm_one (hu1 (parent k))
    linear_combination (ω * (u (parent k) * starRingEnd ℂ (u (parent k)))) * h1
      + (((‖T (parent k) k‖ : ℝ) : ℂ) * ω) * h2
  · rw [hrec j hj]
    have hfj : f j = starRingEnd ℂ ω * phase (T j (parent j)) := by
      simp only [hf, hkj, ne_eq, not_true_eq_false, if_false]
    rw [hfj, map_mul, map_mul, Complex.conj_conj]
    have h1 := mul_conj_phase (T j (parent j))
    have h2 := mul_conj_of_norm_one (hu1 (parent j))
    linear_combination (ω * (u (parent j) * starRingEnd ℂ (u (parent j)))) * h1
      + (((‖T j (parent j)‖ : ℝ) : ℂ) * ω) * h2

/-- **Oriented forests: convexity.** Under the forest hypotheses of `phaseAligned_of_forest`,
`W_p(T)` is convex and equals the disk hull. This extends the convexity of `W_p(T)` for upper
triangular `2 × 2` matrices due to Mandal–Bhanja–Bag–Paul (2022, Cor. 2.6.1). For bounded
operators on `ℓ_p(ι)` compare Müller–Tomilov (arXiv:2606.22693), Theorem 3.18 (star-shapedness of
the closure of `W(T)`) and Theorem 3.20. -/
theorem convex_spatialRangeN_of_forest {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    (parent : ι → ι) (depth : ι → ℕ)
    (hdepth : ∀ k, depth k ≠ 0 → depth (parent k) + 1 = depth k)
    (hsupp : ∀ j k, j ≠ k → T j k ≠ 0 →
      (depth k ≠ 0 ∧ j = parent k ∧ T k j = 0) ∨ (depth j ≠ 0 ∧ k = parent j ∧ T k j = 0)) :
    Convex ℝ (spatialRangeN p T) :=
  convex_spatialRangeN_of_aligned hp (phaseAligned_of_forest parent depth hdepth hsupp)

/-- **Oriented forests: every diagonal entry is a star-centre.** -/
theorem starConvex_spatialRangeN_of_forest {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ}
    (parent : ι → ι) (depth : ι → ℕ)
    (hdepth : ∀ k, depth k ≠ 0 → depth (parent k) + 1 = depth k)
    (hsupp : ∀ j k, j ≠ k → T j k ≠ 0 →
      (depth k ≠ 0 ∧ j = parent k ∧ T k j = 0) ∨ (depth j ≠ 0 ∧ k = parent j ∧ T k j = 0))
    (i : ι) : StarConvex ℝ (T i i) (spatialRangeN p T) :=
  (convex_spatialRangeN_of_forest hp parent depth hdepth hsupp).starConvex
    (LpCrouzeixAndHermitianRigidity.diag_mem_spatialRangeN (by linarith) T i)

/-- **One-directional arrowheads (hubs with spokes of either orientation).** If every
off-diagonal entry lies in row or column `i₀` and `T i₀ k T k i₀ = 0` for all `k`, then `W_p(T)` is
convex. This contains the row and column hubs. -/
theorem convex_spatialRangeN_of_arrowhead {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (harrow : ∀ j k, j ≠ k → T j k ≠ 0 → j = i₀ ∨ k = i₀)
    (honeway : ∀ k, k ≠ i₀ → T i₀ k = 0 ∨ T k i₀ = 0) : Convex ℝ (spatialRangeN p T) := by
  refine convex_spatialRangeN_of_forest hp (fun _ => i₀) (fun k => if k = i₀ then 0 else 1)
    (fun k hk => by split_ifs at hk ⊢ <;> simp_all) ?_
  intro j k hjk hT
  rcases harrow j k hjk hT with rfl | rfl
  · left
    refine ⟨by simp [Ne.symm hjk], rfl, ?_⟩
    rcases honeway k (Ne.symm hjk) with h | h
    · exact absurd h hT
    · exact h
  · right
    refine ⟨by simp [hjk], rfl, ?_⟩
    rcases honeway j hjk with h | h
    · exact h
    · exact absurd h hT

/-- Row hubs on `ℓ_p^n` have convex numerical range. -/
theorem convex_spatialRangeN_of_rowHub {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → j ≠ i₀ → T j k = 0) : Convex ℝ (spatialRangeN p T) := by
  refine convex_spatialRangeN_of_arrowhead hp (i₀ := i₀) (fun j k hjk h => ?_) (fun k => ?_)
  · by_contra hc
    push_neg at hc
    exact h (hT j k hjk hc.1)
  · intro hk
    exact Or.inr (hT k i₀ hk hk)

/-- Column hubs on `ℓ_p^n` have convex numerical range. -/
theorem convex_spatialRangeN_of_colHub {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i₀ : ι}
    (hT : ∀ j k, j ≠ k → k ≠ i₀ → T j k = 0) : Convex ℝ (spatialRangeN p T) := by
  refine convex_spatialRangeN_of_arrowhead hp (i₀ := i₀) (fun j k hjk h => ?_) (fun k => ?_)
  · by_contra hc
    push_neg at hc
    exact h (hT j k hjk hc.2)
  · intro hk
    exact Or.inl (hT i₀ k (Ne.symm hk) hk)

/-- **Tridiagonal matrices with one-directional coupling.** If `T` on `ℓ_p^n` is tridiagonal and
on each edge `{k, k+1}` at most one of `T k (k+1)`, `T (k+1) k` is nonzero (e.g. upper or lower
bidiagonal, or any mixture), then `W_p(T)` is convex; in particular it is star-shaped with respect to
every diagonal entry. -/
theorem convex_spatialRangeN_of_tridiagonal_oneway {n : ℕ} {p : ℝ} (hp : 1 < p)
    {T : Matrix (Fin n) (Fin n) ℂ}
    (htri : ∀ j k : Fin n, j ≠ k → T j k ≠ 0 → j.val + 1 = k.val ∨ k.val + 1 = j.val)
    (honeway : ∀ j k : Fin n, j.val + 1 = k.val → T j k = 0 ∨ T k j = 0) :
    Convex ℝ (spatialRangeN p T) := by
  refine convex_spatialRangeN_of_forest hp (fun k => ⟨k.val - 1, by omega⟩) (fun k => k.val)
    (fun k hk => by simp only; omega) ?_
  intro j k hjk hT
  rcases htri j k hjk hT with h | h
  · left
    refine ⟨by omega, Fin.ext (by simp only; omega), ?_⟩
    rcases honeway j k h with h' | h'
    · exact absurd h' hT
    · exact h'
  · right
    refine ⟨by omega, Fin.ext (by simp only; omega), ?_⟩
    rcases honeway k j h with h' | h'
    · exact h'
    · exact absurd h' hT

end Forest

/-! ### Arbitrary index types: `ℓ_p(ι)`, e.g. `ℓ_p(ℕ)` -/

section LpSpace

open scoped ENNReal
open OperatorTheoryNotes.BipartiteAndTridiagonalStarShaped

variable {ι : Type} [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Sources on `ℓ_p(ι)`** (`1 < p < ∞`). If `T e_{i₀} = d₀ e_{i₀}` (a coordinate eigenvector),
then `W(T)` is star-shaped with respect to `d₀`; no condition on the rest of `T`. -/
theorem starConvex_lpSpatialRange_of_source (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d₀ : ℂ}
    (hsrc : ∀ j, j ≠ i₀ → T (lp.single p i₀ 1) j = 0) (hd : T (lp.single p i₀ 1) i₀ = d₀) :
    StarConvex ℝ d₀ (lpSpatialRange T) := by
  have hp0 : 0 < p.toReal := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, hxw⟩
  obtain ⟨y, hy0, hxeq, hv, hnorm⟩ := lp_slice_data hp0 x i₀
  obtain ⟨E, hE⟩ : ∃ E, HasSum (lpPairingTerm T y) E := ⟨_, (summable_lpPairingTerm hp T y).hasSum⟩
  have hsum : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      HasSum (lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y))
      (d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
        + ((β ^ p.toReal : ℝ) : ℂ) * E) := by
    intro α β hβ
    have hTi : T (α • lp.single p i₀ 1 + (β : ℂ) • y) i₀ = α * d₀ + (β : ℂ) * T y i₀ := by
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hd]
    have hTj : ∀ j, j ≠ i₀ → T (α • lp.single p i₀ 1 + (β : ℂ) • y) j = (β : ℂ) * T y j := by
      intro j hj
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hsrc j hj, mul_zero, zero_add]
    have hf : lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y) = fun j =>
        (if j = i₀ then d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
          else 0) + ((β ^ p.toReal : ℝ) : ℂ) * lpPairingTerm T y j :=
      funext fun j => rowTerm hp0 hβ (hv α β) hy0 hTi hTj j
    rw [hf]
    exact (hasSum_ite_eq i₀ _).add (hE.mul_left _)
  have hxm : ‖x i₀‖ ^ p.toReal + ‖y‖ ^ p.toReal = 1 := by
    have h := hnorm (x i₀) 1 zero_le_one
    rw [hxeq, hx] at h
    simp only [Real.one_rpow, one_mul] at h
    linarith
  have hw : w = d₀ * ((‖x i₀‖ ^ p.toReal : ℝ) : ℂ) + T y i₀ * dualC p.toReal (x i₀) + E := by
    have h := hsum (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [hxw.unique h]; simp
  have hdeg : ‖y‖ ^ p.toReal = 0 → T y i₀ = 0 ∧ E = 0 := by
    intro h0
    have hy' : y = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp h0)
    subst hy'
    refine ⟨by simp, ?_⟩
    have : lpPairingTerm T 0 = 0 := by funext j; simp [lpPairingTerm]
    rw [this] at hE
    exact hE.unique hasSum_zero
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p.toReal + β ^ p.toReal * ‖y‖ ^ p.toReal = 1 →
      d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + (β : ℂ) * T y i₀ * dualC p.toReal α
        + ((β ^ p.toReal : ℝ) : ℂ) * E ∈ lpSpatialRange T :=
    fun α β hβ h1 => ⟨_, norm_eq_one_of_rpow hp0 (norm_nonneg _) (by rw [hnorm α β hβ, h1]),
      hsum α β hβ⟩
  rw [hw]
  exact rowHub_slice hp (Real.rpow_nonneg (norm_nonneg _) _) hxm hdeg hW

/-- **Sinks on `ℓ_p(ι)`** (`1 < p < ∞`). If `(T y)_{i₀} = 0` whenever `y_{i₀} = 0` (equivalently
`(T x)_{i₀} = d₀ x_{i₀}`), and `(T e_{i₀})_{i₀} = d₀`, then `W(T)` is star-shaped with respect to
`d₀`; no condition on the rest of `T`. -/
theorem starConvex_lpSpatialRange_of_sink (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d₀ : ℂ}
    (hsink : ∀ y : lp (fun _ : ι => ℂ) p, y i₀ = 0 → T y i₀ = 0)
    (hd : T (lp.single p i₀ 1) i₀ = d₀) :
    StarConvex ℝ d₀ (lpSpatialRange T) := by
  have hp0 : 0 < p.toReal := by linarith
  apply starConvex_of_forall_mem_subset
  rintro w ⟨x, hx, hxw⟩
  obtain ⟨y, hy0, hxeq, hv, hnorm⟩ := lp_slice_data hp0 x i₀
  obtain ⟨E, hE⟩ : ∃ E, HasSum (lpPairingTerm T y) E := ⟨_, (summable_lpPairingTerm hp T y).hasSum⟩
  set P : ι → ℂ := fun j => T (lp.single p i₀ 1) j * starRingEnd ℂ (y j)
    * ((‖y j‖ ^ (p.toReal - 2) : ℝ) : ℂ) with hP
  have hpt : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y) =
      fun j => (if j = i₀ then d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) else 0)
        + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * P j
        + ((β ^ p.toReal : ℝ) : ℂ) * lpPairingTerm T y j := by
    intro α β hβ
    have hTi : T (α • lp.single p i₀ 1 + (β : ℂ) • y) i₀ = α * d₀ := by
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hd, hsink y hy0, mul_zero, add_zero]
    have hTj : ∀ j, j ≠ i₀ → T (α • lp.single p i₀ 1 + (β : ℂ) • y) j
        = α * T (lp.single p i₀ 1) j + (β : ℂ) * T y j := by
      intro j _
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    exact funext fun j => colTerm hp hβ (b := fun j => T (lp.single p i₀ 1) j) (hv α β) hy0 hTi
      hTj j
  have hPs : Summable P := by
    have h1 := summable_lpPairingTerm hp T ((1 : ℂ) • lp.single p i₀ 1 + ((1 : ℝ) : ℂ) • y)
    rw [hpt 1 1 zero_le_one] at h1
    have h2 := (h1.sub ((hasSum_ite_eq i₀ (d₀ * ((‖(1 : ℂ)‖ ^ p.toReal : ℝ) : ℂ))).summable)).sub
      (hE.summable.mul_left ((((1 : ℝ) ^ p.toReal : ℝ) : ℂ)))
    convert h2 using 1
    funext j
    simp only [norm_one, Real.one_rpow, Complex.ofReal_one, one_mul, mul_one]
    ring
  obtain ⟨B, hB⟩ : ∃ B, HasSum P B := ⟨_, hPs.hasSum⟩
  have hsum : ∀ (α : ℂ) (β : ℝ), 0 ≤ β →
      HasSum (lpPairingTerm T (α • lp.single p i₀ 1 + (β : ℂ) • y))
      (d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * B
        + ((β ^ p.toReal : ℝ) : ℂ) * E) := by
    intro α β hβ
    rw [hpt α β hβ]
    exact ((hasSum_ite_eq i₀ _).add (hB.mul_left _)).add (hE.mul_left _)
  have hxm : ‖x i₀‖ ^ p.toReal + ‖y‖ ^ p.toReal = 1 := by
    have h := hnorm (x i₀) 1 zero_le_one
    rw [hxeq, hx] at h
    simp only [Real.one_rpow, one_mul] at h
    linarith
  have hw : w = d₀ * ((‖x i₀‖ ^ p.toReal : ℝ) : ℂ) + x i₀ * B + E := by
    have h := hsum (x i₀) 1 zero_le_one
    rw [hxeq] at h
    rw [hxw.unique h]; simp
  have hdeg : ‖y‖ ^ p.toReal = 0 → B = 0 ∧ E = 0 := by
    intro h0
    have hy' : y = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp h0)
    subst hy'
    have hP0 : P = 0 := by funext j; simp [hP]
    have hT0 : lpPairingTerm T 0 = 0 := by funext j; simp [lpPairingTerm]
    rw [hP0] at hB
    rw [hT0] at hE
    exact ⟨hB.unique hasSum_zero, hE.unique hasSum_zero⟩
  have hW : ∀ (α : ℂ) (β : ℝ), 0 ≤ β → ‖α‖ ^ p.toReal + β ^ p.toReal * ‖y‖ ^ p.toReal = 1 →
      d₀ * ((‖α‖ ^ p.toReal : ℝ) : ℂ) + α * ((β ^ (p.toReal - 1) : ℝ) : ℂ) * B
        + ((β ^ p.toReal : ℝ) : ℂ) * E ∈ lpSpatialRange T :=
    fun α β hβ h1 => ⟨_, norm_eq_one_of_rpow hp0 (norm_nonneg _) (by rw [hnorm α β hβ, h1]),
      hsum α β hβ⟩
  rw [hw]
  exact colHub_slice hp (Real.rpow_nonneg (norm_nonneg _) _) hxm hdeg hW

/-- The centre `d₀ = (T e_{i₀})_{i₀}` belongs to `W(T)` on `ℓ_p(ι)`. -/
theorem center_mem_lpSpatialRange (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {i₀ : ι} {d₀ : ℂ}
    (hd : T (lp.single p i₀ 1) i₀ = d₀) : d₀ ∈ lpSpatialRange T :=
  hd ▸ single_mem_lpSpatialRange (by linarith) T i₀

/-- **Out-arborescences on `ℓ_p(ℕ)`-type spaces.** If the matrix entries `⟨T e_k⟩_j` vanish
for `j ≠ k` unless `j = parent k` and the root has no parent, the root is a source; hence `W(T)` is
star-shaped with respect to `(T e_root)_root`. Stated directly in terms of the root column. -/
theorem starConvex_lpSpatialRange_of_outTree_root (hp : 1 < p.toReal)
    {T : lp (fun _ : ι => ℂ) p →L[ℂ] lp (fun _ : ι => ℂ) p} {root : ι} (parent : ι → ι)
    (htree : ∀ j k, j ≠ k → T (lp.single p k 1) j ≠ 0 → j = parent k ∧ k ≠ root) :
    StarConvex ℝ (T (lp.single p root 1) root) (lpSpatialRange T) :=
  starConvex_lpSpatialRange_of_source hp
    (fun j hj => by
      by_contra h
      exact (htree j root hj h).2 rfl) rfl

end LpSpace

end

end OperatorTheoryNotes.TreeGraphStarShaped
