import Mathlib
import OperatorTheoryNotes.TreeGraphStarShaped

/-!
# Star-centres of `W_p(T)` at vertices on no cycle: compression and cut vertices

Let `1 < p < ∞` and let `T` act on `ℓ_p^ι` (finite `ι`). This file studies when the diagonal entry
`T i i` is a star-centre of the spatial numerical range `W(T) = {⟨T x, J x⟩ : ‖x‖_p = 1}`.

**Compression.** If `e₀, …, e_{m-1}` are vectors with pairwise disjoint supports and unit `p`-mass,
the compression `S j k = ⟨T e_k, J e_j⟩` satisfies `⟨T x, J x⟩ = ⟨S v, J v⟩` for `x = ∑ vₖ eₖ`
(`pairingN_combine`) and `W(S) ⊆ W(T)` (`spatialRangeN_compress_subset`); no structure of `T` is
used. This is the block compression (2.3) of Müller–Tomilov (arXiv:2606.22693v1, pp. 18–19).

**Reduction to `3 × 3`.** Suppose `ι = A ⊔ {i} ⊔ D` with no arc from `D` to `A ∪ {i}` and no arc from
`i` to `A` (`T` is block upper triangular with the `1 × 1` block `{i}` in the middle; for acyclic
support take `D` = descendants of `i`). For a unit vector `x` with nonzero parts on `A` and on `D`
the compression to `(x_A/‖x_A‖, e_i, x_D/‖x_D‖)` is an upper triangular `3 × 3` matrix `S` with
`S 1 1 = T i i`, `⟨T x, J x⟩ ∈ W(S) ⊆ W(T)` (`exists_upperTriangular_compression`). Hence the
star-centre question at `T i i` reduces to `3 × 3` upper triangular matrices at the middle entry.

**Cut vertices.** If moreover there is no arc from `A` to `D` (every arc meeting both sides passes
through `i`), the compression is upper bidiagonal, hence `W(S)` is convex
(`TreeGraphStarShaped.convex_spatialRangeN_of_tridiagonal_oneway`) and contains the segment from
`T i i` to `⟨T x, J x⟩`. Therefore `W(T)` is star-shaped with respect to `T i i`
(`starConvex_spatialRangeN_of_cut`). No condition is imposed on the blocks `T_AA`, `T_DD` (they may
contain cycles). This contains the source (`D = ∅`) and sink (`A = ∅`) theorems of
`TreeGraphStarShaped`. Corollary for acyclic support with a strict rank function `r`: if no arc
jumps over the level of `i` (`starConvex_spatialRangeN_of_rank_cut`).

Scope (NUMERICAL, stand `g83_acyclic_star_shaped_every_vertex.py`, not proved here): acyclic support
alone does not suffice. The transitive tournament
`S = [[-4+i, 0.7, -1.6i], [0, 0, 1.7], [0, 0, -1+4i]]` on `ℓ_10^3` (also on `ℓ_6^3`) has `W(S)` not
star-shaped about its middle diagonal entry `0`: a point of a segment `[0, w]`, `w ∈ W(S)`, lies at
distance about `0.116` from `W(S)` (dense grid over the full parametrisation with local
refinement, and a black-box solver). Adversarially optimised `3 × 3` upper triangular matrices fail
in the same way for `p = 4` and `p = 3`; since `W_p(T) = W_q(Tᵀ)`, the conjugate exponents fail as
well. By the reduction above every failure for a vertex on no cycle is already visible on a `3 × 3`
upper triangular compression, and the cut-vertex condition (no arc `A → D`) is exactly the case in
which that compression is bidiagonal.
-/

open Real Complex Set Matrix

namespace OperatorTheoryNotes.AcyclicStarShaped

open OperatorTheoryNotes.LpSpatialNumericalRange
open OperatorTheoryNotes.TreeGraphStarShaped

noncomputable section

/-! ### Compression to disjointly supported families -/

section Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dualC_mul (p : ℝ) (z w : ℂ) : dualC p (z * w) = dualC p z * dualC p w := by
  unfold dualC
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), map_mul]
  push_cast; ring

lemma dualC_zero (p : ℝ) : dualC p 0 = 0 := by simp [dualC]

lemma dualC_one (p : ℝ) : dualC p 1 = 1 := by simp [dualC]

lemma pairingN_eq_sum_dualC (p : ℝ) {κ : Type} [Fintype κ] (M : Matrix κ κ ℂ) (x : κ → ℂ) :
    pairingN p M x = ∑ l, (M *ᵥ x) l * dualC p (x l) := by
  unfold pairingN dualC
  simp only [mul_assoc]

/-- A family of vectors with pairwise disjoint supports. -/
def DisjointSupp {m : ℕ} (e : Fin m → ι → ℂ) : Prop :=
  ∀ l j k, j ≠ k → e j l = 0 ∨ e k l = 0

/-- The combination `∑ₖ vₖ eₖ`. -/
def combine {m : ℕ} (e : Fin m → ι → ℂ) (v : Fin m → ℂ) : ι → ℂ := fun l => ∑ k, v k * e k l

/-- The compression `S j k = ⟨T e_k, J e_j⟩`. -/
def compress {m : ℕ} (p : ℝ) (T : Matrix ι ι ℂ) (e : Fin m → ι → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun j k => ∑ l, (T *ᵥ e k) l * dualC p (e j l)

omit [Fintype ι] [DecidableEq ι] in
/-- Labels of supports give disjointness. -/
lemma disjointSupp_of_label {m : ℕ} {e : Fin m → ι → ℂ} (lab : ι → Fin m)
    (h : ∀ j l, e j l ≠ 0 → lab l = j) : DisjointSupp e := by
  intro l j k hjk
  by_contra hc
  push Not at hc
  exact hjk ((h j l hc.1).symm.trans (h k l hc.2))

omit [Fintype ι] [DecidableEq ι] in
lemma combine_cases {m : ℕ} {e : Fin m → ι → ℂ} (he : DisjointSupp e) (l : ι) :
    (∀ k, e k l = 0) ∨ ∃ j, ∀ k, k ≠ j → e k l = 0 := by
  by_cases h : ∃ j, e j l ≠ 0
  · obtain ⟨j, hj⟩ := h
    right
    refine ⟨j, fun k hk => ?_⟩
    rcases he l k j hk with h' | h'
    · exact h'
    · exact absurd h' hj
  · push Not at h
    exact Or.inl h

omit [Fintype ι] [DecidableEq ι] in
lemma dualC_combine (p : ℝ) {m : ℕ} {e : Fin m → ι → ℂ} (he : DisjointSupp e) (v : Fin m → ℂ)
    (l : ι) : dualC p (combine e v l) = ∑ k, dualC p (v k) * dualC p (e k l) := by
  rcases combine_cases he l with h | ⟨j, hj⟩
  · simp [combine, h, dualC_zero]
  · have h1 : combine e v l = v j * e j l := by
      unfold combine
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [hj k hk, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)]
    rw [h1, dualC_mul, Finset.sum_eq_single j (fun k _ hk => by rw [hj k hk, dualC_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h)]

omit [Fintype ι] [DecidableEq ι] in
lemma norm_rpow_combine {p : ℝ} (hp : 0 < p) {m : ℕ} {e : Fin m → ι → ℂ} (he : DisjointSupp e)
    (v : Fin m → ℂ) (l : ι) : ‖combine e v l‖ ^ p = ∑ k, ‖v k‖ ^ p * ‖e k l‖ ^ p := by
  rcases combine_cases he l with h | ⟨j, hj⟩
  · simp [combine, h, Real.zero_rpow hp.ne']
  · have h1 : combine e v l = v j * e j l := by
      unfold combine
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [hj k hk, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)]
    rw [h1, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Finset.sum_eq_single j (fun k _ hk => by rw [hj k hk, norm_zero, Real.zero_rpow hp.ne',
        mul_zero]) (fun h => absurd (Finset.mem_univ j) h)]

omit [DecidableEq ι] in
lemma mulVec_combine (T : Matrix ι ι ℂ) {m : ℕ} (e : Fin m → ι → ℂ) (v : Fin m → ℂ) (l : ι) :
    (T *ᵥ combine e v) l = ∑ k, v k * (T *ᵥ e k) l := by
  simp only [Matrix.mulVec, dotProduct, combine, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring

omit [DecidableEq ι] in
lemma triple_sum {m : ℕ} (G E : Fin m → ι → ℂ) (v dv : Fin m → ℂ) :
    ∑ l, (∑ k, v k * G k l) * (∑ j, dv j * E j l)
      = ∑ j, (∑ k, (∑ l, G k l * E j l) * v k) * dv j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] in
/-- **Compression identity.** For a disjointly supported family, `⟨T x, J x⟩ = ⟨S v, J v⟩` with
`x = ∑ vₖ eₖ` and `S = compress p T e`. -/
theorem pairingN_combine (p : ℝ) (T : Matrix ι ι ℂ) {m : ℕ} {e : Fin m → ι → ℂ}
    (he : DisjointSupp e) (v : Fin m → ℂ) :
    pairingN p T (combine e v) = pairingN p (compress p T e) v := by
  rw [pairingN_eq_sum_dualC, pairingN_eq_sum_dualC]
  simp only [mulVec_combine, dualC_combine p he]
  rw [triple_sum (fun k l => (T *ᵥ e k) l) (fun j l => dualC p (e j l)) v (fun j => dualC p (v j))]
  rfl

omit [DecidableEq ι] in
/-- Mass of a combination. -/
theorem mass_combine {p : ℝ} (hp : 0 < p) {m : ℕ} {e : Fin m → ι → ℂ} (he : DisjointSupp e)
    (v : Fin m → ℂ) :
    ∑ l, ‖combine e v l‖ ^ p = ∑ k, ‖v k‖ ^ p * ∑ l, ‖e k l‖ ^ p := by
  simp only [norm_rpow_combine hp he, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- **`W(S) ⊆ W(T)`** for the compression to a disjointly supported family of unit vectors. -/
theorem spatialRangeN_compress_subset {p : ℝ} (hp : 0 < p) (T : Matrix ι ι ℂ) {m : ℕ}
    {e : Fin m → ι → ℂ} (he : DisjointSupp e) (hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1) :
    spatialRangeN p (compress p T e) ⊆ spatialRangeN p T := by
  rintro z ⟨v, hv, rfl⟩
  refine ⟨combine e v, ?_, (pairingN_combine p T he v).symm⟩
  rw [mass_combine hp he]
  simp only [hunit, mul_one]
  exact hv

omit [DecidableEq ι] in
/-- An entry of the compression vanishes if `T` has no arc from the support of `e j` to the support
of `e k`. -/
lemma compress_eq_zero {p : ℝ} (T : Matrix ι ι ℂ) {m : ℕ} (e : Fin m → ι → ℂ) {j k : Fin m}
    (h : ∀ l n, e j l ≠ 0 → e k n ≠ 0 → T l n = 0) : compress p T e j k = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : e j l = 0
  · rw [hl, dualC_zero, mul_zero]
  · have : (T *ᵥ e k) l = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases hn : e k n = 0
      · simp [hn]
      · simp [h l n hl hn]
    rw [this, zero_mul]

/-- The compression at a coordinate vector reproduces the diagonal entry. -/
lemma compress_single_diag {p : ℝ} (T : Matrix ι ι ℂ) {m : ℕ} (e : Fin m → ι → ℂ) {j : Fin m}
    {i : ι} (hj : e j = Pi.single i 1) : compress p T e j j = T i i := by
  unfold compress
  rw [hj, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct, Pi.single_apply, dualC_one]
  · intro l _ hl
    simp [hl, dualC_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Segment from a compression.** If `x = ∑ vₖ eₖ` for a disjointly supported unit family with
`e j₀ = e_i` and the compression is tridiagonal with one-directional coupling, then the segment from
`T i i` to `⟨T x, J x⟩` lies in `W(T)`. -/
theorem segment_subset_of_compress {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) {m : ℕ}
    {e : Fin m → ι → ℂ} (he : DisjointSupp e) (hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1)
    {x : ι → ℂ} (hx : ∑ l, ‖x l‖ ^ p = 1) {v : Fin m → ℂ} (hxv : combine e v = x) {i : ι}
    {j₀ : Fin m} (hj₀ : e j₀ = Pi.single i 1)
    (htri : ∀ j k : Fin m, j ≠ k → compress p T e j k ≠ 0 → j.val + 1 = k.val ∨ k.val + 1 = j.val)
    (honeway : ∀ j k : Fin m, j.val + 1 = k.val →
      compress p T e j k = 0 ∨ compress p T e k j = 0) :
    segment ℝ (T i i) (pairingN p T x) ⊆ spatialRangeN p T := by
  have hp0 : 0 < p := by linarith
  have hconv := convex_spatialRangeN_of_tridiagonal_oneway hp htri honeway
  have hc : T i i ∈ spatialRangeN p (compress p T e) := by
    rw [← compress_single_diag T e hj₀]
    exact LpCrouzeixAndHermitianRigidity.diag_mem_spatialRangeN hp0 _ j₀
  have hv : ∑ k, ‖v k‖ ^ p = 1 := by
    have h := mass_combine hp0 he v
    simp only [hunit, mul_one, hxv, hx] at h
    exact h.symm
  have hw : pairingN p T x ∈ spatialRangeN p (compress p T e) :=
    ⟨v, hv, by rw [← hxv, pairingN_combine p T he v]⟩
  exact (hconv.segment_subset hc hw).trans (spatialRangeN_compress_subset hp0 T he hunit)

end Compression

/-! ### Small tridiagonal patterns -/

section Patterns

lemma tri_three (S : Matrix (Fin 3) (Fin 3) ℂ) (h02 : S 0 2 = 0) (h20 : S 2 0 = 0)
    (h10 : S 1 0 = 0) (h21 : S 2 1 = 0) :
    (∀ j k : Fin 3, j ≠ k → S j k ≠ 0 → j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧
      ∀ j k : Fin 3, j.val + 1 = k.val → S j k = 0 ∨ S k j = 0 := by
  refine ⟨fun j k hjk hS => ?_, fun j k hjk => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp_all
  · fin_cases j <;> fin_cases k <;> simp_all

lemma tri_two (S : Matrix (Fin 2) (Fin 2) ℂ) (h10 : S 1 0 = 0) :
    (∀ j k : Fin 2, j ≠ k → S j k ≠ 0 → j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧
      ∀ j k : Fin 2, j.val + 1 = k.val → S j k = 0 ∨ S k j = 0 := by
  refine ⟨fun j k hjk hS => ?_, fun j k hjk => ?_⟩
  · fin_cases j <;> fin_cases k <;> simp_all
  · fin_cases j <;> fin_cases k <;> simp_all

lemma tri_one (S : Matrix (Fin 1) (Fin 1) ℂ) :
    (∀ j k : Fin 1, j ≠ k → S j k ≠ 0 → j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧
      ∀ j k : Fin 1, j.val + 1 = k.val → S j k = 0 ∨ S k j = 0 := by
  refine ⟨fun j k hjk _ => absurd (Subsingleton.elim j k) hjk, fun j k hjk => ?_⟩
  fin_cases j
  fin_cases k
  simp at hjk

end Patterns

/-! ### Splitting a vector at a vertex -/

section Split

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The part of `x` on `A = ι \ (D ∪ {i})`. -/
def partA (D : Finset ι) (i : ι) (x : ι → ℂ) : ι → ℂ := fun l => if l ∈ D ∨ l = i then 0 else x l

/-- The part of `x` on `D`. -/
def partD (D : Finset ι) (x : ι → ℂ) : ι → ℂ := fun l => if l ∈ D then x l else 0

/-- `y / ‖y‖_p` (the zero vector stays zero). -/
def normed (p : ℝ) (y : ι → ℂ) : ι → ℂ :=
  fun l => (((∑ n, ‖y n‖ ^ p) ^ (-(1 / p)) : ℝ) : ℂ) * y l

omit [Fintype ι] in
lemma partA_ne_zero {D : Finset ι} {i : ι} {x : ι → ℂ} {l : ι} (h : partA D i x l ≠ 0) :
    l ∉ D ∧ l ≠ i := by
  unfold partA at h
  by_contra hc
  exact h (by simp only [show l ∈ D ∨ l = i by tauto, ite_true])

omit [Fintype ι] in
lemma partD_ne_zero {D : Finset ι} {x : ι → ℂ} {l : ι} (h : partD D x l ≠ 0) : l ∈ D := by
  unfold partD at h
  by_contra hc
  exact h (by simp [hc])

omit [DecidableEq ι] in
lemma normed_ne_zero {p : ℝ} {y : ι → ℂ} {l : ι} (h : normed p y l ≠ 0) : y l ≠ 0 := by
  intro hy
  apply h
  simp [normed, hy]

omit [Fintype ι] in
lemma single_ne_zero {i l : ι} (h : (Pi.single i (1 : ℂ) : ι → ℂ) l ≠ 0) : l = i := by
  by_contra hc
  exact h (by simp [hc])

omit [Fintype ι] in
lemma split_apply {D : Finset ι} {i : ι} (hi : i ∉ D) (x : ι → ℂ) (l : ι) :
    x l = partA D i x l + x i * (Pi.single i (1 : ℂ) : ι → ℂ) l + partD D x l := by
  unfold partA partD
  by_cases hD : l ∈ D
  · have : l ≠ i := fun h => hi (h ▸ hD)
    simp [hD, this]
  · by_cases hl : l = i
    · subst hl; simp [hD]
    · simp [hD, hl]

omit [DecidableEq ι] in
lemma mass_normed {p : ℝ} (hp : 0 < p) {y : ι → ℂ} (h : 0 < ∑ n, ‖y n‖ ^ p) :
    ∑ l, ‖normed p y l‖ ^ p = 1 := by
  set M := ∑ n, ‖y n‖ ^ p
  have hc : 0 ≤ M ^ (-(1 / p)) := Real.rpow_nonneg h.le _
  have hcp : (M ^ (-(1 / p))) ^ p = M⁻¹ := by
    rw [← Real.rpow_mul h.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
  have hterm : ∀ l, ‖normed p y l‖ ^ p = M⁻¹ * ‖y l‖ ^ p := by
    intro l
    rw [normed, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      Real.mul_rpow hc (norm_nonneg _), hcp]
  simp only [hterm, ← Finset.mul_sum]
  exact inv_mul_cancel₀ h.ne'

omit [DecidableEq ι] in
lemma scale_normed {p : ℝ} {y : ι → ℂ} (h : 0 < ∑ n, ‖y n‖ ^ p) (l : ι) :
    (((∑ n, ‖y n‖ ^ p) ^ (1 / p) : ℝ) : ℂ) * normed p y l = y l := by
  unfold normed
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero]
  simp

lemma mass_single {p : ℝ} (hp : 0 < p) (i : ι) :
    ∑ l, ‖(Pi.single i (1 : ℂ) : ι → ℂ) l‖ ^ p = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [hl, Real.zero_rpow hp.ne']
  · intro h; exact absurd (Finset.mem_univ i) h

end Split

/-! ### Vertices on no cycle -/

section Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The three-term family `(x_A / ‖x_A‖, e_i, x_D / ‖x_D‖)`. -/
def family3 (p : ℝ) (D : Finset ι) (i : ι) (x : ι → ℂ) : Fin 3 → ι → ℂ :=
  ![normed p (partA D i x), Pi.single i 1, normed p (partD D x)]

/-- Coefficients of `x` in `family3`. -/
def coeff3 (p : ℝ) (D : Finset ι) (i : ι) (x : ι → ℂ) : Fin 3 → ℂ :=
  ![(((∑ n, ‖partA D i x n‖ ^ p) ^ (1 / p) : ℝ) : ℂ), x i,
    (((∑ n, ‖partD D x n‖ ^ p) ^ (1 / p) : ℝ) : ℂ)]

lemma family3_disjoint (p : ℝ) {D : Finset ι} {i : ι} (hi : i ∉ D) (x : ι → ℂ) :
    DisjointSupp (family3 p D i x) := by
  refine disjointSupp_of_label (fun l => if l ∈ D then 2 else if l = i then 1 else 0) ?_
  intro j l hl
  fin_cases j
  · obtain ⟨h1, h2⟩ := partA_ne_zero (normed_ne_zero hl)
    simp [h1, h2]
  · have := single_ne_zero hl
    subst this
    simp [hi]
  · have := partD_ne_zero (normed_ne_zero hl)
    simp [this]

lemma family3_unit {p : ℝ} (hp : 0 < p) {D : Finset ι} {i : ι} {x : ι → ℂ}
    (ha : 0 < ∑ n, ‖partA D i x n‖ ^ p) (hb : 0 < ∑ n, ‖partD D x n‖ ^ p) (k : Fin 3) :
    ∑ l, ‖family3 p D i x k l‖ ^ p = 1 := by
  fin_cases k
  · exact mass_normed hp ha
  · exact mass_single hp i
  · exact mass_normed hp hb

lemma combine_family3 {p : ℝ} {D : Finset ι} {i : ι} (hi : i ∉ D) {x : ι → ℂ}
    (ha : 0 < ∑ n, ‖partA D i x n‖ ^ p) (hb : 0 < ∑ n, ‖partD D x n‖ ^ p) :
    combine (family3 p D i x) (coeff3 p D i x) = x := by
  funext l
  simp only [combine, Fin.sum_univ_three, family3, coeff3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [scale_normed ha, scale_normed hb]
  exact (split_apply hi x l).symm

/-- Entries of the three-term compression below the diagonal vanish when `i` lies on no cycle
through the partition `A ⊔ {i} ⊔ D`. -/
lemma compress_family3_lower {p : ℝ} {T : Matrix ι ι ℂ} {D : Finset ι} {i : ι}
    (hDi : ∀ j ∈ D, T j i = 0) (hDA : ∀ j ∈ D, ∀ k, k ∉ D → k ≠ i → T j k = 0)
    (hiA : ∀ k, k ∉ D → k ≠ i → T i k = 0) (x : ι → ℂ) :
    compress p T (family3 p D i x) 1 0 = 0 ∧ compress p T (family3 p D i x) 2 0 = 0 ∧
      compress p T (family3 p D i x) 2 1 = 0 := by
  refine ⟨compress_eq_zero T _ fun l n hl hn => ?_, compress_eq_zero T _ fun l n hl hn => ?_,
    compress_eq_zero T _ fun l n hl hn => ?_⟩
  · have hl' := single_ne_zero (by simpa [family3] using hl)
    obtain ⟨h1, h2⟩ := partA_ne_zero (normed_ne_zero (by simpa [family3] using hn))
    subst hl'
    exact hiA n h1 h2
  · have hl' := partD_ne_zero (normed_ne_zero (by simpa [family3] using hl))
    obtain ⟨h1, h2⟩ := partA_ne_zero (normed_ne_zero (by simpa [family3] using hn))
    exact hDA l hl' n h1 h2
  · have hl' := partD_ne_zero (normed_ne_zero (by simpa [family3] using hl))
    have hn' := single_ne_zero (by simpa [family3] using hn)
    subst hn'
    exact hDi l hl'

/-- The `(0, 2)` entry vanishes when there is no arc from `A` to `D`. -/
lemma compress_family3_corner {p : ℝ} {T : Matrix ι ι ℂ} {D : Finset ι} {i : ι}
    (hAD : ∀ j, j ∉ D → j ≠ i → ∀ k ∈ D, T j k = 0) (x : ι → ℂ) :
    compress p T (family3 p D i x) 0 2 = 0 := by
  refine compress_eq_zero T _ fun l n hl hn => ?_
  obtain ⟨h1, h2⟩ := partA_ne_zero (normed_ne_zero (by simpa [family3] using hl))
  have hn' := partD_ne_zero (normed_ne_zero (by simpa [family3] using hn))
  exact hAD l h1 h2 n hn'

/-- **Reduction to `3 × 3` upper triangular matrices.** Let `ι = A ⊔ {i} ⊔ D` with no arc from `D`
to `A ∪ {i}` and no arc from `i` to `A`. For a unit vector `x` with nonzero parts on `A` and on `D`
there is an upper triangular `3 × 3` matrix `S` with `S 1 1 = T i i`, `⟨T x, J x⟩ ∈ W(S)` and
`W(S) ⊆ W(T)`. -/
theorem exists_upperTriangular_compression {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i : ι}
    {D : Finset ι} (hi : i ∉ D) (hDi : ∀ j ∈ D, T j i = 0)
    (hDA : ∀ j ∈ D, ∀ k, k ∉ D → k ≠ i → T j k = 0) (hiA : ∀ k, k ∉ D → k ≠ i → T i k = 0)
    {x : ι → ℂ} (hx : ∑ l, ‖x l‖ ^ p = 1) (ha : 0 < ∑ n, ‖partA D i x n‖ ^ p)
    (hb : 0 < ∑ n, ‖partD D x n‖ ^ p) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.BlockTriangular id ∧ S 1 1 = T i i ∧
      pairingN p T x ∈ spatialRangeN p S ∧ spatialRangeN p S ⊆ spatialRangeN p T := by
  have hp0 : 0 < p := by linarith
  have he := family3_disjoint p hi x
  have hunit := family3_unit hp0 ha hb
  have hxv := combine_family3 hi ha hb
  obtain ⟨h10, h20, h21⟩ := compress_family3_lower (p := p) hDi hDA hiA x
  refine ⟨compress p T (family3 p D i x), ?_, compress_single_diag T _ (by simp [family3]), ?_,
    spatialRangeN_compress_subset hp0 T he hunit⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [Fin.lt_def]
  · have hv : ∑ k, ‖coeff3 p D i x k‖ ^ p = 1 := by
      have h := mass_combine hp0 he (coeff3 p D i x)
      simp only [hunit, mul_one, hxv, hx] at h
      exact h.symm
    exact ⟨_, hv, by rw [← pairingN_combine p T he, hxv]⟩

/-- Degenerate splittings: if `x` vanishes on `A` or on `D`, a one- or two-term compression is
upper triangular, so the segment from `T i i` to `⟨T x, J x⟩` lies in `W(T)`. -/
theorem segment_subset_of_degenerate {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i : ι}
    {D : Finset ι} (hi : i ∉ D) (hDi : ∀ j ∈ D, T j i = 0)
    (hiA : ∀ k, k ∉ D → k ≠ i → T i k = 0) {x : ι → ℂ} (hx : ∑ l, ‖x l‖ ^ p = 1)
    (hdeg : ∑ n, ‖partA D i x n‖ ^ p = 0 ∨ ∑ n, ‖partD D x n‖ ^ p = 0) :
    segment ℝ (T i i) (pairingN p T x) ⊆ spatialRangeN p T := by
  have hp0 : 0 < p := by linarith
  have hsplit := split_apply hi x
  have hmb := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partD D x n)) p
  have hma := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partA D i x n)) p
  rcases hdeg with ha | hb
  · have hA0 := UnequalDiagonalStarShaped.eq_zero_of_mass_eq_zero hp0 ha
    rcases hmb.eq_or_lt with hb | hb
    · -- `x` is a multiple of `e_i`
      have hD0 := UnequalDiagonalStarShaped.eq_zero_of_mass_eq_zero hp0 hb.symm
      set e : Fin 1 → ι → ℂ := ![Pi.single i 1]
      have he : DisjointSupp e := disjointSupp_of_label (fun _ => 0) fun j _ _ => Subsingleton.elim _ _
      have hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1 := fun k => by
        fin_cases k; exact mass_single hp0 i
      have hxv : combine e ![x i] = x := by
        funext l
        have h := hsplit l
        simp only [hA0, hD0, Pi.zero_apply, zero_add, add_zero] at h
        simp [combine, e, h]
      obtain ⟨htri, honeway⟩ := tri_one (compress p T e)
      exact segment_subset_of_compress hp T he hunit hx hxv (j₀ := 0) rfl htri honeway
    · set e : Fin 2 → ι → ℂ := ![Pi.single i 1, normed p (partD D x)]
      have he : DisjointSupp e := by
        refine disjointSupp_of_label (fun l => if l ∈ D then 1 else 0) fun j l hl => ?_
        fin_cases j
        · have := single_ne_zero (by simpa [e] using hl)
          subst this; simp [hi]
        · have := partD_ne_zero (normed_ne_zero (by simpa [e] using hl))
          simp [this]
      have hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1 := fun k => by
        fin_cases k
        · exact mass_single hp0 i
        · exact mass_normed hp0 hb
      have hxv : combine e ![x i, (((∑ n, ‖partD D x n‖ ^ p) ^ (1 / p) : ℝ) : ℂ)] = x := by
        funext l
        have h := hsplit l
        simp only [hA0, Pi.zero_apply, zero_add] at h
        simp only [combine, Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [scale_normed hb]
        exact h.symm
      have h10 : compress p T e 1 0 = 0 := compress_eq_zero T _ fun l n hl hn => by
        have hl' := partD_ne_zero (normed_ne_zero (by simpa [e] using hl))
        have hn' := single_ne_zero (by simpa [e] using hn)
        subst hn'
        exact hDi l hl'
      obtain ⟨htri, honeway⟩ := tri_two _ h10
      exact segment_subset_of_compress hp T he hunit hx hxv (j₀ := 0) rfl htri honeway
  · have hD0 := UnequalDiagonalStarShaped.eq_zero_of_mass_eq_zero hp0 hb
    rcases hma.eq_or_lt with ha | ha
    · have hA0 := UnequalDiagonalStarShaped.eq_zero_of_mass_eq_zero hp0 ha.symm
      set e : Fin 1 → ι → ℂ := ![Pi.single i 1]
      have he : DisjointSupp e := disjointSupp_of_label (fun _ => 0) fun j _ _ => Subsingleton.elim _ _
      have hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1 := fun k => by
        fin_cases k; exact mass_single hp0 i
      have hxv : combine e ![x i] = x := by
        funext l
        have h := hsplit l
        simp only [hA0, hD0, Pi.zero_apply, zero_add, add_zero] at h
        simp [combine, e, h]
      obtain ⟨htri, honeway⟩ := tri_one (compress p T e)
      exact segment_subset_of_compress hp T he hunit hx hxv (j₀ := 0) rfl htri honeway
    · set e : Fin 2 → ι → ℂ := ![normed p (partA D i x), Pi.single i 1]
      have he : DisjointSupp e := by
        refine disjointSupp_of_label (fun l => if l = i then 1 else 0) fun j l hl => ?_
        fin_cases j
        · obtain ⟨-, h2⟩ := partA_ne_zero (normed_ne_zero (by simpa [e] using hl))
          simp [h2]
        · have := single_ne_zero (by simpa [e] using hl)
          simp [this]
      have hunit : ∀ k, ∑ l, ‖e k l‖ ^ p = 1 := fun k => by
        fin_cases k
        · exact mass_normed hp0 ha
        · exact mass_single hp0 i
      have hxv : combine e ![(((∑ n, ‖partA D i x n‖ ^ p) ^ (1 / p) : ℝ) : ℂ), x i] = x := by
        funext l
        have h := hsplit l
        simp only [hD0, Pi.zero_apply, add_zero] at h
        simp only [combine, Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [scale_normed ha]
        exact h.symm
      have h10 : compress p T e 1 0 = 0 := compress_eq_zero T _ fun l n hl hn => by
        have hl' := single_ne_zero (by simpa [e] using hl)
        obtain ⟨h1, h2⟩ := partA_ne_zero (normed_ne_zero (by simpa [e] using hn))
        subst hl'
        exact hiA n h1 h2
      obtain ⟨htri, honeway⟩ := tri_two _ h10
      exact segment_subset_of_compress hp T he hunit hx hxv (j₀ := 1) rfl htri honeway

/-- **Cut vertices are star-centres.** Let `1 < p` and `ι = A ⊔ {i} ⊔ D` (`A = ι \ (D ∪ {i})`) such
that every arc of the support digraph of `T` lies inside `A`, inside `D`, goes from `A` to `i`, or
from `i` to `D`. Then `W_p(T)` is star-shaped with respect to `T i i`. The blocks `T_AA`, `T_DD` are
arbitrary. -/
theorem starConvex_spatialRangeN_of_cut {p : ℝ} (hp : 1 < p) {T : Matrix ι ι ℂ} {i : ι}
    {D : Finset ι} (hi : i ∉ D) (hDi : ∀ j ∈ D, T j i = 0)
    (hDA : ∀ j ∈ D, ∀ k, k ∉ D → k ≠ i → T j k = 0) (hiA : ∀ k, k ∉ D → k ≠ i → T i k = 0)
    (hAD : ∀ j, j ∉ D → j ≠ i → ∀ k ∈ D, T j k = 0) :
    StarConvex ℝ (T i i) (spatialRangeN p T) := by
  have hp0 : 0 < p := by linarith
  rw [starConvex_iff_segment_subset]
  rintro w ⟨x, hx, rfl⟩
  have hmb := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partD D x n)) p
  have hma := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partA D i x n)) p
  rcases hma.eq_or_lt with ha | ha
  · exact segment_subset_of_degenerate hp hi hDi hiA hx (Or.inl ha.symm)
  rcases hmb.eq_or_lt with hb | hb
  · exact segment_subset_of_degenerate hp hi hDi hiA hx (Or.inr hb.symm)
  have he := family3_disjoint p hi x
  obtain ⟨h10, h20, h21⟩ := compress_family3_lower (p := p) hDi hDA hiA x
  have h02 := compress_family3_corner (p := p) (T := T) hAD x
  obtain ⟨htri, honeway⟩ := tri_three _ h02 h20 h10 h21
  exact segment_subset_of_compress hp T he (family3_unit hp0 ha hb) hx (combine_family3 hi ha hb)
    (j₀ := 1) (by simp [family3]) htri honeway

/-- **Equivalence with the `3 × 3` case.** If every upper triangular `3 × 3` matrix has `W_p` star-
shaped about its middle diagonal entry, then the same holds at every vertex `i` lying on no cycle
(block upper triangular position `A, {i}, D`), for every matrix. (The hypothesis fails for some
`p`; see the module docstring. The statement shows that `3 × 3` is the universal case.) -/
theorem starConvex_of_upperTriangular_three {p : ℝ} (hp : 1 < p)
    (H : ∀ S : Matrix (Fin 3) (Fin 3) ℂ, S.BlockTriangular id →
      StarConvex ℝ (S 1 1) (spatialRangeN p S))
    {T : Matrix ι ι ℂ} {i : ι} {D : Finset ι} (hi : i ∉ D) (hDi : ∀ j ∈ D, T j i = 0)
    (hDA : ∀ j ∈ D, ∀ k, k ∉ D → k ≠ i → T j k = 0) (hiA : ∀ k, k ∉ D → k ≠ i → T i k = 0) :
    StarConvex ℝ (T i i) (spatialRangeN p T) := by
  rw [starConvex_iff_segment_subset]
  rintro w ⟨x, hx, rfl⟩
  have hmb := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partD D x n)) p
  have hma := Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) =>
    Real.rpow_nonneg (norm_nonneg (partA D i x n)) p
  rcases hma.eq_or_lt with ha | ha
  · exact segment_subset_of_degenerate hp hi hDi hiA hx (Or.inl ha.symm)
  rcases hmb.eq_or_lt with hb | hb
  · exact segment_subset_of_degenerate hp hi hDi hiA hx (Or.inr hb.symm)
  obtain ⟨S, hS, hS11, hw, hsub⟩ := exists_upperTriangular_compression hp hi hDi hDA hiA hx ha hb
  have hstar := H S hS
  rw [hS11, starConvex_iff_segment_subset] at hstar
  exact (hstar hw).trans hsub

/-- **Rank-function form.** Let the support digraph of `T` carry a strict rank function `r`
(`T j k ≠ 0`, `j ≠ k` ⇒ `r j < r k`; i.e. the support is acyclic). If no arc avoiding `i` jumps
over the level of `i` (`r j ≤ r i < r k` with `j ≠ i` forces `T j k = 0`), then `W_p(T)` is
star-shaped with respect to `T i i`. -/
theorem starConvex_spatialRangeN_of_rank_cut {α : Type} [LinearOrder α] {p : ℝ} (hp : 1 < p)
    {T : Matrix ι ι ℂ} {r : ι → α} (hr : ∀ j k, j ≠ k → T j k ≠ 0 → r j < r k) {i : ι}
    (hcut : ∀ j k, j ≠ i → r j ≤ r i → r i < r k → T j k = 0) :
    StarConvex ℝ (T i i) (spatialRangeN p T) := by
  classical
  set D : Finset ι := Finset.univ.filter fun l => r i < r l
  have hmem : ∀ l, l ∈ D ↔ r i < r l := fun l => by simp [D]
  refine starConvex_spatialRangeN_of_cut hp (D := D) (by simp [hmem]) ?_ ?_ ?_ ?_
  · intro j hj
    by_contra h
    have hji : j ≠ i := fun h' => by subst h'; exact lt_irrefl _ ((hmem _).1 hj)
    exact lt_asymm ((hmem j).1 hj) (hr j i hji h)
  · intro j hj k hk _
    by_contra h
    have hjk : j ≠ k := fun h' => by subst h'; exact hk hj
    have := hr j k hjk h
    rw [hmem] at hj hk
    push Not at hk
    exact lt_asymm (lt_of_lt_of_le this hk) hj
  · intro k hk hki
    by_contra h
    exact hk ((hmem k).2 (hr i k (Ne.symm hki) h))
  · intro j hj hji k hk
    rw [hmem] at hj hk
    push Not at hj
    exact hcut j k hji hj hk

end Cut

end

end OperatorTheoryNotes.AcyclicStarShaped
