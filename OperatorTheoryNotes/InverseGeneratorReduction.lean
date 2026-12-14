import Mathlib

/-!
# Inverse generators: the dissipative barrier and rescaling

Let `A` generate a bounded semigroup on a Hilbert space and let `A` be invertible. The inverse
generator problem asks whether `e^{tA⁻¹}` is bounded as well. On a Hilbert space this fails in
general (Lorist–Meyries–Veraar, arXiv:2608.06272); for exponentially stable semigroups the
optimal growth of `‖e^{tA⁻¹}‖` (between `(log log t)^α` and `log t`) is not settled here
(claimed solved in jinshanmu/OpenProblemsInNLA MF-17, unrefereed; not checked by us). This module
records two elementary facts used in finite-dimensional reductions.

Machine-checked:

* `dissipative_inverse`: if `Re ⟪Bx, x⟫ ≤ 0` for all `x` and `B` is invertible, the same holds
  for `B⁻¹`.
* `norm_exp_le_one_of_dissipative`: a bounded dissipative operator generates a contraction
  semigroup, `‖e^{tB}‖ ≤ 1` for `t ≥ 0` (derivative of `‖e^{sB}x‖²`).
* `norm_exp_inv_le_of_similar_dissipative`, `norm_exp_le_of_similar_dissipative` (dissipative
  barrier): if `A = S B S⁻¹` with `B` invertible and dissipative, then both `‖e^{tA}‖` and
  `‖e^{tA⁻¹}‖` are bounded by `‖S‖ ‖S⁻¹‖` for `t ≥ 0`. Hence a sequence of matrices with
  bounded semigroups and unbounded inverse semigroups cannot be uniformly similar to dissipative
  matrices.
* `exp_smul_inverse_rescale`: rescaling `A ↦ cA` changes `e^{tA⁻¹}` into `e^{(t/c)A⁻¹}`, so the
  quantity `sup_t ‖e^{tA⁻¹}‖` is invariant and one may normalise `‖A⁻¹‖ = 1` (this is the scaling
  step of the direct-sum reduction; the direct sum itself is not formalized).
-/

namespace OperatorTheoryNotes.InverseGeneratorReduction

open NormedSpace

section Rescale

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- `(cA)⁻¹ = c⁻¹ A⁻¹`, and `e^{t (cA)⁻¹} = e^{(t/c) A⁻¹}`. -/
theorem exp_smul_inverse_rescale (A : 𝔸ˣ) {c : ℂ} (hc : c ≠ 0) (t : ℂ) :
    (c • (A : 𝔸)) * (c⁻¹ • (↑A⁻¹ : 𝔸)) = 1 ∧ (c⁻¹ • (↑A⁻¹ : 𝔸)) * (c • (A : 𝔸)) = 1 ∧
      exp (t • (c⁻¹ • (↑A⁻¹ : 𝔸))) = exp ((t / c) • (↑A⁻¹ : 𝔸)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]
  · rw [smul_smul, div_eq_mul_inv]

end Rescale

section Dissipative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `B` is dissipative: `Re ⟪Bx, x⟫ ≤ 0` for every `x`. -/
def Dissipative (B : E →L[ℂ] E) : Prop :=
  ∀ x : E, RCLike.re (inner ℂ (B x) x) ≤ 0

omit [CompleteSpace E] in
/-- The inverse of an invertible dissipative operator is dissipative. -/
theorem dissipative_inverse (B : (E →L[ℂ] E)ˣ) (h : Dissipative (B : E →L[ℂ] E)) :
    Dissipative (↑B⁻¹ : E →L[ℂ] E) := by
  intro y
  set x := (↑B⁻¹ : E →L[ℂ] E) y with hx
  have hy : y = (B : E →L[ℂ] E) x := by
    rw [hx, ← mul_apply_eq_comp, Units.mul_inv,
      one_apply_eq_self]
  have e : RCLike.re (inner ℂ x ((B : E →L[ℂ] E) x)) =
      RCLike.re (inner ℂ ((B : E →L[ℂ] E) x) x) := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [hy]
  calc _ = _ := e
    _ ≤ 0 := h x

/-- A bounded dissipative operator generates a contraction semigroup. -/
theorem norm_exp_le_one_of_dissipative (B : E →L[ℂ] E) (h : Dissipative B) {t : ℝ}
    (ht : 0 ≤ t) : ‖exp ((t : ℂ) • B)‖ ≤ 1 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hsm : ∀ s : ℝ, (s : ℂ) • B = s • B := fun s => (Complex.coe_smul s B)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  -- f(s) = ‖e^{sB}x‖² is antitone
  let g : ℝ → E := fun s => exp (s • B) x
  have hg : ∀ s, HasDerivAt g ((B * exp (s • B)) x) s := fun s => by
    have hD := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
    exact ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hD
  have hf : ∀ s, HasDerivAt (fun s => ‖g s‖ ^ 2)
      (2 * inner ℝ (g s) ((B * exp (s • B)) x)) s :=
    fun s => (hg s).norm_sq
  have hneg : ∀ s, 2 * inner ℝ (g s) ((B * exp (s • B)) x) ≤ 0 := by
    intro s
    have e1 : (B * exp (s • B)) x = B (g s) := rfl
    have e2 : inner ℝ (g s) (B (g s)) = RCLike.re (inner ℂ (g s) (B (g s))) := rfl
    have e3 : RCLike.re (inner ℂ (g s) (B (g s))) = RCLike.re (inner ℂ (B (g s)) (g s)) := by
      rw [← inner_conj_symm, RCLike.conj_re]
    rw [e1, e2, e3]
    nlinarith [h (g s)]
  have hanti := antitone_of_hasDerivAt_nonpos hf hneg
  have h0 : g 0 = x := by simp [g]
  have key : ‖g t‖ ^ 2 ≤ ‖g 0‖ ^ 2 := hanti ht
  rw [h0] at key
  have : ‖g t‖ ≤ ‖x‖ := by nlinarith [norm_nonneg (g t), norm_nonneg x]
  rw [hsm, one_mul]
  exact this

/-- Conjugation by a unit commutes with `t • ·` and `exp`. -/
theorem exp_smul_conj (S : (E →L[ℂ] E)ˣ) (X : E →L[ℂ] E) (t : ℂ) :
    exp (t • ((S : E →L[ℂ] E) * X * ↑S⁻¹)) = (S : E →L[ℂ] E) * exp (t • X) * ↑S⁻¹ := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [← exp_units_conj, mul_smul_comm, smul_mul_assoc]

/-- **Dissipative barrier (forward semigroup).** If `A = S B S⁻¹` with `B` dissipative, then
`‖e^{tA}‖ ≤ ‖S‖ ‖S⁻¹‖` for `t ≥ 0`. -/
theorem norm_exp_le_of_similar_dissipative (S : (E →L[ℂ] E)ˣ) (B : E →L[ℂ] E)
    (h : Dissipative B) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • ((S : E →L[ℂ] E) * B * ↑S⁻¹))‖ ≤ ‖(S : E →L[ℂ] E)‖ * ‖(↑S⁻¹ : E →L[ℂ] E)‖ := by
  rw [exp_smul_conj]
  calc ‖(S : E →L[ℂ] E) * exp ((t : ℂ) • B) * ↑S⁻¹‖
      ≤ ‖(S : E →L[ℂ] E)‖ * ‖exp ((t : ℂ) • B)‖ * ‖(↑S⁻¹ : E →L[ℂ] E)‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ‖(S : E →L[ℂ] E)‖ * 1 * ‖(↑S⁻¹ : E →L[ℂ] E)‖ := by
        gcongr; exact norm_exp_le_one_of_dissipative B h ht
    _ = _ := by ring

/-- **Dissipative barrier (inverse semigroup).** If `A = S B S⁻¹` with `B` invertible and
dissipative, then `A` is invertible with `A⁻¹ = S B⁻¹ S⁻¹` and
`‖e^{tA⁻¹}‖ ≤ ‖S‖ ‖S⁻¹‖` for `t ≥ 0`. -/
theorem norm_exp_inv_le_of_similar_dissipative (S B : (E →L[ℂ] E)ˣ)
    (h : Dissipative (B : E →L[ℂ] E)) {t : ℝ} (ht : 0 ≤ t) :
    ((S * B * S⁻¹)⁻¹ : (E →L[ℂ] E)ˣ) = S * B⁻¹ * S⁻¹ ∧
      ‖exp ((t : ℂ) • (((S * B * S⁻¹)⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E))‖ ≤
        ‖(S : E →L[ℂ] E)‖ * ‖(↑S⁻¹ : E →L[ℂ] E)‖ := by
  have hinv : ((S * B * S⁻¹)⁻¹ : (E →L[ℂ] E)ˣ) = S * B⁻¹ * S⁻¹ := by group
  refine ⟨hinv, ?_⟩
  rw [hinv]
  push_cast
  exact norm_exp_le_of_similar_dissipative S _ (dissipative_inverse B h) ht

end Dissipative

end OperatorTheoryNotes.InverseGeneratorReduction
