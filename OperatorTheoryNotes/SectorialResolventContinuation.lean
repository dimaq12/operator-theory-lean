import Mathlib

/-!
# Holomorphic-type continuation of a resolvent into a disc / sector

We work on a complex Banach space `E` with an unbounded operator `A : D(A) →ₗ[ℂ] E`
given by its domain `D(A) : Submodule ℂ E`.  We assume that for one real point
`μ > 0` the operator `μ + A` has a bounded two-sided inverse `R = (μ + A)⁻¹` with
range in `D(A)` and `‖R‖ ≤ M / μ`, `M ≥ 1` (structure `ResolventAtPoint`).

For `z : ℂ` with `‖z - μ‖ < μ / M` we define the continued resolvent
`R(z) := R * Ring.inverse (1 - (μ - z) • R)` (`ResolventAtPoint.contRes`) and prove:

* `Ring.inverse (1 - (μ - z) • R)` equals the Neumann series `∑ₙ ((μ - z) • R)ⁿ`
  (`neumann_eq_tsum`), and it commutes with `R` (`res_mul_neumann_comm`), so the two
  orders of composition agree (`contRes_eq_neumann_mul`);
* `R(z)` maps into `D(A)` (`contLift`, `contLift_coe`) and is a two-sided inverse of
  `z + A`: `z • R(z) x + A (R(z) x) = x` (`contRes_right_inv`) and
  `R(z) (z • y + A y) = y` for `y ∈ D(A)` (`contRes_left_inv`);
* uniqueness: any operator that is a left inverse of `z + A` on `D(A)` equals `R(z)`
  (`eq_contRes_of_left_inv`); at `z = μ` one recovers `R` (`contRes_self`);
* the disc bound `‖R(z)‖ ≤ M / (μ - M ‖z - μ‖)` (`norm_contRes_le`) and its conical
  (sectorial) form: for `0 ≤ q < 1` and `‖z - μ‖ ≤ q μ / M`,
  `‖R(z)‖ ≤ (M + q) / ((1 - q) ‖z‖)` (`norm_contRes_le_conical`).

Concrete instance on `ℓ² = lp (fun _ : ℕ => ℂ) 2`:

* the scalar estimate `μ cos θ + r ≤ ‖μ + r e^{iθ}‖` (`norm_add_sector_ge`), hence
  `‖(μ + λ)⁻¹‖ ≤ 1 / (μ cos θ)` for `λ = r e^{iθ}`, `r ≥ 0`, `|θ| < π/2`
  (`norm_inv_add_eigenvalue_le`);
* bounded diagonal multipliers `diagMul` with `‖diagMul c‖ ≤ sup ‖c k‖`
  (`norm_diagMul_le`), the diagonal operator `diagOp ev` on its maximal domain
  `diagDom ev`, and a `ResolventAtPoint` for it under the bounds
  `μ ≤ M ‖μ + ev k‖`, `‖ev k‖ ≤ M ‖μ + ev k‖` (`diagonalResolvent`);
* the instance `sectorDiagonalResolvent` for eigenvalues `(k + 1) e^{iθ}`, `|θ| < π/2`,
  with `M = 1 / cos θ`, to which all the abstract results above apply.

Not proved here: holomorphy of `z ↦ R(z)` as a map into `E →L[ℂ] E`, the resolvent
identity between different points `z`, closedness/density of the domain, and gluing
the discs into a full sector `ℂ ∖ Σ_ω` from the family of real points `μ > 0`.
-/

open Ring

namespace OperatorTheoryNotes.SectorialResolventContinuation

/-- Data of an unbounded operator `A` on a complex Banach space together with a bounded
two-sided inverse `res = (μ + A)⁻¹` at one real point `μ > 0`, with `‖res‖ ≤ M / μ`. -/
structure ResolventAtPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] where
  /-- The domain `D(A)`. -/
  dom : Submodule ℂ E
  /-- The operator `A : D(A) → E`. -/
  op : dom →ₗ[ℂ] E
  /-- The real base point `μ`. -/
  μ : ℝ
  μ_pos : 0 < μ
  /-- The resolvent constant `M`. -/
  M : ℝ
  one_le_M : 1 ≤ M
  /-- The bounded resolvent `(μ + A)⁻¹`. -/
  res : E →L[ℂ] E
  /-- The resolvent viewed as a map into the domain. -/
  lift : E →ₗ[ℂ] dom
  lift_coe : ∀ x, (lift x : E) = res x
  right_inv : ∀ x, (μ : ℂ) • res x + op (lift x) = x
  left_inv : ∀ y : dom, res ((μ : ℂ) • (y : E) + op y) = y
  norm_res_le : ‖res‖ ≤ M / μ

namespace ResolventAtPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (S : ResolventAtPoint E)

lemma M_pos : 0 < S.M := lt_of_lt_of_le one_pos S.one_le_M

/-- The perturbation `(μ - z) • R`. -/
noncomputable def perturb (z : ℂ) : E →L[ℂ] E := ((S.μ : ℂ) - z) • S.res

/-- The inverse `(1 - (μ - z) • R)⁻¹` (as `Ring.inverse`). -/
noncomputable def neumann (z : ℂ) : E →L[ℂ] E := Ring.inverse (1 - S.perturb z)

/-- The continued resolvent `R(z) = R * (1 - (μ - z) • R)⁻¹`. -/
noncomputable def contRes (z : ℂ) : E →L[ℂ] E := S.res * S.neumann z

/-- The continued resolvent as a map into the domain. -/
noncomputable def contLift (z : ℂ) : E →ₗ[ℂ] S.dom :=
  S.lift.comp (S.neumann z).toLinearMap

theorem contLift_coe (z : ℂ) (x : E) : (S.contLift z x : E) = S.contRes z x := by
  simp [contLift, contRes, S.lift_coe]

theorem contRes_apply (z : ℂ) (x : E) : S.contRes z x = S.res (S.neumann z x) := rfl

theorem norm_perturb_le (z : ℂ) : ‖S.perturb z‖ ≤ S.M / S.μ * ‖z - S.μ‖ := by
  unfold perturb
  calc ‖((S.μ : ℂ) - z) • S.res‖ ≤ ‖(S.μ : ℂ) - z‖ * ‖S.res‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖z - S.μ‖ * (S.M / S.μ) := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left S.norm_res_le (norm_nonneg _)
    _ = S.M / S.μ * ‖z - S.μ‖ := mul_comm _ _

lemma mul_dist_lt_one {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    S.M / S.μ * ‖z - S.μ‖ < 1 := by
  have hμ := S.μ_pos
  have hM := S.M_pos
  rw [lt_div_iff₀ hM] at hz
  rw [div_mul_eq_mul_div, div_lt_one hμ]
  linarith

theorem norm_perturb_lt_one {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    ‖S.perturb z‖ < 1 :=
  lt_of_le_of_lt (S.norm_perturb_le z) (S.mul_dist_lt_one hz)

theorem isUnit_one_sub_perturb {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    IsUnit (1 - S.perturb z) :=
  (Units.oneSub _ (S.norm_perturb_lt_one hz)).isUnit

/-- The inverse agrees with the Neumann series `∑ₙ ((μ - z) • R)ⁿ`. -/
theorem neumann_eq_tsum {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    S.neumann z = ∑' n : ℕ, S.perturb z ^ n :=
  (geom_series_eq_inverse _ (S.norm_perturb_lt_one hz)).symm

theorem res_mul_one_sub_perturb (z : ℂ) :
    S.res * (1 - S.perturb z) = (1 - S.perturb z) * S.res := by
  simp only [perturb, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

theorem res_mul_neumann_comm {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    S.res * S.neumann z = S.neumann z * S.res := by
  have hu := S.isUnit_one_sub_perturb hz
  set V := S.neumann z with hV
  set U := 1 - S.perturb z with hU
  have h1 : U * V = 1 := mul_inverse_cancel U hu
  have h2 : V * U = 1 := inverse_mul_cancel U hu
  have hc : S.res * U = U * S.res := S.res_mul_one_sub_perturb z
  calc S.res * V = (V * U) * S.res * V := by rw [h2, one_mul]
    _ = V * (U * S.res) * V := by rw [mul_assoc V U]
    _ = V * (S.res * U) * V := by rw [hc]
    _ = V * S.res * (U * V) := by simp only [mul_assoc]
    _ = V * S.res := by rw [h1, mul_one]

/-- Both orders of composition give the same continued resolvent. -/
theorem contRes_eq_neumann_mul {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    S.contRes z = S.neumann z * S.res :=
  S.res_mul_neumann_comm hz

/-- `R(z)` is a right inverse of `z + A`. -/
theorem contRes_right_inv {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) (x : E) :
    z • S.contRes z x + S.op (S.contLift z x) = x := by
  have hu := S.isUnit_one_sub_perturb hz
  set w := S.neumann z x with hw
  have h1 : ((1 - S.perturb z) * S.neumann z) x = x := by
    rw [neumann, mul_inverse_cancel _ hu]; rfl
  have h1' : w - ((S.μ : ℂ) - z) • S.res w = x := by
    simpa [perturb, hw] using h1
  have h2 : S.contLift z x = S.lift w := rfl
  rw [S.contRes_apply, h2]
  calc z • S.res w + S.op (S.lift w)
      = ((S.μ : ℂ) • S.res w + S.op (S.lift w)) - ((S.μ : ℂ) - z) • S.res w := by
        rw [sub_smul]; abel
    _ = x := by rw [S.right_inv w]; exact h1'

/-- `R(z)` is a left inverse of `z + A` on the domain. -/
theorem contRes_left_inv {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) (y : S.dom) :
    S.contRes z (z • (y : E) + S.op y) = y := by
  have hu := S.isUnit_one_sub_perturb hz
  have h1 : S.res (z • (y : E) + S.op y)
      = S.res ((S.μ : ℂ) • (y : E) + S.op y) - ((S.μ : ℂ) - z) • S.res y := by
    rw [← map_smul, ← map_sub, sub_smul]
    congr 1; abel
  have h2 : S.res (z • (y : E) + S.op y) = (1 - S.perturb z) (y : E) := by
    rw [h1, S.left_inv y]; simp [perturb]
  have h3 : (S.neumann z * (1 - S.perturb z)) (y : E) = y := by
    rw [neumann, inverse_mul_cancel _ hu]; rfl
  rw [S.contRes_eq_neumann_mul hz]
  show S.neumann z (S.res (z • (y : E) + S.op y)) = y
  rw [h2]
  exact h3

/-- Uniqueness: every left inverse of `z + A` on the domain is `R(z)`. -/
theorem eq_contRes_of_left_inv {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) (B : E →L[ℂ] E)
    (hB : ∀ y : S.dom, B (z • (y : E) + S.op y) = y) : B = S.contRes z := by
  ext x
  have := hB (S.contLift z x)
  rw [S.contLift_coe, S.contRes_right_inv hz] at this
  exact this

/-- At `z = μ` the continued resolvent is the original resolvent. -/
theorem contRes_self : S.contRes (S.μ : ℂ) = S.res := by
  simp [contRes, neumann, perturb]

theorem norm_neumann_le {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    ‖S.neumann z‖ ≤ (1 - ‖S.perturb z‖)⁻¹ := by
  have ht := S.norm_perturb_lt_one hz
  rw [S.neumann_eq_tsum hz]
  refine le_trans (tsum_geometric_le_of_norm_lt_one _ ht) ?_
  have : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

/-- Disc bound for the continued resolvent. -/
theorem norm_contRes_le {z : ℂ} (hz : ‖z - S.μ‖ < S.μ / S.M) :
    ‖S.contRes z‖ ≤ S.M / (S.μ - S.M * ‖z - S.μ‖) := by
  have hμ := S.μ_pos
  have hM := S.M_pos
  have ht := S.norm_perturb_le z
  have ha := S.mul_dist_lt_one hz
  have hpos : 0 < S.μ - S.M * ‖z - S.μ‖ := by
    rw [lt_div_iff₀ hM] at hz; linarith
  calc ‖S.contRes z‖ ≤ ‖S.res‖ * ‖S.neumann z‖ := norm_mul_le _ _
    _ ≤ (S.M / S.μ) * (1 - S.M / S.μ * ‖z - S.μ‖)⁻¹ := by
        apply mul_le_mul S.norm_res_le _ (norm_nonneg _) (by positivity)
        refine le_trans (S.norm_neumann_le hz) ?_
        apply inv_anti₀ (by linarith) (by linarith)
    _ = S.M / (S.μ - S.M * ‖z - S.μ‖) := by
        field_simp

/-- Conical (sectorial) form of the bound: `‖R(z)‖ ≤ (M + q) / ((1 - q) ‖z‖)`. -/
theorem norm_contRes_le_conical {q : ℝ} (hq1 : q < 1) {z : ℂ}
    (hz : ‖z - S.μ‖ ≤ q * S.μ / S.M) :
    z ≠ 0 ∧ ‖S.contRes z‖ ≤ (S.M + q) / ((1 - q) * ‖z‖) := by
  have hμ := S.μ_pos
  have hM := S.M_pos
  have hM1 := S.one_le_M
  set d := ‖z - S.μ‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hMd : S.M * d ≤ q * S.μ := by
    rw [le_div_iff₀ hM] at hz; linarith
  have hz' : d < S.μ / S.M := by
    rw [lt_div_iff₀ hM]; nlinarith
  have hzle : ‖z‖ ≤ S.μ + d := by
    have := norm_sub_norm_le z (S.μ : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at this
    linarith
  have hzge : S.μ - d ≤ ‖z‖ := by
    have := norm_sub_norm_le (S.μ : ℂ) z
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at this
    rw [norm_sub_rev] at this
    linarith
  have hdlt : d < S.μ := by nlinarith
  have hzpos : 0 < ‖z‖ := by linarith
  refine ⟨norm_pos_iff.mp hzpos, ?_⟩
  refine le_trans (S.norm_contRes_le hz') ?_
  have hpos : 0 < S.μ - S.M * d := by nlinarith
  rw [div_le_div_iff₀ hpos (by nlinarith)]
  -- `M (1 - q) ‖z‖ ≤ (M + q) (μ - M d)`
  have key1 : S.M * ‖z‖ ≤ S.M * (S.μ + d) := mul_le_mul_of_nonneg_left hzle hM.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) hd0,
    mul_nonneg (sub_nonneg.mpr hM1) hd0]

end ResolventAtPoint

/-- For real `μ, r, θ`: `μ cos θ + r ≤ ‖μ + r e^{iθ}‖`. -/
theorem norm_add_sector_ge (μ r θ : ℝ) :
    μ * Real.cos θ + r ≤ ‖(μ : ℂ) + r * Complex.exp (θ * Complex.I)‖ := by
  set e : ℂ := Complex.exp ((-θ : ℝ) * Complex.I) with he
  have hu : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod : e * ((μ : ℂ) + r * Complex.exp (θ * Complex.I)) = μ * e + r := by
    rw [mul_add, mul_left_comm, he, ← Complex.exp_add]
    have h0 : ((-θ : ℝ) : ℂ) * Complex.I + θ * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, mul_one, mul_comm]
  have hre : (e * ((μ : ℂ) + r * Complex.exp (θ * Complex.I))).re = μ * Real.cos θ + r := by
    rw [hprod, he, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.ofReal_re]
  calc μ * Real.cos θ + r = (e * ((μ : ℂ) + r * Complex.exp (θ * Complex.I))).re := hre.symm
    _ ≤ ‖e * ((μ : ℂ) + r * Complex.exp (θ * Complex.I))‖ := Complex.re_le_norm _
    _ = ‖(μ : ℂ) + r * Complex.exp (θ * Complex.I)‖ := by rw [norm_mul, hu, one_mul]

lemma cos_pos_of_abs_lt {θ : ℝ} (hθ : |θ| < Real.pi / 2) : 0 < Real.cos θ := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [neg_abs_le θ]
  · linarith [le_abs_self θ]

/-- Scalar resolvent bound for a sectorial eigenvalue `λ = r e^{iθ}`, `r ≥ 0`,
`|θ| < π/2`: `‖(μ + λ)⁻¹‖ ≤ 1 / (μ cos θ)`. -/
theorem norm_inv_add_eigenvalue_le {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r)
    (hθ : |θ| < Real.pi / 2) :
    ‖((μ : ℂ) + r * Complex.exp (θ * Complex.I))⁻¹‖ ≤ 1 / (μ * Real.cos θ) := by
  have hpos : 0 < μ * Real.cos θ := mul_pos hμ (cos_pos_of_abs_lt hθ)
  have hnorm := norm_add_sector_ge μ r θ
  rw [norm_inv, one_div]
  exact inv_anti₀ hpos (by linarith)

/-! ### Diagonal operators on `ℓ²` -/

section Diagonal

open scoped ENNReal

/-- `ℓ²(ℕ, ℂ)`. -/
local notation "L2" => lp (fun _ : ℕ => ℂ) 2

lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma memℓp_mul_of_bound (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) (x : L2) :
    Memℓp (fun k => c k * x k) 2 :=
  ((lp.memℓp x).norm.const_smul C).mono fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)

/-- Multiplication by a bounded sequence on `ℓ²`, as a linear map. -/
noncomputable def diagMulLinear (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨fun k => c k * x k, memℓp_mul_of_bound c hc x⟩
  map_add' x y := by
    refine lp.ext (funext fun k => ?_)
    show c k * (x + y : L2) k = c k * x k + c k * y k
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' a x := by
    refine lp.ext (funext fun k => ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    show c k * (a * x k) = a * (c k * x k)
    ring

lemma diagMulLinear_apply (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) (x : L2) (k : ℕ) :
    diagMulLinear c hc x k = c k * x k := rfl

lemma norm_diagMulLinear_le (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) (x : L2) :
    ‖diagMulLinear c hc x‖ ≤ C * ‖x‖ := by
  have hp := two_toReal_pos
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  apply lp.norm_le_of_tsum_le hp (mul_nonneg hC (norm_nonneg _))
  rw [Real.mul_rpow hC (norm_nonneg _), lp.norm_rpow_eq_tsum hp, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((lp.memℓp _).summable hp)
    (((lp.memℓp x).summable hp).mul_left _)
  rw [diagMulLinear_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hc k) hp.le)
    (by positivity)

/-- Multiplication by a bounded sequence `c`, `‖c k‖ ≤ C`, as a bounded operator on `ℓ²`. -/
noncomputable def diagMul (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) : L2 →L[ℂ] L2 :=
  (diagMulLinear c hc).mkContinuous C (norm_diagMulLinear_le c hc)

lemma diagMul_apply (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) (x : L2) (k : ℕ) :
    diagMul c hc x k = c k * x k := rfl

theorem norm_diagMul_le (c : ℕ → ℂ) {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) : ‖diagMul c hc‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (le_trans (norm_nonneg _) (hc 0)) _

/-- Maximal domain of the diagonal operator with eigenvalues `ev`. -/
def diagDom (ev : ℕ → ℂ) : Submodule ℂ L2 where
  carrier := {x | Memℓp (fun k => ev k * x k) 2}
  add_mem' {x y} hx hy := by
    show Memℓp (fun k => ev k * (x + y : L2) k) 2
    convert Memℓp.add hx hy using 1
    funext k
    simp [mul_add]
  zero_mem' := by
    show Memℓp (fun k => ev k * (0 : L2) k) 2
    convert zero_memℓp (E := fun _ : ℕ => ℂ) (p := 2) using 1
    funext k
    simp
  smul_mem' a x hx := by
    show Memℓp (fun k => ev k * (a • x : L2) k) 2
    convert hx.const_smul a using 1
    funext k
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The (generally unbounded) diagonal operator `x ↦ (ev k * x k)ₖ` on its maximal domain. -/
noncomputable def diagOp (ev : ℕ → ℂ) : diagDom ev →ₗ[ℂ] L2 where
  toFun y := ⟨fun k => ev k * (y : L2) k, y.2⟩
  map_add' x y := by
    refine lp.ext (funext fun k => ?_)
    show ev k * ((x + y : diagDom ev) : L2) k = ev k * (x : L2) k + ev k * (y : L2) k
    rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' a x := by
    refine lp.ext (funext fun k => ?_)
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    show ev k * (a * (x : L2) k) = a * (ev k * (x : L2) k)
    ring

lemma diagOp_apply (ev : ℕ → ℂ) (y : diagDom ev) (k : ℕ) :
    diagOp ev y k = ev k * (y : L2) k := rfl

/-- A diagonal operator on `ℓ²` whose eigenvalues satisfy the resolvent bounds
`μ ≤ M ‖μ + ev k‖` and `‖ev k‖ ≤ M ‖μ + ev k‖` gives a `ResolventAtPoint`. -/
noncomputable def diagonalResolvent (ev : ℕ → ℂ) {μ M : ℝ} (hμ : 0 < μ) (hM : 1 ≤ M)
    (h1 : ∀ k, μ ≤ M * ‖(μ : ℂ) + ev k‖) (h2 : ∀ k, ‖ev k‖ ≤ M * ‖(μ : ℂ) + ev k‖) :
    ResolventAtPoint L2 :=
  have hne : ∀ k, (μ : ℂ) + ev k ≠ 0 := fun k h => by
    have := h1 k; rw [h, norm_zero, mul_zero] at this; linarith
  have hc : ∀ k, ‖((μ : ℂ) + ev k)⁻¹‖ ≤ M / μ := fun k => by
    have hpos : 0 < ‖(μ : ℂ) + ev k‖ := norm_pos_iff.mpr (hne k)
    rw [norm_inv, le_div_iff₀ hμ, inv_mul_le_iff₀ hpos]
    linarith [h1 k]
  have hd : ∀ k, ‖ev k * ((μ : ℂ) + ev k)⁻¹‖ ≤ M := fun k => by
    have hpos : 0 < ‖(μ : ℂ) + ev k‖ := norm_pos_iff.mpr (hne k)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos]
    exact h2 k
  { dom := diagDom ev
    op := diagOp ev
    μ := μ
    μ_pos := hμ
    M := M
    one_le_M := hM
    res := diagMul (fun k => ((μ : ℂ) + ev k)⁻¹) hc
    lift := LinearMap.codRestrict (diagDom ev) (diagMul (fun k => ((μ : ℂ) + ev k)⁻¹) hc)
      (fun x => by
        show Memℓp (fun k => ev k * (((μ : ℂ) + ev k)⁻¹ * x k)) 2
        convert memℓp_mul_of_bound _ hd x using 1
        funext k
        ring)
    lift_coe := fun x => rfl
    right_inv := fun x => by
      refine lp.ext (funext fun k => ?_)
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      show (μ : ℂ) * (((μ : ℂ) + ev k)⁻¹ * x k) + ev k * (((μ : ℂ) + ev k)⁻¹ * x k) = x k
      rw [← add_mul, ← mul_assoc, mul_inv_cancel₀ (hne k), one_mul]
    left_inv := fun y => by
      refine lp.ext (funext fun k => ?_)
      show ((μ : ℂ) + ev k)⁻¹ * ((μ : ℂ) * (y : L2) k + ev k * (y : L2) k) = (y : L2) k
      rw [← add_mul, ← mul_assoc, inv_mul_cancel₀ (hne k), one_mul]
    norm_res_le := norm_diagMul_le _ hc }

/-- The sectorial diagonal operator on `ℓ²` with eigenvalues `(k + 1) e^{iθ}`, `|θ| < π/2`,
with resolvent at `μ > 0` and constant `M = 1 / cos θ`. -/
noncomputable def sectorDiagonalResolvent {θ μ : ℝ} (hθ : |θ| < Real.pi / 2) (hμ : 0 < μ) :
    ResolventAtPoint L2 :=
  have hcos := cos_pos_of_abs_lt hθ
  have hM : 1 ≤ 1 / Real.cos θ := by
    rw [le_div_iff₀ hcos, one_mul]; exact Real.cos_le_one θ
  diagonalResolvent (fun k => ((k : ℝ) + 1 : ℝ) * Complex.exp (θ * Complex.I)) hμ hM
    (fun k => by
      have := norm_add_sector_ge μ ((k : ℝ) + 1) θ
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcos]
      linarith)
    (fun k => by
      have := norm_add_sector_ge μ ((k : ℝ) + 1) θ
      have hn : ‖(((k : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = (k : ℝ) + 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hn]
      have h0 : 0 ≤ μ * Real.cos θ := (mul_pos hμ hcos).le
      have hnn : 0 ≤ ‖(μ : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ :=
        norm_nonneg _
      calc (k : ℝ) + 1 ≤ ‖(μ : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ := by
            linarith
        _ ≤ _ := le_mul_of_one_le_left hnn hM)

theorem sectorDiagonalResolvent_M {θ μ : ℝ} (hθ : |θ| < Real.pi / 2) (hμ : 0 < μ) :
    (sectorDiagonalResolvent hθ hμ).M = 1 / Real.cos θ := rfl

theorem sectorDiagonalResolvent_res_apply {θ μ : ℝ} (hθ : |θ| < Real.pi / 2) (hμ : 0 < μ)
    (x : L2) (k : ℕ) :
    (sectorDiagonalResolvent hθ hμ).res x k
      = ((μ : ℂ) + (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))⁻¹ * x k := rfl

end Diagonal

end OperatorTheoryNotes.SectorialResolventContinuation

