import Mathlib
import OperatorTheoryNotes.DimensionFreeNilpotentOrderK

/-!
# Single-eigenvalue operators: a circle criterion with `√n` growth

Let `W(T)` be the spatial numerical range. For `T = λ + N` with `N^n = 0` the module
`DimensionFreeNilpotentOrderK` gives `‖f(T)‖ ≤ C_k sup_{W(T)} |f|` with a constant growing
super-exponentially in the nilpotency order. Here we record a bound which grows only like `√n`
under a geometric hypothesis.

## Main results

* `sum_norm_sq_eval_rootOfUnity`: the discrete Parseval identity
  `∑_{l<m} |∑_{j<m} c_j ω^{lj}|² = m ∑_{j<m} |c_j|²`, `ω = e^{2πi/m}`.
* `sum_norm_hasseDeriv_mul_pow_le`: if `|f| ≤ M` on the circle `|z - λ| = r`, then the Taylor
  coefficients at `λ` satisfy `∑_{j<n} |f^{[j]}(λ)| r^j ≤ √n M`.
* `norm_aeval_le_of_sphere_subset`: if `N^n = 0`, the circle `|z - λ| = r` lies in `W(λ + N)`,
  `‖N^j‖ ≤ K r^j` for `j < n`, and `|f| ≤ M` on `W(λ + N)`, then `‖f(λ + N)‖ ≤ K √n M`.
  This holds in every complex normed space.
* `lpShift`: the forward (nilpotent) shift on `ℓ_p^{m+1}`; `lpShift_pow_succ_eq_zero`,
  `norm_lpShift_pow_le_one`.
* `sphere_subset_spatialNumericalRange_lpShift`: for `1 < p < ∞`, `c ≠ 0`, `m ≥ 1`, the circle
  `|z - λ| = |c| m/(m+1)` lies in `W(λ + c S)`.
* `norm_aeval_lpShift_le`: for every `λ, c ∈ ℂ`, every `1 < p < ∞` and every polynomial `f`,
  `‖f(λ + c S)‖ ≤ e √(m+1) sup_{W(λ + c S)} |f|` on `ℓ_p^{m+1}`.

## Context

For the cyclic shift Müller and Tomilov (arXiv:2606.22693, Prop. 4.17) prove the lower bound
`c n^{α_p}`, `α_p = |1/p - 1/2|`, for `C^W_{n,p}`; the same Rudin–Shapiro argument applies
verbatim to the nilpotent shift `S` (which also has `W(S) ⊆ 𝔻̄`). Hence on the class
`{λ + c S}` the best constant lies between `c n^{α_p}` and `e √n`; the exponents agree in the
limits `p → 1, ∞`. Interpolating the `ℓ_1`/`ℓ_∞` estimate of this module with the `ℓ_2`
estimate (Riesz–Thorin) would give `e n^{α_p}`; that step is not formalized here.

Question 4.18 itself (the general bound `C^W_{n,p} ≤ C'_p n^{α_p}`, even restricted to
single-eigenvalue operators `λ + N`) remains OPEN. For a general nilpotent `N` the constant `K`
in `norm_aeval_le_of_sphere_subset` (with `r` the radius of the largest circle around `λ`
contained in `W(T)`) can grow exponentially in `n`, so the circle criterion alone does not
yield polynomial growth.
-/

open Complex Polynomial Metric Set
open scoped Real ENNReal ComplexConjugate

namespace OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth

open OperatorTheoryNotes.BoundarySemisimplicityAndAlgebraRange
open OperatorTheoryNotes.LpAlgebraRangeAllDimComplete
open OperatorTheoryNotes.LpSpatialRangeAllDimComplete
open OperatorTheoryNotes.DimensionFreeSmoothNilpotentCrouzeix
open OperatorTheoryNotes.DimensionFreeNilpotentOrderK

/-! ### Discrete Parseval identity -/

/-- The primitive `m`-th root of unity `e^{2πi/m}`. -/
noncomputable def rootOfUnity (m : ℕ) : ℂ := exp (2 * π * I / m)

theorem norm_rootOfUnity (m : ℕ) : ‖rootOfUnity m‖ = 1 := by
  rw [rootOfUnity, Complex.norm_exp]
  have : (2 * π * I / (m : ℂ)).re = 0 := by
    rw [show (2 * π * I / (m : ℂ)) = ((2 * π / m : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [this, Real.exp_zero]

theorem conj_rootOfUnity (m : ℕ) : conj (rootOfUnity m) = (rootOfUnity m)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [Complex.mul_conj', norm_rootOfUnity]
  simp

/-- Orthogonality of the characters `l ↦ ω^{lj}`. -/
theorem sum_rootOfUnity_pow_mul_conj (m : ℕ) (hm : m ≠ 0) {j k : ℕ} (hj : j < m)
    (hk : k < m) :
    ∑ l ∈ Finset.range m, (rootOfUnity m ^ j * conj (rootOfUnity m) ^ k) ^ l
      = if j = k then (m : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (rootOfUnity m) m := Complex.isPrimitiveRoot_exp m hm
  have hω0 : rootOfUnity m ≠ 0 := by
    intro h; have := norm_rootOfUnity m; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [conj_rootOfUnity, inv_pow]
  split_ifs with hjk
  · subst hjk
    rw [mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp
  · set ζ := rootOfUnity m ^ j * (rootOfUnity m ^ k)⁻¹ with hζ
    have hζ1 : ζ ≠ 1 := by
      intro h
      have h' : rootOfUnity m ^ j = rootOfUnity m ^ k := by
        rw [hζ, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h
        exact h
      exact hjk (hprim.pow_inj hj hk h')
    have hζm : ζ ^ m = 1 := by
      rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k, pow_mul, pow_mul,
        hprim.pow_eq_one]
      simp
    rw [geom_sum_eq hζ1, hζm, sub_self, zero_div]

/-- **Discrete Parseval identity.** For `ω = e^{2πi/m}` and any coefficients `c_j`,
`∑_{l<m} |∑_{j<m} c_j ω^{lj}|² = m ∑_{j<m} |c_j|²`. -/
theorem sum_norm_sq_eval_rootOfUnity (m : ℕ) (hm : m ≠ 0) (c : ℕ → ℂ) :
    ∑ l ∈ Finset.range m, ‖∑ j ∈ Finset.range m, c j * (rootOfUnity m ^ l) ^ j‖ ^ 2
      = m * ∑ j ∈ Finset.range m, ‖c j‖ ^ 2 := by
  set ω := rootOfUnity m with hω
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  calc ∑ l ∈ Finset.range m, (∑ j ∈ Finset.range m, c j * (ω ^ l) ^ j)
          * conj (∑ j ∈ Finset.range m, c j * (ω ^ l) ^ j)
      = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
          (c j * conj (c k)) * (ω ^ j * conj ω ^ k) ^ l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [map_mul, map_pow]
        ring
    _ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
          (c j * conj (c k)) * ∑ l ∈ Finset.range m, (ω ^ j * conj ω ^ k) ^ l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range m, (c j * conj (c j)) * m := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Finset.sum_congr rfl fun k hk =>
          by rw [sum_rootOfUnity_pow_mul_conj m hm hj (Finset.mem_range.mp hk)]]
        simp [mul_ite, Finset.sum_ite_eq, Finset.mem_range.mpr hj]
    _ = (m : ℂ) * ∑ j ∈ Finset.range m, c j * conj (c j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Taylor coefficients bounded on a circle -/

/-- **`ℓ_1` bound for Taylor coefficients.** If `|f| ≤ M` on the circle `|z - λ| = r`, then
`∑_{j<n} |f^{[j]}(λ)| r^j ≤ √n M`, where `f^{[j]}` is the `j`-th Hasse derivative. -/
theorem sum_norm_hasseDeriv_mul_pow_le (f : ℂ[X]) (lam : ℂ) {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ sphere lam r, ‖f.eval z‖ ≤ M) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖(hasseDeriv j f).eval lam‖ * r ^ j ≤ √(n : ℝ) * M := by
  set g := taylor lam f with hg
  set m := max n (g.natDegree + 1) with hmdef
  have hm : m ≠ 0 := by omega
  have hnm : n ≤ m := le_max_left _ _
  have hdeg : g.natDegree < m := by omega
  set c : ℕ → ℂ := fun j => g.coeff j * (r : ℂ) ^ j with hc
  have hpt : ∀ l : ℕ,
      ‖∑ j ∈ Finset.range m, c j * (rootOfUnity m ^ l) ^ j‖ ≤ M := by
    intro l
    have he : ∑ j ∈ Finset.range m, c j * (rootOfUnity m ^ l) ^ j
        = f.eval ((r : ℂ) * rootOfUnity m ^ l + lam) := by
      rw [← taylor_eval, ← hg, eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc, mul_pow]
      ring
    rw [he]
    refine hf _ ?_
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_right, norm_mul, norm_pow, norm_rootOfUnity,
      one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpt 0)
  have hpars := sum_norm_sq_eval_rootOfUnity m hm c
  have hle : ∑ l ∈ Finset.range m, ‖∑ j ∈ Finset.range m, c j * (rootOfUnity m ^ l) ^ j‖ ^ 2
      ≤ m * M ^ 2 := by
    calc _ ≤ ∑ l ∈ Finset.range m, M ^ 2 := Finset.sum_le_sum fun l _ => by
            gcongr; exact hpt l
      _ = m * M ^ 2 := by simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsq : ∑ j ∈ Finset.range m, ‖c j‖ ^ 2 ≤ M ^ 2 := by
    rw [hpars] at hle
    exact le_of_mul_le_mul_left hle hmpos
  have hsqn : ∑ j ∈ Finset.range n, ‖c j‖ ^ 2 ≤ M ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hnm)
      fun _ _ _ => by positivity).trans hsq
  have hcj : ∀ j, ‖(hasseDeriv j f).eval lam‖ * r ^ j = ‖c j‖ := by
    intro j
    rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, hg, taylor_coeff]
  simp_rw [hcj]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
    (fun j => ‖c j‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    at hCS
  have h2 : (∑ j ∈ Finset.range n, ‖c j‖) ^ 2 ≤ (n : ℝ) * M ^ 2 :=
    hCS.trans (by gcongr)
  have h3 := Real.abs_le_sqrt h2
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM] at h3
  exact (le_abs_self _).trans h3

/-! ### The circle criterion -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Circle criterion.** Let `N^n = 0`, `r > 0`, `K ≥ 0` with `‖N^j‖ ≤ K r^j` for `j < n`, and
`|f| ≤ M` on the circle `|z - λ| = r`. Then `‖f(λ + N)‖ ≤ K √n M`. -/
theorem norm_aeval_le_of_sphere {N : E →L[ℂ] E} {n : ℕ} (hN : N ^ n = 0) (lam : ℂ)
    {r K M : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K) (hK : ∀ j < n, ‖N ^ j‖ ≤ K * r ^ j) (f : ℂ[X])
    (hf : ∀ z ∈ sphere lam r, ‖f.eval z‖ ≤ M) :
    ‖aeval (lam • (1 : E →L[ℂ] E) + N) f‖ ≤ K * √(n : ℝ) * M := by
  rw [aeval_smul_one_add_eq_sum_of_pow_eq_zero hN lam f]
  have hS := sum_norm_hasseDeriv_mul_pow_le f lam hr hf n
  calc ‖∑ i ∈ Finset.range n, (hasseDeriv i f).eval lam • N ^ i‖
      ≤ ∑ i ∈ Finset.range n, ‖(hasseDeriv i f).eval lam • N ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, K * (‖(hasseDeriv i f).eval lam‖ * r ^ i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_smul]
        calc ‖(hasseDeriv i f).eval lam‖ * ‖N ^ i‖
            ≤ ‖(hasseDeriv i f).eval lam‖ * (K * r ^ i) := by
              gcongr; exact hK i (Finset.mem_range.mp hi)
          _ = K * (‖(hasseDeriv i f).eval lam‖ * r ^ i) := by ring
    _ = K * ∑ i ∈ Finset.range n, ‖(hasseDeriv i f).eval lam‖ * r ^ i := by
        rw [Finset.mul_sum]
    _ ≤ K * (√(n : ℝ) * M) := by gcongr
    _ = K * √(n : ℝ) * M := by ring

/-- **Circle criterion, numerical range form.** If `N^n = 0`, the circle `|z - λ| = r` lies in
the spatial numerical range `W(λ + N)`, `‖N^j‖ ≤ K r^j` for `j < n`, and `|f| ≤ M` on
`W(λ + N)`, then `‖f(λ + N)‖ ≤ K √n M`. -/
theorem norm_aeval_le_of_sphere_subset {N : E →L[ℂ] E} {n : ℕ} (hN : N ^ n = 0) (lam : ℂ)
    {r K M : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K) (hK : ∀ j < n, ‖N ^ j‖ ≤ K * r ^ j)
    (hsph : sphere lam r ⊆ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N)) (f : ℂ[X])
    (hfM : ∀ z ∈ spatialNumericalRange (lam • (1 : E →L[ℂ] E) + N), ‖f.eval z‖ ≤ M) :
    ‖aeval (lam • (1 : E →L[ℂ] E) + N) f‖ ≤ K * √(n : ℝ) * M :=
  norm_aeval_le_of_sphere hN lam hr hK0 hK f fun z hz => hfM z (hsph hz)

/-! ### Points of the spatial numerical range on `ℓ_p^n` -/

theorem dualCoeff_ofReal_mul (q : ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    dualCoeff q ((t : ℂ) * z) = ((t ^ (q - 1) : ℝ) : ℂ) * dualCoeff q z := by
  by_cases hz : z = 0
  · simp [dualCoeff, hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [dualCoeff, dualCoeff, map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le hn.le]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

theorem dualCoeff_of_norm_eq_one (q : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : dualCoeff q z = conj z := by
  simp [dualCoeff, hz]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `x₀ ≠ 0` in `ℓ_p^n` the quotient `⟨T x₀, J x₀⟩ / ⟨x₀, J x₀⟩`, with
`J x₀ = (\bar x_j |x_j|^{p-2})_j`, belongs to the spatial numerical range of `T`. -/
theorem div_mem_spatialNumericalRange (hp : 1 < p.toReal) {n : ℕ}
    (T : WithLp p (Fin n → ℂ) →L[ℂ] WithLp p (Fin n → ℂ)) {x₀ : WithLp p (Fin n → ℂ)}
    (hx₀ : x₀ ≠ 0) :
    (∑ j, dualCoeff p.toReal (x₀.ofLp j) * (T x₀).ofLp j)
        / (∑ j, dualCoeff p.toReal (x₀.ofLp j) * x₀.ofLp j)
      ∈ spatialNumericalRange T := by
  have hΦ := isPolyNormingSelection_of_isNormingSelection
    (isNormingSelection_lpDualSel (n := n) hp)
  set u := unitVec x₀ with hu
  have hun : ‖u‖ = 1 := norm_unitVec hx₀
  have hmem := hΦ.apply_mem T hun
  set q := p.toReal with hq
  set t : ℝ := ‖x₀‖⁻¹ with ht
  have htpos : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hx₀)
  have hcoe : ((‖x₀‖ : ℂ))⁻¹ = (t : ℂ) := by rw [ht]; push_cast; rfl
  have hus : u = (t : ℂ) • x₀ := by rw [hu, unitVec, hcoe]
  have hΦy : ∀ y : WithLp p (Fin n → ℂ), lpDualSel p n u y
      = ((t ^ (q - 1) : ℝ) : ℂ) * ∑ j, dualCoeff q (x₀.ofLp j) * y.ofLp j := by
    intro y
    rw [lpDualSel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hus, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dualCoeff_ofReal_mul q htpos]
    ring
  have h1 : lpDualSel p n u u = 1 := hΦ.apply_self u hun
  set A0 := ∑ j, dualCoeff q (x₀.ofLp j) * x₀.ofLp j with hA0
  set A1 := ∑ j, dualCoeff q (x₀.ofLp j) * (T x₀).ofLp j with hA1
  have hΦs : ∀ w : WithLp p (Fin n → ℂ), lpDualSel p n u ((t : ℂ) • w)
      = ((t ^ (q - 1) : ℝ) : ℂ) * (t : ℂ) * ∑ j, dualCoeff q (x₀.ofLp j) * w.ofLp j := by
    intro w
    rw [map_smul, hΦy, smul_eq_mul]
    ring
  have hsA0 : ((t ^ (q - 1) : ℝ) : ℂ) * (t : ℂ) * A0 = 1 := by
    rw [← h1, hA0, ← hΦs, ← hus]
  have hTu : lpDualSel p n u (T u) = ((t ^ (q - 1) : ℝ) : ℂ) * (t : ℂ) * A1 := by
    have hT' : T u = (t : ℂ) • T x₀ := by rw [hus, map_smul]
    rw [hT', hΦs, hA1]
  have hA0ne : A0 ≠ 0 := by
    intro h; rw [h, mul_zero] at hsA0; exact zero_ne_one hsA0
  have hkey : A1 / A0 = lpDualSel p n u (T u) := by
    rw [hTu, div_eq_iff hA0ne]
    calc A1 = A1 * (((t ^ (q - 1) : ℝ) : ℂ) * (t : ℂ) * A0) := by rw [hsA0, mul_one]
      _ = _ := by ring
  rw [hkey]
  exact hmem

/-! ### The nilpotent shift on `ℓ_p^{m+1}` -/

/-- Coordinates of the forward shift: `(S x)_0 = 0`, `(S x)_i = x_{i-1}`. -/
def shiftFun (m : ℕ) (x : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
  fun i => if h : (i : ℕ) = 0 then 0 else x ⟨(i : ℕ) - 1, by omega⟩

variable (p) in
/-- The forward shift `S e_i = e_{i+1}`, `S e_m = 0`, on `ℓ_p^{m+1}`. -/
noncomputable def lpShift (m : ℕ) : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp p (shiftFun m x.ofLp)
      map_add' := fun x y => by
        ext i
        simp only [shiftFun, WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        simp only [shiftFun, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem lpShift_apply (m : ℕ) (x : WithLp p (Fin (m + 1) → ℂ)) (i : Fin (m + 1)) :
    (lpShift p m x).ofLp i = shiftFun m x.ofLp i := rfl

theorem lpShift_pow_apply (m j : ℕ) (x : WithLp p (Fin (m + 1) → ℂ)) (i : Fin (m + 1)) :
    ((lpShift p m ^ j) x).ofLp i
      = if h : j ≤ (i : ℕ) then x.ofLp ⟨(i : ℕ) - j, by omega⟩ else 0 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show (lpShift p m ^ j * lpShift p m) x = (lpShift p m ^ j) (lpShift p m x) from rfl, ih]
    by_cases h1 : j + 1 ≤ (i : ℕ)
    · rw [dite_eq_left (by omega), dite_eq_left h1, lpShift_apply, shiftFun, dite_eq_right (by simp; omega)]
      congr 2
    · rw [dite_eq_right h1]
      by_cases h2 : j ≤ (i : ℕ)
      · rw [dite_eq_left h2, lpShift_apply, shiftFun, dite_eq_left (by simp; omega)]
      · rw [dite_eq_right h2]

theorem lpShift_pow_succ_eq_zero (m : ℕ) : lpShift p m ^ (m + 1) = 0 := by
  ext x i
  rw [lpShift_pow_apply, dite_eq_right (by omega)]
  rfl

theorem norm_lpShift_apply_le (hp : 1 < p.toReal) (m : ℕ) (x : WithLp p (Fin (m + 1) → ℂ)) :
    ‖lpShift p m x‖ ≤ ‖x‖ := by
  have hp0 : 0 < p.toReal := by linarith
  rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
  have hS : ∀ i : Fin (m + 1), ‖(lpShift p m x).ofLp i‖ ^ p.toReal
      = Fin.cases (motive := fun _ => ℝ) 0 (fun k : Fin m => ‖x.ofLp k.castSucc‖ ^ p.toReal)
        i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [lpShift_apply, shiftFun, Real.zero_rpow hp0.ne']
    · rw [lpShift_apply, shiftFun, dite_eq_right (by simp)]
      simp only [Fin.cases_succ]
      congr 3
  calc ∑ i, ‖(lpShift p m x).ofLp i‖ ^ p.toReal
      = ∑ k : Fin m, ‖x.ofLp k.castSucc‖ ^ p.toReal := by
        simp_rw [hS]
        rw [Fin.sum_univ_succ]
        simp
    _ ≤ ∑ k : Fin m, ‖x.ofLp k.castSucc‖ ^ p.toReal + ‖x.ofLp (Fin.last m)‖ ^ p.toReal :=
        le_add_of_nonneg_right (by positivity)
    _ = ∑ i, ‖x.ofLp i‖ ^ p.toReal :=
        (Fin.sum_univ_castSucc (fun i => ‖x.ofLp i‖ ^ p.toReal)).symm

theorem norm_lpShift_le_one (hp : 1 < p.toReal) (m : ℕ) : ‖lpShift p m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_lpShift_apply_le hp m x

theorem norm_lpShift_pow_le_one (hp : 1 < p.toReal) (m j : ℕ) : ‖lpShift p m ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact norm_one_clm_le
  | succ j ih =>
    rw [pow_succ]
    calc ‖lpShift p m ^ j * lpShift p m‖ ≤ ‖lpShift p m ^ j‖ * ‖lpShift p m‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr; exact norm_lpShift_le_one hp m
      _ = 1 := one_mul 1

/-- For `|v| = 1` the point `λ + c v m/(m+1)` lies in `W(λ + c S)`; it is attained at the
unimodular vector `x_i = \bar v^i`. -/
theorem shift_point_mem (hp : 1 < p.toReal) (m : ℕ) (lam c v : ℂ) (hv : ‖v‖ = 1) :
    lam + c * v * ((m : ℂ) / ((m : ℂ) + 1))
      ∈ spatialNumericalRange (lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ))
        + c • lpShift p m) := by
  set x₀ : WithLp p (Fin (m + 1) → ℂ) := WithLp.toLp p (fun i => conj v ^ (i : ℕ)) with hx₀
  have hcv : ‖conj v‖ = 1 := by rw [Complex.norm_conj, hv]
  have hvv : v * conj v = 1 := by rw [Complex.mul_conj', hv]; simp
  have hx₀ne : x₀ ≠ 0 := by
    intro h
    have := congrArg (fun y : WithLp p (Fin (m + 1) → ℂ) => y.ofLp 0) h
    simp [hx₀] at this
  have hmem := div_mem_spatialNumericalRange hp
    (lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ)) + c • lpShift p m) hx₀ne
  have hd : ∀ i : Fin (m + 1), dualCoeff p.toReal (x₀.ofLp i) = v ^ (i : ℕ) := by
    intro i
    rw [hx₀, PiLp.toLp_apply, dualCoeff_of_norm_eq_one _ (by rw [norm_pow, hcv, one_pow]),
      map_pow, Complex.conj_conj]
  have hA0 : ∑ i, dualCoeff p.toReal (x₀.ofLp i) * x₀.ofLp i = (m : ℂ) + 1 := by
    simp_rw [hd]
    have : ∀ i : Fin (m + 1), v ^ (i : ℕ) * x₀.ofLp i = 1 := by
      intro i; rw [hx₀, PiLp.toLp_apply, ← mul_pow, hvv, one_pow]
    simp_rw [this]
    simp
  have hSx : ∀ i : Fin (m + 1), v ^ (i : ℕ) * (lpShift p m x₀).ofLp i
      = Fin.cases (motive := fun _ => ℂ) 0 (fun _ : Fin m => v) i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [lpShift_apply, shiftFun]
    · rw [lpShift_apply, shiftFun, dite_eq_right (by simp)]
      simp only [Fin.cases_succ, hx₀, PiLp.toLp_apply, Fin.val_succ]
      rw [show (k : ℕ) + 1 - 1 = k by omega, pow_succ, mul_comm (v ^ (k : ℕ)) v, mul_assoc,
        ← mul_pow, hvv, one_pow, mul_one]
  have hA1 : ∑ i, dualCoeff p.toReal (x₀.ofLp i)
        * ((lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ)) + c • lpShift p m) x₀).ofLp i
      = lam * ((m : ℂ) + 1) + c * ((m : ℂ) * v) := by
    have hsplit : ∀ i : Fin (m + 1), dualCoeff p.toReal (x₀.ofLp i)
        * ((lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ)) + c • lpShift p m) x₀).ofLp i
        = lam * (dualCoeff p.toReal (x₀.ofLp i) * x₀.ofLp i)
          + c * (v ^ (i : ℕ) * (lpShift p m x₀).ofLp i) := by
      intro i
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hd]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA0]
    simp_rw [hSx]
    rw [Fin.sum_univ_succ]
    simp
  rw [hA1, hA0] at hmem
  convert hmem using 1
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp

/-- For `c ≠ 0` and `m ≥ 1` the whole circle `|z - λ| = |c| m/(m+1)` lies in `W(λ + c S)`. -/
theorem sphere_subset_spatialNumericalRange_lpShift (hp : 1 < p.toReal) {m : ℕ} (hm : 1 ≤ m)
    (lam : ℂ) {c : ℂ} (hc : c ≠ 0) :
    sphere lam (‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)))
      ⊆ spatialNumericalRange (lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ))
        + c • lpShift p m) := by
  intro z hz
  rw [mem_sphere, dist_eq_norm] at hz
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  set v := (z - lam) / (c * ((m : ℂ) / ((m : ℂ) + 1))) with hvdef
  have hden : c * ((m : ℂ) / ((m : ℂ) + 1)) ≠ 0 := mul_ne_zero hc (div_ne_zero hmC hm1)
  have hnden : ‖c * ((m : ℂ) / ((m : ℂ) + 1))‖ = ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [norm_mul, norm_div]
    congr 2
    · exact Complex.norm_natCast m
    · rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
  have hv : ‖v‖ = 1 := by
    rw [hvdef, norm_div, hz, hnden, div_self]
    rw [← hnden]
    exact norm_ne_zero_iff.mpr hden
  have h := shift_point_mem hp m lam c v hv
  have hz' : lam + c * v * ((m : ℂ) / ((m : ℂ) + 1)) = z := by
    rw [hvdef]
    field_simp
    ring
  rwa [hz'] at h

theorem one_add_inv_pow_le_exp_one {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) :
    (((m : ℝ) + 1) / m) ^ j ≤ Real.exp 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : ((m : ℝ) + 1) / m = 1 / m + 1 := by field_simp; ring
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) / m := by rw [hb]; have : 0 ≤ 1 / (m : ℝ) := by positivity
                                              linarith
  calc (((m : ℝ) + 1) / m) ^ j ≤ (((m : ℝ) + 1) / m) ^ m := pow_le_pow_right₀ h1 hj
    _ ≤ (Real.exp (1 / m)) ^ m := by
        rw [hb]; exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem smul_lpShift_pow_apply (m j : ℕ) (c : ℂ) (x : WithLp p (Fin (m + 1) → ℂ)) :
    ((c • lpShift p m) ^ j) x = c ^ j • (lpShift p m ^ j) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 : ((c • lpShift p m) ^ (j + 1)) x = ((c • lpShift p m) ^ j) ((c • lpShift p m) x) := by
      rw [pow_succ]; rfl
    have h2 : (lpShift p m ^ (j + 1)) x = (lpShift p m ^ j) (lpShift p m x) := by
      rw [pow_succ]; rfl
    rw [h1, ih, ContinuousLinearMap.smul_apply, map_smul, smul_smul, h2, pow_succ]

theorem norm_smul_lpShift_pow_le (hp : 1 < p.toReal) (m j : ℕ) (c : ℂ) :
    ‖(c • lpShift p m) ^ j‖ ≤ ‖c‖ ^ j :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    rw [smul_lpShift_pow_apply, norm_smul, norm_pow]
    calc ‖c‖ ^ j * ‖(lpShift p m ^ j) x‖ ≤ ‖c‖ ^ j * (‖lpShift p m ^ j‖ * ‖x‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖c‖ ^ j * (1 * ‖x‖) := by gcongr; exact norm_lpShift_pow_le_one hp m j
      _ = ‖c‖ ^ j * ‖x‖ := by ring

/-- **`√n` growth for the nilpotent shift.** On `ℓ_p^{m+1}`, `1 < p < ∞`, for every `λ, c ∈ ℂ`
and every polynomial `f` with `|f| ≤ M` on `W(λ + c S)`,
`‖f(λ + c S)‖ ≤ e √(m+1) M`. -/
theorem norm_aeval_lpShift_le (hp : 1 < p.toReal) (m : ℕ) (lam c : ℂ) (f : ℂ[X]) {M : ℝ}
    (hfM : ∀ z ∈ spatialNumericalRange (lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ))
      + c • lpShift p m), ‖f.eval z‖ ≤ M) :
    ‖aeval (lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ)) + c • lpShift p m) f‖
      ≤ Real.exp 1 * √((m : ℝ) + 1) * M := by
  have hlam := hfM _ (shift_point_mem hp m lam c 1 (by simp))
  by_cases hdeg : c = 0 ∨ m = 0
  · have hz : lam + c * 1 * ((m : ℂ) / ((m : ℂ) + 1)) = lam := by
      rcases hdeg with h | h <;> simp [h]
    rw [hz] at hlam
    have hN0 : c • lpShift p m = 0 := by
      rcases hdeg with h | h
      · ext x i
        rw [ContinuousLinearMap.smul_apply, h, zero_smul]
        rfl
      · subst h
        ext x i
        rw [ContinuousLinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, lpShift_apply,
          shiftFun, dite_eq_left (by omega)]
        simp
    have hN1 : (c • lpShift p m) ^ 1 = 0 := by rw [pow_one, hN0]
    rw [aeval_smul_one_add_eq_sum_of_pow_eq_zero hN1 lam f]
    simp only [Finset.sum_range_one, pow_zero, hasseDeriv_zero, LinearMap.id_apply]
    have hM : 0 ≤ M := (norm_nonneg _).trans hlam
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hs : 1 ≤ √((m : ℝ) + 1) := by
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √((m : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
    calc ‖f.eval lam • (1 : WithLp p (Fin (m + 1) → ℂ) →L[ℂ] WithLp p (Fin (m + 1) → ℂ))‖
        ≤ ‖f.eval lam‖ * 1 := by rw [norm_smul]; gcongr; exact norm_one_clm_le
      _ ≤ M := by rw [mul_one]; exact hlam
      _ = 1 * 1 * M := by ring
      _ ≤ Real.exp 1 * √((m : ℝ) + 1) * M := by gcongr
  · rw [not_or] at hdeg
    obtain ⟨hc, hm0⟩ := hdeg
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm
    set r := ‖c‖ * ((m : ℝ) / ((m : ℝ) + 1)) with hr
    have hrpos : 0 < r := by rw [hr]; have := norm_pos_iff.mpr hc; positivity
    have hN : (c • lpShift p m) ^ (m + 1) = 0 := by
      ext x i
      rw [smul_lpShift_pow_apply, lpShift_pow_succ_eq_zero]
      simp
    have hK : ∀ j < m + 1, ‖(c • lpShift p m) ^ j‖ ≤ Real.exp 1 * r ^ j := by
      intro j hj
      have hcr : ‖c‖ = r * (((m : ℝ) + 1) / m) := by
        rw [hr]; field_simp
      calc ‖(c • lpShift p m) ^ j‖ ≤ ‖c‖ ^ j := norm_smul_lpShift_pow_le hp m j c
        _ = r ^ j * (((m : ℝ) + 1) / m) ^ j := by rw [hcr, mul_pow]
        _ ≤ r ^ j * Real.exp 1 := by
            gcongr; exact one_add_inv_pow_le_exp_one hm (by omega)
        _ = Real.exp 1 * r ^ j := by ring
    have h := norm_aeval_le_of_sphere_subset hN lam hrpos (Real.exp_pos 1).le hK
      (sphere_subset_spatialNumericalRange_lpShift hp hm lam hc) f hfM
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rwa [hcast] at h

end OperatorTheoryNotes.SingleEigenvaluePolynomialGrowth
