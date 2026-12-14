import Mathlib
import OperatorTheoryNotes.HilbertRangeInsideLpRange

/-!
# Persymmetry and the inclusion `W_2(T) ⊆ W_p(T)`

`W_p(T) = {⟨T y, J y⟩ : ‖y‖_p = 1}` is the spatial numerical range on `ℓ_p^n` (`spatialRangeN`),
`W_2(T)` the classical numerical range. We continue `HilbertRangeInsideLpRange`, where
`W_2(T) ⊆ W_p(T)` is proved for persymmetric, graded, nonnegative matrices with zero diagonal
(e.g. the truncated shift).

Main statements (all machine-checked):

* `massPairing_perm_conj`, `spatialRangeN_eq_of_perm_conj`: if `T (σ k) (σ j) = T j k` for a
  permutation `σ` (`Tᵀ` permutation-similar to `T`), then `W_p(T) = W_q(T)` for conjugate
  exponents `1/p + 1/q = 1`; special cases `spatialRangeN_eq_of_persymmetric` (`σ = rev`) and
  `spatialRangeN_eq_of_transpose_eq` (complex symmetric, `σ = id`);
* `massPairing_add_smul_one`, `hilbert_subset_add_smul_one`: the inclusion is stable under
  `T ↦ T + c I`; `hilbert_subset_jordan`: `W_2 ⊆ W_p` for every Jordan block `c I + S_n`;
* `sqrt_five_div_four_mem_hilbert`, `sqrt_five_div_four_not_mem`, `not_hilbert_subset_wshift`:
  for the weighted shift `[[0,1,0],[0,0,1/2],[0,0,0]]` (graded, nonnegative, zero diagonal, not
  persymmetric) the point `√5/4 ∈ W_2(T)` is not in `W_{7/4}(T)`. So persymmetry cannot be removed
  from the graded theorem; the earlier counterexample `[[0,1,1],[0,0,1/5],[0,0,0]]` is not
  persymmetric either (`T₀₁ ≠ T₁₂`);
* `exists_zero_of_winding`: a winding criterion proved with the homotopy lifting property of
  the covering `exp : ℂ → ℂ \ {0}` (no winding numbers needed);
* `continuous_massPairing`, `mem_spatialRangeN_of_loop`: if a closed continuous loop of
  mass–phase points has values `w(t) ∈ W_p(T)` with `Re(e^{-2πit}(w(t) - z)) > 0`, then
  `z ∈ W_p(T)`. Thus a continuous loop realising a support function `≥` that of `W_2(T)` puts
  the interior of `W_2(T)` into `W_p(T)`.

Open (numerical evidence only): `W_2(T) ⊆ W_p(T)` for all persymmetric `T`. For
`U_n` (ones above the diagonal), `n ≥ 3`, the inclusion was proved later in
`UpperOnesHilbertInclusion` (`hilbert_subset_upperOnes`); the remarks below are historical. Numerically the top eigenvector `x_ω` of
`Re(ω̄ U_n)` has palindromic masses and `Re(ω̄ ⟨U_n y, J y⟩) ≥ λ_max(Re(ω̄ U_n))` at the
corresponding `ℓ_p` vector `y`, for every `ω ≠ -1` and every `p`; together with a continuous
choice of the loop this would give the inclusion via `mem_spatialRangeN_of_loop`. Neither the
inequality nor the continuity is proved here. The analogous inequality fails for general
Hermitian matrices, so the structure of `U_n` would have to be used.
-/

open Real Complex Set

namespace OperatorTheoryNotes.PersymmetricHilbertInclusion

open OperatorTheoryNotes.LpSpatialNumericalRange OperatorTheoryNotes.HilbertRangeInsideLpRange
open OperatorTheoryNotes.LpCrouzeixAndHermitianRigidity

noncomputable section

section Duality

variable {ι : Type} [Fintype ι]

lemma sum_sum_perm (σ : Equiv.Perm ι) (f : ι → ι → ℂ) :
    ∑ j, ∑ k, f (σ k) (σ j) = ∑ j, ∑ k, f j k :=
  calc ∑ j, ∑ k, f (σ k) (σ j) = ∑ j, ∑ x, f x (σ j) :=
        Finset.sum_congr rfl fun j _ => Equiv.sum_comp σ (fun x => f x (σ j))
    _ = ∑ y, ∑ x, f x y := Equiv.sum_comp σ (fun y => ∑ x, f x y)
    _ = _ := Finset.sum_comm

/-- **Exponent duality.** If `T (σ k) (σ j) = T j k` for a permutation `σ` (i.e. `Tᵀ` is
permutation-similar to `T`), then reversing masses and phases along `σ` exchanges `p` and its
conjugate exponent `q`. -/
theorem massPairing_perm_conj {p q : ℝ} (hpq : 1 / q = 1 - 1 / p) {T : Matrix ι ι ℂ}
    (σ : Equiv.Perm ι) (hT : ∀ j k, T (σ k) (σ j) = T j k) (m θ : ι → ℝ) :
    massPairing p T (m ∘ σ.symm) (fun j => -θ (σ.symm j)) = massPairing q T m θ := by
  have hq' : 1 - 1 / q = 1 / p := by linarith
  unfold massPairing
  refine (sum_sum_perm σ _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp, hT, hpq, Equiv.symm_apply_apply]
  congr 1
  · congr 1
    push_cast
    ring_nf
  · congr 1
    push_cast
    ring

theorem spatialRangeN_subset_of_perm_conj {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {T : Matrix ι ι ℂ} (σ : Equiv.Perm ι)
    (hT : ∀ j k, T (σ k) (σ j) = T j k) : spatialRangeN q T ⊆ spatialRangeN p T := by
  intro z hz
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem hq T hz
  rw [← massPairing_perm_conj (p := p) (by linarith) σ hT]
  refine massPairing_mem hp T (fun j => hm _) ?_ _
  rw [← hs]
  exact Equiv.sum_comp σ.symm m

/-- **`W_p(T) = W_q(T)` for conjugate exponents** whenever `T (σ k) (σ j) = T j k` for a
permutation `σ`: persymmetric matrices (`σ = rev`), complex symmetric matrices (`σ = id`).
On `ℓ_p^2` the identities `V_p(T) = V_q(Tᵗ)` and `V_p(T) = V_q(T*)` are Theorems 2.11 and 2.12 of
Mandal–Bhanja–Bag–Paul (J. Convex Anal. 29 (2022) 371–380); for general `n` the same argument
applies (`J` is a bijection of the unit spheres). -/
theorem spatialRangeN_eq_of_perm_conj {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {T : Matrix ι ι ℂ} (σ : Equiv.Perm ι)
    (hT : ∀ j k, T (σ k) (σ j) = T j k) : spatialRangeN p T = spatialRangeN q T :=
  Subset.antisymm (spatialRangeN_subset_of_perm_conj hq hp (by linarith) σ hT)
    (spatialRangeN_subset_of_perm_conj hp hq hpq σ hT)

/-- A matrix on `Fin n` is persymmetric if it is symmetric about the anti-diagonal. -/
def IsPersymmetric {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ j k, T (Fin.rev k) (Fin.rev j) = T j k

theorem spatialRangeN_eq_of_persymmetric {n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {T : Matrix (Fin n) (Fin n) ℂ} (hT : IsPersymmetric T) :
    spatialRangeN p T = spatialRangeN q T :=
  spatialRangeN_eq_of_perm_conj hp hq hpq Fin.revPerm hT

theorem spatialRangeN_eq_of_transpose_eq {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {T : Matrix ι ι ℂ} (hT : T.transpose = T) :
    spatialRangeN p T = spatialRangeN q T :=
  spatialRangeN_eq_of_perm_conj hp hq hpq (Equiv.refl ι) fun j k => by
    simpa using congrFun (congrFun hT j) k

end Duality

section ConstantDiagonal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem massPairing_add_smul_one (p : ℝ) (T : Matrix ι ι ℂ) (c : ℂ) {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j) (θ : ι → ℝ) :
    massPairing p (T + c • (1 : Matrix ι ι ℂ)) m θ
      = massPairing p T m θ + c * ∑ j, ((m j : ℝ) : ℂ) := by
  unfold massPairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 1
  rw [sub_self, zero_mul, Complex.exp_zero, mul_one, ← Real.rpow_add' (hm j) (by norm_num)]
  norm_num

/-- Adding a scalar matrix preserves the inclusion `W_2 ⊆ W_p`. -/
theorem hilbert_subset_add_smul_one {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (c : ℂ)
    (h : spatialRangeN 2 T ⊆ spatialRangeN p T) :
    spatialRangeN 2 (T + c • (1 : Matrix ι ι ℂ)) ⊆ spatialRangeN p (T + c • 1) := by
  intro z hz
  obtain ⟨m, θ, hm, hs, rfl⟩ := exists_mass_of_mem (by norm_num : (1 : ℝ) < 2) _ hz
  have hs' : ∑ j, ((m j : ℝ) : ℂ) = 1 := by exact_mod_cast hs
  rw [massPairing_add_smul_one 2 T c hm, hs']
  obtain ⟨m', θ', hm', hs'', he⟩ :=
    exists_mass_of_mem hp T (h (massPairing_mem (by norm_num) T hm hs θ))
  have hs''' : ∑ j, ((m' j : ℝ) : ℂ) = 1 := by exact_mod_cast hs''
  have := massPairing_mem hp (T + c • 1) hm' hs'' θ'
  rwa [massPairing_add_smul_one p T c hm', hs''', ← he] at this

/-- **`W_2 ⊆ W_p` for Jordan blocks** `c I + S_n`, all `n`, all `1 < p < ∞`. -/
theorem hilbert_subset_jordan {p : ℝ} (hp : 1 < p) (n : ℕ) (c : ℂ) :
    spatialRangeN 2 (truncShift n + c • (1 : Matrix (Fin n) (Fin n) ℂ))
      ⊆ spatialRangeN p (truncShift n + c • 1) :=
  hilbert_subset_add_smul_one hp _ c (hilbert_subset_truncShift hp n)

end ConstantDiagonal

section WeightedShift

/-- The weighted shift with weights `1, 1/2` on `ℓ_p^3`: graded, nonnegative, zero diagonal,
but not persymmetric. -/
def wshift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1 / 2; 0, 0, 0]

theorem wshift_not_persymmetric : ¬ IsPersymmetric wshift := by
  intro h
  have := h 0 1
  simp [wshift, Fin.rev] at this

theorem massPairing_wshift (p : ℝ) (m θ : Fin 3 → ℝ) :
    massPairing p wshift m θ
      = ((m 1 ^ (1 / p) * m 0 ^ (1 - 1 / p) : ℝ) : ℂ) * exp ((θ 1 - θ 0) * I)
        + 1 / 2 * ((m 2 ^ (1 / p) * m 1 ^ (1 - 1 / p) : ℝ) : ℂ) * exp ((θ 2 - θ 1) * I) := by
  simp [massPairing, wshift, Fin.sum_univ_three]

theorem norm_massPairing_wshift_le (p : ℝ) {m : Fin 3 → ℝ} (hm : ∀ j, 0 ≤ m j)
    (θ : Fin 3 → ℝ) :
    ‖massPairing p wshift m θ‖
      ≤ m 1 ^ (1 / p) * m 0 ^ (1 - 1 / p) + 1 / 2 * (m 2 ^ (1 / p) * m 1 ^ (1 - 1 / p)) := by
  rw [massPairing_wshift]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  have e1 : ‖exp ((((θ 1 : ℝ) : ℂ) - ((θ 0 : ℝ) : ℂ)) * I)‖ = 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I]
  have e2 : ‖exp ((((θ 2 : ℝ) : ℂ) - ((θ 1 : ℝ) : ℂ)) * I)‖ = 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  rw [norm_mul, norm_mul, norm_mul, e1, e2, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  norm_num

/-- The top point `√5/4` of the Hilbert range (Perron vector `(2/5, 1/2, 1/10)` in masses). -/
theorem sqrt_five_div_four_mem_hilbert :
    (((√5 / 4 : ℝ)) : ℂ) ∈ spatialRangeN 2 wshift := by
  have hm : ∀ j, (0 : ℝ) ≤ (![2 / 5, 1 / 2, 1 / 10] : Fin 3 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hs : ∑ j, (![2 / 5, 1 / 2, 1 / 10] : Fin 3 → ℝ) j = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have h := massPairing_mem (by norm_num : (1 : ℝ) < 2) wshift hm hs 0
  convert h using 1
  rw [massPairing_wshift]
  simp only [Pi.zero_apply, sub_self, zero_mul, Complex.exp_zero, mul_one]
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  have a1 : √(1 / 2 * (2 / 5) : ℝ) = √5 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith
  have a2 : √(1 / 10 * (1 / 2) : ℝ) = √5 / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith
  rw [a1, a2]
  push_cast
  ring

/-- Weighted AM–GM with exponents `4/7, 3/7` and a scale `u > 0`. -/
lemma young_four_sevenths {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) :
    a ^ (4 / 7 : ℝ) * b ^ (3 / 7 : ℝ) ≤ 4 / 7 * (a / u ^ 3) + 3 / 7 * (u ^ 4 * b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 4 / 7) (w₂ := 3 / 7)
    (p₁ := a / u ^ 3) (p₂ := u ^ 4 * b) (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)
  have hu3 : (u ^ 3) ^ (4 / 7 : ℝ) = (u ^ 4) ^ (3 / 7 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      ← Real.rpow_mul hu.le]
    norm_num
  have hpos : 0 < (u ^ 4) ^ (3 / 7 : ℝ) := by positivity
  rw [Real.div_rpow ha (by positivity), Real.mul_rpow (by positivity) hb, hu3] at h
  calc a ^ (4 / 7 : ℝ) * b ^ (3 / 7 : ℝ)
      = a ^ (4 / 7 : ℝ) / (u ^ 4) ^ (3 / 7 : ℝ) * ((u ^ 4) ^ (3 / 7 : ℝ) * b ^ (3 / 7 : ℝ)) := by
        field_simp
    _ ≤ _ := h

/-- **The inclusion `W_2(T) ⊆ W_p(T)` fails for a graded nonnegative weighted shift.** For
`T = wshift` (weights `1, 1/2`) and `p = 7/4`, the point `√5/4 ∈ W_2(T)` is not in `W_p(T)`:
every point of `W_{7/4}(T)` has modulus at most `0.5588 < √5/4 ≈ 0.55902` (Young's inequality
with scales `u = 16/15`, `v = 4/5`). -/
theorem sqrt_five_div_four_not_mem :
    (((√5 / 4 : ℝ)) : ℂ) ∉ spatialRangeN (7 / 4) wshift := by
  intro hz
  obtain ⟨m, θ, hm, hs, he⟩ := exists_mass_of_mem (by norm_num : (1 : ℝ) < 7 / 4) wshift hz
  have hn := norm_massPairing_wshift_le (7 / 4) hm θ
  rw [← he] at hn
  have e1 : (1 : ℝ) / (7 / 4) = 4 / 7 := by norm_num
  have e2 : (1 : ℝ) - 4 / 7 = 3 / 7 := by norm_num
  rw [e1, e2] at hn
  have y1 := young_four_sevenths (hm 1) (hm 0) (show (0 : ℝ) < 16 / 15 by norm_num)
  have y2 := young_four_sevenths (hm 2) (hm 1) (show (0 : ℝ) < 4 / 5 by norm_num)
  have hsum : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hs
  have hb : ‖(((√5 / 4 : ℝ)) : ℂ)‖ ≤ 5588 / 10000 := by
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    norm_num at y1 y2
    linarith
  have hsq : (5588 / 10000 : ℝ) < √5 / 4 := by
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  linarith

/-- Hence graded + nonnegative + zero diagonal is not sufficient: persymmetry cannot be dropped
from `hilbert_subset_of_persymmetric_graded`. -/
theorem not_hilbert_subset_wshift :
    ¬ spatialRangeN 2 wshift ⊆ spatialRangeN (7 / 4) wshift :=
  fun h => sqrt_five_div_four_not_mem (h sqrt_five_div_four_mem_hilbert)

end WeightedShift

section Winding

local notation "𝕀" => unitInterval

/-- **A winding criterion without winding numbers.** Let `H : [0,1]² → ℂ` be continuous, constant
on the edge `s = 0`, with equal values on the edges `t = 0` and `t = 1`, and such that the loop
`t ↦ H(1, t)` satisfies `Re(e^{-2πit} H(1, t)) > 0` (it turns once around `0`). Then `H` has a
zero. Proof: otherwise `H` lifts through the covering `exp : ℂ → ℂ \ {0}` (homotopy lifting);
the lift is closed along `s = 1`, while `2πit + log(e^{-2πit} H(1,t))` is a lift gaining `2πi`. -/

theorem exists_zero_of_winding (H : 𝕀 × 𝕀 → ℂ) (hH : Continuous H)
    (h0 : ∀ t, H (0, t) = H (0, 0)) (hside : ∀ s, H (s, 0) = H (s, 1))
    (hloop : ∀ t : 𝕀, 0 < (exp (-(2 * Real.pi * (t : ℝ) : ℂ) * I) * H (1, t)).re) :
    ∃ x, H x = 0 := by
  by_contra hne
  push Not at hne
  set p : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨_, z.exp_ne_zero⟩ with hp
  have cov : IsCoveringMap p := Complex.isCoveringMap_exp
  let Hc : C(𝕀 × 𝕀, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨H x, hne x⟩, hH.subtype_mk _⟩
  let f : C(𝕀, ℂ) := ContinuousMap.const 𝕀 (Complex.log (H (0, 0)))
  have H_0 : ∀ a, Hc (0, a) = p (f a) := fun a => by
    apply Subtype.ext
    simp [Hc, f, hp, Complex.exp_log (hne (0, 0)), h0 a]
  set G := cov.liftHomotopy Hc f H_0 with hG
  have hGl : ∀ x, Complex.exp (G x) = H x := fun x => by
    have := congrFun (cov.liftHomotopy_lifts Hc f H_0) x
    exact congrArg Subtype.val this
  have hG0 : ∀ a, G (0, a) = Complex.log (H (0, 0)) := fun a => cov.liftHomotopy_zero Hc f H_0 a
  -- the two sides have the same lift
  have side : (fun s : 𝕀 => G (s, 0)) = fun s => G (s, 1) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by rw [hG0, hG0])
    funext s
    apply Subtype.ext
    simp only [Function.comp, hp, hGl, hside s]
  have side1 : G (1, 0) = G (1, 1) := congrFun side 1
  -- an explicit lift of the last loop
  set h : 𝕀 → ℂ := fun t => exp (-(2 * Real.pi * (t : ℝ) : ℂ) * I) * H (1, t) with hh
  have hslit : ∀ t, h t ∈ Complex.slitPlane := fun t => Or.inl (hloop t)
  have hhc : Continuous h := by
    have : Continuous fun t : 𝕀 => H (1, t) := hH.comp (by fun_prop)
    fun_prop
  set L : 𝕀 → ℂ := fun t => (2 * Real.pi * (t : ℝ) : ℂ) * I + Complex.log (h t) with hL
  have hLc : Continuous L := by
    refine Continuous.add (by fun_prop) ?_
    exact ContinuousOn.comp_continuous (g := Complex.log)
      (fun z hz => (continuousAt_clog hz).continuousWithinAt) hhc hslit
  have hLe : ∀ t, Complex.exp (L t) = H (1, t) := fun t => by
    have hne' : h t ≠ 0 := Complex.slitPlane_ne_zero (hslit t)
    simp only [hL]
    rw [Complex.exp_add, Complex.exp_log hne']
    simp only [hh, ← mul_assoc, ← Complex.exp_add]
    simp
  set c := G (1, 0) - L 0 with hc
  have hec : Complex.exp c = 1 := by
    rw [hc, Complex.exp_sub, hGl, hLe, div_self (hne _)]
  have last : (fun t : 𝕀 => G (1, t)) = fun t => L t + c := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by rw [hc]; ring)
    funext t
    apply Subtype.ext
    simp only [Function.comp, hp, hGl, Complex.exp_add, hLe, hec, mul_one]
  have e1 := congrFun last 1
  have e0 := congrFun last 0
  have hL1 : L 1 = 2 * Real.pi * I + L 0 := by
    simp only [hL, hh, Set.Icc.coe_one, Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero,
      neg_zero, zero_mul, Complex.exp_zero, one_mul, zero_add]
    have : exp (-(2 * Real.pi : ℝ) * I) = 1 := by
      rw [show (-(2 * Real.pi : ℝ) : ℂ) * I = -(2 * Real.pi * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    push_cast at this ⊢
    rw [mul_one, this, one_mul, ← hside 1]
  have : (2 * Real.pi : ℂ) * I = 0 := by
    have := side1
    rw [e0, e1, hL1] at this
    linear_combination -this
  have hpi : (2 * Real.pi : ℂ) * I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact hpi this


variable {ι : Type} [Fintype ι]

theorem continuous_massPairing {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 1 < p)
    (T : Matrix ι ι ℂ) {μ θ : X → ι → ℝ} (hμ : Continuous μ) (hθ : Continuous θ) :
    Continuous fun x => massPairing p T (μ x) (θ x) := by
  have hp0 : 0 < p := by linarith
  have h1 : (0 : ℝ) ≤ 1 / p := by positivity
  have h2 : (0 : ℝ) ≤ 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  unfold massPairing
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
  have hμk : Continuous fun x => μ x k := (continuous_apply k).comp hμ
  have hμj : Continuous fun x => μ x j := (continuous_apply j).comp hμ
  have hθk : Continuous fun x => θ x k := (continuous_apply k).comp hθ
  have hθj : Continuous fun x => θ x j := (continuous_apply j).comp hθ
  have r1 := (Real.continuous_rpow_const h1).comp hμk
  have r2 := (Real.continuous_rpow_const h2).comp hμj
  refine Continuous.mul (continuous_const.mul ?_) ?_
  · exact Complex.continuous_ofReal.comp (r1.mul r2)
  · exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp hθk).sub (Complex.continuous_ofReal.comp hθj)).mul
        continuous_const)

/-- **Loop criterion for `W_p(T)`.** Let `t ↦ (m(t), θ(t))`, `t ∈ [0, 1]`, be a closed continuous
loop of mass–phase points (`m(t)` a probability vector). If the values
`w(t) = Φ_p(m(t), θ(t)) ∈ W_p(T)` satisfy `Re(e^{-2πit}(w(t) - z)) > 0` for all `t`, i.e. each
`w(t)` lies strictly beyond `z` in the direction `e^{2πit}`, then `z ∈ W_p(T)`. The loop is
coned off inside the convex mass–phase domain and `exists_zero_of_winding` is applied. In
particular, if a continuous loop realises a support function `h(ω) ≥ h_{W_2(T)}(ω)`, every
interior point of `W_2(T)` lies in `W_p(T)`. -/
theorem mem_spatialRangeN_of_loop {p : ℝ} (hp : 1 < p) (T : Matrix ι ι ℂ) (z : ℂ)
    (m θ : ℝ → ι → ℝ) (hmc : Continuous m) (hθc : Continuous θ) (hm : ∀ t j, 0 ≤ m t j)
    (hs : ∀ t, ∑ j, m t j = 1) (hm1 : m 1 = m 0) (hθ1 : θ 1 = θ 0)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (exp (-(2 * Real.pi * t : ℝ) * I) * (massPairing p T (m t) (θ t) - z)).re) :
    z ∈ spatialRangeN p T := by
  set M : 𝕀 × 𝕀 → ι → ℝ := fun x => fun j => (1 - (x.1 : ℝ)) * m 0 j + (x.1 : ℝ) * m x.2 j
    with hM
  set Θ : 𝕀 × 𝕀 → ι → ℝ := fun x => fun j => (1 - (x.1 : ℝ)) * θ 0 j + (x.1 : ℝ) * θ x.2 j
    with hΘ
  have hMc : Continuous M := by
    refine continuous_pi fun j => ?_
    have : Continuous fun x : 𝕀 × 𝕀 => m x.2 j :=
      (continuous_apply j).comp (hmc.comp (continuous_subtype_val.comp continuous_snd))
    fun_prop
  have hΘc : Continuous Θ := by
    refine continuous_pi fun j => ?_
    have : Continuous fun x : 𝕀 × 𝕀 => θ x.2 j :=
      (continuous_apply j).comp (hθc.comp (continuous_subtype_val.comp continuous_snd))
    fun_prop
  obtain ⟨x, hx⟩ := exists_zero_of_winding (fun x => massPairing p T (M x) (Θ x) - z)
    ((continuous_massPairing hp T hMc hΘc).sub continuous_const)
    (fun t => by simp [hM, hΘ])
    (fun s => by simp [hM, hΘ, hm1, hθ1])
    (fun t => by
      have := hpos t ⟨t.2.1, t.2.2⟩
      simpa [hM, hΘ] using this)
  have hM0 : ∀ j, 0 ≤ M x j := fun j => by
    have h1 := x.1.2.1
    have h2 := x.1.2.2
    have := hm 0 j
    have := hm x.2 j
    simp only [hM]
    nlinarith
  have hMs : ∑ j, M x j = 1 := by
    simp only [hM, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    ring
  have := massPairing_mem hp T hM0 hMs (Θ x)
  rwa [sub_eq_zero.mp hx] at this

end Winding

end

end OperatorTheoryNotes.PersymmetricHilbertInclusion
