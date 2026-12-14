import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace OperatorTheoryNotes

open scoped BigOperators InnerProductSpace
open Complex Matrix

/-!
# Degenerate L^p Dirac systems & star quantum graphs: algebraic lemmas

Machine-checked (`0 sorry`, standard axioms) algebraic / analytic lemmas,
motivated by Gomilko–Rzepnicki, Math. Nachr. 299 (2026) 3266–3295 (arXiv:2507.12147; half-plane
`L^p` Dirac asymptotics; Makin 2020/2024, Lunyov-Malamud 2024). The spectral-asymptotics
theorems of Gomilko–Rzepnicki are not formalized here.

For DEGENERATE (non-Birkhoff-regular) rank-1 boundary conditions
`C Y(0) + D Y(1) = 0` with `C = I`, `D = !![0,1;0,0]` (rank 1), the characteristic
determinant collapses to `Δ(μ) = det (C + D M(μ)) = 1 + M₂₁(μ)` for *every* `2×2`
monodromy `M`.  For the free monodromy `M = diag(e^{iμ}, e^{-iμ})` the lower-left
entry vanishes, so `Δ_free ≡ 1`: the free degenerate problem has EMPTY spectrum
(no zeros in any horizontal strip — the strip methods fail, the half-plane is
needed).  The eigenvalues reappear, with the singular potential, only at infinity,
on a logarithmic curve governed by the identity `Im μ = log ‖e^{-iμ}‖`.  The loss
of the Riesz basis property is captured by the rank-1 oblique spectral-projector
norm lower bound `‖P‖ ≥ ‖ψ‖‖φ‖ / ‖⟪φ,ψ⟫‖ ≥ 1`, which blows up as the eigenfunction
`ψ` and the adjoint eigenfunction `φ` become asymptotically orthogonal.

Four genuinely closable pieces (no spectral-theory black boxes):

1. `degenerate_det_reduction` : `det (1 + D * M) = 1 + M 1 0` for the rank-1 `D`.
2. `free_degenerate_no_eigenvalue` : the free degenerate determinant is `≡ 1 ≠ 0`.
3. `im_eq_log_abs_exp_neg_I_mul` / `log_curve_im` : the log-curve identity.
4. `rankOne_projector_norm_lower` / `_ge_one` : Riesz-failure projector bound.
-/

/-! ## Part 1 — Degenerate characteristic-determinant reduction -/

/-- The rank-1 degenerate boundary matrix `D = !![0,1;0,0]`. -/
def Ddeg : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- **Degenerate determinant reduction.** For the identity boundary block `C = 1`
and the rank-1 degenerate block `D = !![0,1;0,0]`, the characteristic determinant
of *any* `2×2` monodromy `M` collapses to `1 + M₂₁`:
`det (1 + D * M) = 1 + M 1 0`. -/
theorem degenerate_det_reduction (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 + Ddeg * M).det = 1 + M 1 0 := by
  simp only [Ddeg, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.empty_val']
  norm_num

/-- The free monodromy of the Dirac system, `M(μ) = diag(e^{iμ}, e^{-iμ})` (diagonal form).
Convention: `DiracBorgMarchenko` uses the `J`-form `J Y' + Q Y = μ Y`, `J = [[0,1],[-1,0]]`,
whose free monodromy is the rotation matrix `[[cos μ, -sin μ],[sin μ, cos μ]]`; the two are
conjugate by a constant matrix. -/
noncomputable def freeMonodromy (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (I * μ), 0; 0, Complex.exp (-(I * μ))]

/-- Its lower-left entry vanishes. -/
@[simp] theorem freeMonodromy_lowerLeft (μ : ℂ) : freeMonodromy μ 1 0 = 0 := by
  simp [freeMonodromy]

/-- **Free degenerate determinant is the nonzero constant `1`.** -/
theorem free_degenerate_det_eq_one (μ : ℂ) :
    (1 + Ddeg * freeMonodromy μ).det = 1 := by
  rw [degenerate_det_reduction, freeMonodromy_lowerLeft, add_zero]

/-- **No free eigenvalues.** The free degenerate characteristic determinant never
vanishes, so the free degenerate problem has empty spectrum: its zeros escape every
horizontal strip and only the half-plane asymptotics can locate the eigenvalues of
the perturbed (singular-potential) operator. -/
theorem free_degenerate_no_eigenvalue (μ : ℂ) :
    (1 + Ddeg * freeMonodromy μ).det ≠ 0 := by
  rw [free_degenerate_det_eq_one]; exact one_ne_zero

/-! ## Part 2 — The logarithmic eigenvalue curve -/

/-- The modulus of the dominant exponential equals `exp (Im μ)`. -/
theorem norm_exp_neg_I_mul (μ : ℂ) :
    ‖Complex.exp (-(I * μ))‖ = Real.exp μ.im := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im]

/-- **Log-curve identity.** `Im μ = log ‖e^{-iμ}‖`.  At an eigenvalue of the
degenerate problem the characteristic equation forces `e^{-iμ}` to equal the
(power-growing) Fourier transform of the singular potential, so this identity turns
the power law `‖e^{-iμ}‖ ≍ |μ|^{1-α}` into the logarithmic escape
`Im μ_n = (1-α) log|μ_n| + O(1)`. -/
theorem im_eq_log_norm_exp_neg_I_mul (μ : ℂ) :
    μ.im = Real.log (‖Complex.exp (-(I * μ))‖) := by
  rw [norm_exp_neg_I_mul, Real.log_exp]

/-- **Logarithmic escape.** If the degenerate characteristic equation pins the
dominant exponential at modulus `R > 0`, the imaginary part of the eigenvalue is
exactly `log R`.  With `R = (2|μ|)^{1-α}/C` this is the `(1-α) log|μ|` escape. -/
theorem log_curve_im {μ : ℂ} {R : ℝ} (_hR : 0 < R)
    (h : ‖Complex.exp (-(I * μ))‖ = R) : μ.im = Real.log R := by
  rw [im_eq_log_norm_exp_neg_I_mul, h]

/-! ## Part 3 — Riesz-basis failure: rank-1 oblique projector norm blow-up -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Rank-1 oblique spectral-projector norm lower bound.** Let `ψ` be a root
vector (`T ψ = μ ψ`) and `φ` the biorthogonal adjoint root vector
(`T* φ = conj μ · φ`) with non-degenerate pairing `⟪φ, ψ⟫ ≠ 0`.  The spectral
projector `P` onto the eigenline satisfies `P φ = (⟪φ,φ⟫/⟪φ,ψ⟫) • ψ`, and then its
operator norm is bounded below by the geometric mean ratio:
`‖ψ‖ * ‖φ‖ ≤ ‖P‖ * ‖⟪φ, ψ⟫‖`.  As `ψ` and `φ` become asymptotically orthogonal
(`⟪φ,ψ⟫ → 0` with `‖ψ‖,‖φ‖` bounded away from `0`), `‖P‖ → ∞` — the quantitative
destruction of the Riesz basis property. -/
theorem rankOne_projector_norm_lower
    (P : E →L[ℂ] E) (ψ φ : E) (hφ : φ ≠ 0)
    (hov : (⟪φ, ψ⟫_ℂ) ≠ 0)
    (hP : P φ = ((⟪φ, φ⟫_ℂ) / (⟪φ, ψ⟫_ℂ)) • ψ) :
    ‖ψ‖ * ‖φ‖ ≤ ‖P‖ * ‖(⟪φ, ψ⟫_ℂ)‖ := by
  have hφn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  -- ‖P φ‖ = ‖φ‖^2 * ‖ψ‖ / ‖⟪φ,ψ⟫‖
  have hself : ‖(⟪φ, φ⟫_ℂ)‖ = ‖φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [norm_pow]
  have hPφ : ‖P φ‖ = ‖φ‖ ^ 2 * ‖ψ‖ / ‖(⟪φ, ψ⟫_ℂ)‖ := by
    rw [hP, norm_smul, norm_div, hself]
    ring
  -- ‖P φ‖ ≤ ‖P‖ * ‖φ‖
  have hbound : ‖P φ‖ ≤ ‖P‖ * ‖φ‖ := P.le_opNorm φ
  rw [hPφ] at hbound
  have hovn : 0 < ‖(⟪φ, ψ⟫_ℂ)‖ := by
    rw [norm_pos_iff]; exact hov
  -- clear the denominator
  rw [div_le_iff₀ hovn] at hbound
  -- hbound : ‖φ‖^2 * ‖ψ‖ ≤ ‖P‖ * ‖φ‖ * ‖⟪φ,ψ⟫‖
  have key : ‖φ‖ * (‖ψ‖ * ‖φ‖) ≤ ‖φ‖ * (‖P‖ * ‖(⟪φ, ψ⟫_ℂ)‖) := by
    nlinarith [hbound, hφn, norm_nonneg ψ, norm_nonneg P, hovn.le]
  exact le_of_mul_le_mul_left key hφn

/-- **Projector norm is at least `1`.** By Cauchy-Schwarz `‖⟪φ,ψ⟫‖ ≤ ‖φ‖‖ψ‖`, the
spectral projector always has `‖P‖ ≥ 1` (equality in the self-adjoint case), and the
lower bound of `rankOne_projector_norm_lower` is `≥ 1`. -/
theorem rankOne_projector_norm_ge_one
    (P : E →L[ℂ] E) (ψ φ : E) (hψ : ψ ≠ 0) (hφ : φ ≠ 0)
    (hov : (⟪φ, ψ⟫_ℂ) ≠ 0)
    (hP : P φ = ((⟪φ, φ⟫_ℂ) / (⟪φ, ψ⟫_ℂ)) • ψ) :
    1 ≤ ‖P‖ := by
  have hlow := rankOne_projector_norm_lower P ψ φ hφ hov hP
  have hcs : ‖(⟪φ, ψ⟫_ℂ)‖ ≤ ‖φ‖ * ‖ψ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) φ ψ
    exact this
  have hψn : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hφn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hovn : 0 < ‖(⟪φ, ψ⟫_ℂ)‖ := norm_pos_iff.mpr hov
  -- ‖ψ‖‖φ‖ ≤ ‖P‖ ‖⟪φ,ψ⟫‖ ≤ ‖P‖ ‖φ‖‖ψ‖  ⟹ 1 ≤ ‖P‖
  have hPnn : 0 ≤ ‖P‖ := norm_nonneg P
  nlinarith [hlow, hcs, hψn, hφn, hovn, hPnn,
    mul_le_mul_of_nonneg_left hcs hPnn]

/-! ## Axiom audit — every theorem depends only on the standard trio
`[propext, Classical.choice, Quot.sound]` (0 sorry, 0 custom axiom). -/

#print axioms degenerate_det_reduction
#print axioms free_degenerate_det_eq_one
#print axioms free_degenerate_no_eigenvalue
#print axioms norm_exp_neg_I_mul
#print axioms im_eq_log_norm_exp_neg_I_mul
#print axioms log_curve_im
#print axioms rankOne_projector_norm_lower
#print axioms rankOne_projector_norm_ge_one

end OperatorTheoryNotes
