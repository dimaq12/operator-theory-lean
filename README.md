# Operator Theory Notes 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24958343.svg)](https://doi.org/10.5281/zenodo.24958343)

Notes on horocycle semigroups, spatial numerical ranges on `ℓ_p^2`, diagonal Padé schemes,
small Kreiss constants, numerical ranges and invariant subspaces, and transitive commutants, with Lean 4 formalizations and numerical companions.

These notes complement recent work of Lorist–Meyries–Veraar (arXiv:2608.06272),
Lorist–Schwenninger (arXiv:2608.03841), Zwart
(arXiv:2611.25759), Müller–Tomilov (arXiv:2606.22693, arXiv:2606.22715, arXiv:2612.00340),
Chalmoukis–Tsikalas–Yakubovich (arXiv:2512.10025), Oliva-Maza–Tomilov (arXiv:2606.02807),
Król–Latushkin–Tomilov (arXiv:2611.14951), Batty–Gomilko–Tomilov (Math. Ann. 379 (2021), 23–93; arXiv:1810.11799) and
Gomilko–Tomilov (arXiv:2403.14411). We are grateful to these authors; everything here builds on their ideas.

Author: Dmitry Serikov (dmitry.serikoff@gmail.com). Repository: https://github.com/dimaq12/operator-theory-lean · Zenodo archive: https://doi.org/10.5281/zenodo.24958343

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/*.lean` | Lean 4 library, 14 modules (namespace `OperatorTheoryNotes.<Module>`) |
| `OperatorTheoryNotes/AxiomAudit.lean` | `#print axioms` for every theorem of the library (749 theorems: 737 use only `propext`, `Classical.choice`, `Quot.sound`; 12 use no axioms) |
| `computational/01_*.py … 10_*.py` | numerical companions, one per topic |
| `computational/run_all_checks.py` | runs all companions and summarises the results |
| `paper/operator_theory_notes_2026.tex`, `.pdf` | the accompanying manuscript |
| `notes/01_lp2_spatial_numerical_ranges.{tex,pdf}` | Spatial numerical ranges on `ℓ_p^2` are always star-shaped |
| `notes/02_unequal_tridiagonal_toeplitz_lp.{tex,pdf}` | Variational support formulas and chiral four-cycles for unequal tridiagonal Toeplitz operators on `ℓ_p` |
| `notes/03_horocycle_semigroups_conditional_bases.{tex,pdf}` | Simultaneous blow-up of conjugate inverse generators on conditional Schauder bases and a two-window lacunarity equivalence |
| `notes/04_toeplitz_bases_and_diagonal_pade.{tex,pdf}` | A Lean 4 formalization of the Toeplitz Schauder basis, critical `θ = 1/2` divergence, and residues of diagonal Padé schemes |
| `notes/05_small_kreiss_constants_and_foguel_blocks.{tex,pdf}` | Circular variation bounds for small Kreiss constants and similarity lower bounds for Foguel-type block operators |
| `notes/06_perturbed_dilations_crouzeix.{tex,pdf}` | An ultrapower-free Hilbert-space proof of perturbed `ρ`-dilations for Crouzeix's theorem with commutator defect |
| `notes/07_numerical_ranges_and_invariant_subspaces.{tex,pdf}` | Collinear numerical ranges, spectral boundary transfer, and Dini–logarithmic divergence for rough Toeplitz symbols |
| `notes/08_irrational_rotations_and_intertwiners.{tex,pdf}` | Cocycle growth and Domar-type intertwiner bounds for irrational rotation operators |
| `notes/09_incomplete_tensor_products_and_slow_modes.{tex,pdf}` | Norm models of automatic boundedness on incomplete tensor products and slow-mode spectral gaps |
| `notes/10_subdiagonal_pade_and_besov_calculi.{tex,pdf}` | Subdiagonal Padé Wronskian identities, extremal Besov–Cayley constants, and multiplicative functional calculi |

## What is proved, and where

| Module | Machine-checked | Paper level only, or open |
|---|---|---|
| `LpSpatialNumericalRange` | For every `2 × 2` matrix on `ℓ_p^2`, `1 < p < ∞`, the spatial numerical range `W(T)` (defined from unit vectors) is star-shaped, with an explicit star centre on `[d, a]` (`spatialRange_star_shaped`, `muller_tomilov_lp2_always_star_shaped`). Star kernels of convex joins: for star-shaped `A`, `B` (no condition on `A ∩ B`), the segment between star centres lies in the star kernel of the convex join (`star_center_convexJoin`); `W(A ⊕_p B)` is the convex join of `W(A)` and `W(B)` (`spatialRangeN_fromBlocks`); hence every finite-dimensional `ℓ_p` direct sum of `1 × 1` and `2 × 2` blocks has star-shaped `W(T)` (`lp_block_one_two_always_star_shaped`). Unequal tridiagonal Toeplitz operators `a_{-1}S_L + a_0 + a_1S_R` (Remark 4.8 of arXiv:2606.22693), on finitely supported unit vectors: variational formula for the support function (`tridiag_support_eq`); strict gap between the values of `S_R` and the bound set of Theorem 4.2 for `p ≠ 2` (`tridiag_upper_bound_strict_gap`); a two-periodic witness lying strictly beyond the spectral ellipse (`tridiag_strict_thickening_beyond_ellipse`, non-vacuous by `tridiag_thickening_nonvacuous`). | `ℓ_p^n` for `n ≥ 3` (beyond block sums) and `ℓ_p`: open; a raster probe of 25 indecomposable `3 × 3` matrices found no counterexample (heuristic only). Block sums on infinite `ℓ_p`: not formalized. Toeplitz: the passage from finitely supported vectors to the closure of the range is paper level; no closed form of the support function is claimed (two-periodic witnesses are not optimal). Crouzeix growth: open. |
| `HorocycleConditionalBasis` | Zwart's question: for any conditional basis, families acting on the basis by `e^{μ_k t}` and `e^{\bar μ_k t}` (`t ≥ 0`) blow up at common times `t ↓ 0` and are not strongly continuous (`zwart_conjecture`). Hypotheses carried in the statement: the diagonal action of the semigroup on basis vectors, a Grünblum bound, and conditionality encoded as failure of sign unconditionality. The hypothesis on the diagonal action is discharged for `C₀`-semigroups: from `T 0 = 1`, the semigroup law, strong continuity and the generator relation at `φ_k` one obtains `T t φ_k = e^{μ_k t} φ_k` (`eigen_semigroup_action`, `eigen_action_of_generator`), giving `zwart_no_C0_semigroup`. The Grünblum bound is derived for every biorthogonal Schauder basis of a Banach space by the Banach–Steinhaus theorem (`exists_bound_basisProj`, `grunblumBound_of_schauder`), so `zwart_no_C0_semigroup_schauder` needs only a Schauder basis that is not sign-unconditional. Complex and sign unconditionality coincide (`complexUnconditional_iff_signUnconditional`). For the injective bounded multiplier `Aφ_k = μ_k⁻¹φ_k`, each `φ_k` lies in `ran(A) = D(A⁻¹)` with `A⁻¹φ_k = μ_kφ_k`, which links Zwart's `A⁻¹` to the eigenpair hypothesis of `zwart_no_C0_semigroup_schauder`. A two-window lacunarity condition characterizing Zwart's variation bound is a full equivalence: the window condition holds if and only if the variation is bounded (`window_criterion`, `window_of_variation_bounded`, `window_criterion_iff`). | Growth rates `Θ((log t)^{1/β})`: numerical only. |
| `CogeneratorAndDiagonalPade` | Direct sums on `lp E 2`; the Kreiss identity for Cayley transforms; residue `2p(p+1)` of `(-1)^p r_{[p,p]}` at infinity; `|r_{[p,p]}(iη)| = 1`; scalar ingredients for even tower starts, phase locking and radial damping. Direct sums of the Toeplitz-basis blocks of Proposition 2.1 (`toeplitzPsp_diagLp_norm_le`, `toeplitzMult_diagLp_norm_le`, `toeplitzAlt_le_norm_diagLp`, `toeplitzAlt_not_uniformly_bounded`). | Theorems 1.2, 1.4, Cor. 1.5 of arXiv:2608.06272 (Theorem 1.1 and the Hille–Yosida step are not formalized); the variation constant `< 5π`; instability of all diagonal Padé schemes; an operator with `σ(T) ∩ 𝕋 = {1}` and vanishing (extremely slowly) Kreiss excess — all paper level. Their finite-dimensional input, Proposition 2.1 of arXiv:2608.06272, is now machine-checked (module `ToeplitzBasisConstruction`); the remaining assembly is not. Problem 1.3 there: open. |
| `SmallKreissAndSimilarity` | `‖T^N‖ ≤ 1` ⇒ similarity to a contraction with explicit `S`; the lower resolvent-type bound `(|z|−1)‖x‖ ≤ ‖(zI−A)x‖` for all `|z| > 1` ⇔ numerical radius `≤ 1`; sharp norm bound `2`. Assembly of Theorem 1.6 of arXiv:2608.06272 on the machine-checked Proposition 2.1: for the lacunary angle grid `lacGrid` (factors `π`, `2π`), the operator `circOp` has unimodular eigenvalues, `‖e^{zT}‖ ≤ (1 + 5α/(1−α)·V)e^{|z|}` whenever `V` bounds the circular variation, `T^N = −Δ_±`, `‖T^N‖ ≥ n^α/2` and `T^{2N} = I` (`circOp_theorem`). A grid with factor `π` at every level cannot produce `T^N = −Δ_±` (`circPt_pow_odd_multiple`). Every admissible variation bound satisfies `V ≥ 5/2` (`three_point_lower_bound`, `lacGrid_admissible_bound_ge`), so this route cannot give a constant `C = 5V` below `12.5`. Powers of `2 × 2` block operators `[[A, X], [0, D]]` (`blockOp_pow`) and the resulting lower bound for the similarity constant `‖S⁻¹‖‖S‖ ≥ ‖Σ_{j<k} A^{k−1−j}XD^j‖` (`blockOp_similarity_lower_bound`). | `circOp_theorem` is conditional on the variation bound: the unconditional bound `V ≤ 10` and the Hille–Yosida step to the strong Kreiss condition are paper level, so Question 1 of arXiv:2512.10025 is answered by Theorem 1.6 of arXiv:2608.06272 at paper level only. Numerically `sup V ≈ 3.19` (so `C ≈ 16`), independent of the lacunarity parameter. Questions 2, 3, 4 of arXiv:2512.10025: open. |
| `IrrationalRotationHyperinvariant` | Cocycle `h_t`, its recursion and growth for irrational rotations; Domar-type conditions; intertwiner bounds; ergodic dichotomy. | Domar's theorem, the fibre decomposition and the operator statement on `L^p(𝕋, ℓ_q(ℤ))`: paper level. Question of Lorist–van Neerven–Veraar–Weis (arXiv:2608.20266) on `ℓ^1`: open. |
| `IncompleteTensorProducts` | A norm model of automatic boundedness and the degenerate example `diag(1/2, 2)`; slow-mode gap estimates. | The question in §5.2 of arXiv:2606.02807 (following Remark 5.2) is answered in that preprint itself (Theorem 6.2); our Lean statement is a model. The case `θ ∈ (0,1)` of arXiv:2611.14951 (Theorem 1.4, §5.2): open. |
| `SubdiagonalPadeWronskian` | Padé polynomials defined by their explicit factorial formula; Padé–Wronskian identities for all `(p, q)`; `|Q(it)|² − |P(it)|² ≥ 0` (A-stability) for `r_{[1,2]}` and `r_{[1,3]}`, and its failure for `r_{[0,3]}`. | A-stability for all `n` on the first two subdiagonals is not formalized; the ridge limit (saddle asymptotics): not formalized. |
| `NumericalRangeInvariantSubspaces` | Following Müller–Tomilov (arXiv:2606.22715): a numerical range contained in the real line forces self-adjointness (`selfAdjoint_of_inner_im_eq_zero`); a numerical range contained in a line gives a self-adjoint `ηT + aI` (`affine_selfAdjoint_of_numericalRange_collinear`). Spectral transfer under uniform limits of polynomials, via openness of the units (`circle_subset_spectrum_of_uniform_limit`); polynomial hulls lie in closed convex supersets (`polyHull_subset_of_convex`). Under a polynomial calculus bound `PolyBounded T Ω K` (a hypothesis), closed invariant subspaces of `S = lim q_n(T)` are invariant for `T` (`invariant_of_conformal_pullback`), for every uniform limit of polynomials in `T` (`invariant_of_uniform_closure`), for `T⁻¹` (`invariant_inverse_of_conformal_pullback`, assuming polynomial approximation of `1/z`) and for resolvents outside a disc containing `Ω` (`invariant_resolvent_outside_disk`). Divergence of the Dini-logarithmic integral for the symbol modulus `ω(δ) = c (log log(e^e/δ))^{-1/2}` (`rough_loglog_dini_integral_diverges`, `rough_loglog_dini_not_integrable`). | The constant `K` is a hypothesis: `K = 1 + √2` for `closure W(T)` (Crouzeix–Palencia) is not formalized, and `K = 2` is Crouzeix's conjecture, proved by Lorist–Schwenninger (*A solution to Crouzeix's conjecture*, arXiv:2608.03841) and independently by S. Jin (*The numerical range is a 2-spectral set*, 2026); in our Lean code `K` stays a hypothesis, since neither proof (in particular the double-layer potential identity) is formalized. The completely bounded (matrix-valued) version remains open, as stated in arXiv:2608.03841, §3. The Runge, Mergelyan and Riemann–Carathéodory theorems and the Ambrozie–Müller theorem are not formalized, so Theorem 1.3 of arXiv:2606.22715 itself is not formalized. The invariant subspace problem: open. |
| `RieszDunfordMultiplicative` | Multiplicativity of the Riesz–Dunford calculus in complex Banach algebras. | — |
| `AnalyticBesovCalculus` | Submultiplicativity (`bNorm_mul_le`, assuming `IntegrableOn` of the column suprema of `f·g`) and dilation invariance (`bNorm_dilation`, assuming dilation invariance of `supNorm`) of the Besov norm (Batty–Gomilko–Tomilov, Math. Ann. 379 (2021), 23–93); a Hilbert-space calculus by Riesz representation. `ofInfiniteDimDiagonalLp` verifies the structure on `ℓ²(ℕ)` for accretive diagonal multipliers with constant `C_A = 1`, via `‖f‖_∞ ≤ ‖f‖_B`. | The quadratic estimate is a hypothesis of the structure, verified only for accretive diagonal multipliers on `ℓ²`; completeness of the Besov space is not formalized. |
| `BesovExtremalConstants` | Monotonicity, two-sided bounds and the limit `e⁻¹` of `Cₙ`; `sup u e^{-u} = e⁻¹`. | Optimality on Hilbert space: not addressed. |
| `BlockDividedDifferences` | Powers of upper-triangular block matrices and divided-difference identities. | — |
| `ToeplitzBasisConstruction` | Appendix A and Proposition 2.1 of arXiv:2608.06272 in full: generalized binomial coefficients `a_r(θ)` and their convolution identities (`gb_conv`, `gb_partial_sum`, `gb_partial_conv`) and two-sided bounds (`gb_estimates`); the lower-triangular Toeplitz matrices `T_n(θ)` with `n^θ/2 ≤ ‖T_n(θ)‖ ≤ 2n^θ`, `‖T_n(−θ)‖ ≤ 2` (`norm_toep_le`, `norm_toep_ge`, `norm_toep_neg_le`); the Schur-test estimate `‖T_n(θ)Π_{n,k}T_n(−θ) − Π_{n,k}‖ ≤ 6|θ|/(1−4θ²)` (`norm_toep_proj_toep_sub_le`); the basis, its partial-sum projections `‖P_{n,k}‖ ≤ 1 + 5α/(1−α)`, the multiplier bounds and `n^α/2 ≤ ‖Δ_±‖ ≤ 2n^α` (`toeplitz_basis`). All constants are those of the paper. At the critical parameter `θ = 1/2` (`α = 1`) the uniform bound fails: `‖T_{2k}(1/2)Π_{2k,k}T_{2k}(−1/2) − Π_{2k,k}‖ ≥ H_k/16` with `H_k` the harmonic number, so these norms are unbounded (`toeplitz_critical_half_lower`, `toeplitz_critical_half_divergence`). Lorist, Meyries and Veraar have their own Lean 4 formalization of their finite-dimensional Theorem 1.1, whose proof relies on Appendix A and Proposition 2.1 (https://github.com/zoowirt/inverse-generator-lean); this module is an independent, self-contained Mathlib v4.36 formalization of Appendix A and Proposition 2.1, built to interface with `lp E 2` direct sums and `circOp_theorem`, and adds the new critical-parameter bound `≥ H_k/16`. | Lower bound at `θ = 1/2` is of order `log k`; the exact growth is not determined. |
| `CrouzeixPerturbedDilation` | Lorist–Schwenninger (arXiv:2608.03841), on arbitrary complex Hilbert spaces and without ultrapowers (approximate singular vectors are used instead): `‖T‖ ≤ max ρ (1 + √(ρ/2))` under the perturbed `ρ`-dilation hypotheses (`crouzeix_perturbed_rho_dilation`, Remark 2(ii)); `‖T‖ ≤ 2` for `ρ = 2` (`crouzeix_perturbed_two_dilation`, Lemma 1); the first-order bounds of Remark 2(i), including `1 + √2` (`crouzeix_first_order_bound`, `crouzeix_first_order_one_add_sqrt_two`); an abstract version for homomorphisms with a given dilation (`abstract_dilation_bound`). The constant `1 + √2` from the `n = 1` identity alone, without commutation, under `‖T†T E_1 T‖ ≤ ‖T‖²` (`cb_dilation_one_add_sqrt_two`, Section 3(iii)); Lemma 1 with the commutation hypothesis replaced by a defect bound `|Re⟪(TE_{n+1} − E_{n+1}T)y, (T†)^n y⟫| ≤ η‖y‖²`, giving `‖T‖ ≤ (3 + √(1 + 4η))/2 ≤ 2 + η` (`perturbed_two_dilation_commutator_defect`). | In the abstract version the dilation is a hypothesis: the Arveson and Stinespring theorems are not formalized, nor is the double-layer-potential identity by which Lorist and Schwenninger deduce Crouzeix's conjecture; our Lean code does not prove Crouzeix's conjecture. The completely bounded version is open (arXiv:2608.03841, §3). The condition of Remark 2(i) is assumed along almost norming vectors rather than at an extremal vector. |

The library contains no unproved placeholders and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Reproducing

Lean (Lean 4.36.0, Mathlib v4.36.0):

```
lake exe cache get        # optional: download the Mathlib build cache
lake build
lake env lean OperatorTheoryNotes/AxiomAudit.lean
```

Every line of the audit output lists only the three standard axioms (or no axioms at all).

Numerical companions (Python 3 with NumPy and SciPy; CPU only):

```
python3 computational/run_all_checks.py      # ten companions, 01 … 10
```

The driver runs each script in a single-threaded subprocess, checks its exit status, its PASS
verdict and the absence of non-finite values in its JSON output, and writes the results to
`computational/results/`.

## Disclosure

The formal proofs and the numerical experiments were prepared with substantial assistance from
AI-based tools. All formal statements are checked by Lean; the status of every informal
statement is indicated in the manuscript.
