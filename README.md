# Operator theory in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173375.svg)](https://doi.org/10.5281/zenodo.25173375)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/operator-theory-lean · Zenodo DOI: [10.5281/zenodo.25173375](https://doi.org/10.5281/zenodo.25173375) (all versions: [10.5281/zenodo.24958342](https://doi.org/10.5281/zenodo.24958342))

The Lean 4 library `OperatorTheoryNotes` with the formalisations accompanying five papers on
operator theory and harmonic analysis and a list of open problems. Topics: the von Neumann
inequality on the polydisc $\mathbb D^d$ and lower bounds for the tridisc constant $C(3)$; spatial
numerical ranges $W(T)$ on $\ell_p^n$ and Crouzeix-type constants; rational (Padé) approximation of
bounded $C_0$-semigroups and conditional Schauder bases; Bernstein functions and generalised
Cauchy–Stieltjes transforms; reciprocals $(1-z)(1-F(z))^{-1}$ of renewal power series (the
Erdős–de Bruijn–Kingman problem); and further results on Kreiss constants, similarity, functional
calculi and numerical ranges.

## Papers

| Paper | Lean modules cited |
|---|---|
| [Lower bounds for the tridisc von Neumann constant via graded Gorenstein models](papers/tridisc_von_neumann.pdf) | `TridiskDegree16Record`, `TridiskHilbertBridge`, `GaussianIntTridiskCertificate`, ... |
| [Spatial numerical ranges and finite-dimensional Crouzeix-type constants on $\ell_p^n$](papers/lp_spatial_numerical_range.pdf) | `LpSpatialNumericalRange`, `TruncatedShiftAsymptoticOne`, ... |
| [Instability of diagonal Padé approximants of bounded semigroups and non-generation on conditional Schauder bases](papers/semigroup_pade_schauder.pdf) | `DiagonalPadeInstabilityAndHorocycleBarrier`, `HorocycleConditionalBasis`, ... |
| [Power conjugations of Bernstein functions and products of generalised Stieltjes transforms](papers/bernstein_cauchy_stieltjes.pdf) | `BernsteinPowerSubstitutionCounterexample`, `CauchyProductAllEvenCorners`, `BernsteinExplicitRationalAlphaBound`, ... |
| [Renewal reciprocals, the critical exponent three, and sublevel sets for the Erdős–de Bruijn–Kingman problem](papers/renewal_critical_exponent_three.pdf) | `RenewalCriticalWindow`, `RenewalWeakLThreeAndContinuousTime`, `RenewalCriticalExponentThree`, `RenewalSublevelEndpointAndAperiodicity`, `HerglotzCalderonRenewal` |
| [Six open problems in operator theory](papers/open_problems_operator_theory.pdf) | |

Each paper has an appendix mapping its formalised statements to Lean declarations. The material
of each paper is also available in smaller repositories containing only the modules
needed for one paper: [tridisc-von-neumann-lean](https://github.com/dimaq12/tridisc-von-neumann-lean),
[lp-spatial-numerical-range-lean](https://github.com/dimaq12/lp-spatial-numerical-range-lean),
[semigroup-pade-schauder-lean](https://github.com/dimaq12/semigroup-pade-schauder-lean),
[bernstein-cauchy-stieltjes-lean](https://github.com/dimaq12/bernstein-cauchy-stieltjes-lean) and
[renewal-critical-exponent-lean](https://github.com/dimaq12/renewal-critical-exponent-lean).

## Selected results

| Result | Lean declaration |
|---|---|
| $C(3) \ge 6973/5000$ | `TridiskDegree16Record.vonNeumannConstant_three_ge_deg16_bound` |
| $W(T)$ star-shaped on $\ell_p^2$ | `LpSpatialNumericalRange.spatialRange_star_shaped` |
| truncated shift on $\ell_p^n$ | `TruncatedShiftAsymptoticOne.truncShift_hasWBoundFor_cos` |
| truncated shift: $n^{-\alpha_p}\mathcal C^W(S_n) \to 1$ | `TruncatedShiftTaperedChirpLowerBound.tendsto_truncShift_crouzeix_ratio_one` |
| instability of $r_{[p,p]}$, all $p \ge 1$ | `DiagonalPadeInstabilityAndHorocycleBarrier.diagonal_pade_unbounded_all_orders_hilbert` |
| Zwart's question | `HorocycleConditionalBasis.zwart_no_C0_semigroup_schauder` |
| Cauchy transforms, even orders | `CauchyProductAllEvenCorners.exists_cauchyTransform_even_mul_even_eq` |
| $\sup_n C(3,n) \le 12.11$ | `TridiskImprovedConstantAndBridge.norm_triOp_le_improved_numeric` |
| one $C_0$-semigroup breaking all diagonal Padé schemes | `BesovRationalReproducingAndInfinitePade.single_hilbert_semigroup_diagonal_pade_unbounded_all_orders` |
| renewal reciprocals: weak $L^3$, and not $L^3$ for some aperiodic $F$ | `RenewalWeakLThreeAndContinuousTime.weakLThree_and_not_memLp_three` |
| near-resonance sets: $\lvert E_\varepsilon\rvert \le 8\arctan(\varepsilon/(2-\varepsilon))$ | `RenewalSublevelEndpointAndAperiodicity.volume_norm_one_sub_le_eight_arctan` |

All names are in the namespace `OperatorTheoryNotes`. The module names
`HorocycleConditionalBasis` and `DiagonalPadeInstabilityAndHorocycleBarrier` are historical:
"horocycle" refers to eigenvalues on the line $\operatorname{Re} z = -1$, a horocycle of the left
half-plane, whose discrete translation model is governed by the window variation criterion;
"barrier" refers to the lower bound for the powers of the Padé approximants.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`), together with the package FracLap (pinned commit).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 8735 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

The certificate modules `TridiskQuarticRecord`, `TridiskQuinticRecord`, `TridiskSexticRecord`
and `TridiskOcticRecord` (degrees 4, 5, 6, 8) need considerably more memory to check than the
rest of the library.

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/` | Lean 4 library, 290 modules (namespace `OperatorTheoryNotes`); certificate modules are split into part files in subdirectories of the same name |
| `OperatorTheoryNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `scripts/` | Python scripts reproducing the numerical experiments of the papers (see `scripts/README.md`) |
| `papers/` | the five papers and the list of open problems (`.tex`, `.pdf`, `.bib`) |

## License

Apache License 2.0, see `LICENSE`.

## Earlier material (release of 8 December 2026)

The first public release of this repository (archived on Zenodo, DOI 10.5281/zenodo.24958343) contained ten short notes and a summary paper; they are kept unchanged:

- `notes/` — ten notes (LaTeX sources and PDFs);
- `paper/operator_theory_notes_2026.tex` — the summary paper;
- `computational/` — the accompanying numerical checks (Python, with stored results).

The Lean library in `OperatorTheoryNotes/` supersedes the fifteen modules of that release; all of them are still present under the same names, and the axiom audit now lives in the root file `AxiomAudit.lean`.
