# Block sums, unequal tridiagonal Toeplitz operators and an ℓ_p^3 probe

Source: Müller–Tomilov, arXiv:2606.22693 (Remark 2.11; Section 4: Theorem 4.2, Proposition 4.3, Remark 4.8). Status: **PASS**, non-finite values 0, runtime 98.0 s.

## Exact checks

- S1 splitting identity `W(A ⊕_p B)` = convex join: max error 2.29e-15; homogeneity 5.68e-13; 360 constructive star-centre checks, max gauge of block parts 0.998979241 (≤ 1 means membership).
- S2 edge expansion error 3.13e-15; `Re ≤ F(w)` max violation 0.00e+00; optimal-phase equality error 6.22e-15.
- S4 closed form of the pairing on two-periodic witnesses: max error 2.09e-15.

## Support function of `W_e(T)` for unequal coefficients (numerical)

| p | a₁ | a₋₁ | ψ | chain optimum (N=80) | 2-periodic | 4-periodic | Thm 4.2 bound | spectral ellipse |
|---|---|---|---|---|---|---|---|---|
| 4 | 1.0 | 0.5 | 0.000 | 1.499138 | 1.500000 | 1.500000 | 1.527099 | 1.500000 |
| 4 | 1.0 | 0.5 | 0.393 | 1.398191 | 1.398966 | 1.398966 | 1.433446 | 1.398966 |
| 4 | 1.0 | 0.5 | 0.785 | 1.117520 | 1.118034 | 1.118034 | 1.191898 | 1.118034 |
| 4 | 1.0 | 0.5 | 1.178 | 0.743225 | 0.736813 | 0.736813 | 0.955004 | 0.736813 |
| 4 | 1.0 | 0.5 | 1.571 | 0.624976 | 0.530330 | 0.624874 | 0.872729 | 0.500000 |
| 4 | 1.0 | 0.2 | 0.000 | 1.199315 | 1.200000 | 1.200000 | 1.281276 | 1.200000 |
| 4 | 1.0 | 0.2 | 0.393 | 1.149496 | 1.150149 | 1.150149 | 1.242120 | 1.150149 |
| 4 | 1.0 | 0.2 | 0.785 | 1.019249 | 1.019804 | 1.019804 | 1.147463 | 1.019804 |
| 4 | 1.0 | 0.2 | 1.178 | 0.869677 | 0.870148 | 0.870148 | 1.055074 | 0.870148 |
| 4 | 1.0 | 0.2 | 1.571 | 0.799559 | 0.800000 | 0.800000 | 1.018317 | 0.800000 |
| 1.333 | 1.0 | 0.5 | 0.000 | 1.499140 | 1.500000 | 1.500000 | 1.527099 | 1.500000 |
| 1.333 | 1.0 | 0.5 | 0.393 | 1.398194 | 1.398966 | 1.398966 | 1.433446 | 1.398966 |
| 1.333 | 1.0 | 0.5 | 0.785 | 1.117522 | 1.118034 | 1.118034 | 1.191898 | 1.118034 |
| 1.333 | 1.0 | 0.5 | 1.178 | 0.743213 | 0.736813 | 0.736813 | 0.955004 | 0.736813 |
| 1.333 | 1.0 | 0.5 | 1.571 | 0.624974 | 0.530330 | 0.624874 | 0.872729 | 0.500000 |
| 1.333 | 1.0 | 0.2 | 0.000 | 1.199310 | 1.200000 | 1.200000 | 1.281276 | 1.200000 |
| 1.333 | 1.0 | 0.2 | 0.393 | 1.149500 | 1.150149 | 1.150149 | 1.242120 | 1.150149 |
| 1.333 | 1.0 | 0.2 | 0.785 | 1.019246 | 1.019804 | 1.019804 | 1.147463 | 1.019804 |
| 1.333 | 1.0 | 0.2 | 1.178 | 0.869679 | 0.870148 | 0.870148 | 1.055074 | 0.870148 |
| 1.333 | 1.0 | 0.2 | 1.571 | 0.799558 | 0.800000 | 0.800000 | 1.018317 | 0.800000 |

The chain optimum on 80 sites is a lower estimate of the support function; the exact value is given by the variational formula `tridiag_support_eq` (proved in Lean), but no closed form is claimed.

## Right shift (S3)

- p = 1.333: largest sampled value 0.969521 (≤ 1), Theorem 4.2 radius 1.139754.
- p = 1.5: largest sampled value 0.963594 (≤ 1), Theorem 4.2 radius 1.058267.
- p = 3: largest sampled value 0.965242 (≤ 1), Theorem 4.2 radius 1.058267.
- p = 4: largest sampled value 0.963791 (≤ 1), Theorem 4.2 radius 1.139754.
- p = 6: largest sampled value 0.974740 (≤ 1), Theorem 4.2 radius 1.274541.

## Thickening beyond the spectral ellipse (S4)

- p = 1.333: β_p = 0.353553, threshold a₋₁/a₁ > 0.477592; example a₋₁ = 0.7388: witness extent 0.614757 > ellipse semi-axis 0.261204.
- p = 1.5: β_p = 0.227083, threshold a₋₁/a₁ > 0.629881; example a₋₁ = 0.8149: witness extent 0.412143 > ellipse semi-axis 0.185059.
- p = 3: β_p = 0.227083, threshold a₋₁/a₁ > 0.629881; example a₋₁ = 0.8149: witness extent 0.412143 > ellipse semi-axis 0.185059.
- p = 4: β_p = 0.353553, threshold a₋₁/a₁ > 0.477592; example a₋₁ = 0.7388: witness extent 0.614757 > ellipse semi-axis 0.261204.
- p = 6: β_p = 0.500000, threshold a₋₁/a₁ > 0.333333; example a₋₁ = 0.6667: witness extent 0.833333 > ellipse semi-axis 0.333333.

## ℓ_p^3 probe (S5, heuristic)

25 indecomposable 3×3 matrices (weighted cyclic shifts, one adversarially chosen per p, and random matrices); 0 without a raster star centre; largest row-gap fraction 0.0018. raster heuristic; a matrix without raster star centre would only be a candidate requiring exact verification, not a counterexample.

| p | kind | raster star centres | candidates | row-gap fraction |
|---|---|---|---|---|
| 1.333 | cyclic_adversarial | 447 | 447 | 0.0011 |
| 1.333 | cyclic_random_0 | 1149 | 1149 | 0.0001 |
| 1.333 | cyclic_random_1 | 1231 | 1231 | 0.0000 |
| 1.333 | random_full_0 | 1448 | 1505 | 0.0001 |
| 1.333 | random_full_1 | 1225 | 1225 | 0.0000 |
| 1.5 | cyclic_adversarial | 671 | 671 | 0.0005 |
| 1.5 | cyclic_random_0 | 1380 | 1380 | 0.0000 |
| 1.5 | cyclic_random_1 | 1296 | 1296 | 0.0001 |
| 1.5 | random_full_0 | 1059 | 1080 | 0.0000 |
| 1.5 | random_full_1 | 924 | 924 | 0.0000 |
| 3 | cyclic_adversarial | 1266 | 1266 | 0.0004 |
| 3 | cyclic_random_0 | 1007 | 1007 | 0.0005 |
| 3 | cyclic_random_1 | 1330 | 1330 | 0.0001 |
| 3 | random_full_0 | 1374 | 1374 | 0.0003 |
| 3 | random_full_1 | 1356 | 1356 | 0.0000 |
| 4 | cyclic_adversarial | 1349 | 1351 | 0.0008 |
| 4 | cyclic_random_0 | 1275 | 1275 | 0.0001 |
| 4 | cyclic_random_1 | 1008 | 1008 | 0.0001 |
| 4 | random_full_0 | 1177 | 1177 | 0.0000 |
| 4 | random_full_1 | 1609 | 1609 | 0.0004 |
| 6 | cyclic_adversarial | 1411 | 1411 | 0.0018 |
| 6 | cyclic_random_0 | 1353 | 1353 | 0.0009 |
| 6 | cyclic_random_1 | 1698 | 1698 | 0.0001 |
| 6 | random_full_0 | 1385 | 1396 | 0.0005 |
| 6 | random_full_1 | 1237 | 1237 | 0.0000 |

Star-shapedness of `W(T)` on `ℓ_p^3` for indecomposable `T` remains open; this experiment neither proves it nor exhibits a certified counterexample.
