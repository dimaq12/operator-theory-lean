# Müller–Tomilov (arXiv:2606.22693): star-shapedness on ℓ_p^n and Crouzeix constants

Status: **PASS**, NaN count 0, runtime 190.7 s.

## What is proved (Lean 4, `OperatorTheoryNotes/LpSpatialNumericalRange.lean`)

- `pairing2_param`, `unit_sphere_param`: the ℓ_p^2 parametrisation of ⟨Tx, Jx⟩.
- `ellipse_form`: slices are ellipses with semi-axes Bβ+Cγ, |Bβ−Cγ|.
- `pinch_iff`, `pinch_iff_ratio`, `rStar_mem`, `rStar_pinch`, `pinch_unique`: for p ≠ 2, B, C > 0 the slice degenerates exactly at r_* = κ/(1+κ), κ = (C/B)^{p/(p−2)}, and only there.
- `betaF_tparam`, `gammaF_tparam`, `betaF_four`, `gammaF_four`: rational t-parametrisation; at p = 4 β = t³/(1+t⁴), γ = t/(1+t⁴).
- `filled_tube`: every point a r + d(1−r) + bβ(r)ω + cγ(r)ω̄ with |ω| ≤ 1 lies in W(T): W(T) is the union of the *filled* slice ellipses.
- `star_shaped_of_diag_eq`: if a = d then W(T) ⊂ ℂ is star-shaped with centre a (all b, c, all p > 1).
- `sum_sq_le_card_mul_Lp`: Σ|x_i|² ≤ n^{1−2/p}(Σ|x_i|^p)^{2/p} (p > 2), the source of n^{|1/p−1/2|}.
- `betaF_deriv2`, `gammaF_deriv2` (β'' = −α(1−α)β/(r²(1−r)²), same for γ, α = 1/p), `concaveOn_of_pos_comb_beta_gamma`, `concaveOn_axisPlus`, `concaveOn_axisMinus_right/left`, `star_of_axes_bound`, `star_center_rStar`, `star_center_of_const_sign`, and **`muller_tomilov_lp2_always_star_shaped`** (+ `'` for arbitrary a, b, c, d ∈ ℂ): for every 1 < p < ∞ and every T ∈ L(ℓ_p^2), W(T) is star-shaped; centre z_* = r_* a + (1−r_*) d when p ≠ 2 and bc ≠ 0, any point of [d, a] otherwise. `rStar_paper_example`: r_* = 216/341 for the paper's S.

## Numerical checks

- S1 parametrisation: max error 3.13e-15 over 1200 samples.
- S2 ellipse form error 2.78e-15; pinch residual 2.91e-16; sign changes of Bβ−Cγ on (0,1): [1].
- S3 p = 4 rational parametrisation exact over ℚ: True.
- S4 filled vs hollow tube (raster): p=3: 0 uncovered, p=4: 0 uncovered, p=1.33: 0 uncovered, p=6: 0 uncovered.
- S5 paper's ℓ_3^2 example: membership {'0.0': True, '3.0': False, '6.0': True}; raster star centres found: 18, real parts in [1.617598626274114, 2.8177960664895907] (original coordinates).
- S6 ℓ_p^2 scan (p ∈ {4, 6, 8, 4/3}, normal form α = 1, b = B, c = C e^{iψ}): 256 matrices; without raster star centre: 0; needing an off-axis centre: 0.
- S7 equal diagonal: p=4: 0 bad, p=1.33: 0 bad, p=6: 0 bad, p=8: 0 bad.
- S8 ℓ_p^3 / ℓ_p^4 Monte-Carlo (raster, heuristic): star centres found in 18/18 random samples.
- S9 Crouzeix scale (truncated shift, Rudin–Shapiro polynomials): fitted exponents p=4: 0.250 (α_p = 0.250), p=1.333: 0.250 (α_p = 0.250), p=6: 0.333 (α_p = 0.333), p=1.5: 0.167 (α_p = 0.167); comparison inequality max violation 2.22e-16; 2×2 nilpotent lower bounds C^V_{2,p} ≥ 1/ρ_p = p^{1/p} q^{1/q}: p=4: 1.7548, p=1.333: 1.7548, p=6: 1.5692, p=2: 2.0000, p=3: 1.8899.

## Status of the open problems (honest)

- S10: β''/β identity max rel. error 1.77e-06; axis inequality A_±(r_λ) ≥ λA_±(r_1) on 1000 matrices, max violation 3.56e-16; independent membership of 15000 segment points [z_*, z]: 0 failures; paper's S: r_* = 0.633431 (216/341), z_* = 2.1349 + 0.0534i.

- **ℓ_p^2: solved (positive).** For every 1 < p < ∞ and every T ∈ L(ℓ_p^2), W(T) is star-shaped (Lean: `muller_tomilov_lp2_always_star_shaped`, standard axioms). Proof: filled-tube theorem + concavity of A_+ on [0,1] and of A_− on [0,r_*] and [r_*,1] (from β''/β = γ''/γ = −α(1−α)/(r²(1−r)²)), with A_−(r_*) = 0; the centres c(r) = r a + (1−r) d are affine in r and the axis directions do not depend on r.
- **ℓ_p^n (n ≥ 3) and ℓ_p: still open.** S8 is a heuristic raster exploration only; the paper's Remark 2.11 shows that block embeddings do not transfer the 2×2 mechanism.
- Question 4.18 of arXiv:2606.22693 (finite-dimensional Crouzeix growth): **still open**. The bench reproduces the lower scale n^{α_p} (Rudin–Shapiro) and the comparison inequality; no upper bound C_p n^{α_p} for general T is claimed.
- An exact ℚ[i] certificate of an empty star kernel cannot exist on ℓ_p^2: by the theorem above every W(T) there is star-shaped.
