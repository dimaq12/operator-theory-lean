# 04_tensor_products_and_diffusion

Status: **PASS** (7/7 checks, NaN = 0)

## Part G — arXiv:2606.02807, Section 5.2 and Theorem 6.2
Source check: the question raised in Section 5.2 (following Remark 5.2) is answered inside the same manuscript:
Theorem 6.2 gives (a) factorwise well-defined and nonzero ⇔ (b) strong-limit
well-defined and nonzero ⇔ (c) A_n ≠ 0, ∏ max(1,‖A_n‖) < ∞, ∑|1 − ⟨A_n y_n, y_n⟩| < ∞, with norm identity;
Propositions 6.6 and 6.7 show the nonvanishing assumption is essential.
This bench and the Lean module do not claim a new resolution; they check / formalize the mechanism.

- G0 finite tensor norm identity rel.err = 0.00e+00; elementary multiplicativity rel.err = 7.44e-16
- G1 Guichardet conditions (c), convergent A_n = I + (0.5/n²)R_n: sup_N ∏ max(1,‖A_n‖) = 1.511316 ≤ e^{Σc_n} = 2.275824; ∏⟨A_n e0,e0⟩ → 0.790860 (min |partial product| 0.780049 ≥ e^{−2Σc_n} = 0.193074; relative increment after N = 2000: 1.01e-06 ≤ 2.50e-04); Guichardet sum 0.344857. Divergent A_n = diag(1/2,2): ∏_{n<60} max(1,‖A_n‖) = 1.153e+18 (unbounded), ∏_{n<60}⟨A_n e0,e0⟩ = 8.674e-19 (collapses to 0), Guichardet sum at N = 60: 30.0. Pass: convergent True, divergent True
- G2 diag(1/2,2): ‖D‖ = 2.0, ‖D e0‖ = 0.5, ∏_{n<60}‖D‖ = 1.153e+18; truncated image norms (K=10 free, N=70): 8.882e-16

## Part D — arXiv:2611.14951, Theorem 1.4 and Section 5.2
- D1 commuting pencils: sup |s|·|b/(isb+a)| = 1.000000 ≤ 1, i.e. θ = 1 always; commuting models cannot test θ < 1.
- D1b 2×2 non-commuting pencils: decay exponents 1.0000 and 0.0000 (only integers in finite dimension).
- D2 slow root: residual 4.2e-17; sup_a t·gap = 1.0339 ≤ 16e^-2 = 2.1654; sup_a t²·a·gap = 1.8837 ≤ 108e^-3 = 5.3770
- D3 full HE vs PE (commuting, b = 1, a ∈ (0,0.24]): sup_a t|u−v| ≤ 0.4073; L² log-log slopes {'v': -0.49515585386537364, 'diff': -1.5011719386522762, 'diff_rangeA': -2.500420823729576}
- Open (not resolved here): θ ∈ (0,1) counterparts of parts (ii),(iii) of Theorem 1.4 (Section 5.2 establishes them only for θ = 1) and the inclusion
  B_D^{1/2}(Ω) ⊂ R(Ω) on domains without the Poincaré property (Section 2.3). A t^(-(1+θ)) profile is not derived or tested here.
