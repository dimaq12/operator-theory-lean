# 06_cogenerator_and_diagonal_pade — report

Source: Lorist–Meyries–Veraar, arXiv:2608.06272v3 (Section 1, (1.2)–(1.3); Section 2, Lemma 2.2 and (2.3)); Chalmoukis–Tsikalas–Yakubovich, arXiv:2512.10025, Question 6.3.

**Result: PASS — 21/21 checks, NaN = 0, runtime 68.2 s.**

## Fronts

- **A** infinite-dimensional ℓ² amplification and the Kreiss/Cayley identity (LMV (1.2)/(1.3)).
- **B** even tower y_1 = 2B: parity alternation, a rigorous bound on the variation constant (LMV Lemma 2.2, estimate (2.3), constant 10) and the resulting constant C = 5 V(B).
- **C** exponential tower y_k = 3^k: phase locking of the direct semigroup at t* = (π/2) 3^{2n} and the γ-tower window count.
- **D** diagonal Padé r_[p,p]: exact residue 2p(p+1) at infinity and the operator-norm instability mechanism for p = 1..4.
- **E** Question 6.3 of arXiv:2512.10025, second part: radially damped, parity-shifted LMV blocks with σ(T) ∩ 𝕋 = {1}, vanishing Kreiss excess and unbounded powers.

## Checks

- [x] `A1_direct_sum_norm_and_powers`: ||(+)T_i^m|| = max_i ||T_i^m|| (m=1,2,5,9), max err 0.0e+00
- [x] `A2_cayley_kreiss_identity`: resolvent identity rel.err 3.8e-13; (|z|-1)||R(z,C_h)|| max 4.067 <= 1 + sup||e^tA|| = 9.257
- [x] `A3_block_growth_amplification`: ||Delta_+-|| in [n^a/2, 2n^a] for n=1..64: 1.00, 1.28, 1.72, 2.38, 3.34, 4.70, 6.63
- [x] `B1_even_tower_parity`: y_1 = 2B even => y_k = k+1 (mod 2) for k<=11, B in {1,2,3,8,16,32,1024}
- [x] `B2_hstar_rigorous`: h* = sup 2e^-v + 2|sin(v/2)| <= 2.095614 (argmax v=2.9269)
- [x] `B3_variation_bound_dominates_numerics`: numerical sup_t S_n(t) <= rigorous Vbar(B) for B=1,16,1024 (n=6)
- [x] `B4_constant_limit`: Vbar(2^20)=3.0956 -> 1+h*=3.0956; numerics reach 3.0954 > 3, so the variation route cannot give C < 15 (C < 6.5 is not attainable by this route)
- [x] `B5_constant_improvement`: C_sg(B=16) = 17.40 < 20 (LMV: 50); C_sg(B=2^20) = 15.48 < 5*pi = 15.71
- [x] `B6_operator_semigroup_bound`: max_t ||e^(t(A_n+w_n))|| = 1.316 <= 1 + 5a/(1-a) Vbar(16) = 18.398 (a=0.5, 2n=4,6)
- [x] `C1_phase_lock_arithmetic`: 3^j = (-1)^j (mod 4) and exp(-i(pi/2)3^j) = -i(-1)^j for j<200
- [x] `C2_direct_semigroup_blows_up`: y_k=3^k: ||e^(t* A_n)|| increases with n, e.g. a=0.7: n=2:1.04, n=4:1.50, n=6:1.93, n=8:2.34, n=10:2.72, n=12:3.07; phase-lock estimate |e^(t*l_k)+i(-1)^k| <= 2t*/9^k verified
- [x] `C3_gamma_window_bounded`: max #{k: sqrt(t)<=y_k<=t}: gamma=1.1:8, gamma=1.25:4, gamma=1.5:2, gamma=2.0:1, gamma=3.0:1; exponential 3^k: [5, 46, 455] for log t = 10,100,1000 (grows) -- gamma=2 is NOT critical
- [x] `C4_gamma125_variation_bounded`: sup_t sum|e^(t l_(k+1)) - e^(t l_k)| for y_(k+1)=round(y_k^1.25)+1, n=6..26: 3.32, 5.91, 7.06, 7.17, 7.76, 8.34 (all <= heuristic bound 2(W+2)+2 = 14, W=4; numerical evidence only)
- [x] `D1_pade_coefficient_ratio`: c_{p-1}/c_p = p(p+1) exactly for p=1..12 (not p^2): 1:2, 2:6, 3:12, 4:20, 5:30, 6:42
- [x] `D2_residue_2p(p+1)_and_A_stability`: log((-1)^p r(1/u)) = 2p(p+1) u + 0 u^2 + c3 u^3 + 0 u^4 (exact); |r(i eta)|=1; poles in Re>0; p=1..8
- [x] `D3_diagonal_pade_instability_mechanism`: ||r_[p,p](hqA_n)^m|| / ||e^(pi A_n^-1)|| = 1 +- 1e-3 for p=1..4, n=1..4 (so >= e^-pi n^a/2 up to o(1)); direct-evaluation check err 1.3e-06
- [x] `E1_shifted_power_sign`: exp(-i N_m theta_(2m+j)) = (-1)^j for m<=4, j<=2m^2 (exact parity)
- [x] `E2_block_kreiss_and_damping`: (|z|-1)||R(z,T)|| max 1.018 <= 1+50a/(1-a) = 22.43; damped ratio max 0.045 <= 1
- [x] `E3_vanishing_kreiss_excess`: eps_T(x) at log x = -1..-1e160: 45.608, 45.608, 36.905, 36.905, 32.525, 29.813, 29.813, 26.539, 24.572, 22.232, 20.831 (decreasing to 0 like 1/sqrt(log log log(1/x)))
- [x] `E4_unbounded_powers`: ||T^(N_m)|| >= e^-2 * 1/2 * m^(2 a_m) = 0.29, 0.94, 2.78, 12.98, 114.51, 2489.65 (m=1e1..1e48)
- [x] `E5_uniform_circle_resolvent`: sup_m [2/d + 5a/(1-a) 4 th/d^2] vs 7/d: d=0.5:4.00<=14.0, d=0.1:20.00<=70.0, d=0.01:200.01<=700.0
