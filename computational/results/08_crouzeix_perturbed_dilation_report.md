# Perturbed 2-dilations (Lorist-Schwenninger, arXiv:2608.03841): numerical companion

40 upper-triangular 3x3 complex matrices; disk domains with a 10% margin around W(A); 1024-point boundary quadrature; degree-2 Blaschke products locally maximizing ||f(A)||; powers n <= 24.

- max ||f(A)|| = 1.593514 (bound 2)
- m_1 < 0 in 20/40 instances, min m_1 = -0.0435
- min slack of the one-step bound: 1.049e+00; of the telescoped bound: 2.857e+00

Caveats: the extremal functions are local maximizers among degree-2 Blaschke products; sup_n ||E_n|| is only sampled for n <= N; the domains are disks, not W(A) itself.

## Checks
- [x] DIL: double-layer potential P(s) >= 0 on the boundary min eig 1.82e-02
- [x] DIL: V*V = Phi(1) = I (discrete isometry) err 7.35e-16
- [x] DIL: Q is unitary (|f| = 1 on the circle) err 5.77e-15
- [x] DIL: quadrature converged ||Phi_NQ(f) - Phi_2NQ(f)|| = 1.24e-15
- [x] LEM: E_n commutes with T (n <= N) rel. residual 2.25e-15
- [x] LEM: ||T|| <= 2 for all locally extremal f max ||f(A)|| = 1.593514
- [x] LEM: sup_n ||E_n|| finite on n <= N max 0.374
- [x] LEM: m_1 < 0 occurs (the lemma is needed beyond the first-order case) 20/40 instances, min m_1 = -0.0435
- [x] STEP: kappa m_n - m_{n+1} >= -||u||^2/(kappa(kappa-1)) for n < N min slack 1.049e+00 (40 instances)
- [x] STEP: ||u||^2 <= 2 kappa^2 - kappa m_1 - kappa^3 min slack -1.776e-15
- [x] STEP: kappa m_1 >= -||u||^2/(kappa-1)^2 min slack 2.857e+00
- [x] STEP: ||u||^2 (1 - (kappa-1)^-2) <= kappa^2 (2 - kappa) min slack 2.857e+00
- [x] R2I: kappa <= 1 + sqrt(1 - m_1) min slack 3.939e-01
- [x] R2I: m_1 >= -1 at the computed extremal pairs min m_1 = -0.0435
- [x] KEY: single-vector inequality of `key_inequality` (rho = 2) min value 4.697e+01 over 800 tests
- [x] R2II: max(rho, 1 + sqrt(rho/2)) = 2 at rho = 2 
- [x] R2II: the branches cross at rho = 2 grid crossing 1.9969
