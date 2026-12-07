# Numerical ranges, polynomial calculi and invariant subspaces (Müller–Tomilov, arXiv:2606.22715): numerical companion

All results are NUMERICAL. The general invariant subspace problem on Hilbert space is OPEN; Crouzeix's constant 2 was proved by E. Lorist and F. L. Schwenninger (A solution to Crouzeix's conjecture, arXiv:2608.03841) and independently by S. Jin (The numerical range is a 2-spectral set, 2026); the completely bounded version remains open (arXiv:2608.03841, Section 3). Our Lean code keeps the calculus constant K as a hypothesis.

- maximal sampled ratio ||p(T)|| / max_W |p|: 1.2669
- separating-polynomial margin (minimum): 5.910e-04
- square Dini-log integral at log(1/eps) = 1e300: 7.2772 (lower bound 6.3331); divergence is of order log log log(1/eps)

Caveats: polynomial ratios are local maximizers over low degrees on truncated matrices; the numerical range is computed from a finite support-function grid; the weighted shifts are periodic truncations.

## Checks
- [x] SA: rotated numerical range is real max |Im| 1.78e-15
- [x] SA: eta T + a I is Hermitian defect 2.42e-15
- [x] CRZ: max ||p(T)|| / max_W |p| <= 1 + sqrt 2 (theorem) max ratio 1.2669
- [x] CRZ: max ratio <= 2 on all sampled instances (theorem of Lorist-Schwenninger and Jin; numerical check) max ratio 1.2669
- [x] HULL: |p(z)| > sqrt(R^2 + B^2) >= max_K |p| for the separating polynomial min margin 5.910e-04 over 400 tests
- [x] RES: geometric polynomials converge to the resolvent outside the disk final errors ['2.3e-16', '2.0e-16', '5.0e-16']
- [x] RES: empirical geometric rate <= theta = R / |z0 - c| (+0.05 pre-asymptotic slack) max(rate - theta) 0.00e+00
- [x] DINI: integral >= exact lower bound c^2 (loglog(e - log eps) - loglog(e - log d0)) at log(1/eps)=1e300: 7.2772 >= 6.3331
- [x] DINI: integral increases without bound along eps -> 0 (slowly) values [1.6, 2.672, 3.365, 4.058, 5.485, 6.584, 7.277]
- [x] DINI: substitution L = log(1/d) agrees with direct quadrature 1.8190616711 vs 1.8190616711
- [x] DINI: derivative of -log log(e - log d) equals the comparison integrand rel. err 6.81e-10
- [x] SHIFT: spectral radius equals sqrt(w1 w2) for 2-periodic weights 
- [x] SHIFT: numerical radius = spectral radius iff the weights have constant modulus (sampled cases) 
