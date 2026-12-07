# hyperinvariant construction on L^p(T, l_q(Z)) and DMR on l^1

Run: 2026-12-08 01:50:34, runtime 1.95 s, alpha = (sqrt5-1)/2.
Checks: **21/21 PASS**.

## I. Müller--Tomilov arXiv:2612.00340, Section 6 (irrational rotations)

| quantity | value |
|---|---|
| recursion error h_t(Rx) - min(t g(Rx), 1 + h_t(x)) | 1.8e-13 |
| sup h_t / t at t = 10, 100, 1000, 5000 | 0.5319, 0.1848, 0.0606, 0.0271 (fitted t^-0.479) |
| first t (grid) with h_t(Rx)=h_t(x)+1 on g(Rx)>=0.5, 0.2, 0.1 | 5.0, 50.0, 200.0 |
| max_x sup_k log b~_k(x) on g(Rx) >= 1/4 | 3599.778 |
| sup_k log b~_k at g(Rx) = 0.0025 | 132107.557 |
| fiber intertwining relative residual | 2.8e-14 |
| max_k log v_k / k^2 (k >= 3) vs -log 3 | -1.3414 vs -1.0986 |

Machine-checked in `OperatorTheoryNotes/IrrationalRotationHyperinvariant.lean` (44 theorems,
standard axioms only): cocycle bounds, recursion, increment rule, Lipschitz continuity, steps of
p_n, q_n, the uniform estimate h_t <= J + eps t for every irrational alpha (hence ||h_t||/t -> 0),
the eventual increment on {g(Rx) >= c}, Domar (i)-(iii) for logarithmic weights a_n >= 4n and for
a_n = 4n + 5 p_n, the telescoping bound of the backward-intertwiner weights, the fiber
intertwining identity, standard tails, the fiber step e_c in M_x => e_(c-1) in M_(Rx), and the
ergodic dichotomy (all E_c null or all conull).

Banach scale. Every step of the hyperinvariance argument except the fiber decomposition is
q-independent: ||S_x||_(l_q) = sup_k beta_k(x), ||V_x||_(l_q) = sup_k b_k(x) for all q (checked
exactly for q = 1, 2, inf), V S = S V is a coordinate identity, and the fiber step and the ergodic
step use no orthogonality. The two remaining inputs for L^p(T, l_q(Z)), 1 <= p, q < inf, are
(a) Domar's theorem on weighted l^q (Domar 1981 is stated for weighted l^p, 1 <= p < inf) and
(b) the description of closed L^inf-submodules of L^p(T; l_q) as {f : f(x) in M_x a.e.} with a
measurable closed-subspace-valued M_x (decomposable sets, Hiai--Umegaki 1977), together with a
Castaing representation to pass S M in M and V M in M to the fibers. These are literature inputs,
not machine-checked here; the extension is a paper-level argument, not a Lean theorem.

The backward intertwiner needs an x-dependent normalisation b_0(x): sup_k b~_k(x) is finite on
compacts avoiding lambda^(-1) but grows as Rx -> 1 (table above), exactly as in the paper.

## II. Lorist--van Neerven--Veraar--Weis arXiv:2608.20266, Section 3.4 (open question after Corollary 3.10)

Exact formula used: on L^1(R_+; l^1_N), the maximal-regularity operator f -> int_0^t A e^(-(t-s)A) f(s) ds
has norm M(A) = max_i int_0^inf ||A e^(-tA) e_i||_1 dt (Minkowski for the upper bound, the
convex function x -> int ||K(t)x|| dt is maximised at extreme points +-e_i; approximate identities
eta^(-1) 1_[0,eta] e_i give the lower bound).

Consequence: for every positive diagonal A on l^1, M(A) = 1 (each kernel lam e^(-lam t) has
L^1-norm 1), so a counterexample on l^1 must be non-diagonal. Probe family A = D(I + kappa S):

| case | M(A) | sup ||lam(lam+A)^-1||_1 | R-bound lower bound | M / R_lb |
|---|---|---|---|---|
| k0.5_N4 | 1.8464 | 1.0000 | 1.0000 | 1.8464 |
| k0.5_N8 | 1.9531 | 1.0000 | 1.0000 | 1.9531 |
| k0.5_N12 | 1.9597 | 1.0000 | 1.0000 | 1.9597 |
| k0.5_N16 | 1.9602 | 1.0000 | 1.0000 | 1.9602 |
| k1.0_N4 | 3.8424 | 1.4058 | 1.4058 | 2.7333 |
| k1.0_N8 | 7.4835 | 2.1943 | 2.1943 | 3.4103 |
| k1.0_N12 | 11.1231 | 3.0353 | 3.0353 | 3.6646 |
| k1.0_N16 | 14.7628 | 3.9079 | 3.9079 | 3.7777 |

Finite-dimensional constants are always finite; the probe records growth rates only. The open
question after Corollary 3.10 is **not** resolved by these computations.
