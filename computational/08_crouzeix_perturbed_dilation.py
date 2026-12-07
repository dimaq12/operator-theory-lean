#!/usr/bin/env python3
"""Lorist-Schwenninger, arXiv:2608.03841: perturbed 2-dilations and Crouzeix's constant 2.

CPU-only numerical companion to the Lean module
OperatorTheoryNotes/CrouzeixPerturbedDilation.lean.

Setting. For a 3x3 matrix A and a disk Omega = D(c0, R) slightly larger than the numerical
range W(A), the double-layer potential P(s) = (1/pi) Re(n(s) (s - A)^{-1}) is positive
semidefinite on the boundary, Phi(g) = (1/2) int g P |ds| satisfies Phi(1) = I, and with the
discretized space K = L^2(boundary; C^3), the isometry V x = (P^{1/2} x / sqrt 2)_j and the
multiplication operator Q = f(s) for a finite Blaschke product f of the disk one has
V* Q^n V = Phi(f^n). With T = f(A),

    E_n = 2 V* Q*^n V - T*^n = 2 Phi(f^n)* - (T^n)*,

which commutes with T. The functions f are chosen to (locally) maximize ||f(A)||.

Blocks
  DIL   positivity of P, Phi(1) = I, V isometry, Q unitary (quadrature accuracy)
  LEM   ||T|| <= 2; commutation residual of E_n; sup_n ||E_n||; occurrence of m_1 < 0
  STEP  the one-step bound  kappa m_n - m_{n+1} >= -||u||^2 / (kappa (kappa - 1))  (n <= N),
        the upper bound  ||u||^2 <= 2 kappa^2 - kappa m_1 - kappa^3,  and the telescoped bound
        kappa m_1 >= -||u||^2 / (kappa - 1)^2  (cases with kappa > 1)
  R2I   Remark 2(i): kappa <= 1 + sqrt(1 - m_1), and m_1 >= -1 at the computed extremal pairs
  KEY   the single-vector inequality of the Lean lemma `key_inequality` for random unit vectors
        and several kappa' with (kappa' - 1)^2 >= rho / 2 (rho = 2), with M = max_{n <= N} ||E_n||
  R2II  the constant max(rho, 1 + sqrt(rho / 2)) of Remark 2(ii): equals 2 at rho = 2 and the two
        branches cross exactly at rho = 2
"""
import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""

import json
import math
import sys
import time

import numpy as np
from scipy.linalg import sqrtm
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "results")
os.makedirs(OUTDIR, exist_ok=True)
STEM = "08_crouzeix_perturbed_dilation"
RNG = np.random.default_rng(20261208)
T0 = time.time()
RESULTS = {"task": "companion computation", "source": "arXiv:2608.03841 Lemma 1, Remark 2, Sec. 3",
           "blocks": {}}
CHECKS = []
NAN_COUNT = 0

N_TRIALS = 40
NQ = 1024
N_POW = 24
DIM = 3


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": detail})
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")


def finite(x):
    global NAN_COUNT
    a = np.asarray(x, dtype=complex)
    bad = int(np.sum(~np.isfinite(a)))
    NAN_COUNT += bad
    return bad == 0


def opn(X):
    return float(np.linalg.norm(X, 2))


def disk_data(A, nq=NQ, margin=1.10):
    """Disk Omega = D(c0, R) containing W(A) with a small margin, and boundary quadrature."""
    d = A.shape[0]
    th = np.linspace(0, 2 * np.pi, 720, endpoint=False)
    c0 = np.trace(A) / d
    hs = []
    for t in th:
        B = np.exp(-1j * t) * (A - c0 * np.eye(d))
        hs.append(np.linalg.eigvalsh((B + B.conj().T) / 2)[-1])
    R = margin * max(hs)
    phi = np.linspace(0, 2 * np.pi, nq, endpoint=False)
    sig = c0 + R * np.exp(1j * phi)
    nrm = np.exp(1j * phi)
    wts = np.full(nq, R * 2 * np.pi / nq)
    P = np.empty((nq, d, d), dtype=complex)
    for j, (s, n) in enumerate(zip(sig, nrm)):
        X = n * np.linalg.inv(s * np.eye(d) - A)
        P[j] = (X + X.conj().T) / 2 / np.pi
    return c0, R, sig, wts, P


def blaschke(z, c0, R, a):
    w = (z - c0) / R
    f = np.ones_like(w, dtype=complex)
    for ak in a:
        f = f * (w - ak) / (1 - np.conj(ak) * w)
    return f


def blaschke_matrix(A, c0, R, a):
    d = A.shape[0]
    I = np.eye(d)
    W = (A - c0 * I) / R
    F = I.astype(complex)
    for ak in a:
        F = F @ (W - ak * I) @ np.linalg.inv(I - np.conj(ak) * W)
    return F


def params_to_zeros(p):
    a = p[0::2] + 1j * p[1::2]
    return a / np.maximum(1.0, np.abs(a) / 0.9)


def extremal_blaschke(A, c0, R, deg=2, restarts=4):
    def neg(p):
        return -opn(blaschke_matrix(A, c0, R, params_to_zeros(p)))
    best = None
    for _ in range(restarts):
        r = minimize(neg, RNG.uniform(-0.6, 0.6, 2 * deg), method="Nelder-Mead",
                     options={"maxiter": 1000, "xatol": 1e-10, "fatol": 1e-13})
        if best is None or r.fun < best.fun:
            best = r
    return params_to_zeros(best.x)


def build_instance(A):
    c0, R, sig, wts, P = disk_data(A)
    a = extremal_blaschke(A, c0, R)
    fs = blaschke(sig, c0, R, a)
    T = blaschke_matrix(A, c0, R, a)
    d = A.shape[0]
    nq = len(sig)
    # discretized dilation: K = C^{nq * d}
    Vblocks = [np.sqrt(wts[j] / 2) * sqrtm(P[j] + 0 * np.eye(d)) for j in range(nq)]
    V = np.vstack(Vblocks)
    qdiag = np.repeat(fs, d)
    return dict(A=A, c0=c0, R=R, sig=sig, wts=wts, P=P, a=a, fs=fs, T=T, V=V, qdiag=qdiag)


def perturbations(inst, nmax):
    """E_n = 2 V* Q*^n V - T*^n for n = 1..nmax (computed through the discretized dilation)."""
    V, q, T = inst["V"], inst["qdiag"], inst["T"]
    Es = []
    Tn = np.eye(T.shape[0], dtype=complex)
    for n in range(1, nmax + 1):
        Tn = Tn @ T
        En = 2 * V.conj().T @ ((np.conj(q) ** n)[:, None] * V) - Tn.conj().T
        Es.append(En)
    return Es


def blk_dil(insts):
    B = {}
    pmin = min(float(np.min(np.linalg.eigvalsh(inst["P"]))) for inst in insts)
    phi1 = max(opn(inst["V"].conj().T @ inst["V"] - np.eye(DIM)) for inst in insts)
    qun = max(float(np.max(np.abs(np.abs(inst["qdiag"]) - 1))) for inst in insts)
    # quadrature stability: Phi(f) with NQ and 2 NQ points
    inst = insts[0]
    c0, R, sig2, w2, P2 = disk_data(inst["A"], nq=2 * NQ)
    phi_a = 0.5 * np.einsum("j,j,jab->ab", inst["wts"], inst["fs"], inst["P"])
    phi_b = 0.5 * np.einsum("j,j,jab->ab", w2, blaschke(sig2, c0, R, inst["a"]), P2)
    qerr = opn(phi_a - phi_b)
    B.update(min_eig_P=pmin, max_err_VstarV_minus_I=phi1, max_err_Q_unitary=qun,
             quadrature_change_NQ_to_2NQ=qerr)
    finite([pmin, phi1, qun, qerr])
    check("DIL: double-layer potential P(s) >= 0 on the boundary", pmin > -1e-12, f"min eig {pmin:.2e}")
    check("DIL: V*V = Phi(1) = I (discrete isometry)", phi1 < 1e-8, f"err {phi1:.2e}")
    check("DIL: Q is unitary (|f| = 1 on the circle)", qun < 1e-12, f"err {qun:.2e}")
    check("DIL: quadrature converged", qerr < 1e-8, f"||Phi_NQ(f) - Phi_2NQ(f)|| = {qerr:.2e}")
    return B


def blk_lemma(insts):
    B = {"trials": []}
    worst_comm, worst_norm, supE = 0.0, 0.0, 0.0
    neg = 0
    for inst in insts:
        T = inst["T"]
        Es = perturbations(inst, N_POW)
        comm = max(opn(E @ T - T @ E) for E in Es) / max(1.0, max(opn(E) for E in Es) * opn(T))
        nE = max(opn(E) for E in Es)
        U, S, Vh = np.linalg.svd(T)
        x = Vh[0].conj()
        kappa = float(S[0])
        m1 = float(np.real(np.vdot(x, Es[0] @ T @ x)))
        inst.update(Es=Es, x=x, kappa=kappa, m1=m1)
        worst_comm = max(worst_comm, comm)
        worst_norm = max(worst_norm, kappa)
        supE = max(supE, nE)
        neg += m1 < 0
        B["trials"].append({"kappa": kappa, "m1": m1, "sup_n_le_N_norm_E": nE, "comm_residual": comm})
        finite([kappa, m1, nE, comm])
    B.update(max_norm_T=worst_norm, max_rel_commutator=worst_comm, max_sup_E=supE,
             n_m1_negative=int(neg), n_trials=len(insts),
             m1_min=min(t["m1"] for t in B["trials"]))
    check("LEM: E_n commutes with T (n <= N)", worst_comm < 1e-8, f"rel. residual {worst_comm:.2e}")
    check("LEM: ||T|| <= 2 for all locally extremal f", worst_norm <= 2 + 1e-9, f"max ||f(A)|| = {worst_norm:.6f}")
    check("LEM: sup_n ||E_n|| finite on n <= N", supE < 1e3, f"max {supE:.3f}")
    check("LEM: m_1 < 0 occurs (the lemma is needed beyond the first-order case)", neg > 0,
          f"{neg}/{len(insts)} instances, min m_1 = {B['m1_min']:.4f}")
    return B


def blk_step(insts):
    B = {}
    worst_step, worst_eq4, worst_tel, worst_final = np.inf, np.inf, np.inf, np.inf
    n_big = 0
    for inst in insts:
        kappa, x, T, V, q, Es = inst["kappa"], inst["x"], inst["T"], inst["V"], inst["qdiag"], inst["Es"]
        if kappa <= 1.0 + 1e-6:
            continue
        n_big += 1
        u = np.conj(q) * (V @ (T @ x)) - kappa * (V @ x)
        U2 = float(np.real(np.vdot(u, u)))
        ms = []
        Tn = np.eye(DIM, dtype=complex)
        for n in range(1, N_POW + 1):
            Tn = Tn @ T
            ms.append(float(np.real(np.vdot(x, Es[n - 1] @ Tn @ x))))
        for n in range(1, N_POW):
            lhs = kappa * ms[n - 1] - ms[n]
            worst_step = min(worst_step, lhs + U2 / (kappa * (kappa - 1)))
        m1 = ms[0]
        worst_eq4 = min(worst_eq4, (2 * kappa ** 2 - kappa * m1 - kappa ** 3) - U2)
        worst_tel = min(worst_tel, kappa * m1 + U2 / (kappa - 1) ** 2)
        worst_final = min(worst_final, kappa ** 2 * (2 - kappa) - U2 * (1 - 1 / (kappa - 1) ** 2))
        finite([U2] + ms)
    B.update(instances_with_kappa_gt_1=n_big, min_step_slack=worst_step, min_upper_slack=worst_eq4,
             min_telescoped_slack=worst_tel, min_final_slack=worst_final)
    finite([worst_step, worst_eq4, worst_tel, worst_final])
    check("STEP: kappa m_n - m_{n+1} >= -||u||^2/(kappa(kappa-1)) for n < N", worst_step > -1e-8,
          f"min slack {worst_step:.3e} ({n_big} instances)")
    check("STEP: ||u||^2 <= 2 kappa^2 - kappa m_1 - kappa^3", worst_eq4 > -1e-8, f"min slack {worst_eq4:.3e}")
    check("STEP: kappa m_1 >= -||u||^2/(kappa-1)^2", worst_tel > -1e-8, f"min slack {worst_tel:.3e}")
    check("STEP: ||u||^2 (1 - (kappa-1)^-2) <= kappa^2 (2 - kappa)", worst_final > -1e-8,
          f"min slack {worst_final:.3e}")
    return B


def blk_r2i(insts):
    B = {}
    slack = min(1 + math.sqrt(max(0.0, 1 - inst["m1"])) - inst["kappa"] for inst in insts)
    m1min = min(inst["m1"] for inst in insts)
    B.update(min_slack_one_plus_sqrt=slack, min_m1=m1min)
    finite([slack, m1min])
    check("R2I: kappa <= 1 + sqrt(1 - m_1)", slack > -1e-9, f"min slack {slack:.3e}")
    check("R2I: m_1 >= -1 at the computed extremal pairs", m1min >= -1 - 1e-9, f"min m_1 = {m1min:.4f}")
    return B


def blk_key(insts):
    B = {}
    rho = 2.0
    worst = np.inf
    count = 0
    for inst in insts:
        T, V, q, Es = inst["T"], inst["V"], inst["qdiag"], inst["Es"]
        M = max(opn(E) for E in Es)
        for kp in (2.0, 2.5, 3.0, 4.0):
            assert (kp - 1) ** 2 >= rho / 2
            for _ in range(5):
                x = RNG.normal(size=DIM) + 1j * RNG.normal(size=DIM)
                x /= np.linalg.norm(x)
                s = float(np.linalg.norm(T @ x) ** 2)
                r = T.conj().T @ (T @ x) - kp ** 2 * x
                val = (kp - 1) * (rho * kp ** 2 + rho * s - 2 * kp * s) + 2 * kp * (rho + M) ** 2 * np.linalg.norm(r)
                worst = min(worst, float(val))
                count += 1
    B.update(n_tests=count, min_value=worst)
    finite([worst])
    check("KEY: single-vector inequality of `key_inequality` (rho = 2)", worst >= -1e-9,
          f"min value {worst:.3e} over {count} tests")
    return B


def blk_r2ii():
    B = {}
    rhos = np.linspace(0.05, 6.0, 600)
    bound = np.maximum(rhos, 1 + np.sqrt(rhos / 2))
    at2 = float(max(2.0, 1 + math.sqrt(1.0)))
    diff = rhos - (1 + np.sqrt(rhos / 2))
    cross = float(rhos[np.argmin(np.abs(diff))])
    B.update(bound_at_rho_2=at2, crossing_rho_grid=cross, bound_min=float(bound.min()))
    finite(bound)
    check("R2II: max(rho, 1 + sqrt(rho/2)) = 2 at rho = 2", abs(at2 - 2) < 1e-15)
    check("R2II: the branches cross at rho = 2", abs(cross - 2) < 0.01, f"grid crossing {cross:.4f}")
    return B


def main():
    insts = []
    for _ in range(N_TRIALS):
        A = np.triu(RNG.normal(size=(DIM, DIM)) + 1j * RNG.normal(size=(DIM, DIM)))
        insts.append(build_instance(A))
    print(f"  (instances: {time.time() - T0:.1f}s)")
    RESULTS["blocks"]["DIL"] = blk_dil(insts)
    RESULTS["blocks"]["LEM"] = blk_lemma(insts)
    RESULTS["blocks"]["STEP"] = blk_step(insts)
    RESULTS["blocks"]["R2I"] = blk_r2i(insts)
    RESULTS["blocks"]["KEY"] = blk_key(insts)
    RESULTS["blocks"]["R2II"] = blk_r2ii()
    RESULTS["checks"] = CHECKS
    RESULTS["nan_count"] = NAN_COUNT
    RESULTS["runtime_s"] = time.time() - T0
    npass = sum(c["pass"] for c in CHECKS)
    ok = npass == len(CHECKS) and NAN_COUNT == 0
    RESULTS["status"] = "PASS" if ok else "FAIL"
    with open(os.path.join(OUTDIR, STEM + "_results.json"), "w") as f:
        json.dump(RESULTS, f, indent=2, default=str)
    L = RESULTS["blocks"]
    lines = [
        "# Perturbed 2-dilations (Lorist-Schwenninger, arXiv:2608.03841): numerical companion",
        "",
        f"{N_TRIALS} upper-triangular 3x3 complex matrices; disk domains with a 10% margin around W(A); "
        f"{NQ}-point boundary quadrature; degree-2 Blaschke products locally maximizing ||f(A)||; "
        f"powers n <= {N_POW}.",
        "",
        f"- max ||f(A)|| = {L['LEM']['max_norm_T']:.6f} (bound 2)",
        f"- m_1 < 0 in {L['LEM']['n_m1_negative']}/{N_TRIALS} instances, min m_1 = {L['LEM']['m1_min']:.4f}",
        f"- min slack of the one-step bound: {L['STEP']['min_step_slack']:.3e}; of the telescoped bound: "
        f"{L['STEP']['min_telescoped_slack']:.3e}",
        "",
        "Caveats: the extremal functions are local maximizers among degree-2 Blaschke products; "
        "sup_n ||E_n|| is only sampled for n <= N; the domains are disks, not W(A) itself.",
        "",
        "## Checks",
    ]
    for c in CHECKS:
        lines.append(f"- [{'x' if c['pass'] else ' '}] {c['name']} {c['detail']}")
    with open(os.path.join(OUTDIR, STEM + "_report.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{'PASS' if ok else 'FAIL'}: {npass}/{len(CHECKS)} checks, NaN={NAN_COUNT}, runtime={RESULTS['runtime_s']:.1f}s")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
