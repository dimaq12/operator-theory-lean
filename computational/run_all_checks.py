#!/usr/bin/env python3
"""Run all computational companions of the notes and summarise the results.

Each script is executed in a separate CPU-only, single-threaded subprocess. A script passes
when (i) it exits with status 0, (ii) neither its full stdout nor its full stderr contains
"FAIL:" or "Traceback", (iii) its JSON results file carries an explicit pass flag
(``all_pass`` is true, or ``status``/``verdict`` equals "PASS"), and (iv) that JSON file
contains no NaN or infinite number. Results are written to ``computational/results/``.

Usage:  python3 run_all_checks.py
"""
import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
SCRIPTS = [
    ("01_lp2_numerical_range", "Spatial numerical ranges on l_p^2 (Müller–Tomilov)"),
    ("02_horocycle_conditional_basis", "Horocycle semigroups on conditional bases (Zwart)"),
    ("03_small_kreiss_and_similarity", "Small Kreiss constants (Chalmoukis-Tsikalas-Yakubovich)"),
    ("04_tensor_products_and_diffusion", "Incomplete tensor products; slow diffusive modes"),
    ("05_rotation_hyperinvariant", "Irrational rotation cocycle (Müller–Tomilov)"),
    ("06_cogenerator_and_diagonal_pade", "Cogenerators and diagonal Padé schemes (Lorist-Meyries-Veraar)"),
    ("07_lp_block_sums_toeplitz_and_lp3_probe", "l_p block sums, tridiagonal Toeplitz operators, l_p^3 probe (Müller–Tomilov)"),
    ("08_crouzeix_perturbed_dilation", "Perturbed rho-dilations and the Crouzeix bound (Lorist-Schwenninger)"),
    ("09_small_kreiss_asymptotics_and_foguel", "Circular variation constants and block similarity bounds (Chalmoukis-Tsikalas-Yakubovich)"),
    ("10_invariant_subspaces_crouzeix2_and_toeplitz", "Numerical ranges, polynomial hulls and invariant subspaces (Müller–Tomilov)"),
]
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
           MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1")


def non_finite(obj):
    if isinstance(obj, float):
        return 0 if math.isfinite(obj) else 1
    if isinstance(obj, dict):
        return sum(non_finite(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(non_finite(v) for v in obj)
    return 0


def explicit_pass(data):
    if not isinstance(data, dict):
        return False
    if data.get("all_pass") is True:
        return True
    return any(data.get(k) == "PASS" for k in ("verdict", "status"))


def main():
    RESULTS.mkdir(exist_ok=True)
    rows, t_all = [], time.time()
    for stem, title in SCRIPTS:
        t0 = time.time()
        for suffix in ("_results.json", "_report.md"):   # never accept stale output
            (RESULTS / f"{stem}{suffix}").unlink(missing_ok=True)
        proc = subprocess.run([sys.executable, str(HERE / f"{stem}.py")], cwd=str(HERE), env=ENV,
                              capture_output=True, text=True)
        out_text = proc.stdout + "\n" + proc.stderr
        no_fail_text = ("FAIL:" not in out_text) and ("Traceback" not in out_text)
        bad, flag = None, False
        try:
            with open(RESULTS / f"{stem}_results.json") as fh:
                data = json.load(fh)
            bad = non_finite(data)
            flag = explicit_pass(data)
        except Exception as exc:  # noqa: BLE001
            print(f"  could not read results of {stem}: {exc!r}")
        has_report = (RESULTS / f"{stem}_report.md").is_file()
        ok = proc.returncode == 0 and no_fail_text and flag and bad == 0 and has_report
        rows.append({"script": stem, "title": title, "exit": proc.returncode, "pass": ok,
                     "no_fail_or_traceback": no_fail_text, "json_pass_flag": flag, "report_written": has_report,
                     "non_finite_values": bad, "seconds": round(time.time() - t0, 1)})
        print(f"[{'PASS' if ok else 'FAIL'}] {stem}  ({rows[-1]['seconds']} s)  {title}", flush=True)
        if not ok:
            print(proc.stdout[-2000:], proc.stderr[-2000:])
    n_pass = sum(r["pass"] for r in rows)
    total_bad = sum(r["non_finite_values"] or 0 for r in rows)
    any_unread = any(r["non_finite_values"] is None for r in rows)
    with open(RESULTS / "run_all_checks_summary.json", "w") as fh:
        json.dump({"checks": rows, "passed": n_pass, "total": len(rows), "non_finite_values": total_bad,
                   "seconds": round(time.time() - t_all, 1)}, fh, indent=2)
    all_ok = n_pass == len(rows) and total_bad == 0 and not any_unread
    print(f"SUMMARY: {n_pass}/{len(rows)} PASS, non-finite values: {total_bad}" if all_ok
          else f"SUMMARY: FAIL ({n_pass}/{len(rows)} passed, non-finite values: {total_bad})")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
