"""Solves the probe's plans with the released fast-unsteady program and reads its water balance.

Usage: `python run_release.py <PROGRAM> <PROBE_OUT_DIR> <RECEIPT.json>`. The balance file holds the
storage of every cell, dry ones included, and the water booked in, after each accepted step. The
errors are recomputed here from those two columns and compared with the program's own.
"""

import csv
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

PLANS = ["prism_wave", "subgrid_wave", "subgrid_wide", "subgrid_withdrawal", "subgrid_theta_06",
         "subgrid_courant", "knot_below_bed"]
RUNS = [(plan, solver, False) for plan in PLANS for solver in ("mkl", "faer", "amg")]
RUNS += [(plan, "mkl", True) for plan in PLANS]


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def environment(**extra):
    kept = {k: v for k, v in os.environ.items() if not k.startswith("FAST_UNSTEADY")}
    return kept | extra


def inflow(seconds):
    """The fixture's flood wave (`channel::wave(400.0)`), linear between 300 s ordinates."""
    k = min(int(seconds // 300), 23)
    a, b = (20 + 400 / (1 + ((j - 8) / 4) ** 2) for j in (k, k + 1))
    return a + (b - a) * (seconds - 300 * k) / 300


def booking(rows, theta):
    """Splits the step errors of a run with theta below one, from its own rows.

    The solver takes the normal-depth outflow Q_k of a step whole; the balance books
    theta Q_k + (1 - theta) Q_(k-1). With the inflow known, the rows give every Q_k. What the
    storage gained beyond the inflow less Q_k is water the solver made; the rest is booking.
    """
    before, end, made, shifted = 0.0, 0.0, [], []
    for row in rows:
        seconds = float(row["end_s"]) - end
        end = float(row["end_s"])
        entered, gained = float(row["net_in_ft3"]), float(row["step_error_ft3"])
        booked = inflow(end) - entered / seconds
        flow = (booked - (1 - theta) * before) / theta
        shifted.append(-(1 - theta) * seconds * (flow - before))
        made.append(gained - shifted[-1])
        before = flow
    return {
        "booking_sum_ft3": sum(shifted), "largest_booking_error_ft3": max(shifted, key=abs),
        "water_made_ft3": sum(made), "largest_water_made_in_a_step_ft3": max(made),
        "least_water_made_in_a_step_ft3": min(made),
        "steps_making_over_1_ft3": sum(m > 1 for m in made),
    }


def solve(program, plans, run):
    plan, solver, strict = run
    source = plans / plan / "Channel.p01.tmp.hdf"
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        balance, out = folder / "balance.csv", folder / "Channel.p01.hdf"
        command = [program, "solve", source, "--out", out, "--solver", solver, "--threads", "1"]
        extra = {"FAST_UNSTEADY_VOLUME_BALANCE": str(balance)}
        if strict:
            command += ["--allow-unqualified-feature", "solver.strict_volume"]
            extra["FAST_UNSTEADY_STRICT_VOLUME"] = "1"
        done = subprocess.run(command, env=environment(**extra), capture_output=True, text=True)
        record = {"plan": plan, "solver": solver, "strict_volume": strict,
                  "exit_code": done.returncode}
        if done.returncode or not balance.is_file():
            report = json.loads(done.stdout[done.stdout.index("{"):])
            return record | {"refusals": [r["detail"] for r in report["refusals"]],
                             "output_written": report["output_written"]}
        rows = list(csv.DictReader(balance.open(encoding="utf-8")))
    storage, entered = ([Q(r[c]) for r in rows] for c in ("storage_ft3", "net_in_ft3"))
    # The first row's own start is not in the file: its error is the program's.
    errors = [Q(rows[0]["step_error_ft3"])]
    errors += [storage[k] - storage[k - 1] - entered[k] for k in range(1, len(rows))]
    said = [Q(r["step_error_ft3"]) for r in rows]
    worst = max(range(len(errors)), key=lambda k: abs(errors[k]))
    return record | {
        "steps": len(rows),
        "largest_storage_ft3": float(max(storage)),
        "water_moved_in_ft3": float(sum(x for x in entered if x > 0)),
        "water_moved_out_ft3": float(-sum(x for x in entered if x < 0)),
        "largest_step_error_ft3": float(errors[worst]),
        "largest_step_error_step": worst + 1,
        "steps_with_error_over_1e-3_ft3": sum(abs(e) > Q(1, 1000) for e in errors),
        "steps_that_gain_water": sum(e > Q(1, 1000) for e in errors),
        "steps_that_lose_water": sum(e < -Q(1, 1000) for e in errors),
        "median_abs_step_error_ft3": float(sorted(map(abs, errors))[len(errors) // 2]),
        "sum_abs_step_error_ft3": float(sum(map(abs, errors))),
        "cumulative_error_ft3": float(sum(errors)),
        "reported_cumulative_error_ft3": float(rows[-1]["cumulative_error_ft3"]),
        "largest_gap_to_reported_step_error_ft3": float(max(
            abs(a - b) for a, b in zip(errors, said))),
        "theta_split": booking(rows, 0.6) if plan == "subgrid_theta_06" else None,
        "net_in_by_sign_steps": [sum(x > 0 for x in entered), sum(x < 0 for x in entered)],
    }


def main():
    program, plans, receipt = Path(sys.argv[1]).resolve(), Path(sys.argv[2]) / "plans", sys.argv[3]
    plans = plans.resolve()
    version = subprocess.run([program, "--version"], capture_output=True, text=True, check=True)
    with ThreadPoolExecutor(6) as pool:
        runs = list(pool.map(lambda run: solve(program, plans, run), RUNS))
    result = {
        "program_sha256": sha256(program),
        "version": version.stdout.strip(),
        "plans_sha256": {plan: {f.name: sha256(f) for f in sorted((plans / plan).iterdir())}
                         for plan in PLANS},
        "runs": runs,
    }
    assert all(math.isfinite(r.get("cumulative_error_ft3", 0.0)) for r in runs)
    Path(receipt).write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
