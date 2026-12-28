"""Judges the records of `mass-conservation-l2-probe` in rational arithmetic.

Every double in a record is read back exactly and every balance is a `fractions.Fraction`, so a
number below is the engine's own rounding and nothing of this script's. Values are turned into
floats only to print them. Usage: `python analyze.py <PROBE_OUT_DIR> <RECEIPT.json>`.
"""

import json
import math
import sys
from bisect import bisect_left
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from pathlib import Path

WEIGHT_FLOOR = Q(0.1)  # the engine's RESIDUAL_AREA_FRACTION, a double
ZERO = Q(0)


def storage(cell, z, curve="q"):
    """Volume and storage slope at stage `z`, by the engine's rules without rounding."""
    knots = cell[curve]
    if z > knots[-1][0]:
        return knots[-1][1] + (z - knots[-1][0]) * cell["surface_q"], cell["surface_q"]
    k = max(1, bisect_left(knots, z, key=lambda row: row[0]))
    (z0, v0), (z1, v1) = knots[k - 1], knots[k]
    slope = (v1 - v0) / (z1 - z0)
    return (v0 + (z - z0) * slope if z > z0 else ZERO), slope


def sqrt_up(x):
    """A double at least the square root of a nonnegative rational."""
    return math.nextafter(math.sqrt(x), math.inf) if x else 0.0


def multiply(ptr, col, values, x):
    """Product with the symmetric matrix whose upper triangle these rows store."""
    out = [ZERO] * len(x)
    for row in range(len(x)):
        out[row] += values[ptr[row]] * x[row]
        for i in range(ptr[row] + 1, ptr[row + 1]):
            out[row] += values[i] * x[col[i]]
            out[col[i]] += values[i] * x[row]
    return out


def positive_definite(ptr, col, values):
    """Exact LDL' of the symmetric matrix whose upper triangle these rows store."""
    n = len(ptr) - 1
    a = [{col[i]: values[i] for i in range(ptr[r], ptr[r + 1])} for r in range(n)]
    for k in range(n):
        if a[k].get(k, ZERO) <= 0:
            return False
        later = [(j, v) for j, v in a[k].items() if j > k and v]
        for i, vi in later:
            for j, vj in later:
                if j >= i:
                    a[i][j] = a[i].get(j, ZERO) - vi * vj / a[k][k]
    return True


def replaced_rows(trace, values, slopes):
    """Rows of a matrix whose diagonal is the surface area in place of zero."""
    ptr, col = trace.t["row_ptr"], trace.t["col_idx"]
    joined = {end for r in range(trace.n) for i in range(ptr[r] + 1, ptr[r + 1])
              if values[i] for end in (r, col[i])}
    return sum(slopes[r] == 0 and r not in joined and values[ptr[r]] == trace.cells[r]["surface"]
               for r in range(trace.n))


class Trace:
    def __init__(self, path):
        t = self.t = json.loads(path.read_text(encoding="utf-8"))
        self.cells, self.faces, self.n = t["cells"], t["faces"], len(t["cells"])
        for cell in self.cells:
            cell["surface_q"] = Q(cell["surface"])
            cell["q"] = [(Q(z), Q(v)) for z, v in cell["curve"]]
            if cell["exact_curve"]:
                cell["exact"] = [(Q(z), Q(v)) for z, v in cell["exact_curve"]]
        self.theta = Q(t["theta"])

    def ends(self, face):
        """Physical cells of a face with the sign of its flow in each."""
        return [(c, s) for c, s in zip(self.faces[face], (1, -1)) if c < self.n]

    def flow(self, face, term, old, new):
        """The one discharge of a face that the balance uses, positive along its normal."""
        if term[0] == "closed":
            return ZERO
        if term[0] == "flux":
            return Q(term[1])
        k = Q(term[1])
        if term[0] == "interior":
            a, b = self.faces[face]
            start, end, sign = old[a] - old[b], new[a] - new[b], 1
        else:
            (c, sign), = self.ends(face)
            start, end = old[c] - Q(term[2]), new[c] - Q(term[2])
        return sign * k * (self.theta * end + (1 - self.theta) * start)

    def balance(self, step, new, curve="q"):
        """Residual of each cell, the global defect and the outflow of each boundary face."""
        dt, old = Q(step["dt"]), [Q(z) for z in step["old"]]
        change = [storage(c, z, curve)[0] - storage(c, o, curve)[0]
                  for c, z, o in zip(self.cells, new, old)]
        residual = [v - dt * Q(s) for v, s in zip(change, step["sources"])]
        outflow, flows = [], []
        for face, term in enumerate(step["terms"]):
            q, ends = self.flow(face, term, old, new), self.ends(face)
            flows.append(q)
            for cell, sign in ends:
                residual[cell] += dt * sign * q
            if len(ends) == 1:
                outflow.append(ends[0][1] * q)
        defect = sum(change) + dt * sum(outflow, ZERO) - dt * sum(map(Q, step["sources"]))
        return residual, defect, outflow, flows


def study(trace):
    t, n = trace.t, trace.n
    big = Counter()       # largest values
    count = Counter()
    low = {}
    top = lambda name, v: big.__setitem__(name, max(big[name], float(v)))
    least = lambda name, v: low.__setitem__(name, min(low.get(name, math.inf), float(v)))
    drift = drift_abs = throughput = ZERO
    source = dict.fromkeys(("cells_the_test_covers", "cells_the_test_skips",
                            "steps_not_solved", "raising_stages_to_the_bed",
                            "boundary_flow_after_raising"), ZERO)
    always_dry = [True] * n
    per_solve = []
    worst_l2 = 0.0
    previous = None
    beds = [c["bed"] for c in trace.cells]
    slots = {}
    ptr, col = t["row_ptr"], t["col_idx"]
    for f, cells in enumerate(trace.faces):
        if max(cells) < n:
            slots.setdefault((min(cells), max(cells)), []).append(f)
    for step in t["steps"]:
        count["steps"] += 1
        count["steps_without_a_solve"] += step["iterations"] == 0
        count["steps_not_linked_to_the_previous_state"] += previous not in (None, step["old"])
        previous = step["new"]
        dt = Q(step["dt"])
        raw = list(step["old"])
        solves = []
        for system in step["systems"] or []:
            count["systems"] += 1
            # 1, 5: the assembled right side against the balance with one flow per face.
            exact, defect, _, _ = trace.balance(step, [Q(z) for z in raw])
            rhs = [Q(b) for b in system["rhs"]]
            top("rhs_minus_single_flow_balance_ft3", max(abs(a + b) for a, b in zip(exact, rhs)))
            top("rhs_sum_plus_defect_ft3", abs(sum(rhs) + defect))
            # 3: the matrix, entry by entry.
            values, theta_dt = [Q(v) for v in system["values"]], trace.theta * dt
            row_sum = [ZERO] * n
            for row in range(n):
                count["diagonals_not_stored_first"] += col[ptr[row]] != row
                for i in range(ptr[row] + 1, ptr[row + 1]):
                    count["offdiagonals"] += 1
                    count["lower_triangle_entries"] += col[i] <= row
                    count["offdiagonals_positive"] += values[i] > 0
                    weight = sum(theta_dt * Q(step["terms"][f][1]) for f in slots[row, col[i]]
                                 if step["terms"][f][0] == "interior")
                    top("offdiagonal_error", abs(values[i] + weight))
                    row_sum[row] += values[i]
                    row_sum[col[i]] += values[i]
            stage_weight = [ZERO] * n
            for f, term in enumerate(step["terms"]):
                if term[0] == "stage":
                    stage_weight[trace.ends(f)[0][0]] += theta_dt * Q(term[1])
            residual_ax = ZERO
            before = [Q(z) for z in raw]
            raw = [z + d for z, d in zip(raw, system["delta"])]
            after = [Q(z) for z in raw]
            # The change of stage as stored, which rounds the solver's correction.
            delta = [b - a for a, b in zip(before, after)]
            slopes = [storage(c, z)[1] for c, z in zip(trace.cells, before)]
            if min(slopes) == 0:
                # MC.2c: definite although some cells store nothing, by exact elimination.
                count["systems_with_zero_storage_slopes"] += 1
                count["zero_storage_slopes"] += slopes.count(0)
                count["zero_slope_systems_positive_definite"] += positive_definite(ptr, col, values)
            for row in range(n):
                diagonal = values[ptr[row]]
                excess = diagonal + row_sum[row]
                least("storage_slope_ft2", slopes[row])
                if slopes[row] == stage_weight[row] == row_sum[row] == 0:
                    # The engine writes the surface area where the diagonal would be zero.
                    count["zero_diagonals_replaced"] += 1
                    slopes[row] = trace.cells[row]["surface_q"]
                slope = slopes[row]
                least("diagonal_excess_ft2", excess)
                top("diagonal_excess_minus_storage_and_boundary_ft2",
                    abs(excess - slope - stage_weight[row]))
            # MC.3d: inner residual, and the defect after the update.
            inner = [a - b for a, b in zip(multiply(ptr, col, values, delta), rhs)]
            norm = sqrt_up(sum(r * r for r in inner))
            scale = sqrt_up(sum(b * b for b in rhs))
            # The solver's own answer, and the change of stage that was stored: adding a small
            # correction to a stage near 100 ft rounds it, and MC.3d needs what was stored.
            asked = [Q(d) for d in system["delta"]]
            own = sqrt_up(sum((a - b) ** 2 for a, b in zip(multiply(ptr, col, values, asked), rhs)))
            top("solver_residual_l2_ft3", own)
            top("solver_residual_relative", own / scale if scale else 0.0)
            top("stored_update_residual_l2_ft3", norm)
            # The bound is for exact entries: the measured rounding of the right side and of the
            # matrix's column sums comes on top of it.
            rounding = sum(abs(a + b) for a, b in zip(exact, rhs)) + sum(
                abs((values[ptr[i]] + row_sum[i] - slopes[i] - stage_weight[i]) * delta[i])
                for i in range(n))
            secant = sum(abs(storage(c, b)[0] - storage(c, a)[0] - s * d)
                         for c, a, b, s, d in zip(trace.cells, before, after, slopes, delta))
            _, updated, _, _ = trace.balance(step, after)
            bound = Q(sqrt_up(Q(n))) * Q(norm) + secant
            count["mc3d_past_bound"] += abs(updated) > bound
            count["mc3d_past_bound_and_measured_rounding"] += abs(updated) > bound + rounding
            top("mc3d_excess_over_bound_ft3", abs(updated) - bound)
            solves.append([scale, own, norm, float(secant), float(abs(updated))])
        new = step["new"]
        per_solve.append(solves)
        if step["systems"] is not None:
            assert raw == step["solved"]
        raw = step["solved"]
        count["steps_rebuilt_bit_for_bit"] += [max(z, b) for z, b in zip(raw, beds)] == new
        # 2: volume at the solved stage and at the floored one.
        for cell, z, floored in zip(trace.cells, raw, new):
            if z != floored:
                count["floored_cells"] += 1
                top("floor_depth_ft", floored - z)
                top("floor_volume_change_ft3",
                    abs(storage(cell, Q(floored))[0] - storage(cell, Q(z))[0]))
        # 4, 8: the balance at the stage the last solve left and at the one the step returned,
        # split into the cells the engine's test covers and the rest: it skips the cells at or
        # below their bed unless the strict test is on. A step without a solve tests nothing, also
        # under the strict test. It is counted apart, as `not_solved`.
        tau = Q(t["volume_tolerance"])
        ran = step["iterations"] > 0
        assert ran or raw == new
        for name, stages in (("solved", raw), ("returned", new)) if ran else (("not_solved", new),):
            state = [Q(z) for z in stages]
            residual, defect, outflow, flows = trace.balance(step, state)
            count["telescoping_failures"] += sum(residual) != defect
            weight = [max(storage(c, z)[1], WEIGHT_FLOOR * c["surface_q"])
                      for c, z in zip(trace.cells, state)]
            covered = [ran and (t["strict"] or z > b) for z, b in zip(stages, beds)]
            depth = [abs(r) / w for r, w in zip(residual, weight)]
            tested = max((d for d, w in zip(depth, covered) if w), default=ZERO)
            untested = sum((abs(r) for r, w in zip(residual, covered) if not w), ZERO)
            accepted = tested <= tau
            top(f"{name}_tested_residual_ft", tested)
            top(f"{name}_untested_residual_ft",
                max((d for d, w in zip(depth, covered) if not w), default=ZERO))
            top(f"{name}_untested_residual_sum_ft3", untested)
            count[f"{name}_steps"] += 1
            if ran:
                count[f"{name}_steps_tested_within_tolerance"] += accepted
            count[f"{name}_untested_cells"] += covered.count(False)
            count[f"{name}_untested_cells_over_1e-6_ft3"] += sum(
                abs(r) > Q(1, 10**6) and not w for r, w in zip(residual, covered))
            count[f"{name}_dry_cells"] += sum(z <= b for z, b in zip(stages, beds))
            norm = sqrt_up(sum(r * r for r in residual))
            top(f"{name}_residual_l2_ft3", norm)
            top(f"{name}_defect_ft3", abs(defect))
            count[f"{name}_mc3a_violations"] += abs(defect) > Q(sqrt_up(Q(n))) * Q(norm)
            cellwise = sum((tau * a for a, w in zip(weight, covered) if w), ZERO) + untested
            count[f"{name}_mc3b_violations_where_accepted"] += accepted and abs(defect) > cellwise
            if name == "not_solved":
                solved, left = flows, defect
                source["steps_not_solved"] += defect
            elif name == "solved":
                solved, left = flows, defect
                covered_sum = sum((r for r, w in zip(residual, covered) if w), ZERO)
                source["cells_the_test_covers"] += covered_sum
                source["cells_the_test_skips"] += defect - covered_sum
            least("test_weight_ft2", min(weight))
        worst_l2 = max(worst_l2, norm)
        # The rest arises when the engine raises stages to the bed: in the cells raised, whose
        # table may start lower, and in the boundary flow at the stages returned.
        raised = sum((storage(c, Q(z))[0] - storage(c, Q(r))[0]
                      for c, z, r in zip(trace.cells, new, raw)), ZERO)
        source["raising_stages_to_the_bed"] += raised
        source["boundary_flow_after_raising"] += defect - left - raised
        always_dry = [d and z == b for d, z, b in zip(always_dry, new, beds)]
        # 5: signs at the boundary.
        count["boundary_outflows"] += sum(q > 0 for q in outflow)
        count["boundary_inflows"] += sum(q < 0 for q in outflow)
        for f, term in enumerate(step["terms"]):
            if term[0] == "stage" and term[1] > 0:
                (_, sign), = trace.ends(f)
                count["stage_face_outflows"] += sign * flows[f] > 0
                count["stage_face_inflows"] += sign * flows[f] < 0
        count["negative_sources"] += sum(s < 0 for s in step["sources"])
        # 1: the discharge the step reports against the one its balance used.
        for f, (reported, used) in enumerate(zip(step["discharge"], solved)):
            gap = abs(Q(reported) - used)
            kind = "interior" if len(trace.ends(f)) == 2 else "boundary"
            top(f"reported_minus_solved_{kind}_cfs", gap)
            top(f"reported_minus_solved_{kind}_ft3", gap * dt)
            count[f"reported_differs_{kind}_faces"] += gap > Q(1, 10**9)
        drift += defect
        drift_abs += abs(defect)
        throughput += dt * (sum(map(abs, outflow)) + sum(abs(Q(s)) for s in step["sources"]))
    k = len(t["steps"])
    count["cells_never_wet"] = sum(always_dry) if k else 0
    assert sum(source.values()) == drift
    # 10: the same states on the tables that the perturbed ones stand for.
    table = None
    if "exact" in trace.cells[0]:
        errors, stage_spread, worst, violations, attained = [], 0.0, 0.0, 0, 0.0
        seen = [[] for _ in range(n)]
        for step in t["steps"]:
            old, new = ([Q(z) for z in step[x]] for x in ("old", "new"))
            held = [(storage(c, z)[0], storage(c, z, "exact")[0]) for c, z in zip(trace.cells, new)]
            for i, (v, e) in enumerate(held):
                if e > 0:
                    seen[i].append(v / e - 1)
                    errors.append(float(v / e - 1))
            residual, defect, _, _ = trace.balance(step, new)
            true = trace.balance(step, new, "exact")[1]
            norm = sqrt_up(sum(r * r for r in residual))
            shift = ZERO
            for i, c in enumerate(trace.cells):
                change = storage(c, new[i], "exact")[0] - storage(c, old[i], "exact")[0]
                # One factor per cell, as the theorem has it: the cell's own at the new stage.
                # A cell that drained keeps the last factor it had.
                factor = seen[i][-1] if seen[i] else ZERO
                shift += abs(factor) * abs(change)
            bound = Q(math.sqrt(n) * norm) + shift
            worst = max(worst, float(abs(true)))
            violations += abs(true) > bound * (1 + Q(1, 10**12))
        for factors in seen:
            if factors:
                stage_spread = max(stage_spread, float(max(factors) - min(factors)))
        histogram = Counter(math.floor(e / 0.02) * 2 for e in errors)
        table = {
            "samples": len(errors),
            "signed_error_histogram_percent": {
                f"[{b},{b + 2})": histogram[b] for b in sorted(histogram)},
            "mean_signed_error": math.fsum(errors) / len(errors),
            "smallest": min(errors), "largest": max(errors),
            "largest_spread_over_stage_in_one_cell": stage_spread,
            "largest_defect_on_reference_table_ft3": worst,
            "steps_past_mc4d_bound_with_one_factor_per_cell": violations,
        }
    # A step the engine refused: what it said, and the matrix of its last system.
    refused = t["refused"]
    if refused:
        values = [Q(v) for v in refused["systems"][-1]["values"]]
        slopes = [storage(c, Q(z))[1] for c, z in zip(trace.cells, refused["old"])]
        refused = {
            "message": refused["message"], "systems": len(refused["systems"]),
            "zero_storage_slopes_at_start": slopes.count(0),
            # Rows without an off-diagonal entry that hold the surface area on the diagonal although
            # the table has no slope there.
            "zero_diagonals_replaced": sum(
                replaced_rows(trace, s["values"], slopes) for s in refused["systems"]),
            # The quadratic form at the constant vector, which MC.2d makes zero.
            "energy_of_constant_vector": float(sum(
                v * (1 if i in ptr else 2) for i, v in enumerate(values))),
            "largest_diagonal": float(max(values[i] for i in ptr[:-1])),
            "positive_definite": positive_definite(ptr, col, values),
        }
    return {
        "refused": refused,
        "cells": n, "theta": t["theta"], "strict": t["strict"], "krylov_tolerance": t["krylov"],
        "counts": dict(sorted(count.items())),
        "largest": dict(sorted(big.items())),
        "smallest": dict(sorted(low.items())),
        "run": {
            "drift_ft3": float(drift), "sum_abs_defect_ft3": float(drift_abs),
            "boundary_and_source_volume_ft3": float(throughput),
            "made_by_ft3": {name: float(v) for name, v in source.items()},
            "mc3c_bound_k_sqrt_n_eps_ft3": k * math.sqrt(n) * worst_l2,
            "mc3c_holds": abs(drift) <= Q(k * math.sqrt(n) * worst_l2) * (1 + Q(1, 10**12)),
        },
        "solves": per_solve if t["krylov"] else None,
        "table": table,
    }


def rank_and_gap(first_u, first_v, first_sum):
    """How far the third vector lies from the span of the other two, relative to its length."""
    u, v, s = ([Q(x) for x in w] for w in (first_u, first_v, first_sum))
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    a, b, c = dot(u, u), dot(u, v), dot(v, v)
    det = a * c - b * b
    x, y = (dot(u, s) * c - dot(v, s) * b) / det, (dot(v, s) * a - dot(u, s) * b) / det
    rest = [w - x * p - y * q for w, p, q in zip(s, u, v)]
    return math.sqrt(dot(rest, rest) / dot(s, s))


def preconditioners(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    j, amg = data["jacobi"], data["amg"]
    diagonal = [Q(j["values"][i]) for i in j["row_ptr"][:-1]]
    spread = 0.0
    for right, first in ((j["u"], j["first_u"]), (j["v"], j["first_v"])):
        steps = [Q(x) * d / Q(b) for x, d, b in zip(first, diagonal, right) if b]
        spread = max(spread, float((max(steps) - min(steps)) / abs(steps[0])))
        assert all((b == 0) == (x == 0) for b, x in zip(right, first))
    return {
        "jacobi": {
            "n": j["n"], "smallest_diagonal": float(min(diagonal)),
            "relative_spread_of_first_iterate_times_diagonal_over_b": spread,
            "sum_outside_span": rank_and_gap(j["first_u"], j["first_v"], j["first_sum"]),
            "repeat_bit_equal": j["first_u"] == j["first_u_again"],
        },
        "amg": [{
            "n": m["n"], "levels": m["levels"], "iterations": m["iterations"],
            "iterations_to_1e-10": m["full_iterations"],
            "sum_outside_span": rank_and_gap(m["first_u"], m["first_v"], m["first_sum"]),
            "repeat_bit_equal": m["first_u"] == m["first_u_again"],
        } for m in amg],
    }


def tables(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    curves = {name: [(Q(z), Q(v)) for z, v in rows] for name, rows in data["curves"]}
    out = {}
    for row in data["rows"]:
        cell = {"q": curves[row["table"]], "surface_q": Q(data["surface"])}
        z, level = Q(row["stage"]), Q(row["inverse_stage"])
        volume, slope = storage(cell, z)
        r = out.setdefault(row["table"], Counter())
        r["samples"] += 1
        r["largest_volume_error_ft3"] = max(
            r["largest_volume_error_ft3"], float(abs(Q(row["volume"]) - volume)))
        r["slope_mismatches"] += abs(Q(row["slope"]) - slope) > Q(1, 10**9)
        if volume == 0:
            r["stages_at_or_below_first_knot"] += 1
            r["those_inverted_to_first_knot"] += level == cell["q"][0][0]
            continue
        # The equal-volume stage of MC.4c: volume scaled by 1 + delta at the inverted stage.
        delta = Q(row["delta"])
        back = (1 + delta) * storage(cell, level)[0]
        r["largest_equal_volume_error_ft3"] = max(
            r["largest_equal_volume_error_ft3"], float(abs(back - volume)))
        # The largest slope anywhere, the surface area above the table included.
        steepest = max([cell["surface_q"]] + [(b[1] - a[1]) / (b[0] - a[0])
                                              for a, b in zip(cell["q"], cell["q"][1:])])
        # The perturbed tables are float32: what the volumes miss each other by comes off.
        need = (abs(delta) * volume - abs(back - volume)) / (1 + delta)
        r["below_mc4c_with_largest_slope"] += abs(level - z) * steepest < need
        r["below_mc4c_with_surface_area"] += abs(level - z) * cell["surface_q"] < need
        if delta == 0:
            r["largest_unperturbed_stage_move_ft"] = max(
                r["largest_unperturbed_stage_move_ft"], float(abs(level - z)))
    clamps = {}
    for row in data["clamps"]:
        r = clamps.setdefault(row["shape"], Counter())
        r["samples"] += 1
        r["first_knot_minus_bed_ft"] = row["first_knot"] - row["bed"]
        r["volume_changed"] += row["volume"] != row["volume_after_floor"]
        r["largest_volume_added_ft3"] = max(
            r["largest_volume_added_ft3"], row["volume_after_floor"] - row["volume"])
    return {"inverse": out, "clamps": clamps, "zero_surface_refusal": data["zero_surface_refusal"]}


def judge(path):
    return study(Trace(path))


def main():
    source, receipt = Path(sys.argv[1]), Path(sys.argv[2])
    paths = sorted(source.glob("trace_*.json"))
    with ProcessPoolExecutor(8) as pool:
        cases = dict(zip([p.stem.removeprefix("trace_") for p in paths], pool.map(judge, paths)))
    result = {
        "cases": cases,
        "backends": json.loads((source / "backend_parity.json").read_text(encoding="utf-8")),
        "preconditioners": preconditioners(source / "preconditioners.json"),
        "storage_tables": tables(source / "storage_tables.json"),
    }
    receipt.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
