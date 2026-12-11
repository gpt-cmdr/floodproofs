"""Run the two SWMM reproducers on one or more command-line engines and print the evidence.

usage:  python -I verify_reproducers.py [--workdir DIR] LABEL=path/to/runswmm [LABEL=path ...]

Any engine with the "<input> <report> <output>" command line works (EPA runswmm, openswmm).
Standard library only. Run files are written to a temporary directory and removed.
Values in the diverged (non-converging) regime depend on the compiler; the pass/fail
pattern is the evidence, not the exact digits.
"""
import argparse, pathlib, re, struct, subprocess, tempfile

HERE = pathlib.Path(__file__).resolve().parent
SLOT = (HERE / "slot_surcharge_varstep_divergence.inp").read_text()
ORIF = (HERE / "side_orifice_nonmonotone.inp").read_text()

# (routing step s, VARIABLE_STEP, MAX_TRIALS or None for the default of 8)
CASES = [(5, 0, None), (20, 0, None), (22, 0, None), (23, 0, None), (24, 0, None),
         (25, 0, None), (30, 0, None), (60, 0, None),
         (23, 0, 200), (23.5, 0, 200), (23.7, 0, 200), (24, 0, 200),
         (30, 0.75, None), (60, 0.75, None), (30, 0.75, 200), (60, 0.75, 200)]


def set_option(deck, name, value):
    new, n = re.subn(rf"(?m)^({name}\s+)\S+", rf"\g<1>{value}", deck)
    return new if n else deck.replace("[OPTIONS]\n", f"[OPTIONS]\n{name:<20} {value}\n")


def run(exe, deck, work):
    (work / "m.inp").write_text(deck)
    for ext in ("rpt", "out"):
        (work / f"m.{ext}").unlink(missing_ok=True)
    subprocess.run([exe, "m.inp", "m.rpt", "m.out"], cwd=work, capture_output=True,
                   timeout=600, check=False)
    rpt = (work / "m.rpt").read_text(errors="replace")
    if "ERROR" in rpt or "Analysis ended" not in rpt:
        raise RuntimeError(f"{exe} failed:\n{rpt[-1500:]}")
    return rpt


def summary(rpt):
    def grab(pattern, text=rpt):
        m = re.search(pattern + r"[\s.]*:?\s*(-?[\d.]+)", text)
        return float(m.group(1)) if m else float("nan")
    routing = rpt[rpt.index("Flow Routing Continuity"):]
    return (grab(r"Continuity Error \(%\)", routing), grab("Minimum Time Step"),
            grab("Average Time Step"), grab("Maximum Time Step"),
            grab("Average Iterations per Step"), grab("% of Steps Not Converging"))


def series(path):
    """(S1 depth, OR1 flow) per reporting period from a SWMM binary output file."""
    b = path.read_bytes()
    nsub, nnode, nlink, npol = struct.unpack_from("<4i", b, 12)
    _, _, start, periods, _, _ = struct.unpack_from("<6i", b, len(b) - 24)
    nodevars, linkvars = 6 + npol, 5 + npol
    floats = nsub * (8 + npol) + nnode * nodevars + nlink * linkvars + 15
    rows = []
    for p in range(periods):
        v = struct.unpack_from(f"<{floats}f", b, start + p * (8 + 4 * floats) + 8)
        rows.append((v[nsub * (8 + npol)], v[nsub * (8 + npol) + nnode * nodevars]))
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workdir", help="parent folder for temporary run files")
    ap.add_argument("engines", nargs="+", metavar="LABEL=PATH")
    args = ap.parse_args()
    engines = [(label, str(pathlib.Path(path).resolve()))
               for label, path in (e.split("=", 1) for e in args.engines)]

    for label, exe in engines:
        with tempfile.TemporaryDirectory(dir=args.workdir) as tmp:
            work = pathlib.Path(tmp)
            print(f"\n=== {label} :: slot_surcharge_varstep_divergence.inp")
            print("ROUTING_STEP VARIABLE_STEP trials | continuity%    dt min / avg / max   iters  %nonconv")
            for dt, var, trials in CASES:
                deck = set_option(set_option(SLOT, "ROUTING_STEP", dt), "VARIABLE_STEP", var)
                if trials:
                    deck = set_option(deck, "MAX_TRIALS", trials)
                c, lo, avg, hi, it, nc = summary(run(exe, deck, work))
                print(f"{dt:>12} {var:>13} {trials or 8:>6} | {c:11.3f}  {lo:6.2f} {avg:6.2f} {hi:6.2f}  {it:6.2f}  {nc:7.2f}")

            print(f"\n=== {label} :: side_orifice_nonmonotone.inp")
            run(exe, ORIF, work)
            rows = series(work / "m.out")
            print("  time(s)   head above crest (ft)   orifice flow (cfs)")
            drops, previous = [], None
            for k, (head, flow) in enumerate(rows, 1):
                mark = ""
                if previous and head > previous[0] and flow < previous[1] - 1e-3:
                    drops.append((previous, (head, flow)))
                    mark = "   <-- head up, flow down"
                print(f"  {20 * k:7d}   {head:21.4f}   {flow:18.4f}{mark}")
                previous = (head, flow)
            if drops:
                (h0, q0), (h1, q1) = drops[0]
                print(f"  NON-MONOTONE: head {h0:.4f} -> {h1:.4f} ft, flow {q0:.4f} -> {q1:.4f} cfs "
                      f"({100 * (q1 / q0 - 1):+.1f} %)")
            else:
                print("  monotone: flow never decreased while head rose")


if __name__ == "__main__":
    main()
