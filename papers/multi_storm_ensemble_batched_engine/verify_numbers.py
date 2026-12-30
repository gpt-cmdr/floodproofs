"""Audit the published snapshot, optionally reading the four original archives."""
import argparse
import json
import re
import tempfile
from pathlib import Path
from statistics import mean

from figures import make_figures
from results import campaign_table, find, findings
from stage_c import CARDS, FIXED, check, costs, digest, extract

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parents[1]
LEDGER = ROOT / "registry/campaign_ledger.json"


def file_hash(path):
    return digest(path.read_bytes().replace(b"\r\n", b"\n"))


def strings(rows):
    return [{k: str(v) for k, v in row.items()} for row in rows]


def verify_runs(d):
    check(len(d["cpu"]) == 144 and len(d["single_storm"]) == 40, "C1 coverage")
    for r in d["single_storm"]:
        case, cores = r["case"], r["cores"]
        def matching(row):
            return row["case"] == case and row["cores"] == cores

        native = [x for x in d["native"] if matching(x) and
                  (cores == "16" or not x["tag"].startswith("native-"))]
        cpu = [x for x in d["cpu"] if matching(x) and x["solver_ran"] == r["shipped_default_solver"]
               and x["follow_ras_exactly"] == "False" and x["cn_loss_mode"] != "linux"]
        for name, runs in (("native702", native), ("cpu", cpu)):
            check(len(runs) == int(r[name+"_runs"]), (case, cores, name, "n"))
            value = mean(float(x["wall_s"]) for x in runs)
            check(abs(value-float(r[name+"_wall_s"])) <= .000501, (case, cores, name, value))
        ratio = mean(float(x["wall_s"]) for x in native) / mean(float(x["wall_s"]) for x in cpu)
        check(abs(ratio-float(r["cpu_x"])) < .00051, (case, cores, "speedup", ratio))
        for card in CARDS:
            runs = [x for x in d["mode1"] if x["card"] == card and x["case"] == case
                    and x["group"] == "corpus" and cores == "8"]
            check([x["wall_s"] for x in runs] == ([r[card+"_wall_s"]] if r[card+"_wall_s"] else []),
                  (case, cores, card))
            if runs and case != FIXED:
                speed = float(r["native702_wall_s"]) / float(runs[0]["wall_s"])
                check(f"{speed:.2f}" == r[card+"_x"], (card, case, speed))
            else:
                check(not r[card+"_x"], (card, case, "no headline ratio"))
    check(len(d["convergence"]) == 13, "paired comparisons")
    for r in d["convergence"]:
        for mode, suffix in (("converged", ""), ("exact", "-exact")):
            name = r["case"] + "-" + r["solver"] + suffix + "-8c-r1"
            run = find(d["cpu"], tag=name)
            for k in ("wall_s", "steps_not_converged"):
                check(r[mode+"_"+k] == run[k], (name, k))
        check(abs(float(r["converged_wall_s"])/float(r["exact_wall_s"]) -
                  float(r["converged_over_exact_wall"])) < .000051, r["case"])
    check(all(x["exit_code"] == "0" and x["dss"] == "written" for x in d["cpu"]), "CPU DSS")
    for r in d["guadalupe"]:
        source = r["platform"] if r["platform"] in ("cpu", "native") else "mode1"
        raw = find(d[source], tag=r["tag"])
        for key in ("case", "cores", "wall_s", "init_s", "peak_rss_gib", "peak_vram_mib"):
            check(r[key] == raw.get(key, ""), (r["tag"], key))


def verify_campaign(d):
    storms = d["midg02_storms"]
    check([x["storm_id"] for x in storms] == [f"mc_{i:03}" for i in range(100)], "MC coverage")
    for i, s in enumerate(storms):
        check(int(s["batch_idx"]) == i//10 and s["storm_ok"] == s["wse_finite"] == "True"
              and s["storm_exit_code"] == "4" and float(s["rain_scale"]) == 1, s["storm_id"])
    check(len(d["midg02_native"]) == len(d["kalamazoo32"]) == 4, "native sampling")
    for i, b in enumerate(d["midg02_batches"]):
        j = (i % 10) * 10
        check(b["first"] == storms[j]["storm_id"] and b["last"] == storms[j+9]["storm_id"]
              and b["card"] == ("a10" if i < 10 else "a100") and b["storms"] == "10"
              and b["dss"] == "omitted" and b["member_warning"] == "4" and b["rc"] == "0", i)
    check(len(d["midg02_batches"]) == 11 and strings(costs(d)) == d["midg02_campaign"], "MC totals")
    for r in d["midg02_campaign"]:
        n, t = int(r["measured"]), float(r["measured_s"])
        check(f"{3600*n/t:.2f}" == r["storms_per_h"] and
              f"{t*float(r['usd_per_h'])/(36*n):.2f}" == r["usd_per_100"], r["platform"])


def verify_explicit(d):
    payloads = {}
    for r in d["mode2"]:
        key = r["model"], r["card"] + "_" + r["target"]
        if r["status"] == "refused":
            check(r["rc"] == "3" and not any(r[k] for k in ("solve_s", "peak_vram_mib",
                  "m_cell_steps_s", "total_wall_s")), key)
            continue
        check(key not in payloads, key)
        payloads[key] = r["payload_sha256"]
        work = int(r["cells"]) * int(r["area_steps_inc_warmup"])
        if int(r["areas"]) > 1:
            areas = [a for a in d["mode2_areas"] if a["card"] == r["card"]]
            check(len(areas) == int(r["areas"]) and
                  sum(int(a["cells"]) for a in areas) == int(r["cells"]), key)
            work = sum(int(a["cells"])*(int(a["steps"])+int(a["warm_up_steps"])) for a in areas)
        check(work == int(r["cell_steps"]) and
              abs(work/float(r["solve_s"])/1e6 - float(r["m_cell_steps_s"])) < 1e-8, key)
    check(len(d["mode2_pairs"]) == 27, "pair count")
    for pair in d["mode2_pairs"]:
        model = pair["model"]
        for side in ("reference", "compared"):
            check(payloads[model, pair[side]] == pair[side+"_payload_sha256"], (model, side))
        check(pair["reference_payload_sha256"] == pair["compared_payload_sha256"]
              and all(pair[k] == "True" for k in ("dataset_bits_equal", "numeric_attrs_equal",
                       "receipt_ledger_and_steps_equal", "bitwise_match")), model)


def verify_text(d):
    manuscript = (PAPER / "manuscript.md").read_text(encoding="utf8")
    claims = (PAPER / "CLAIM_MAP.md").read_text(encoding="utf8")
    ledger = json.loads(LEDGER.read_text(encoding="utf8"))
    campaign = find(ledger["campaigns"], id="fast-unsteady-v070-stage-c")
    evidence = " ".join(x["evidence"] for x in campaign["records"])
    for key, (sentence, sources) in findings(d).items():
        actual = [i for i, line in enumerate(manuscript.splitlines(), 1) if sentence in line]
        rows = [line for line in claims.splitlines() if line.startswith(f"| `{key}` |")]
        check(actual and len(rows) == 1 and sentence in rows[0], key)
        check([(int(a), int(b)) for a, b in re.findall(r"L(\d+)-L(\d+)", rows[0])]
              == [(i, i) for i in actual], (key, "lines"))
        check(all(f"data/{s}.csv" in rows[0] for s in sources.split()), (key, "sources"))
        if key not in {"GPU", "KZ"}:
            check(sentence in evidence, (key, "ledger"))
    check(campaign_table(d) in manuscript, "Table 1")
    for term in ("e6fd5c8", "v0.7.0", "2026-12-30", "7.0.2", "0 user-kernel PTX FMAs",
                 "0 host FMAs", "four plugins", "39 NVIDIA libdevice", "SASS", "-fmad=false",
                 "0.01 ft", "16.6 ft on 914 faces", "0.0 ft maximum", "152 lines",
                 "Node Index = 1", "storm_layer", "warning 4", "exit 3", "HEC-RAS 2025"):
        check(term in manuscript, term)
    for row in d["midg02_campaign"]:
        check(f"USD {row['usd_per_h']}/h" in manuscript, row["platform"])
    for file in (PAPER / "data").glob("*.csv"):
        check(file_hash(file) in claims, file.name)
    print(f"{len(findings(d))} result statements, all occurrences, source links, ledger and Table 1 agree")


def verify_snapshot():
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        make_figures.generate(folder)
        rendered = {p.name: file_hash(p) for p in folder.glob("*.svg")}
        check(rendered == {p.name: file_hash(p) for p in (PAPER/"figures").glob("*.svg")}, "SVGs")
    manifest = (PAPER / "SHA256SUMS.txt").read_text(encoding="utf8").splitlines()
    files = [p for p in PAPER.rglob("*") if p.suffix in {".md", ".csv", ".svg", ".py", ".bib"}]
    check(sorted(manifest) == sorted(f"{file_hash(f)}  {f.relative_to(PAPER).as_posix()}" for f in files),
          "reviewed file set or digest")
    print(f"{len(rendered)} regenerated figures, no label collisions, {len(files)} public digests verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", nargs=4, metavar=("NATIVE", "C1", "C2", "C3"), type=Path)
    args = parser.parse_args()
    d = {p.stem: make_figures.read(p.stem) for p in (PAPER/"data").glob("*.csv")}
    if args.sources:
        source = extract(args.sources)
        check(set(source) == set(d), "CSV inventory")
        for name, rows in source.items():
            check(strings(rows) == d[name], name)
        print(f"{sum(map(len, d.values()))} CSV rows reproduced from hash-checked sources")
    else:
        print("Public checks only. Supply --sources for archive checks.")
    verify_runs(d)
    verify_campaign(d)
    verify_explicit(d)
    verify_text(d)
    verify_snapshot()
    print("PASS: 0 numerical discrepancies")


if __name__ == "__main__":
    main()
