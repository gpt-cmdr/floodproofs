"""Read the four original, read-only archives. Publish only selected fields."""
import csv
import hashlib
import io
import json
from statistics import mean
from functools import lru_cache
from pathlib import Path

CARDS = ("a10", "a100")
GUAD = "guad-dw-20m"
FIXED = GUAD + "-nodeidx1"


def check(condition, context):
    if not condition:
        raise ValueError(f"Evidence mismatch: {context}")


def select(row, fields):
    return {k: row[k] for k in fields.split()}


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Archive:
    def __init__(self, root):
        self.root = Path(root)
        manifest = (self.root / "SHA256SUMS").read_bytes()
        self.sha = digest(manifest)
        self.index = {}
        for line in manifest.decode("utf-8-sig").splitlines():
            sha, name = line.split(maxsplit=1)
            self.index[name.removeprefix("*./")] = sha
        self.used = set()
        self.summary = self.read("SUMMARY.md")

    @lru_cache(None)
    def read(self, name):
        path = (self.root / name).resolve()
        check(path.is_relative_to(self.root.resolve()), name)
        data = path.read_bytes()
        check(digest(data) == self.index[name], name)
        self.used.add(name)
        return data.decode("utf-8-sig")

    def csv(self, name):
        return list(csv.DictReader(io.StringIO(self.read(name + ".csv"))))

    def json(self, name):
        return json.loads(self.read(name + ".json"))

    def contains(self, *terms):
        for term in terms:
            check(term in self.summary, term)


def native_runs(native, cpu):
    catalog = native.json("OCI_NATIVE702_CATALOG")
    check(catalog["one_run_at_a_time_per_vm"], "native isolation")
    flags = [r for r in native.csv("oci_native702_flagships") if "#" not in r["tag"]]
    samples = native.csv("oci_native702_campaigns")
    for r in flags + samples:
        if r.get("row") == "projected":
            continue
        log = native.json(r["record"].removesuffix(".json"))
        check(log["success"] and log["tag"] == r["tag"] and
              log["wall_s"] == float(r["wall_s"]) and
              log["engine_sha256"] == catalog["rasunsteady_sha256"][0], r["tag"])
    records = [select(r, "tag case cells cores wall_s init_s peak_rss_gib capped_steps cpu_steal_pct")
               for r in flags]
    for r in cpu.csv("oci_v070_native_controls"):
        if r["case"] == FIXED:
            raw = cpu.json(f"raw/{r['vm']}/{r['tag']}")
            check(raw["success"] and raw["wall_s"] == float(r["wall_s"]), r["tag"])
            records.append(dict(select(r, "tag case cores wall_s"), cells="5365818",
                                init_s="", peak_rss_gib=round(raw["peak_rss_mib"]/1024, 2),
                                capped_steps="", cpu_steal_pct=r["steal_pct"]))
    check(all(x["flag_F_still_writes_dss"] == "True" for x in
              native.csv("oci_native702_dss_control")), "DSS controls")
    native.contains("0.525 s of 159 s (0.33 %)", "152 boundary lines", "$0.368/h")
    trace = native.read("results/oci-nat702-1/strace-gal.txt").splitlines()
    times = [float(line.split()[1]) for line in trace if ".dss>" in line]
    wall = float(trace[-1].split()[1]) - float(trace[0].split()[1])
    return records, samples, [dict(case="gal-swe-1s-6m", trace_s=round(wall, 3),
                                   dss_span_s=round(max(times)-min(times), 3))]


def cpu_runs(src):
    failures = [p for p in src.index if "/mkl_without_libgomp1/" in p
                and p.endswith(".json") and not p.endswith(".receipt.json")]
    check(len(failures) == 5 and all(json.loads(src.read(p))["rc"] == 127 for p in failures),
          "loader failures")
    rows = src.csv("oci_v070_cpu_single")
    out = []
    for r in rows:
        tag = r["tag"]
        name = f"raw/{r['vm']}/{tag}"
        log = src.json(name)
        check(log["success"] and log["rc"] == int(r["exit_code"]) == 0 and
              log["wall_s"] == float(r["wall_s"]) and log["dss"]["verdict"] == r["dss"] == "written"
              and log["solver_ran"] == r["solver_ran"] and r["steal_flag"] == "False", tag)
        for k in ("steps_redone", "steps_not_converged"):
            check(log["converged_steps"][k] == int(r[k]), (tag, k))
        if r["stage_grade_vs_oci_compact"]:
            grades = src.json(name + ".grade_compact")
            check(all(g["stage_L2"] for g in grades) == (r["stage_grade_vs_oci_compact"] == "L2")
                  and all(g["bitwise"] for g in grades) == (r["stage_bitwise"] == "True")
                  and max(g["max_dwse_ft"] for g in grades) == float(r["max_dwse_ft"]), tag)
        if r["full_grade_vs_lambda_native"]:
            full = src.json("full_grades/" + tag + "/report")
            if tag == "mid-swe-2s-36m-faer-8c-r1":
                metric = full["l2"]["metrics"]["wse"]
                check(round(metric["max_abs"], 1) == 16.6 and
                      "Stage per Face" in metric["worst_dataset"], tag)
            check(full["verdict"] == r["full_grade_vs_lambda_native"], tag)
        out.append(dict(select(r, "tag case cells cores solver_requested solver_ran follow_ras_exactly "
                               "cn_loss_mode exit_code wall_s peak_rss_gib steps steps_redone "
                               "steps_not_converged dss accuracy_tier stage_grade_vs_oci_compact "
                               "max_dwse_ft cells_over_0p01 stage_bitwise full_grade_vs_lambda_native "
                               "steal_pct"), threads=log["threads_report"]))
    src.contains("144 v0.7.0 runs", "14 at 1 core", "23 of 24", "147.72", "3.39x", "4.09x", "69 of 75", "20 of 23", "5 to 21 %", "914 faces",
                 "0 fused multiply-add", "libgomp1", "Breach")
    return out


def gpu_runs(src):
    out = []
    for card in CARDS:
        base = f"results/{card}/res/"
        audit = src.read(base + "fma-check.log")
        for plugin in ("agmg", "mode2", "mode2_lts", "ras2025"):
            src.contains(f"libfast_unsteady_gpu_{plugin}.so")
        check("sass_div_sqrt_fma=" in audit, card)
        check("user_ptx_fma=0, libdevice_ptx_fma=39" in audit and "HOST_FMA_COUNT=0" in audit, card)
        rows = src.csv("lambda_" + card + "_v070_mode1")
        rows += [r for r in src.csv("lambda_v070_ab_fp32ir_amg")
                 if r["gpu_sku"].lower().split("_")[0] == card and r["variant"] != "default"]
        for r in rows:
            tag = r["tag"]
            log = src.json(base + tag)
            report = src.json(base + "grade/" + tag + ".grade")
            grade = report["summary"]
            if r["case"] == GUAD and r["group"] == "corpus":
                check(all(a["ts_bitwise_equal"] for a in report["areas"].values()), tag)
            check(log["rc"] == int(r["rc"]) == 0 and log["wall_s"] == float(r["wall_s"])
                  and log["peak_vram_mib"] == float(r["peak_vram_mib"])
                  and log["peak_rss_gib"] == float(r["peak_rss_gib"])
                  and grade["verdict"] == r["grade_verdict"]
                  and abs(grade["ts_max_ft"] - float(r["ts_max_ft"])) < 0.00000051, tag)
            out.append(dict(card=card, **select(r, "tag case cells group variant target solver_used "
                                                "wall_s gpu_solve_s peak_rss_gib peak_vram_mib "
                                                "redone_steps still_unconverged grade_verdict "
                                                "ts_max_ft peak_max_ft steal_pct")))
    src.contains("e6fd5c8aa7b6b4181ac049bff0941779f5e54db2", "100/100", "13.41", "31.83", "0.000000 ft", "63.60", "8.38×",
                 "Cells Center Manning's n", "storm_layer", "Faces Area Elevation Values[:, 3]",
                 "$1.29/h", "$1.99/h", "12.13×", "3.46×", "28.80×", "5.33×", "$9.62", "$6.25")
    return out


def campaigns(src, samples):
    check(src.json("results/a10/res/mc100-orig-materialize-refused")["rc"] == 2, "initial pack")
    storms = src.csv("lambda_a10_v070_midg02_100mc_batched")
    batches = []
    for i in range(11):
        members = [r for r in storms if int(r["batch_idx"]) == i]
        card = "a10" if i < 10 else "a100"
        host = members[0]["vm"].removeprefix("v070-c2-") if i < 10 else card
        base = f"results/{host}/res/"
        tag = f"mc100-b{i:02}-B10" if i < 10 else "mc10-a100-B10"
        log = src.json(base + tag)
        verify = src.json(base + "verify/" + tag + ".verify")
        check(log["rc"] == verify["rc"] == 0 and (card == "a10" or log["wall_s"] == verify["wall_s"])
              and verify["all_ok"] and len(log["ids"]) == 10, tag)
        if card == "a10":
            check(log["ids"] == [x["storm_id"] for x in members], tag)
            for r, v in zip(members, verify["per_storm"], strict=True):
                check(v["storm"] == r["storm_id"] and v["wse_finite"] and r["wse_finite"] == "True"
                      and float(r["batch_wall_s"]) == log["wall_s"]
                      and float(r["batch_peak_vram_mib"]) == log["peak_vram_mib"], r["storm_id"])
        for j, member in enumerate(log["ensemble_summary"]["per_storm"]):
            warning = src.json(base + f"raw/{tag}.storm-{j}.hdf.omitted_outputs")
            check(member["ok"] and member["exit_code"] == warning["warning_exit_code"] == 4
                  and warning["entries"][0]["family"] == "dss_output", (tag, j))
        batches.append(dict(card=card, first=log["ids"][0], last=log["ids"][-1],
                            storms=len(log["ids"]), **select(log, "rc wall_s peak_vram_mib peak_rss_gib steal_pct"),
                            member_warning=4, dss="omitted"))
    def sample(suite):
        return [select(x, "storm sim_h wall_s usd_per_h capped_steps") for x in samples
                if x["row"] == "measured" and x["suite"] == suite]
    return {"midg02_native": sample("mc"), "kalamazoo32": sample("warmup32"),
            "midg02_batches": batches,
            "midg02_storms": [select(r, "batch_idx storm_id window_h storm_ok storm_exit_code "
                                     "rain_scale wse_finite max_depth_peak_ft") for r in storms]}


def scaling(src):
    rows = []
    payloads = {}
    for card in CARDS:
        audit = src.read(card + "/logs/build.log")
        check("user_ptx_fma=0, libdevice_ptx_fma=0" in audit and ".so host_fma=0" in audit, card)
        for r in src.csv("lambda_" + card + "_v070_mode2b"):
            path = r["log_path"]
            log = src.json(path + "/stats")
            receipt = src.json(path + "/stdout")
            check(log["rc"] == int(r["rc"]) and log["total_wall_s"] == float(r["total_wall_s"])
                  and receipt["physics"] == "ras2025-explicit", path)
            if r["status"] == "ok":
                saved = src.json(path + "/payload")
                ledger = {k: v for k, v in receipt["run"].items() if k != "wall_s"}
                payloads[r["model"], card+"_"+r["target"]] = (
                    saved["datasets"], saved["numeric_attributes"], ledger)
                check(receipt["run"]["wall_s"] == float(r["solve_s"]) and
                      log["peak_vram_mib"] == float(r["peak_vram_mib"]) and
                      src.json(path + "/payload")["payload_sha256"] == r["payload_sha256"], path)
            else:
                check(log["rc"] == 3 and receipt["verdict"] == "refused", path)
                r["total_wall_s"] = r["peak_vram_mib"] = ""
            rows.append(select(r, "card model cells areas target status rc duration_s total_wall_s "
                               "solve_s area_steps_inc_warmup cell_steps m_cell_steps_s peak_vram_mib "
                               "payload_sha256 source_sha256"))
    for summary in src.csv("mode2b_scaling_summary"):
        for card in CARDS:
            found = [r for r in rows if r["card"] == card and r["model"] == summary["model"]
                     and r["target"] == "gpu"]
            check((found[0]["status"] if found else "unmeasured") == summary[card+"_status"], summary["model"])
            if found and found[0]["status"] == "ok":
                for k in ("solve_s", "m_cell_steps_s", "peak_vram_mib"):
                    check(found[0][k] == summary[card+"_"+k], (card, summary["model"], k))
    src.contains("11/11", "16/16", "ten disconnected outer rings", "466.66", "378.53")
    pairs = src.csv("cpu_vs_gpu_bitwise") + src.csv("a10_vs_a100_bitwise")
    for pair in pairs:
        model = pair["model"]
        check(payloads[model, pair["reference"]] == payloads[model, pair["compared"]],
              (model, pair["reference"], pair["compared"]))
    return {"mode2": rows, "mode2_areas": src.csv("per_area"), "mode2_pairs": pairs}


def costs(data):
    """Reproduce C2 ratios with the displayed OCI hours and dollar totals."""
    native = data["midg02_native"]
    price = float(native[0]["usd_per_h"])
    hours = mean(float(x["wall_s"]) for x in native) * 100 / 3600
    base = round(hours, 1)
    usd = round(hours * price, 2)
    result = []
    for platform, rate in (("native", price), ("a10", 1.29), ("a100", 1.99)):
        batches = [r for r in data["midg02_batches"] if r["card"] == platform]
        n = sum(int(x["storms"]) for x in batches) if batches else len(native)
        wall = sum(float(x["wall_s"]) for x in batches or native)
        h = wall * 100 / n / 3600
        amount = round(h * rate, 2)
        result.append(dict(platform=platform, measured=n, basis="measured" if n == 100 else "projected",
                           batch=10 if batches else 1, measured_s=f"{wall:.3f}", usd_per_h=rate,
                           hours_per_100=f"{h:.4f}", storms_per_h=f"{100/h:.2f}",
                           usd_per_100=f"{amount:.2f}", time_ratio=f"{base/h:.2f}",
                           cost_ratio=f"{usd/amount:.2f}",
                           peak_vram_mib=max((int(float(x["peak_vram_mib"])) for x in batches), default="")))
    return result


def extract(paths):
    native, cpu, gpu, explicit = archives = [Archive(p) for p in paths]
    flags, samples, dss = native_runs(native, cpu)
    out = {"dss": dss, "native": flags, "cpu": cpu_runs(cpu), "mode1": gpu_runs(gpu),
           **campaigns(gpu, samples), **scaling(explicit)}
    out["midg02_campaign"] = costs(out)
    for suite, key, count in (("mc", "midg02_native", 100), ("warmup32", "kalamazoo32", 32)):
        proj = next(x for x in samples if x["suite"] == suite and x["row"] == "projected")
        seconds = mean(float(r["wall_s"]) for r in out[key]) * count
        check(round(seconds) == int(proj["wall_s"]) and
              round(seconds * .368 / 3600, 2) == float(proj["usd"]), suite)
    out["convergence"] = [select(x, "case solver native702_capped_steps converged_wall_s "
                                "converged_steps_redone converged_steps_not_converged exact_wall_s "
                                "exact_steps_not_converged converged_over_exact_wall")
                          for x in cpu.csv("oci_v070_converged_vs_exact")]
    out["single_storm"] = []
    for x in cpu.csv("oci_v070_vs_native702"):
        solver = "faer" if x["shipped_default_solver"] == "faer" else "default"
        row = select(x, "case cells cores native702_wall_s native702_runs shipped_default_solver")
        row.update(cpu_wall_s=x[solver+"_wall_s"], cpu_runs=x[solver+"_runs"],
                   cpu_x=x["shipped_default_speedup"])
        for card in CARDS:
            match = next((g for g in out["mode1"] if g["case"] == x["case"] and g["card"] == card
                          and g["group"] == "corpus" and x["cores"] == "8"), None)
            row[card+"_wall_s"] = match["wall_s"] if match else ""
            row[card+"_x"] = (f"{float(x['native702_wall_s'])/float(match['wall_s']):.2f}"
                              if match and x["case"] != FIXED else "")
        out["single_storm"].append(row)
    out["guadalupe"] = []
    for kind in ("native", "cpu", "mode1"):
        for r in out[kind]:
            if r["case"] not in (GUAD, FIXED) or (kind == "mode1" and r["group"] != "corpus"):
                continue
            out["guadalupe"].append(dict(platform=r.get("card", kind), **{
                k: r.get(k, "") for k in "tag case cores wall_s init_s peak_rss_gib peak_vram_mib".split()}))
    out["sources"] = [dict(track=name, manifest_sha256=a.sha, files_checked=len(a.used))
                      for name, a in zip(("Native", "C1", "C2", "C3"), archives)]
    for r in out["sources"]:
        print(f"{r['track']}: {r['files_checked']} original files matched SHA-256")
    return out
