"""Compute the quantitative statements used in the paper, map and ledger."""
from decimal import Decimal, ROUND_HALF_UP
from statistics import mean

from figures.make_figures import PLANS
from stage_c import FIXED, GUAD, check


def find(rows, **criteria):
    matches = [r for r in rows if all(r[k] == v for k, v in criteria.items())]
    check(len(matches) == 1, criteria)
    return matches[0]


KZ = "kz-swe-2s-30m"
CUM = "cum-swe-2s-10m"


def baseline(d, case):
    return [r for r in d["native"] if r["case"] == case and r["cores"] == "8"
            and not r["tag"].startswith("native-")]


def avg(rows, field):
    return mean(Decimal(r[field]) for r in rows)


def explicit(d, name):
    return find(d["mode2"], model=name, card="a100", target="gpu", status="ok")


def timing_tables(d):
    """Return the two timing tables and their plain-text claim-map equivalents."""
    stages = []
    for case, name, card in ((KZ, "Kalamazoo", "a100"), (GUAD, "Guadalupe", "a10"),
                             (FIXED, "Guadalupe edited", "a10")):
        native = baseline(d, case)
        single = find(d["single_storm"], case=case, cores="8")
        cpu = [r for r in d["cpu"] if r["case"] == case and r["cores"] == "8"
               and r["solver_ran"] == single["shipped_default_solver"]
               and r["follow_ras_exactly"] == "False" and r["cn_loss_mode"] != "linux"]
        gpu = find(d["mode1"], case=case, card=card, group="corpus")
        for platform, runs in (("CPU", cpu), (card.upper(), [gpu])):
            check(all(r["dss"] == "written" for r in runs), (case, platform))
            values = [name + " / " + platform]
            for left, right in (("init_s", "setup_s"), ("time_loop_s", "loop_s"), ("wall_s", "wall_s")):
                ref, test = avg(native, left), avg(runs, right)
                values.append(f"{ref:.2f} / {test:.2f} ({ref/test:.2f}×)")
            stages.append(values)
    rates = []
    for model, label in PLANS:
        row = explicit(d, model)
        duration, wall = float(row["duration_s"]), float(row["total_wall_s"])
        window = f"{duration/3600:g} h" if duration % 3600 == 0 else f"{duration/60:g} min"
        ratio = duration/wall
        rates.append([label, f"{int(row['cells']):,}", window, f"{wall:.2f}",
                      (f"{ratio:,.0f}" if ratio >= 100 else f"{ratio:.1f}") + "×"])

    def table(headers, rows, sources):
        lines = [headers, [":---"] + ["---:"]*(len(headers)-1), *rows]
        markdown = "\n".join("| " + " | ".join(row) + " |" for row in lines)
        summary = ". ".join(", ".join(row) for row in [headers, *rows]) + "."
        return markdown, summary, sources

    return {
        "STAGES": table(["Plan / engine", "Setup incl. ramp (s)", "Unsteady loop (s)", "Wall (s)"],
                        stages, "native cpu mode1 guadalupe single_storm"),
        "RT": table(["A100 plan", "Cells", "Window", "Wall (s)", "Real time"],
                    rates, "mode2"),
    }


def compare_windows(d):
    def matched(case, model):
        rows, run = baseline(d, case), explicit(d, model)
        check(rows and all(int(x["duration_s"]) == float(run["duration_s"]) and x["cells"] == run["cells"]
                  for x in rows), (case, "window"))
        return rows, run

    def solve_time(run):
        # The comparison notes display solve times from millisecond summaries.
        return Decimal(run["solve_s"]).quantize(Decimal("0.001")).quantize(Decimal("0.01"), ROUND_HALF_UP)

    def rain(case, model, label, precision, water_digits):
        rows, run = matched(case, model)
        check(all(int(x["ramp_steps"]) == 0 and float(x["start_acft"]) == 0 for x in rows)
              and float(run["rain_ft3"]) > 0, (case, "rain"))
        wall, loop = avg(rows, "wall_s"), avg(rows, "time_loop_s")
        total, solve = Decimal(run["total_wall_s"]), Decimal(run["solve_s"])
        water = Decimal(run["rain_ft3"])/43560/avg(rows, "excess_acft")
        return (f"{label} took {wall:.2f} s on native and {total:.2f} s on A100 overall ({wall/total:.{precision}f}×). "
                f"The native loop took {loop:.2f} s and the explicit solve {solve_time(run)} s "
                f"({loop/solve:.{precision}f}×). Uninfiltrated rain was {water:.{water_digits}f}× "
                "the native curve-number excess.", "native mode2 single_storm")

    kz, dry = matched(KZ, "kalamazoo_48k")
    gal, bay = matched("gal-swe-1s-6m", "galveston_534k")
    mode1 = find(d["mode1"], case=KZ, card="a100", group="corpus")
    ramp, = {int(x["ramp_steps"]) for x in kz}
    step_s = float(dry["duration_s"]) / int(mode1["loop_steps"])
    check(step_s == 2 and ramp > 0, "Kalamazoo ramp clock")
    counter = int(mode1["vram_swe_steps"]) - int(mode1["loop_steps"])
    check(mode1["grade_verdict"] == "L2_STAGE_PASS" and counter == ramp-1, KZ)
    cum = find(d["single_storm"], case=CUM, cores="8")
    default = find(d["mode1"], case=CUM, card="a100", group="corpus")
    ir = find(d["mode1"], case=CUM, card="a100", variant="fp32_ir")
    check(ir["grade_verdict"] == default["grade_verdict"] == "L2_STAGE_PASS", CUM)
    return {
        "RAMP": (f"Kalamazoo used a {ramp*step_s/3600:g} h ramp ({ramp:,} nominal {step_s:g} s intervals) before "
                 f"the {float(dry['duration_s'])/60:g} min window. The Mode 1 A100 session, including ramp-up, "
                 f"took {float(mode1['session_s']):.2f} s. Its GPU counter records {counter:,} steps "
                 f"outside the {int(mode1['loop_steps']):,}-step loop. Saved stages passed.",
                 "native mode1 mode2"),
        "CUMRAIN": rain(CUM, "cummins_151m", "Cummins", 1, 1),
        "MIDRAIN": rain("mid-swe-2s-36m", "midg02_508k_rain", "MIDG02 rain", 2, 2),
        "CUMM1": (f"On Cummins, Mode 1 A100 passed the stage test in {float(default['wall_s']):.2f} s "
                  f"({cum['a100_x']}× overall) and in {float(ir['wall_s']):.2f} s "
                  f"({float(cum['native702_wall_s'])/float(ir['wall_s']):.2f}×) with FP32 iterative refinement.",
                  "single_storm mode1"),
        "KZDRY": (f"Kalamazoo started dry in Mode 2b. Native initialized for {avg(kz, 'init_s'):.2f} s "
                  f"including the ramp. Inflow during the window was {avg(kz, 'in_acft'):.2f} ac-ft "
                  f"on native and {float(dry['boundary_inflow_ft3'])/43560:,.1f} ac-ft in Mode 2b. "
                  f"The {avg(kz, 'time_loop_s'):.2f} s loop and {solve_time(dry)} s solve give a "
                  f"{avg(kz, 'time_loop_s')/Decimal(dry['solve_s']):.2f}× timing ratio only.",
                  "native mode2"),
        "GAL": (f"Galveston used a {avg(gal, 'start_acft'):,.0f} ac-ft native hotstart "
                f"({avg(gal, 'init_s'):.2f} s initialization, {avg(gal, 'time_loop_s'):.2f} s loop, "
                f"{avg(gal, 'wall_s'):.2f} s wall). Mode 2b started dry "
                f"({solve_time(bay)} s solve, {float(bay['total_wall_s']):.2f} s wall).",
                "native mode2"),
    }


def findings(d):
    cpu, gpu, single = d["cpu"], d["mode1"], d["single_storm"]
    cpu8 = [r for r in single if r["cores"] == "8"]
    cpu1 = [r for r in single if r["cores"] == "1"]
    common = [r for r in cpu1 if not r["case"].startswith("chip-")]

    def wins(rows):
        return f"{sum(float(r['cpu_x']) > 1 for r in rows)}/{len(rows)}"

    def be(cores):
        return find(single, case="be19-dw-3d", cores=cores)

    def card_results(card):
        runs = [r for r in gpu if r["card"] == card and r["group"] == "corpus"]
        faster = sum(float(r["wall_s"]) < float(find(cpu8, case=r["case"])["native702_wall_s"])
                     for r in runs)
        passed = sum(r["grade_verdict"] == "L2_STAGE_PASS" for r in runs)
        return f"{card.upper()} ran faster in {faster}/{len(runs)} settings and passed stage in {passed}/{len(runs)}"

    def run(tag):
        return find(cpu, tag=tag)

    def grad(key):
        grades = [r[key] for r in cpu if r[key]]
        return f"{grades.count('L2')}/{len(grades)}"

    def pair_count(device):
        pairs = [p for p in d["mode2_pairs"] if p["compared"] == device]
        return f"{sum(p['bitwise_match']=='True' for p in pairs)}/{len(pairs)}"

    paired = {p["model"] for p in d["mode2_pairs"] if p["compared"] == "a10_gpu"}
    stage_bits = sum(r["stage_bitwise"] == "True" for r in cpu)
    conv = d["convergence"]
    excess = [100*(float(x["converged_wall_s"])/float(x["exact_wall_s"])-1) for x in conv]
    settled = sum(int(x["converged_steps_not_converged"]) == 0 for x in conv)
    guad = find(cpu8, case=GUAD)
    g16 = find(single, case=GUAD, cores="16")
    fixed = find(gpu, case=FIXED, card="a10", group="corpus")
    base = find(d["native"], tag=FIXED+"-8c-r1")
    control = find(d["native"], tag="native-"+FIXED+"-8c-r2")
    a10 = find(d["midg02_campaign"], platform="a10")
    a100 = find(d["midg02_campaign"], platform="a100")
    native = find(d["midg02_campaign"], platform="native")
    cases = d["kalamazoo32"]
    hours = mean(float(r["wall_s"]) for r in cases)*32/3600
    flow = explicit(d, "midg02_508k_flow_nd")
    rain = explicit(d, "midg02_508k_rain")
    ten = explicit(d, "guadalupe_537m_10areas_flow_nd")
    vram = float(ten["peak_vram_mib"])
    dss, = d["dss"]
    span, elapsed = float(dss["dss_span_s"]), float(dss["trace_s"])
    pits = [run("mid-dw-60s-4h-"+s+"-8c-r1") for s in ("faer", "mkl")]
    breach = [run("be01-swe-5s-72h-default"+s+"-8c-r1") for s in ("", "-exact")]
    up = run("upgu3-dw-60s-3h-faer-8c-r1")
    up_gpu = find(gpu, group="cn_linux")
    check(run("upgu3-dw-60s-3h-faer-cnlinux-8c-r1")["stage_bitwise"] == "True", "UPGU3")
    check(all(run(k+"-default-exact-8c-r1")["stage_bitwise"] == "True"
              for k in ("mid-swe-2s-36m", "tuo-swe-02s-60m")), "follow")
    check(run(GUAD+"-faer-8c-r1")["stage_bitwise"] == "True" and
          run(GUAD+"-faer-8c-r1")["full_grade_vs_lambda_native"] == "L2", GUAD)
    check(run(FIXED+"-faer-8c-r1")["stage_bitwise"] == "True", FIXED)
    ok = sum(x["exit_code"] == "0" and x["dss"] == "written" for x in cpu)
    return {
        "CPU": (f"The default CPU solver beat native in {wins(cpu8)} settings at eight cores "
                f"including `{FIXED}` ({wins([r for r in cpu8 if r['case'] != FIXED])} without it) "
                f"and {wins(cpu1)} at one core ({wins(common)} excluding Chippewa).", "single_storm"),
        "P19": (f"BaldEagle p19 ({int(be('8')['cells']):,} cells) was the only loss, "
                f"{float(be('8')['cpu_x']):.2f}× at eight requested cores versus "
                f"{float(be('1')['cpu_x']):.2f}× at one. The eight-core request used "
                f"{run('be19-dw-3d-faer-8c-r1')['threads']} threads.", "cpu single_storm"),
        "GPU": (card_results("a10") + ". " + card_results("a100") + ".", "mode1 single_storm"),
        "DSS": (f"All {ok}/{len(cpu)} OCI CPU runs wrote HDF and DSS and exited 0. "
                f"The Galveston trace spans {span:.3f} s of DSS activity in {elapsed:.0f} s "
                f"({100*span/elapsed:.2f}%).", "cpu dss"),
        "STOP": (f"Across {len(conv)} CPU pairs the default retry policy cost "
                 f"{min(excess):.0f}–{max(excess):.0f}% more time. "
                 f"{100*settled/len(conv):.0f}% of those default runs ended with zero unsettled steps.",
                 "convergence cpu"),
        "GRADE": (f"CPU stage passed in {grad('stage_grade_vs_oci_compact')} graded runs "
                  f"({stage_bits} bitwise). Full L2 passed in {grad('full_grade_vs_lambda_native')} reports.",
                  "cpu"),
        "P01": (f"The unqualified 72 h breach missed stage by up to {float(breach[0]['max_dwse_ft']):.2f} ft. "
                f"{int(breach[0]['cells_over_0p01']):,} cells exceeded tolerance after retries and "
                f"{int(breach[1]['cells_over_0p01']):,} in follow mode.", "cpu"),
        "PITS": ("MIDG02 diffusion wave missed in " +
                 " and ".join(f"{p['cells_over_0p01']} cells ({p['solver_ran']}, "
                              f"{float(p['max_dwse_ft']):.2f} ft)" for p in pits) + ".", "cpu"),
        "CN": (f"UPGU3 diffusion wave missed by up to {float(up['max_dwse_ft']):.4f} ft on CPU. "
               f"The Linux loss setting gave bitwise CPU stage equality but left an A10 maximum of "
               f"{float(up_gpu['ts_max_ft']):.6f} ft.", "cpu mode1"),
        "GUAD": (f"Unedited Guadalupe ({int(guad['cells']):,} cells) took "
                 f"{float(guad['native702_wall_s']):.2f} s on native, {float(guad['cpu_wall_s']):.2f} s "
                 f"on CPU ({float(guad['cpu_x']):.2f}×) and {float(guad['a10_wall_s']):.2f} s on A10 "
                 f"({guad['a10_x']}×). The matched 16-core ratio was {float(g16['cpu_x']):.2f}×.",
                 "single_storm guadalupe"),
        "EDIT": (f"The edited A10 run took {float(fixed['wall_s']):.2f} s and used "
                 f"{float(fixed['peak_rss_gib']):.1f} GiB of host memory versus "
                 f"{float(base['peak_rss_gib']):.1f} GiB for native. Its maximum stage difference was "
                 f"{fixed['ts_max_ft']} ft.", "guadalupe mode1"),
        "START": (f"Startup alone took {float(base['init_s']):.0f} s of the edited native run's "
                  f"{float(base['wall_s']):.2f} s. A later C1 control took {float(control['wall_s']):.2f} s.",
                  "native"),
        "MC": (f"A10 completed {a10['measured']}/100 storms in {float(a10['measured_s']):,.3f} s "
               f"of summed batch time. Peak device memory was {int(a10['peak_vram_mib']):,} MiB "
               f"({int(a10['peak_vram_mib'])/1024:.2f} GiB).", "midg02_batches midg02_storms"),
        "COST": (f"A10 cost USD {a10['usd_per_100']} per 100 storms at {a10['storms_per_h']} storms/h. "
                 f"Native projects to USD {native['usd_per_100']} from {native['measured']} storms. "
                 f"The {a100['measured']}-storm A100 check projects to USD {a100['usd_per_100']} "
                 f"at {a100['storms_per_h']} storms/h.", "midg02_native midg02_campaign"),
        "RATIOS": (f"Native-to-GPU time and cost ratios were {a10['time_ratio']}× and {a10['cost_ratio']}× "
                   f"for A10, {a100['time_ratio']}× and {a100['cost_ratio']}× for A100.",
                   "midg02_campaign"),
        "KZ": (f"The {len(cases)} native Kalamazoo forks project to {hours:.1f} h and "
               f"USD {hours*float(cases[0]['usd_per_h']):.2f} for 32 storms.", "kalamazoo32"),
        **compare_windows(d),
        "LTS": (f"All {len(PLANS)} complete Figure 6 plans requested `LtsLevels3` with zero warm-up "
                f"and dry starts. C3 controls included Tulsa with {explicit(d, 'tulsa')['barrels']} culvert "
                "barrels and Muncie with turbulent diffusion and `GlobalStepping`.", "mode2"),
        "BITS": (f"Mode 2b matched bit for bit in {pair_count('a10_gpu')} CPU–GPU pairs "
                 f"({len(paired)} models at 1 and 8 threads) and "
                 f"{pair_count('a100_gpu')} A10–A100 pairs.", "mode2_pairs"),
        "FLOW": (f"At {int(flow['cells']):,} cells, MIDG02 reached "
                 f"{float(flow['m_cell_steps_s']):.1f} million nominal cell-steps/s with flow forcing and "
                 f"{float(rain['m_cell_steps_s']):.1f} million with rain on A100.", "mode2"),
        "AREAS": (f"The {ten['areas']}-area Guadalupe flow case reached "
                  f"{float(ten['m_cell_steps_s']):.1f} million nominal cell-steps/s on A100. Solve time was "
                  f"{float(ten['solve_s']):.2f} s within {float(ten['total_wall_s']):.2f} s end to end. "
                  f"That is {float(ten['duration_s'])/float(ten['solve_s']):.1f}× real time for the solve alone. "
                  f"Peak device memory was {vram:,.4f} MiB ({vram/1024:.2f} GiB).", "mode2 mode2_areas"),
    }


def campaign_table(d):
    lines = ["| Platform | Measured | Basis for 100 | Storms/h | USD/100 | Time ratio | Cost ratio |",
             "| :--- | ---: | :--- | ---: | ---: | ---: | ---: |"]
    for r, name in zip(d["midg02_campaign"], ["OCI native", "Lambda A10", "Lambda A100 SXM4"], strict=True):
        lines.append(f"| {name} | {r['measured']} | {r['basis']} | {r['storms_per_h']} | "
                     f"{r['usd_per_100']} | {r['time_ratio']}× | {r['cost_ratio']}× |")
    return "\n".join(lines)
