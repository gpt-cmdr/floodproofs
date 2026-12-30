"""Compute the quantitative statements used in the paper, map and ledger."""
from statistics import mean

from stage_c import CARDS, FIXED, GUAD, check


def find(rows, **criteria):
    matches = [r for r in rows if all(r[k] == v for k, v in criteria.items())]
    check(len(matches) == 1, criteria)
    return matches[0]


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

    def mode2(name):
        return find(d["mode2"], model=name, card="a100", target="gpu")

    def pair_count(device):
        pairs = [p for p in d["mode2_pairs"] if p["compared"] == device]
        return f"{sum(p['bitwise_match']=='True' for p in pairs)}/{len(pairs)}"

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
    flow = mode2("midg02_508k_flow_nd")
    rain = mode2("midg02_508k_rain")
    ten = mode2("guadalupe_537m_10areas_flow_nd")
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
        "BITS": (f"Mode 2b matched bit for bit in {pair_count('a10_gpu')} CPU–GPU pairs and "
                 f"{pair_count('a100_gpu')} A10–A100 pairs.", "mode2_pairs"),
        "FLOW": (f"At {int(flow['cells']):,} cells, MIDG02 reached "
                 f"{float(flow['m_cell_steps_s']):.1f} million cell-steps/s with flow forcing and "
                 f"{float(rain['m_cell_steps_s']):.1f} million with rain on A100.", "mode2"),
        "AREAS": (f"The {ten['areas']}-area Guadalupe flow case reached "
                  f"{float(ten['m_cell_steps_s']):.1f} million cell-steps/s on A100. Solve time was "
                  f"{float(ten['solve_s']):.2f} s within {float(ten['total_wall_s']):.2f} s end to end. "
                  f"Peak device memory was {vram:,.4f} MiB ({vram/1024:.2f} GiB).", "mode2 mode2_areas"),
    }


def campaign_table(d):
    lines = ["| Platform | Measured | Basis for 100 | Storms/h | USD/100 | Time ratio | Cost ratio |",
             "| :--- | ---: | :--- | ---: | ---: | ---: | ---: |"]
    for r, name in zip(d["midg02_campaign"], ["OCI native", "Lambda A10", "Lambda A100 SXM4"], strict=True):
        lines.append(f"| {name} | {r['measured']} | {r['basis']} | {r['storms_per_h']} | "
                     f"{r['usd_per_100']} | {r['time_ratio']}× | {r['cost_ratio']}× |")
    return "\n".join(lines)
