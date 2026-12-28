"""Draw Figures 3 to 6 from the CSV files in ../data. Standard library only.

    python make_figures.py

Writes fig3_speedup_by_model.svg, fig4_cost_per_100_storms.svg,
fig5_guadalupe.svg and fig6_campaign_cost.svg next to this file.
"""

import csv
import math
import os
from html import escape

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
FONT = "Arial, Helvetica, sans-serif"
INK, MUTED, GRID = "#191919", "#595959", "#e2e2e2"
BLUE, ORANGE, AQUA, GRAY = "#257de0", "#f47230", "#00b894", "#8a8a8a"


def rows(name):
    with open(os.path.join(DATA, name), encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


class Svg:
    def __init__(self, w, h, label):
        self.w, self.h, self.b = w, h, []
        self.b.append(
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" '
            'role="img" aria-label="%s">' % (w, h, w, h, escape(label, quote=True)))
        self.b.append('<rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>' % (w, h))

    def text(self, x, y, s, size=12, anchor="start", fill=INK, bold=False, halo=False):
        if halo:
            w = 0.6 * size * len(s)
            self.b.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="#ffffff"/>'
                          % (x - 2 - (w if anchor == "end" else 0), y - size, w + 4, size + 4))
        self.b.append(
            '<text x="%.1f" y="%.1f" font-family="%s" font-size="%s" font-weight="%d" '
            'text-anchor="%s" fill="%s">%s</text>'
            % (x, y, FONT, size, 700 if bold else 400, anchor, fill, escape(s)))

    def line(self, x1, y1, x2, y2, stroke=GRID, width=1.0, dash=None):
        extra = ' stroke-dasharray="%s"' % dash if dash else ""
        self.b.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="%s"%s/>'
                      % (x1, y1, x2, y2, stroke, width, extra))

    def bar(self, x, y, w, h, fill):
        r = min(4.0, w / 2)
        self.b.append('<path d="M%.1f %.1fH%.1fQ%.1f %.1f %.1f %.1fV%.1fQ%.1f %.1f %.1f %.1fH%.1fZ" fill="%s"/>'
                      % (x, y, x + w - r, x + w, y, x + w, y + r, y + h - r, x + w, y + h, x + w - r, y + h, x, fill))

    def mark(self, kind, x, y, color, hollow=False):
        a = 'fill="%s" stroke="%s" stroke-width="2"' % (("#ffffff", color) if hollow else (color, "#ffffff"))
        r = 5.0 if hollow else 6.0
        if kind == "circle":
            self.b.append('<circle cx="%.1f" cy="%.1f" r="%.1f" %s/>' % (x, y, r, a))
            return
        pts = {
            "square": [(-1, -1), (1, -1), (1, 1), (-1, 1)],
            "diamond": [(0, -1.25), (1.25, 0), (0, 1.25), (-1.25, 0)],
            "triangle": [(0, -1.2), (1.2, 0.95), (-1.2, 0.95)],
        }[kind]
        s = r * 0.92
        self.b.append('<polygon points="%s" %s/>'
                      % (" ".join("%.1f,%.1f" % (x + px * s, y + py * s) for px, py in pts), a))

    def save(self, name):
        with open(os.path.join(HERE, name), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(self.b) + "\n</svg>\n")


def num(r, k):
    return float(r[k]) if r[k] else None


def log_axis(lo, hi, x0, x1):
    a, b = math.log10(lo), math.log10(hi)
    return lambda v: x0 + (math.log10(v) - a) / (b - a) * (x1 - x0)


def case_name(r):
    return "%s, %s, %s" % (r["model"], r["equations"], r["window"])


def legend(s, x, y, items):
    for kind, color, hollow, label, width in items:
        s.mark(kind, x + 6, y - 4, color, hollow)
        s.text(x + 18, y, label, 12)
        x += width


def fig3():
    data = sorted(rows("single_storm.csv"), key=lambda r: (-(num(r, "gpu_speedup") or 0), -(num(r, "cpu_speedup") or 0)))
    x0, x1, top, step = 250, 940, 104, 27
    bottom = top + step * len(data)
    s = Svg(980, bottom + 78, "Speedup over native HEC-RAS 7.0.2 for each benchmark case")
    s.text(24, 32, "Speedup over native HEC-RAS 7.0.2, one storm at a time", 17, bold=True)
    s.text(24, 52, "Wall time of the whole command on one cloud VM type. Native and CPU runs use 8 cores.", 12, fill=MUTED)
    legend(s, 24, 80, [("circle", BLUE, False, "v0.6.0 CPU, 8 cores", 156), ("square", ORANGE, False, "v0.6.0 GPU (A10)", 144),
                       ("diamond", AQUA, False, "Mode 2 (explicit, not a parity engine)", 256),
                       ("circle", MUTED, True, "hollow: misses the 0.01 ft grade", 0)])
    x = log_axis(0.4, 260, x0, x1)
    for v in (0.5, 1, 2, 5, 10, 20, 50, 100, 200):
        s.line(x(v), top - 8, x(v), bottom, MUTED if v == 1 else GRID, 1.5 if v == 1 else 1, "6 4" if v == 1 else None)
        s.text(x(v), bottom + 18, "%g×" % v, 12, "middle", MUTED)
    for i, r in enumerate(data):
        y = top + step * i + step / 2
        c, g, m = num(r, "cpu_speedup"), num(r, "gpu_speedup"), num(r, "mode2_vs_native")
        s.text(x0 - 12, y + 4, case_name(r), 12, "end")
        have = [v for v in (c, g, m) if v]
        s.line(x(min(have)), y, x(max(have)), y, "#cfcfcf", 2)
        if c and g and abs(math.log(g / c)) < 0.12:
            yc, yg = y - 6, y + 6
        else:
            yc = yg = y
        if c:
            s.mark("circle", x(c), yc, BLUE, r["cpu_grade"] == "miss")
        if g:
            s.mark("square", x(g), yg, ORANGE, r["gpu_grade"] == "miss")
            left = bool(c and c > g)
            s.text(x(g) + (-11 if left else 11), yg + 4, "%.1f×" % g, 11, "end" if left else "start", MUTED, halo=True)
        if m:
            s.mark("diamond", x(m), y, AQUA)
            s.text(x(m) + 12, y + 4, "%.0f×" % m, 11, fill=MUTED, halo=True)
    s.text((x0 + x1) / 2, bottom + 40, "Speedup (log scale)", 12, "middle", MUTED)
    s.text(24, bottom + 64, "No GPU marker: refused by v0.6.0, or not run (Bald Eagle p06). Mode 2 is not graded; its stage differences are in Table 5.", 11.5, fill=MUTED)
    s.save("fig3_speedup_by_model.svg")


def fig4():
    data = sorted(rows("single_storm.csv"), key=lambda r: -float(r["native_usd_per_100"]))
    x0, x1, top, step = 250, 940, 104, 27
    bottom = top + step * len(data)
    s = Svg(980, bottom + 96, "Cost per 100 storms for each benchmark case")
    s.text(24, 32, "Cost per 100 storm windows on one A10 VM at $1.29 per hour", 17, bold=True)
    s.text(24, 52, "Cost is price times wall time. Compare markers within a row; windows differ between rows.", 12, fill=MUTED)
    legend(s, 24, 80, [("circle", GRAY, False, "Native, one at a time", 164), ("square", ORANGE, False, "GPU, one at a time", 150),
                       ("triangle", ORANGE, False, "GPU, best batch tested", 178),
                       ("diamond", AQUA, False, "Mode 2, one at a time (not a parity engine)", 0)])
    x = log_axis(0.015, 50, x0, x1)
    for v in (0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 5, 10, 20, 50):
        s.line(x(v), top - 8, x(v), bottom)
        s.text(x(v), bottom + 18, ("$%.2f" % v) if v < 1 else "$%g" % v, 12, "middle", MUTED)
    for i, r in enumerate(data):
        y = top + step * i + step / 2
        vals = [num(r, k) for k in ("native_usd_per_100", "gpu_usd_per_100", "batch_usd_per_100", "mode2_usd_per_100")]
        s.text(x0 - 12, y + 4, case_name(r), 12, "end")
        have = [v for v in vals if v]
        s.line(x(min(have)), y, x(max(have)), y, "#cfcfcf", 2)
        for v, kind, color in zip(vals, ("circle", "square", "triangle", "diamond"), (GRAY, ORANGE, ORANGE, AQUA)):
            if v:
                s.mark(kind, x(v), y, color)
    s.text((x0 + x1) / 2, bottom + 40, "Dollars per 100 storm windows (log scale)", 12, "middle", MUTED)
    s.text(24, bottom + 64, "Native here leaves 22 of 30 vCPUs idle. Up to three 8-core runs might fit on the VM; that was not measured, so read its cost as an upper bound.", 11.5, fill=MUTED)
    s.text(24, bottom + 82, "Batches repeat one storm, so they test sharing at its best. Mixed-storm costs are in Figure 6.", 11.5, fill=MUTED)
    s.save("fig4_cost_per_100_storms.svg")


def hbar_panel(s, x0, x1, top, items, hi, ticks, fmt, bar_h=20, gap=2, group_gap=20):
    y = top
    scale = lambda v: x0 + v / hi * (x1 - x0)
    end = top + sum(len(g[1]) * (bar_h + gap) + group_gap for g in items) - group_gap
    for t in ticks:
        s.line(scale(t), top - 6, scale(t), end + 4)
        s.text(scale(t), end + 22, fmt(t), 12, "middle", MUTED)
    for name, bars in items:
        mid = y + len(bars) * (bar_h + gap) / 2
        lines = name.split("|")
        for k, part in enumerate(lines):
            s.text(x0 - 10, mid + 4 + (k - (len(lines) - 1) / 2) * 15, part, 12, "end", INK if k == 0 else MUTED)
        for v, color, label in bars:
            s.bar(x0, y, max(scale(v) - x0, 2), bar_h, color)
            s.text(scale(v) + 6, y + bar_h / 2 + 4, label, 12)
            y += bar_h + gap
        y += group_gap
    s.line(x0, top - 6, x0, end + 4, "#9a9a9a")
    return end


def swatches(s, x, y, items):
    for color, label, width in items:
        s.b.append('<rect x="%.1f" y="%.1f" width="12" height="12" rx="2" fill="%s"/>' % (x, y - 10, color))
        s.text(x + 18, y, label, 12)
        x += width


def fig_campaign():
    camp = {(r["engine"], r["suite"]): r for r in rows("midg02_campaign.csv")}
    s = Svg(980, 400, "Cost per 100 storms for the MIDG02 and Kalamazoo campaigns")
    s.text(24, 32, "Cost per 100 storms for two storm campaigns", 17, bold=True)
    swatches(s, 24, 58, [(ORANGE, "Parity engine on the GPU", 190), (AQUA, "Mode 2 (explicit, not a parity engine, final state only)", 0)])
    s.text(24, 92, "a. MIDG02, 507,853 cells: projected to the full suite", 13, bold=True)
    items = []
    for key, name in (("atlas14", "Atlas 14"), ("sst", "Storm transposition"), ("mc", "Monte Carlo")):
        p, m = camp["parity", key], camp["explicit", key]
        note = "ran %s and %s of %s" % (p["storms_measured"], m["storms_measured"], p["storms_total"])
        items.append((name + "|" + note, [(float(p["projected_usd_per_100"]), ORANGE, "$%.2f" % float(p["projected_usd_per_100"])),
                                          (float(m["projected_usd_per_100"]), AQUA, "$%.2f" % float(m["projected_usd_per_100"]))]))
    end = hbar_panel(s, 168, 480, 112, items, 25, (0, 5, 10, 15, 20, 25), lambda v: "$%d" % v)
    s.text(550, 92, "b. Kalamazoo, 48,124 cells: 32 of 32 storms run", 13, bold=True)
    kz = {r["run"]: r for r in rows("kalamazoo32.csv")}
    items = []
    for key, name, color in (("No fork, fim-slim", "Batch of 32,|own warm-ups", ORANGE), ("Fork, fim-slim", "Batch of 32,|shared warm-up", ORANGE),
                             ("Mode 2, one at a time", "Mode 2,|one at a time", AQUA)):
        v = float(kz[key]["usd_per_100"])
        items.append((name, [(v, color, "$%.2f" % v)]))
    hbar_panel(s, 654, 920, 112, items, 2, (0, 0.5, 1, 1.5, 2), lambda v: "$%.2f" % v, bar_h=22, group_gap=30)
    y = end + 52
    for k, line in enumerate((
            "Panel a scales measured seconds per simulated hour to all 291 storms. Parity storms ran up to 8 at a time, except Monte Carlo, which v0.6.0 cannot batch.",
            "Panel b is fully measured. Its Mode 2 runs started from the parity engine's saved state, so they paid for no warm-up.",
            "The two panels have different scales. No native campaign was run on this VM type, so none is shown.")):
        s.text(24, y + 18 * k, line, 11.5, fill=MUTED)
    s.save("fig6_campaign_cost.svg")


def fig_guadalupe():
    g = {r["run"]: r for r in rows("guadalupe.csv")}
    order = (("Native, 8 cores", "Native,|8 cores", GRAY), ("CPU, 8 cores, cold", "v0.6.0 CPU,|8 cores", BLUE), ("GPU, full output", "v0.6.0 GPU|(A10)", ORANGE))
    s = Svg(980, 330, "Wall time and peak memory for the 5.37 million cell Guadalupe benchmark")
    s.text(24, 32, "Guadalupe, 5,365,818 cells: 20 simulated minutes in 53 steps", 17, bold=True)
    s.text(24, 62, "a. Wall time, seconds", 13, bold=True)
    items = [(name, [(float(g[k]["wall_s"]), c, "%.1f s" % float(g[k]["wall_s"]))]) for k, name, c in order]
    hbar_panel(s, 116, 430, 84, items, 600, (0, 200, 400, 600), lambda v: "%d" % v, bar_h=22, group_gap=30)
    s.text(520, 62, "b. Peak memory, GiB", 13, bold=True)
    items = []
    for k, name, c in order:
        host = float(g[k]["peak_host_rss_gib"])
        bars = [(host, c, "%.1f host" % host)]
        if g[k]["peak_device_mib"]:
            dev = float(g[k]["peak_device_mib"]) / 1024
            bars.append((dev, "#c2410c", "%.1f GPU" % dev))
        items.append((name, bars))
    hbar_panel(s, 612, 900, 84, items, 65, (0, 20, 40, 60), lambda v: "%d" % v, bar_h=22, group_gap=30)
    s.text(24, 288, "Full output, cold start. The v0.6.0 runs miss the 0.01 ft grade: 99.82% of wet cell-rows agree within 0.01 ft and the largest difference is 2.36 ft.", 11.5, fill=MUTED)
    s.text(24, 306, "The benchmark joins ten models into one mesh area. No flow passes between them.", 11.5, fill=MUTED)
    s.save("fig5_guadalupe.svg")


if __name__ == "__main__":
    fig3()
    fig4()
    fig_guadalupe()
    fig_campaign()
