"""Regenerate the six vector figures with Python's standard library."""
import csv
from html import escape
from math import log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
INK, MUTED, GRID = "#122e43", "#435c6b", "#d2dfe5"
TEAL, BLUE, GOLD = "#00756b", "#3156a0", "#a64a13"
CARDS = ("a10", "a100")
COLORS = (TEAL, BLUE)


def read(name):
    with (HERE.parent / "data" / (name + ".csv")).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


class Figure:
    def __init__(self, height, title, description):
        self.height = height
        self.boxes = []
        self.svg = [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1040 {height}" '
            f'width="1040" height="{height}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title><desc id="desc">{escape(description)}</desc>',
            '<rect width="100%" height="100%" fill="white"/>']
        self.text(26, 41, title, 24, INK, bold=True)
        self.text(26, 73, description, 15, MUTED)
        self.line(26, 94, 1014, 94, INK, 2)

    def text(self, x, y, text, size=15, color=INK, anchor="start", bold=False):
        # Conservative monospace bounds include ascenders, descenders and a gutter.
        width = len(text) * size * .64
        x0 = x - {"start": 0, "middle": width/2, "end": width}[anchor]
        x1, top, bottom = x0 + width, y - size, y + size * .27
        if not (0 <= x0 <= x1 <= 1040 and 0 <= top < bottom <= self.height):
            raise ValueError(f"Clipped label: {text}")
        for l, t, r, b, label in self.boxes:
            if l < x1 and x0 < r and t < bottom and top < b:
                raise ValueError(f"Label collision: {label} / {text}")
        self.boxes.append((x0, top, x1, bottom, text))
        self.svg.append(f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" fill="{color}" '
                        f'font-family="DejaVu Sans Mono,monospace" font-size="{size}" '
                        f'font-weight="{700 if bold else 400}">{escape(text)}</text>')

    def line(self, x, y, x2, y2, color=GRID, width=1):
        self.svg.append(f'<path d="M{x:.2f},{y:.2f} L{x2:.2f},{y2:.2f}" '
                        f'stroke="{color}" stroke-width="{width}"/>')

    def bar(self, x, y, length, color, h=10):
        self.svg.append(f'<rect x="{x}" y="{y-h/2}" width="{length:.3f}" height="{h}" fill="{color}"/>')

    def end(self):
        return "\n".join(self.svg + ["</svg>", ""])


def design():
    f = Figure(405, "Where storms can share work",
               "The release batches different inputs. The mathematical proposal shares a preconditioner.")
    for x, color, title, lines in (
        (26, TEAL, "Stage C  /  Mode 1", ["One mesh and a batch of storms", "Vary rain, face roughness and CN",
                                          "Advance each member's state", "Write member results to HDF"]),
        (548, BLUE, "L1  /  proposed method", ["Bound each storage and face weight", "Build a geometric reference",
                                                "Keep the operator for each storm", "Test dry edges and coarse groups"])):
        f.text(x, 133, title, 19, color, bold=True)
        for i, label in enumerate(lines):
            y = 176 + i * 48
            f.line(x+13, y-10, x+13, y+31 if i < 3 else y, GRID, 2)
            f.bar(x, y-5, 26, color, 26)
            f.text(x+13, y, str(i+1), 14, "white", "middle", True)
            f.text(x+43, y, label, 17)
    f.line(26, 352, 1014, 352)
    f.text(26, 383, "The prototype failed its acceptance tests. No measured speedup is attributed to it.", 15, GOLD)
    return f.end()


def bounds():
    f = Figure(472, "Scalar distortion as the coefficient range grows",
               "Coefficient range R runs horizontally. The two-sided factor uses a vertical log scale.")
    x = lambda r: 78 + (r-1)*6.8
    y = lambda z: 403 - 46*log2(z)
    for z in (1, 2, 4, 8, 16, 32, 64):
        f.line(78, y(z), x(100), y(z))
        f.text(60, y(z)+5, str(z), anchor="end")
    for r in (1, 20, 40, 60, 80, 100):
        f.text(x(r), 432, str(r), anchor="middle")
    for label, fun, color in (("Arithmetic", lambda r: (1+r)/2, GOLD), ("Geometric", lambda r: r**.5, INK),
                              ("2 bins", lambda r: r**.25, BLUE), ("3 bins", lambda r: r**(1/6), TEAL)):
        points = " ".join(f"{x(r):.2f},{y(fun(r)):.2f}" for r in range(1, 101))
        f.svg.append(f'<polyline points="{points}" stroke="{color}" stroke-width="3" fill="none"/>')
        f.text(780, y(fun(100))+5, f"{label:<11} {fun(100):5.2f}", 17, color, bold=True)
    return f.end()


def speed():
    rows = [r for r in read("single_storm") if r["cores"] == "8" and "nodeidx" not in r["case"]]
    f = Figure(896, "Mode 1 wall time relative to native on eight cores",
               "Native seconds / engine seconds. Above 1 is faster. The outlet edit is shown separately.")
    for j, (key, name, color) in enumerate(zip(("cpu", *CARDS), ("OCI CPU", "A10", "A100 SXM4"), (INK, *COLORS))):
        left = 276 + 250*j
        f.text(left, 124, name, 16, color, bold=True)
        f.line(left+48, 140, left+48, 838, MUTED)
        for i, row in enumerate(rows):
            y = 156 + i*30.5
            if j == 0:
                f.text(26, y, row["case"], 15)
                f.line(26, y+10, 1014, y+10)
            v = row[key+"_x"]
            if v:
                length = 22*log2(float(v))
                f.bar(left+48+min(0, length), y-5, abs(length), color if length > 0 else GOLD)
            f.text(left+214, y, (f"{float(v):.2f}" if v else "—"), 15, color, "end")
    f.text(26, 874, "Bars use a log scale centered at 1. Dashes mark untested cases. Speed alone says nothing about stage.", 14, MUTED)
    return f.end()


def batches():
    f = Figure(585, "MIDG02 wall time per ten-storm batch",
               "Seconds per process. The A100 check repeats the first A10 batch. All members omit DSS.")
    rows = read("midg02_batches")
    for i, row in enumerate(rows):
        y = 134 + 35*i
        t = float(row["wall_s"])
        color = TEAL if row["card"] == "a10" else BLUE
        f.text(26, y, f"{row['card'].upper():4}   {row['first']}–{row['last']}")
        f.bar(278, y-6, t/5, color, 15)
        f.text(996, y, f"{t:,.2f} s", 16, color, "end", True)
    for t in range(0, 3001, 1000):
        f.line(278+t/5, 504, 278+t/5, 511, INK)
        f.text(278+t/5, 532, f"{t:,}", anchor="middle")
    f.line(278, 504, 878, 504, INK)
    for x, r in zip((26, 366, 706), read("midg02_campaign")):
        f.text(x, 567, f"{r['platform'].upper()}  {r['basis']}  " + "$"+r["usd_per_100"]+"/100", 14, INK, bold=True)
    return f.end()


def guadalupe():
    f = Figure(462, "Guadalupe wall time and host memory",
               "Eight-core baseline and CPU means. GPU entries are single runs. Memory is peak host RSS.")
    runs = read("guadalupe")
    for i, (case, label) in enumerate((("guad-dw-20m", "Unedited"), ("guad-dw-20m-nodeidx1", "152 outlets"))):
        x = 26 + 512*i
        f.text(x, 132, label, 19, INK, bold=True)
        f.text(x+364, 162, "Wall (s)", 15, MUTED, "end")
        f.text(x+464, 162, "GiB", 15, MUTED, "end")
        for j, (device, color) in enumerate(zip(("native", "cpu", *CARDS), (GOLD, INK, *COLORS))):
            rr = [r for r in runs if r["case"] == case and r["platform"] == device and
                  r["cores"] in ("", "8") and not r["tag"].startswith("native-") and
                  (device != "cpu" or "faer" in r["tag"])]
            wall = sum(float(r["wall_s"]) for r in rr)/len(rr)
            rss = max(float(r["peak_rss_gib"]) for r in rr)
            y = 202 + 48*j
            f.text(x, y, device.upper(), 15, color, bold=True)
            f.bar(x+76, y-5, wall*.225, color, 15)
            f.text(x+364, y, f"{wall:.2f}", 16, anchor="end")
            f.text(x+464, y, f"{rss:.2f}", 16, anchor="end")
    f.line(26, 377, 1014, 377)
    delay = float(next(r["init_s"] for r in runs if r["tag"].endswith("nodeidx1-8c-r1")))
    f.text(26, 410, f"Native startup on the edited input took {delay:.0f} s. Its wall time is excluded from headline ratios.", 15, GOLD)
    f.text(26, 440, "The edited GPU runs also miss the stage threshold. Device memory is separate from host RSS.", 15, MUTED)
    return f.end()


def scaling():
    f = Figure(540, "Mode 2b throughput by forcing and mesh",
               "Million cell-steps per solve second. Each bar starts at zero. Only complete ladder runs appear.")
    rows = {(r["model"], r["card"]): r for r in read("mode2") if r["target"] == "gpu"}
    names = [("tuolumne_25k", "Tuolumne"), ("kalamazoo_48k", "Kalamazoo"),
             ("midg02_508k_rain", "MIDG02 rain"), ("midg02_508k_flow_nd", "MIDG02 flow"),
             ("galveston_534k", "Galveston"), ("cummins_151m", "Cummins"),
             ("guadalupe_537m_10areas_flow_nd", "Guadalupe flow")]
    f.text(26, 128, "Input", color=MUTED)
    f.text(275, 128, "Cells", color=MUTED, anchor="end")
    for j, card in enumerate(CARDS):
        f.text(885+112*j, 128, card.upper(), 16, COLORS[j], "end", True)
        for i, (key, label) in enumerate(names):
            r = rows[key, card]
            y = 166 + i*49
            if j == 0:
                f.text(26, y, label)
                f.text(275, y, f"{int(r['cells']):,}", anchor="end")
                f.line(26, y+19, 1014, y+19)
            rate = float(r["m_cell_steps_s"])
            f.bar(309, y-11+12*j, rate, COLORS[j], 9)
            f.text(885+112*j, y, f"{rate:.1f}", 16, COLORS[j], "end")
    f.text(26, 512, "Guadalupe uses ten independent areas. The single-area input was refused on both devices.", 15, MUTED)
    return f.end()


def generate(directory=HERE):
    for name, render in (("fig1_ensemble_batched_architecture", design),
                         ("fig2_spectral_minimax_and_clustering", bounds),
                         ("fig3_speedup_by_model", speed), ("fig5_batch_times", batches),
                         ("fig4_guadalupe", guadalupe), ("fig6_explicit_scaling", scaling)):
        (directory / (name + ".svg")).write_text(render(), encoding="utf8", newline="\n")


if __name__ == "__main__":
    generate()
