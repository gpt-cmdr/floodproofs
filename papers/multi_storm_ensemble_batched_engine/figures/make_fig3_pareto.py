#!/usr/bin/env python3
"""Regenerate Figure 3, cost against batch wall time (pure Python, standard library only).

    python make_fig3_pareto.py   # writes fig3_cost_time_pareto.svg

Every point is a measured value from manuscript Table 6 and Section 6.2.
"""
import math
import os
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))
INK, MUTED, GRID = "#191919", "#5b6470", "#e4e7eb"
FONT = 'font-family="Arial, Helvetica, sans-serif"'
SERIES = (
    ("native", "Native HEC-RAS 7.0.2, Genoa CPU", "#257de0", "circle"),
    ("cpu", "Engine 0.4.0-exp, Genoa CPU", "#f47230", "square"),
    ("gpu", "Engine 0.4.0-exp, GPU", "#00b894", "triangle"),
)
# (label, batch wall s, $ per 100 storms, label dx, label dy, text-anchor)
PANELS = (
    ("GalIs, 0.5 h window", "534k cells, 98.6% wet", {
        "native": (("4x8c", 107.79, 0.910, 9, 4, "start"), ("8x4c", 147.0, 0.621, 9, 4, "start"),
                   ("16x2c", 222.7, 0.470, 9, 4, "start")),
        "cpu": (("4x8c", 27.33, 0.231, 0, -11, "middle"), ("8x4c", 40.9, 0.173, 0, 20, "middle"),
                ("16x2c", 72.28, 0.153, 0, 20, "middle")),
        "gpu": (("A10", 114.8, 0.257, 10, -2, "start"), ("A100", 104.9, 0.181, -10, 2, "end"),
                ("RTX 6000", 118.8, 0.142, 10, 6, "start")),
    }),
    ("Cummins2D onset, 3 h window", "1.51M cells, 0.8% wet", {
        "native": (("4x8c", 129.6, 1.094, -10, 4, "end"), ("6x4c", 182.1, 1.025, 8, 14, "start"),
                   ("6x2c", 302.2, 1.701, 0, -11, "middle")),
        "cpu": (("4x8c", 48.90, 0.413, 0, -11, "middle"), ("8x4c", 68.2, 0.288, 10, 0, "start"),
                ("16x2c", 109.81, 0.232, 10, 2, "start")),
        "gpu": (("A10", 46.2, 0.138, -10, 5, "end"), ("A100", 83.4, 0.192, -10, 0, "end"),
                ("RTX 6000", 87.4, 0.140, 10, 6, "start")),
    }),
    ("Cummins2D peak burst, 20 min", "1.51M cells, 86% wet", {
        "native": (("4x8c", 403.5, 3.408, -10, 4, "end"), ("6x4c", 361.9, 2.037, -10, 4, "end")),
        "cpu": (("4x8c", 80.7, 0.681, 0, -11, "middle"), ("8x4c", 118.9, 0.502, 10, -2, "start"),
                ("16x2c", 192.4, 0.406, 0, 20, "middle")),
        "gpu": (("A10", 117.1, 0.350, -10, 2, "end"), ("A100", 112.3, 0.259, -10, 4, "end"),
                ("RTX 6000", 134.4, 0.215, 10, 6, "start")),
    }),
)
X_TICKS, Y_TICKS = (20, 50, 100, 200, 500), (0.1, 0.2, 0.5, 1, 2, 5)
PW, PH, TOP, GAP, LEFT = 290, 330, 118, 22, 62
W, H = LEFT + 3 * PW + 2 * GAP + 14, TOP + PH + 62


def pos(v, lo, hi, span):
    return span * math.log(v / lo) / math.log(hi / lo)


def marker(shape, x, y, color):
    ring = 'stroke="#ffffff" stroke-width="2"'
    if shape == "circle":
        return '<circle cx="%.1f" cy="%.1f" r="6" fill="%s" %s/>' % (x, y, color, ring)
    if shape == "square":
        return '<rect x="%.1f" y="%.1f" width="11" height="11" fill="%s" %s/>' % (x - 5.5, y - 5.5, color, ring)
    return '<polygon points="%.1f,%.1f %.1f,%.1f %.1f,%.1f" fill="%s" %s/>' % (
        x, y - 7, x - 6.5, y + 5, x + 6.5, y + 5, color, ring)


def text(x, y, s, size=11, fill=INK, anchor="start", extra=""):
    return '<text x="%.1f" y="%.1f" %s font-size="%s" text-anchor="%s" fill="%s"%s>%s</text>' % (
        x, y, FONT, size, anchor, fill, extra, escape(s))


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" '
           'aria-label="Measured cost per 100 storms against batch wall time for three benchmark cases">' % (W, H, W, H),
           '<rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>' % (W, H),
           text(LEFT, 24, "Cost against batch wall time: lower and further left is better", 15, INK, "start", ' font-weight="700"')]
    lx = LEFT + 6
    for _, name, color, shape in SERIES:
        out += [marker(shape, lx, 46, color), text(lx + 12, 50, name, 12)]
        lx += 42 + 6.6 * len(name)
    for i, (title, sub, data) in enumerate(PANELS):
        x0 = LEFT + i * (PW + GAP)
        out += [text(x0, 84, title, 13, INK, "start", ' font-weight="700"'), text(x0, 102, sub, 11, MUTED)]
        for t in Y_TICKS:
            y = TOP + PH - pos(t, 0.1, 5, PH)
            out.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s"/>' % (x0, y, x0 + PW, y, GRID))
            if i == 0:
                out.append(text(x0 - 8, y + 4, "$%g" % t, 11, MUTED, "end"))
        for t in X_TICKS:
            x = x0 + pos(t, 20, 500, PW)
            out.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s"/>' % (x, TOP, x, TOP + PH, GRID))
            out.append(text(x, TOP + PH + 18, "%d s" % t, 11, MUTED, "start" if t == 20 else "end" if t == 500 else "middle"))
        for key, _, color, shape in SERIES:
            pts = [(x0 + pos(p[1], 20, 500, PW), TOP + PH - pos(p[2], 0.1, 5, PH), p) for p in data[key]]
            for x, y, p in pts:
                out.append(marker(shape, x, y, color))
                out.append(text(x + p[3], y + p[4], p[0].replace("x", "\u00d7") if p[0].endswith("c") else p[0], 11, INK, p[5]))
    out.append(text(LEFT + (3 * PW + 2 * GAP) / 2, H - 12, "Batch wall time, first start to last finish (log scale)", 12, INK, "middle"))
    ym = TOP + PH / 2
    out.append(text(14, ym, "Dollars per 100 storms (log scale)", 12, INK, "middle", ' transform="rotate(-90 14 %.1f)"' % ym))
    out.append("</svg>")
    with open(os.path.join(HERE, "fig3_cost_time_pareto.svg"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
