#!/usr/bin/env python3
"""Regenerate Figure 4, full shallow-water cost against batch wall time (standard library only).

    python make_fig4_swe_pareto.py   # writes fig4_swe_cost_time_pareto.svg

Every point is a measured value from manuscript Section 6.8. GPU points are the Table 9b batches.
CPU points also include the slower multi-storm layouts. Marks and colors come from Figure 3.
"""
import os

from make_fig3_pareto import FONT, GRID, HERE, INK, MUTED, marker, pos, text

SERIES = (
    ("native", "Native HEC-RAS 7.0.2, Genoa CPU", "#257de0", "circle"),
    ("cpu", "Engine (unreleased), Genoa CPU", "#f47230", "square"),
    ("gpu", "Engine (unreleased), GPU", "#00b894", "triangle"),
)
# (label, batch wall s, $ per 100 storms, label dx, label dy, text-anchor)
PANELS = (
    ("Kalamazoo, 30 min window", "48k cells, 2 s step, 6 h warm-up included", {
        "native": (("4x8c", 770.8, 6.509, 10, 4, "start"), ("16x2c", 1251.3, 2.642, 10, 4, "start")),
        "cpu": (("4x8c", 597.2, 5.043, -10, 4, "end"), ("8x4c", 676.7, 2.857, -10, 4, "end"),
                ("16x2c", 938.6, 1.982, -10, 4, "end")),
        "gpu": (("A100 B32", 880.8, 1.522, -10, 6, "end"), ("A10 B32", 1190.3, 1.333, 10, 4, "start"),
                ("RTX 6000 B32", 1313.5, 0.787, 0, 20, "middle")),
    }),
    ("MIDG02, 36 min window", "508k cells, 2 s step", {
        "native": (("4x8c", 671.0, 5.666, 10, 4, "start"), ("8x4c", 811.3, 3.425, 10, 4, "start")),
        "cpu": (("4x8c", 318.2, 2.687, -10, 4, "end"), ("8x4c", 457.5, 1.932, 10, 0, "start"),
                ("16x2c", 755.8, 1.595, 10, 4, "start")),
        "gpu": (("A10 B19", 469.3, 0.885, 10, 2, "start"), ("A100 B35", 378.5, 0.598, -10, 4, "end"),
                ("RTX 6000 B19", 558.6, 0.564, 10, 6, "start")),
    }),
    ("GalIs, 6 min window", "534k cells, 1 s step", {
        "native": (("4x8c", 323.4, 2.731, 10, 4, "start"), ("8x4c", 326.2, 1.377, 10, 2, "start"),
                   ("16x2c", 538.5, 1.137, 10, 4, "start")),
        "cpu": (("4x8c", 109.4, 0.924, 0, -11, "middle"), ("8x4c", 163.9, 0.692, 10, 0, "start"),
                ("16x2c", 287.5, 0.607, 10, 4, "start")),
        "gpu": (("A10 B16", 127.0, 0.284, 10, 2, "start"), ("A100 B36", 124.4, 0.191, -10, 0, "end"),
                ("RTX 6000 B16", 140.1, 0.168, 10, 8, "start")),
    }),
    ("Cummins2D, 10 min window", "1.51M cells, 2 s step, GPU setup forced onto the device", {
        "native": (("4x8c", 939.3, 7.932, -10, 4, "end"),),
        "cpu": (("4x8c", 435.4, 3.676, -10, 4, "end"), ("8x4c", 630.5, 2.662, 10, 4, "start")),
        "gpu": (("A10 B6", 202.6, 1.210, 10, 2, "start"), ("A100 B12", 147.4, 0.679, -10, 4, "end"),
                ("RTX 6000 B6", 215.8, 0.690, 10, 6, "start")),
    }),
)
X_TICKS, Y_TICKS = (50, 100, 200, 500, 1000, 2000), (0.1, 0.2, 0.5, 1, 2, 5, 10)
X0, X1, Y0, Y1 = 50, 2000, 0.1, 10
PW, PH, TOP, GAPX, GAPY, LEFT = 440, 290, 118, 30, 78, 62
W, H = LEFT + 2 * PW + GAPX + 14, TOP + 2 * PH + GAPY + 62


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" '
           'aria-label="Measured cost per 100 storms against batch wall time for four full shallow-water fixtures">'
           % (W, H, W, H),
           '<rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>' % (W, H),
           text(LEFT, 24, "Full shallow-water cost against batch wall time: lower and further left is better", 15, INK,
                "start", ' font-weight="700"')]
    lx = LEFT + 6
    for _, name, color, shape in SERIES:
        out += [marker(shape, lx, 46, color), text(lx + 12, 50, name, 12)]
        lx += 42 + 6.6 * len(name)
    for i, (title, sub, data) in enumerate(PANELS):
        x0, y0 = LEFT + (i % 2) * (PW + GAPX), TOP + (i // 2) * (PH + GAPY)
        out += [text(x0, y0 - 34, title, 13, INK, "start", ' font-weight="700"'), text(x0, y0 - 16, sub, 11, MUTED)]
        for t in Y_TICKS:
            y = y0 + PH - pos(t, Y0, Y1, PH)
            out.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s"/>' % (x0, y, x0 + PW, y, GRID))
            if i % 2 == 0:
                out.append(text(x0 - 8, y + 4, "$%g" % t, 11, MUTED, "end"))
        for t in X_TICKS:
            x = x0 + pos(t, X0, X1, PW)
            out.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s"/>' % (x, y0, x, y0 + PH, GRID))
            out.append(text(x, y0 + PH + 18, "{:,} s".format(t), 11, MUTED,
                            "start" if t == X0 else "end" if t == X1 else "middle"))
        for key, _, color, shape in SERIES:
            for label, wall, cost, dx, dy, anchor in data[key]:
                x, y = x0 + pos(wall, X0, X1, PW), y0 + PH - pos(cost, Y0, Y1, PH)
                out.append(marker(shape, x, y, color))
                out.append(text(x + dx, y + dy, label.replace("x", "\u00d7") if label.endswith("c") else label, 11, INK,
                                anchor))
    out.append(text(LEFT + (2 * PW + GAPX) / 2, H - 12, "Batch wall time, first start to last finish (log scale)", 12,
                    INK, "middle"))
    ym = TOP + PH + GAPY / 2
    out.append(text(14, ym, "Dollars per 100 storms (log scale)", 12, INK, "middle",
                    ' transform="rotate(-90 14 %.1f)"' % ym))
    out.append("</svg>")
    with open(os.path.join(HERE, "fig4_swe_cost_time_pareto.svg"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
