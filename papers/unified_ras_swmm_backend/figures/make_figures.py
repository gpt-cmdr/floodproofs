"""Regenerate the three vector figures of Paper 5 (standard library only).

Usage: python -I -B figures/make_figures.py
Writes fig1_unified_architecture.svg, fig2_shared_stiffness_landscape.svg, fig3_staged_roadmap.svg
next to this script. Every text label is registered with an estimated bounding box; the script
fails if two labels overlap or if a label exceeds the box it is declared to sit in.
"""
import math
import os
import sys
import textwrap

sys.dont_write_bytecode = True  # never write __pycache__ into the package

HERE = os.path.dirname(os.path.abspath(__file__))
FONT = "Arial, Helvetica, sans-serif"
INK = "#0f172a"
MUTED = "#475569"
PUB_FILL, PUB_EDGE = "#e3f1ee", "#0f766e"
PR_EDGE = "#b45309"
PROP_EDGE = "#475569"
BAD = "#b91c1c"
CW = 0.53  # estimated average glyph width in em (Arial ~0.5; slightly conservative)


# --------------------------------------------------------------------------- numeric self-check (Section 4.4)
K_BARREL, DT_BARREL, A_BARREL = 7.5e-5, 10.0, 1.0e4
BETA = DT_BARREL * (2.0 / A_BARREL) / math.sqrt(K_BARREL)  # ft^(1/2); lagged step d+ = d - BETA*sqrt(d)
MU_COEF = BETA / 2.0  # tangent stiffness mu = MU_COEF / sqrt(DeltaH)


def verify_numbers():
    """Re-derive every number quoted in Section 4.4 and in Figure 2 Panel B; fail loudly on any mismatch."""
    assert abs(BETA - 0.2309401) < 1e-6 and abs(MU_COEF - 0.11547005) < 1e-8
    thr_half, thr_one = (MU_COEF / 0.5) ** 2, MU_COEF ** 2  # DeltaH at tangent mu = 1/2 and mu = 1
    assert abs(thr_half - 0.053333) < 1e-5 and abs(thr_one - 0.013333) < 1e-5
    assert abs(BETA ** 2 - thr_half) < 1e-12 and abs(BETA ** 2 / 4 - thr_one) < 1e-12
    # lagged map on a square-root law: d+ = d - beta*sgn(d)*sqrt|d|; secant slope is twice the tangent slope
    step = lambda d: d - BETA * math.copysign(math.sqrt(abs(d)), d)
    for d0 in (0.2, 0.05, 0.01, 1e-3, 1e-4, 1e-5):
        d = d0
        for _ in range(400):
            d = step(d)
        assert abs(abs(d) - BETA ** 2 / 4) < 1e-9 and abs(step(d) + d) < 1e-9, (d0, d)  # bounded two-step cycle, +/-0.013333 ft
    # single Newton-linearized implicit step: d+ = d (1-mu)/(1+mu), sign flip iff mu > 1
    lin = lambda d: d * (2 * math.sqrt(d) - BETA) / (2 * math.sqrt(d) + BETA)
    assert lin(thr_one * 1.01) > 0 > lin(thr_one * 0.99)
    assert abs(lin(0.005) / 0.005 + 0.2404) < 1e-3 and abs(lin(0.001) / 0.001 + 0.5700) < 1e-3
    # converged nonlinear implicit step: d+ + beta sqrt(d+) = d is monotone (0 < d+ < d) for every d > 0
    for d in (1e-6, 1e-4, 1e-2, 1.0):
        r = (-BETA + math.sqrt(BETA ** 2 + 4 * d)) / 2  # root sqrt(d+)
        assert 0 < r * r < d
    # relaxation factor omega = 1/2 (Section 4.4): flow under-relaxation and damped nodal Picard thresholds
    w = 0.5
    assert abs(2 * (2 - w) / w - 6) < 1e-12 and abs((1 - math.sqrt(1 - w)) ** 2 / w - 0.171573) < 1e-6 and abs(2 / w - 1 - 3) < 1e-12
    for mu, expect in ((5.99, True), (6.01, False)):
        a, b = (2 - w - w * mu), (1 - w)  # z^2 - a z + b = 0
        disc = a * a - 4 * b
        mod = math.sqrt(b) if disc < 0 else max(abs((a + math.sqrt(disc)) / 2), abs((a - math.sqrt(disc)) / 2))
        assert (mod < 1) == expect, (mu, mod)
    assert abs(math.sqrt(1 - w) - 0.7071) < 1e-4  # modulus of the complex roots
    # nonlinear-regularization claim (Section 4.6): relative shortfall ~ eps^2 / (4 dH^2)
    eps, dH = 1e-3, 0.05
    ratio = (dH / math.hypot(dH, eps)) ** 0.5
    assert abs((1 - ratio) - eps ** 2 / (4 * dH ** 2)) < 1e-7
    print("numeric self-check passed: beta=%.4f, mu=%.4f/sqrt(dH), thresholds %.4f and %.4f ft, cycle +/-%.6f ft" % (BETA, MU_COEF, thr_half, thr_one, BETA ** 2 / 4))
    return thr_half, thr_one


class Svg:
    def __init__(self, w, h, name):
        self.w, self.h, self.name = w, h, name
        self.parts = []
        self.texts = []  # (x0, y0, x1, y1, string)
        self.boxes = []  # named containers for fit checks

    def add(self, s):
        self.parts.append(s)

    def hatch(self, x, y, w, h, color, opacity=0.45, rx=0, gap=7):
        """Diagonal hatch lines clipped geometrically to a rectangle (no clipPath, so every renderer agrees)."""
        ls = []
        k = -h
        while k < w:
            t0 = max(0.0, -k / h)
            t1 = min(1.0, (w - k) / h)
            if t0 < t1:
                xa, ya = x + k + t0 * h, y + h - t0 * h
                xb, yb = x + k + t1 * h, y + h - t1 * h
                ls.append(f'<line x1="{xa:.1f}" y1="{ya:.1f}" x2="{xb:.1f}" y2="{yb:.1f}"/>')
            k += gap
        self.add(f'<g stroke="{color}" stroke-width="1.3" opacity="{opacity}">' + "".join(ls) + "</g>")

    def rect(self, x, y, w, h, kind="pub", rx=6, sw=1.6):
        if kind == "pub":
            self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{PUB_FILL}" stroke="{PUB_EDGE}" stroke-width="{sw}"/>')
        elif kind == "pr":
            self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="#fff6e8"/>')
            self.hatch(x, y, w, h, PR_EDGE, 0.30, rx)
            self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="none" stroke="{PR_EDGE}" stroke-width="{sw}"/>')
        elif kind == "prop":
            self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="#ffffff" stroke="{PROP_EDGE}" stroke-width="{sw}" stroke-dasharray="7 4"/>')
        elif kind == "plain":
            self.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="#ffffff" stroke="{PROP_EDGE}" stroke-width="1"/>')
        self.boxes.append((x, y, x + w, y + h))

    def text(self, x, y, s, size=12, anchor="start", weight="400", fill=INK, plate=False, inside=None, italic=False):
        """Register and emit one line of text. y is the baseline. plate=True adds a white plate behind (for hatched fills)."""
        w = CW * size * len(s)
        x0 = x if anchor == "start" else (x - w / 2 if anchor == "middle" else x - w)
        box = (x0, y - size * 0.82, x0 + w, y + size * 0.25)
        if inside is not None:
            ix0, iy0, ix1, iy1 = inside
            if box[0] < ix0 - 0.5 or box[2] > ix1 + 0.5 or box[1] < iy0 - 0.5 or box[3] > iy1 + 0.5:
                raise SystemExit(f"[{self.name}] text exceeds its container: {s!r} {box} not in {inside}")
        for t in self.texts:
            if box[0] < t[2] and t[0] < box[2] and box[1] < t[3] and t[1] < box[3]:
                raise SystemExit(f"[{self.name}] overlapping labels: {s!r} vs {t[4]!r}")
        self.texts.append(box + (s,))
        if plate:
            self.add(f'<rect x="{x0 - 2:.1f}" y="{box[1] - 1:.1f}" width="{w + 4:.1f}" height="{box[3] - box[1] + 2:.1f}" fill="#ffffff" opacity="0.92"/>')
        esc = s.replace("&", "&amp;").replace("<", "&lt;")
        st = ' font-style="italic"' if italic else ""
        self.add(f'<text x="{x}" y="{y}" font-family="{FONT}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" fill="{fill}"{st}>{esc}</text>')

    def lines(self, x, y, ss, size=12, lead=1.28, anchor="start", weight="400", inside=None, plate=False, fill=INK):
        for i, s in enumerate(ss):
            self.text(x, y + i * size * lead, s, size=size, anchor=anchor, weight=weight, inside=inside, plate=plate, fill=fill)

    def arrow(self, x0, y0, x1, y1, color=MUTED):
        self.add(f'<line x1="{x0}" y1="{y0}" x2="{x1}" y2="{y1}" stroke="{color}" stroke-width="1.8" marker-end="url(#arr)"/>')

    def save(self):
        defs = (
            '<defs>'
            f'<marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="{MUTED}"/></marker>'
            '</defs>'
        )
        body = "\n".join(self.parts)
        svg = (
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h}" width="{self.w}" height="{self.h}" role="img">\n'
            f'{defs}\n<rect x="0" y="0" width="{self.w}" height="{self.h}" fill="#ffffff"/>\n{body}\n</svg>\n'
        )
        path = os.path.join(HERE, self.name)
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(svg)
        print("wrote", self.name, len(self.texts), "labels, no overlaps")


def block(s, x, y, w, h, kind, title, body, tag, tsize=12.5, bsize=11, tagsize=10):
    """A status-tagged box: title, wrapped body lines, and a status tag line at the bottom."""
    s.rect(x, y, w, h, kind)
    inner = (x + 4, y + 2, x + w - 4, y + h - 2)
    plate = False
    s.text(x + w / 2, y + 20, title, size=tsize, anchor="middle", weight="700", inside=inner, plate=plate)
    yy = y + 20 + bsize * 1.45
    for ln in body:
        s.text(x + w / 2, yy, ln, size=bsize, anchor="middle", inside=inner, plate=plate)
        yy += bsize * 1.3
    s.text(x + w / 2, y + h - 8, tag, size=tagsize, anchor="middle", weight="700", fill=MUTED, inside=inner, plate=plate)


# --------------------------------------------------------------------------- Figure 1
def fig1():
    s = Svg(960, 690, "fig1_unified_architecture.svg")
    block(s, 40, 14, 420, 70, "pub", "HEC-RAS 7.0.2 project files", ["geometry, plan, and flow data"], "PUBLIC: qualified subset (CPU)")
    block(s, 500, 14, 420, 70, "prop", "EPA SWMM 5.2.4 input", ["network, hydrology, and control data"], "PROPOSED: not shipped")
    s.arrow(250, 84, 250, 112)
    s.arrow(710, 84, 710, 112)
    block(s, 40, 112, 880, 74, "pub", "Front end: parse, feature check, default-deny refusal",
          ["Unsupported features stop the run before any output is written (HEC-RAS: 12 of 73 ledger rows refused)"],
          "PUBLIC for HEC-RAS subset  |  PROPOSED for SWMM")
    s.arrow(250, 186, 250, 214)
    s.arrow(710, 186, 710, 214)
    block(s, 40, 214, 420, 92, "pub", "Mode A: strict legacy parity",
          ["parity tiers P1 bitwise / P2 tolerance / P3 statistical", "reference: HEC-RAS 7.0.2 or EPA SWMM 5.2.4"],
          "PUBLIC (HEC-RAS CPU)  |  SWMM PROPOSED")
    block(s, 500, 214, 420, 92, "prop", "Mode B: opt-in monolithic implicit",
          ["2x2 coupled-structure blocks, C^1 rating laws", "labeled non-parity in every output"],
          "PROPOSED  |  hypothesis C3")
    s.arrow(250, 306, 250, 334)
    s.arrow(710, 306, 710, 334)
    # shared backend container
    s.rect(40, 334, 880, 168, "plain", rx=8, sw=1.2)
    s.text(480, 354, "Shared semi-implicit backend (C1, C5)", size=13, anchor="middle", weight="700")
    cols = [
        ("pub", "Graph", ["storage nodes V(eta)", "links Q(eta_u, eta_d)"], "PUBLIC (HEC-RAS FV, 2D)"),
        ("prop", "Assembly + Newton", ["Stieltjes (head-difference", "ratings) or nonsym. M-matrix;", "nested Newton step"], "PROPOSED for SWMM"),
        ("pub", "CPU solvers", ["oneMKL PARDISO (closed-", "source; bitwise-parity", "backend), faer (open),", "AMG-preconditioned CG"], "PUBLIC (parity: closed MKL)"),
        ("pr", "GPU path", ["plugin ABI, AMG-FCG,", "deterministic reductions"], "OPEN PRs (unmerged)"),
    ]
    for i, (k, t, b, tag) in enumerate(cols):
        block(s, 58 + i * 215, 366, 195, 120, k, t, b, tag, tsize=12.5, bsize=11, tagsize=10)
    s.arrow(250, 502, 250, 530)
    s.arrow(710, 502, 710, 530)
    block(s, 40, 530, 420, 78, "pub", "Results + provenance stamp",
          ["mode, parity tier, refusal ledger, versions"], "PUBLIC (HEC-RAS CPU)")
    block(s, 500, 530, 420, 78, "pub", "Verification contract",
          ["Claim ladder: Lean L1 (Tier A) + L2 oracle tests + L3 replay", "(ladder L1-L4 is unrelated to parity tiers P1-P3)"], "PUBLIC: 29 SWMM theorems; HEC-RAS domain a stub")
    # legend
    ly = 640
    s.rect(40, ly, 34, 20, "pub")
    s.text(82, ly + 15, "Public today (repository state read 2026-12-09)", size=11)
    s.rect(380, ly, 34, 20, "pr")
    s.text(422, ly + 15, "Open, unmerged pull requests", size=11)
    s.rect(660, ly, 34, 20, "prop")
    s.text(702, ly + 15, "Proposed architecture", size=11)
    s.text(40, 681, "Status is encoded by fill pattern and border style, not by color alone.", size=10, fill=MUTED, italic=True)
    s.save()


# --------------------------------------------------------------------------- Figure 2
def band(s, x0, x1, y, kind):
    """One regime band: mono (monotone), osc (sign-flipping/oscillatory but bounded or contractive), bad, cap (stated threshold only)."""
    x, w = x0, x1 - x0
    if kind == "mono":
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="{PUB_FILL}" stroke="{PUB_EDGE}" stroke-width="1.4"/>')
    elif kind == "osc":
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="#fff6e8"/>')
        s.hatch(x, y, w, 22, PR_EDGE, 0.55)
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="none" stroke="{PR_EDGE}" stroke-width="1.4"/>')
    elif kind == "bad":
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="#fbe4e4"/>')
        s.hatch(x, y, w, 22, BAD, 0.55, gap=5)
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="none" stroke="{BAD}" stroke-width="1.4"/>')
    else:  # cap
        s.add(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="22" fill="#ffffff" stroke="{PROP_EDGE}" stroke-width="1.4" stroke-dasharray="7 4"/>')


def axis_rows(s, y, rows, X0, X1, umax, tick, title, sub=None):
    """Draw one titled group of regime rows with its own x axis; return the y below the axis label."""
    s.text(20, y, title, size=14, weight="700")
    y += 24
    px = lambda m: X0 + (X1 - X0) * m / umax
    for label, segs, marks, src in rows:
        s.text(X0 - 12, y + 16, label, size=12, anchor="end", weight="700")
        s.text(X0 - 12, y + 31, src, size=10, anchor="end", fill=MUTED, italic=True)
        for a, b, kind in segs:
            band(s, px(a), px(b), y, kind)
        for m in marks:
            s.add(f'<line x1="{px(float(m)):.1f}" y1="{y - 2}" x2="{px(float(m)):.1f}" y2="{y + 24}" stroke="{INK}" stroke-width="1"/>')
            s.text(px(float(m)), y - 5, m, size=10, anchor="middle", weight="700")
        y += 52
    ay = y + 4
    s.add(f'<line x1="{X0}" y1="{ay}" x2="{X1}" y2="{ay}" stroke="{INK}" stroke-width="1.4"/>')
    m = 0.0
    while m <= umax + 1e-9:
        s.add(f'<line x1="{px(m):.1f}" y1="{ay}" x2="{px(m):.1f}" y2="{ay + 5}" stroke="{INK}" stroke-width="1.2"/>')
        s.text(px(m), ay + 19, ("%g" % m), size=11, anchor="middle")
        m += tick
    yy = ay + 40
    for k, ln in enumerate(sub or []):
        s.text((X0 + X1) / 2, yy + k * 15, ln, size=11 if k else 12, anchor="middle", weight="700" if k == 0 else "400")
    return yy + 15 * max(len(sub or []) - 1, 0) + 18


def fig2():
    thr_half, thr_one = verify_numbers()
    s = Svg(960, 1000, "fig2_shared_stiffness_landscape.svg")
    X0, X1 = 270, 920

    # ---- Panel A1: time stepping (derived here)
    y = axis_rows(
        s, 26,
        [
            ("Lagged exchange", [(0, 1, "mono"), (1, 2, "osc"), (2, 4, "bad")], ["1", "2"], "derived here"),
            ("Implicit linearized (linear rating)", [(0, 4, "mono")], [], "derived here"),
        ],
        X0, X1, 4.0, 1.0,
        "A1. Time stepping of one link between two storages: behaviour from step to step",
        ["per-link mu = dt (1/A_u + 1/A_d) |dQ/dDeltaH|  (secant slope Q/DeltaH if the rating is nonlinear)"],
    )
    # ---- Panel A2: inner iteration (T13 draft), modal mu
    y = axis_rows(
        s, y + 10,
        [
            ("SWMM relaxed Picard, omega = 1/2", [(0, 18, "osc"), (18, 20, "bad")], ["16", "18"], "pre-submission draft (T13)"),
            ("Unrelaxed pump threshold", [(0, 6, "cap"), (6, 20, "bad")], ["6"], "pre-submission draft (T13)"),
            ("Limiter budget (enforced cap)", [(0, 9, "cap")], ["9"], "pre-submission draft (T13)"),
        ],
        X0, X1, 20.0, 2.0,
        "A2. Inner Picard iteration within one step: contraction of the iteration (a different quantity from A1)",
        ["modal mu = dt (v'Lv)/(v'Mv): largest generalized eigenvalue of the conductance operator L against the storage matrix M",
         "equals the per-link mu for one isolated link; can reach about twice the largest per-link mu on a chain"],
    )
    # ---- legend (shared by A1 and A2)
    lx, ly = 20, y + 6
    band(s, lx, lx + 30, ly - 3, "mono"); s.text(lx + 38, ly + 12, "monotone", size=11)
    band(s, lx + 130, lx + 160, ly - 3, "osc"); s.text(lx + 168, ly + 12, "sign-flipping or oscillatory, but contractive or bounded", size=11)
    band(s, lx + 540, lx + 570, ly - 3, "bad"); s.text(lx + 578, ly + 12, "unstable or divergent", size=11)
    ly += 28
    band(s, lx, lx + 30, ly - 3, "cap"); s.text(lx + 38, ly + 12, "inside a stated threshold or enforced cap; behaviour below it not characterized here", size=11)
    notes = [
        "Thresholds depend on the iteration structure. A1 is the step-to-step behaviour of a time-stepping scheme (derived here); A2 is the contraction of an inner",
        "iteration inside one step (T13 draft, modal mu). SWMM row: the eigenvalues are complex on (0,16) (modulus 1/2, oscillatory decay) and real and negative on",
        "(16,18); the threshold 18 is asymptotic: with 8 trials convergence degrades well below 18, which is why the limiter budget is 9.",
    ]
    for k, ln in enumerate(notes):
        s.text(20, ly + 36 + 14 * k, ln, size=10, fill=MUTED, italic=True)

    # ---- Panel B
    by0 = ly + 36 + 14 * len(notes) + 36
    s.text(20, by0, "B. Illustrative square-root rating: tangent mu grows as DeltaH shrinks; thresholds of the lagged step (hypothetical barrel)", size=14, weight="700")
    PX0, PX1, PY0, PY1 = 90, 900, by0 + 36, by0 + 296  # plot box
    HMAX, MMAX = 0.06, 4.0

    def qx(h):
        return PX0 + (PX1 - PX0) * h / HMAX

    def qy(m):
        return PY1 - (PY1 - PY0) * m / MMAX

    s.add(f'<rect x="{PX0}" y="{PY0}" width="{PX1 - PX0}" height="{PY1 - PY0}" fill="#ffffff" stroke="{INK}" stroke-width="1.2"/>')
    for m in (0.5, 1):
        s.add(f'<line x1="{PX0}" y1="{qy(m):.1f}" x2="{PX1}" y2="{qy(m):.1f}" stroke="{MUTED}" stroke-width="1.2" stroke-dasharray="6 4"/>')
    pts = []
    h = 0.0007
    while h <= HMAX:
        m = MU_COEF / math.sqrt(h)
        if m <= MMAX:
            pts.append((qx(h), qy(m)))
        h += 0.0002
    s.add('<polyline fill="none" stroke="%s" stroke-width="2.4" points="%s"/>' % (PUB_EDGE, " ".join(f"{a:.1f},{b:.1f}" for a, b in pts)))
    for hx, m in ((thr_half, 0.5), (thr_one, 1.0)):
        s.add(f'<circle cx="{qx(hx):.1f}" cy="{qy(m):.1f}" r="4.5" fill="{INK}"/>')
    s.text(PX1 - 6, qy(0.5) + 19, "mu = 1/2: lagged exchange starts to flip sign (DeltaH = 0.053 ft)", size=11, anchor="end")
    s.text(PX1 - 6, qy(1) - 7, "mu = 1: flips stop decaying; limit cycle at DeltaH = +/-0.013 ft", size=11, anchor="end")
    s.text(qx(thr_one) + 10, qy(1) - 7, "DeltaH = 0.013 ft", size=11)
    for m in (0, 1, 2, 3, 4):
        s.add(f'<line x1="{PX0 - 5}" y1="{qy(m):.1f}" x2="{PX0}" y2="{qy(m):.1f}" stroke="{INK}" stroke-width="1.2"/>')
        s.text(PX0 - 9, qy(m) + 4, str(m), size=11, anchor="end")
    for i in range(0, 7):
        hh = i * 0.01
        s.add(f'<line x1="{qx(hh):.1f}" y1="{PY1}" x2="{qx(hh):.1f}" y2="{PY1 + 5}" stroke="{INK}" stroke-width="1.2"/>')
        s.text(qx(hh), PY1 + 19, f"{hh:.2f}", size=11, anchor="middle")
    s.text((PX0 + PX1) / 2, PY1 + 40, "head difference DeltaH (ft)", size=12, anchor="middle", weight="700")
    s.text(20, PY0 + (PY1 - PY0) / 2, "mu", size=12, weight="700")
    s.text(PX1 - 12, PY0 + 22, "tangent mu(DeltaH) = 0.1155 / sqrt(DeltaH)", size=12, anchor="end", weight="700")
    s.text(PX1 - 12, PY0 + 39, "K = 7.5e-5 ft/cfs^2, dt = 10 s, A_u = A_d = 1e4 ft^2 (hypothetical)", size=10, anchor="end", fill=MUTED)
    s.text(PX1 - 12, PY0 + 54, "secant slope Q/DeltaH is 2x the tangent slope, so the lagged step acts with 2 mu", size=10, anchor="end", fill=MUTED)
    s.h = int(PY1 + 56)
    s.save()


# --------------------------------------------------------------------------- Figure 3
def fig3():
    s = Svg(960, 640, "fig3_staged_roadmap.svg")
    s.text(20, 24, "Today (2026-12-09): CPU HEC-RAS 7.0.2 parity subset (73-row ledger); 29 Lean theorems for SWMM; GPU, IMEX, and safeguard work in open PRs", size=11, weight="700")
    s.text(20, 41, "Not shipped: SWMM-mode execution and unified implicit 1D/2D coupling in the shared backend.", size=11, fill=MUTED)
    stages = [
        ("pub", "1", "Broad CPU parity +", "GPU qualification",
         ["Every public example plan is", "exact, near, or refused with a", "stated reason; and >= 50% of", "plans per class (1D FD, 1D FV,", "2D DW, 2D SWE) are exact/near", "(stock plans, open solver);", "GPU matches CPU-exact set", "within P2 tolerance, repeatably."],
         ["Any class stays below the", "floor; a plan passes CPU but", "fails GPU without a refusal;", "or GPU runs are not repeatable."],
         "Releases the held GPU paper"),
        ("pr", "2", "Implicit culvert diagnostics", "+ C^1 / 2D prototype",
         ["Chatter diagnostic + mu preflight", "validated on 10+ native projects", "incl. one reproduced ping-pong;", "opt-in C^1 mode, parity unchanged;", "lagged-vs-implicit experiment."],
         ["mu fails to predict onset, or", "ping-pong survives an implicit", "C^1 run at large mu."],
         "Tests hypothesis C3"),
        ("prop", "3", "SWMM dynamic-wave parity", "+ 1D/2D inlet benchmark",
         ["SWMM mode run on a public suite", "with per-model parity tiers and", "refusals; inlet benchmark vs a", "public laboratory dataset."],
         ["Bitwise parity is infeasible", "and no P2 tier is defensible, or", "monolithic coupling shows no", "advantage over lagged coupling."],
         "Tests proposals C1, C2"),
        ("prop", "4", "Public Lean L1 invariants", "+ open reference suite",
         ["Tier A-passing statements: SPD", "operator, antisymmetric exchange,", "nonnegative depth, Newton", "well-posedness; each paired with", "L2 oracle tests; independent", "group reproduces."],
         ["Proofs need hypotheses too", "strong for production code, or", "no independent reproduction."],
         "Tests proposals C4, C6"),
    ]
    bw, gap, x0, y0, h = 214, 21, 22, 70, 372
    for i, (kind, n, t1, t2, gate, fail, tag) in enumerate(stages):
        x = x0 + i * (bw + gap)
        s.rect(x, y0, bw, h, kind)
        inner = (x + 4, y0 + 2, x + bw - 4, y0 + h - 2)
        pl = False
        s.text(x + 10, y0 + 24, f"Milestone {n}", size=13, weight="700", inside=inner, plate=pl)
        s.text(x + 10, y0 + 46, t1, size=12, weight="700", inside=inner, plate=pl)
        s.text(x + 10, y0 + 62, t2, size=12, weight="700", inside=inner, plate=pl)
        s.text(x + 10, y0 + 92, "EXIT GATE", size=10, weight="700", fill=PUB_EDGE, inside=inner, plate=pl)
        s.lines(x + 10, y0 + 108, gate, size=11, inside=inner, plate=pl)
        fy = y0 + 108 + len(gate) * 14.1 + 22
        s.text(x + 10, fy, "FAILS IF", size=10, weight="700", fill=BAD, inside=inner, plate=pl)
        s.lines(x + 10, fy + 16, fail, size=11, inside=inner, plate=pl)
        s.text(x + 10, y0 + h - 14, tag, size=11, weight="700", fill=MUTED, inside=inner, plate=pl)
        if i < 3:
            s.arrow(x + bw + 2, y0 + h / 2, x + bw + gap - 2, y0 + h / 2)
    ly = y0 + h + 26
    s.rect(22, ly, 34, 20, "pub")
    s.text(64, ly + 15, "Work with public partial evidence today", size=11)
    s.rect(330, ly, 34, 20, "pr")
    s.text(372, ly + 15, "Related work in open, unmerged PRs", size=11)
    s.rect(640, ly, 34, 20, "prop")
    s.text(682, ly + 15, "Proposed; no public evidence yet", size=11)
    s.h = ly + 40
    s.save()


if __name__ == "__main__":
    fig1()
    fig2()
    fig3()
