#!/usr/bin/env python3
"""Regenerate the two analytical figures of the Technical Note (pure Python, standard library only).

    python make_figures.py            # writes fig2_crown_blend.svg and fig1_crown_mismatch.svg next to this file

Every curve is a closed form from manuscript Sections 2.2 and 3.1 evaluated on the dimensionless
variables x = (h1 - h_crest)/D_eff and r = (h2 - h_crest)/D_eff.  No measured points are drawn.
"""
import math
import os
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))
BLUE, ORANGE, INK, MUTED, GRID, BAND = "#1f5fa8", "#c4531a", "#1b1f24", "#5b6470", "#dde2e8", "#e9f0f8"
FONT = "font-family=\"Helvetica, Arial, sans-serif\""


def q_weir(x, r):
    if r <= 0:
        sub = 1.0
    elif x <= r:
        sub = 0.0
    else:
        sub = (1.0 - (r / x) ** 1.5) ** (77.0 / 200.0)
    return x ** 1.5 * sub / math.sqrt(2.0)


def q_orif(x, r):
    return math.sqrt(max(0.0, x - max(r, 0.5)))


def delta_q(r):
    return q_weir(1.0, r) - q_orif(1.0, r)


def q_blend(x, r):
    if x < 1.0:
        return q_weir(x, r)
    if x >= 1.25:
        return q_orif(x, r)
    return q_orif(x, r) + delta_q(r) * (1.0 - 4.0 * (x - 1.0))


def r_cross():
    lo, hi = 0.5, 0.99
    for _ in range(80):
        mid = (lo + hi) / 2
        if delta_q(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def sc(v, d0, d1, r0, r1):
    return r0 + (v - d0) * (r1 - r0) / (d1 - d0)


class Svg:
    def __init__(self, w, h, title, desc):
        self.w, self.h = w, h
        self.p = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" '
                  'aria-labelledby="t d"><title id="t">%s</title><desc id="d">%s</desc>' % (w, h, w, h, escape(title), escape(desc)),
                  '<rect width="%d" height="%d" fill="#ffffff"/>' % (w, h)]

    def line(self, x1, y1, x2, y2, color=GRID, width=1, dash=None):
        self.p.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="%s"%s/>' % (
            x1, y1, x2, y2, color, width, ' stroke-dasharray="%s"' % dash if dash else ""))

    def rect(self, x, y, w, h, fill):
        self.p.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"/>' % (x, y, w, h, fill))

    def path(self, pts, color, width=2.2, dash=None):
        d = "M" + " L".join("%.1f %.1f" % p for p in pts)
        self.p.append('<path d="%s" fill="none" stroke="%s" stroke-width="%s" stroke-linejoin="round"%s/>' % (
            d, color, width, ' stroke-dasharray="%s"' % dash if dash else ""))

    def dot(self, x, y, color, hollow=False, r=4.2):
        self.p.append('<circle cx="%.1f" cy="%.1f" r="%s" fill="%s" stroke="%s" stroke-width="1.8"/>' % (
            x, y, r, "#ffffff" if hollow else color, color))

    def text(self, x, y, s, size=12, color=INK, anchor="start", weight="normal"):
        self.p.append('<text x="%.1f" y="%.1f" %s font-size="%s" fill="%s" text-anchor="%s" font-weight="%s">%s</text>' % (
            x, y, FONT, size, color, anchor, weight, escape(s)))

    def save(self, name):
        with open(os.path.join(HERE, name), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("".join(self.p) + "</svg>\n")


def fig1():
    rc = r_cross()
    panels = [(0.50, "r = 0.50 (moderate tailwater)", 0.0, 1.0),
              (rc, "r = %.4f (crossover)" % rc, 0.0, 0.8),
              (0.97, "r = 0.97 (EPA SWMM issue #248 case)", 0.0, 0.6)]
    w, h = 1000, 400
    s = Svg(w, h, "Side-orifice rating curve across the crown: unpatched versus 0.25 D_eff linear blend",
            "Three panels of dimensionless discharge against dimensionless upstream head x at tailwater ratios 0.50, 0.835 and 0.97. "
            "At r=0.50 the unpatched curve jumps up 18.3 percent at the crown; at r=0.97 it drops 18.9 percent; at the crossover r=0.835 there is no step. "
            "The 0.25 D_eff linear blend is continuous in every panel.")
    xa, xb = 0.7, 1.4
    for i, (r, title, ya, yb) in enumerate(panels):
        left, right, top, bottom = 58 + i * 322, 58 + i * 322 + 270, 62, 300
        s.text(left - 40, 30, title, 13, INK, weight="bold")
        for k in range(0, 200):
            t = k * 0.1
            if ya <= t <= yb:
                y = sc(t, ya, yb, bottom, top)
                s.line(left, y, right, y)
                s.text(left - 7, y + 4, "%.1f" % t, 11, MUTED, "end")
        xc, x125 = sc(1.0, xa, xb, left, right), sc(1.25, xa, xb, left, right)
        s.rect(xc, top, x125 - xc, bottom - top, BAND)
        s.text((xc + x125) / 2, top + 14, "blend band", 10.5, MUTED, "middle")
        s.line(left, bottom, right, bottom, MUTED, 1.2)
        for t in (0.8, 0.9, 1.0, 1.1, 1.2, 1.3, 1.4):
            x = sc(t, xa, xb, left, right)
            s.line(x, bottom, x, bottom + 4, MUTED, 1.2)
            s.text(x, bottom + 18, "%.1f" % t, 11, MUTED, "middle")
        s.text(right, bottom + 36, "x = (h1 - h_crest) / D_eff", 11, MUTED, "end")
        n = 140
        weir = [(sc(xa + (1 - xa) * j / n, xa, xb, left, right), sc(q_weir(xa + (1 - xa) * j / n, r), ya, yb, bottom, top)) for j in range(n + 1)]
        orif = [(sc(1 + (xb - 1) * j / n, xa, xb, left, right), sc(q_orif(1 + (xb - 1) * j / n, r), ya, yb, bottom, top)) for j in range(n + 1)]
        blend = [(sc(1 + (xb - 1) * j / n, xa, xb, left, right), sc(q_blend(1 + (xb - 1) * j / n, r), ya, yb, bottom, top)) for j in range(n + 1)]
        s.path(orif, ORANGE, 2.0, "6 4")
        s.path(weir, ORANGE, 2.2)
        s.path(blend, BLUE, 2.6)
        qw, qo = q_weir(1.0, r), q_orif(1.0, r)
        yw, yo = sc(qw, ya, yb, bottom, top), sc(qo, ya, yb, bottom, top)
        if abs(qw - qo) > 1e-3:
            s.line(xc, yw, xc, yo, ORANGE, 1.4, "2 2")
            pct = (qo - qw) / qw * 100.0
            s.text(xc - 9, (yw + yo) / 2 + 4, "%+.1f%% step" % pct, 12, ORANGE, "end", "bold")
        else:
            s.text(xc - 9, yw - 12, "no step (dQ = 0)", 12, MUTED, "end", "bold")
        s.dot(xc, yw, ORANGE)
        s.dot(xc, yo, ORANGE, hollow=True)
    ly = 360
    s.line(58, ly, 90, ly, BLUE, 2.6);              s.text(98, ly + 4, "0.25 D_eff linear blend (C0)", 12)
    s.line(318, ly, 350, ly, ORANGE, 2.2);          s.text(358, ly + 4, "unpatched weir branch (x < 1)", 12)
    s.p.append('<line x1="640" y1="%d" x2="672" y2="%d" stroke="%s" stroke-width="2" stroke-dasharray="6 4"/>' % (ly, ly, ORANGE))
    s.text(680, ly + 4, "unpatched orifice branch (x >= 1)", 12)
    s.text(58, 388, "Closed forms of manuscript Sections 2.2 and 3.1; no measured points. Filled dot: weir limit at x = 1; hollow dot: orifice limit at x = 1.", 10.5, MUTED)
    s.save("fig2_crown_blend.svg")


def fig2():
    rc = r_cross()
    rs = max((i / 20000.0 for i in range(1, 20000)), key=delta_q)
    w, h = 760, 400
    s = Svg(w, h, "Crown mismatch dQ(r) between weir and orifice branches",
            "Dimensionless crown mismatch dQ(r) = Q_weir(1,r) - Q_orif(1,r) against tailwater ratio r from 0 to 1. Negative for 0<r<0.835 "
            "(upward jump across the crown), zero at r=0.835, positive for 0.835<r<1 (drop), peaking at 0.04155 near r=0.9814, "
            "always below the proved bound 1/20.")
    left, right, top, bottom = 80, 720, 46, 316
    ya, yb = -0.12, 0.06
    s.text(left - 60, 26, "Crown mismatch  dQ(r) = Q_weir(1, r) - Q_orif(1, r)", 13, INK, weight="bold")
    for t in (-0.10, -0.05, 0.0, 0.05):
        y = sc(t, ya, yb, bottom, top)
        s.line(left, y, right, y, MUTED if t == 0 else GRID, 1.4 if t == 0 else 1)
        s.text(left - 8, y + 4, "%.2f" % t, 11, MUTED, "end")
    for t in (0, 0.2, 0.4, 0.6, 0.8, 1.0):
        x = sc(t, 0, 1, left, right)
        s.line(x, bottom + 0.0, x, bottom + 5, MUTED, 1.2)
        s.text(x, bottom + 20, "%.1f" % t, 11, MUTED, "middle")
    s.text(right, bottom + 40, "tailwater ratio r = (h2 - h_crest) / D_eff", 11, MUTED, "end")
    yb20 = sc(0.05, ya, yb, bottom, top)
    s.line(left, yb20, right, yb20, BLUE, 1.4, "6 4")
    s.text(left + 6, yb20 - 6, "proved bound dQ < 1/20 on (0, 1)  (Lean lemma deltaQ_lt_one_twentieth)", 11, BLUE)
    pts = [(sc(i / 400.0, 0, 1, left, right), sc(delta_q(i / 400.0), ya, yb, bottom, top)) for i in range(0, 401)]
    s.path(pts, ORANGE, 2.6)
    pt = lambda r: (sc(r, 0, 1, left, right), sc(delta_q(r), ya, yb, bottom, top))
    for r in (0.5, rc, 0.97, rs):
        s.dot(*pt(r), ORANGE)
    x, y = pt(0.5)
    s.text(x + 10, y + 18, "r = 0.50: dQ = %.4f (+18.3%% step up)" % delta_q(0.5), 11.5, INK)
    notes = [(rs, 0.036, "r* = %.4f: max dQ = %.5f (-23.4%% drop)" % (rs, delta_q(rs))),
             (0.97, 0.024, "r = 0.97 (#248): dQ = %.4f (-18.9%% drop)" % delta_q(0.97)),
             (rc, 0.012, "r = %.4f: dQ = 0 (crossover)" % rc)]
    for r, lvl, label in notes:
        ty = sc(lvl, ya, yb, bottom, top)
        s.text(left + 14, ty + 4, label, 11.5, INK)
        px, py = pt(r)
        s.line(left + 14 + 6.3 * len(label), ty, px - 4, py, MUTED, 0.9)
    s.text(left, 372, "Unpatched SWMM jumps UP across the crown where dQ < 0 and DROPS where dQ > 0. Closed form; no measured points.", 10.5, MUTED)
    s.save("fig1_crown_mismatch.svg")


if __name__ == "__main__":
    fig1()
    fig2()
    rc = r_cross()
    print("r_cross=%.6f  dQ(0.5)=%.4f  dQ(0.97)=%.4f" % (rc, delta_q(0.5), delta_q(0.97)))
    print("Q_weir(1,.5)=%.4f Q_orif=%.4f | Q_weir(1,.97)=%.4f Q_orif=%.4f" % (q_weir(1, .5), q_orif(1, .5), q_weir(1, .97), q_orif(1, .97)))
    rs = max((i / 100000.0 for i in range(1, 100000)), key=delta_q)
    print("r*=%.5f dQ*=%.5f rel=%.2f%% | rel(.5)=%+.2f%% rel(.97)=%+.2f%%" % (rs, delta_q(rs), (q_orif(1, rs) - q_weir(1, rs)) / q_weir(1, rs) * 100,
          (q_orif(1, .5) - q_weir(1, .5)) / q_weir(1, .5) * 100, (q_orif(1, .97) - q_weir(1, .97)) / q_weir(1, .97) * 100))
