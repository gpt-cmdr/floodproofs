#!/usr/bin/env python3
"""Regenerate the two analytical figures of Paper 3 (pure Python, standard library only).

    python make_figures.py   # writes fig1_picard_spectrum.svg and fig2_two_branch_limiter.svg

Every curve is a closed form from manuscript Sections 2.3, 2.4, and 3 (Lean spec
domains/swmm/FloodLeanSwmm/Spec/T13_SwmmSlotVarstep.lean). No measured points are drawn.
"""
import math
import os
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))
BLUE, ORANGE, GREEN, INK, MUTED, GRID, BAND = (
    "#1f5fa8",
    "#c4531a",
    "#1f7a4c",
    "#1b1f24",
    "#5b6470",
    "#dde2e8",
    "#e9f0f8",
)
FONT = 'font-family="Helvetica, Arial, sans-serif"'


def picard_spectral_radius(omega, mu):
    """Exact spectral radius of T(omega, mu) = [[1-w, w*mu/2], [-w(1-w), (1-w)-w^2*mu/2]]."""
    b = 2.0 * (1.0 - omega) - 0.5 * (omega ** 2) * mu
    c = (1.0 - omega) ** 2
    disc = b * b - 4.0 * c
    if disc <= 0.0:
        return math.sqrt(c)
    sd = math.sqrt(disc)
    return max(abs(0.5 * (b + sd)), abs(0.5 * (b - sd)))


def scalar_factor_abs(omega, mu):
    """Uncoupled 1-field scalar damped nodal amplification |1 - omega*(1 + mu)|."""
    return abs(1.0 - omega * (1.0 + mu))


def chain_cr_crit(n_pipes):
    """Analytical uniform N-pipe chain slot-Courant limit for mu_max < 18."""
    return 3.0 / math.sqrt(1.0 + math.cos(math.pi / (2.0 * n_pipes)))


def chain_cr_v3(n_pipes, alpha_eff=0.75):
    """Uniform N-pipe chain slot-Courant limit under the v3 local Gershgorin budget (mu <= 16*alpha_eff^2)."""
    return 2.0 * alpha_eff * math.sqrt(2.0) / math.sqrt(1.0 + math.cos(math.pi / (2.0 * n_pipes)))


def conduit_cond(c, f, t):
    return c * t / (1.0 + f * t)


def eq_step(c, f, d_reg, budget):
    """Exact positive equilibrium step t_eq solving t*(c*t/(1+f*t) + d_reg) = budget."""
    # (c + f*d_reg)*t^2 + (d_reg - f*budget)*t - budget = 0
    a = c + f * d_reg
    b = d_reg - f * budget
    return (-b + math.sqrt(b * b + 4.0 * a * budget)) / (2.0 * a)


def two_branch_step(budget, t_last, d_cond, d_reg):
    """Exact twoBranchPressureStep from dynwave.c v3 / Lean T13.4e."""
    d_total = d_cond + d_reg
    if budget <= t_last * d_total:
        return budget / d_total
    return 2.0 * budget / (d_reg + math.sqrt(d_reg * d_reg + 4.0 * (d_cond / t_last) * budget))


def naive_sqrt_step(budget, t_last, d_cond, d_reg):
    """Naive square-root scaling ignoring friction and dt-independent regulators."""
    return math.sqrt(budget * t_last / (d_cond + d_reg))


def sc(v, d0, d1, r0, r1):
    return r0 + (v - d0) * (r1 - r0) / (d1 - d0)


class Svg:
    def __init__(self, w, h, title, desc):
        self.w, self.h = w, h
        self.p = [
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" '
            'aria-labelledby="t d"><title id="t">%s</title><desc id="d">%s</desc>'
            % (w, h, w, h, escape(title), escape(desc)),
            '<rect width="%d" height="%d" fill="#ffffff"/>' % (w, h),
        ]

    def line(self, x1, y1, x2, y2, color=GRID, width=1.0, dash=None):
        self.p.append(
            '<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="%s"%s/>'
            % (x1, y1, x2, y2, color, width, ' stroke-dasharray="%s"' % dash if dash else "")
        )

    def rect(self, x, y, w, h, fill):
        self.p.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"/>' % (x, y, w, h, fill))

    def path(self, pts, color, width=2.2, dash=None):
        d = "M" + " L".join("%.1f %.1f" % p for p in pts)
        self.p.append(
            '<path d="%s" fill="none" stroke="%s" stroke-width="%s" stroke-linejoin="round"%s/>'
            % (d, color, width, ' stroke-dasharray="%s"' % dash if dash else "")
        )

    def dot(self, x, y, color, hollow=False, r=4.2):
        self.p.append(
            '<circle cx="%.1f" cy="%.1f" r="%s" fill="%s" stroke="%s" stroke-width="1.8"/>'
            % (x, y, r, "#ffffff" if hollow else color, color)
        )

    def text(self, x, y, s, size=12, color=INK, anchor="start", weight="normal"):
        self.p.append(
            '<text x="%.1f" y="%.1f" %s font-size="%s" fill="%s" text-anchor="%s" font-weight="%s">%s</text>'
            % (x, y, FONT, size, color, anchor, weight, escape(s))
        )

    def save(self, name):
        with open(os.path.join(HERE, name), "w", encoding="utf-8", newline="\n") as fh:
            fh.write("".join(self.p) + "</svg>\n")


def fig1():
    w, h = 1000, 415
    s = Svg(
        w,
        h,
        "Linearized coupled Picard spectral radius and uniform-chain Courant threshold",
        "Two-panel analytical figure. Left: spectral radius of SWMM link-then-node Picard pass at omega=0.5 "
        "stays flat at 0.5 for mu in [0, 16], hits a defective double eigenvalue at mu=16, crosses stability "
        "threshold 1.0 at mu=18, and diverges for mu>18; compared against omega=1 (threshold 2) and uncoupled "
        "scalar baseline (threshold 3), with shaded v3 cap mu<=9. Right: uniform N-pipe chain critical slot-wave "
        "Courant number converging to 3/sqrt(2) ~= 2.12 versus the conservative v3 local budget envelope.",
    )

    # Panel A: Spectral radius vs mu
    l1, r1, t1, b1 = 64, 520, 56, 306
    xa, xb, ya, yb = 0.0, 22.0, 0.0, 2.0
    s.text(l1 - 40, 28, "A. Coupled Picard spectral radius vs. mode stiffness mu", 13, INK, weight="bold")

    # Shaded v3 enforced band mu in [0, 9]
    x9 = sc(9.0, xa, xb, l1, r1)
    s.rect(l1, t1, x9 - l1, b1 - t1, BAND)
    s.text(sc(6.6, xa, xb, l1, r1), t1 + 16, "v3 cap: mu <= 9", 10.5, BLUE, "middle", "bold")
    s.text(sc(6.6, xa, xb, l1, r1), t1 + 30, "(alpha_eff <= 0.75)", 9.8, MUTED, "middle")

    # Horizontal grid
    for tv in (0.0, 0.5, 1.0, 1.5, 2.0):
        y = sc(tv, ya, yb, b1, t1)
        s.line(l1, y, r1, y, MUTED if tv in (0.0, 1.0) else GRID, 1.3 if tv in (0.0, 1.0) else 1.0,
               "5 4" if tv == 1.0 else None)
        s.text(l1 - 8, y + 4, "%.1f" % tv, 11, MUTED, "end")
    s.text(sc(13.2, xa, xb, l1, r1), sc(1.0, ya, yb, b1, t1) - 6, "stability boundary rho = 1", 10.2, MUTED, "end")

    # Vertical grid & x-ticks
    for tv in (0, 2, 4, 6, 9, 12, 16, 18, 20, 22):
        x = sc(tv, xa, xb, l1, r1)
        s.line(x, b1, x, b1 + 4, MUTED, 1.2)
        s.text(x, b1 + 18, "%d" % tv, 10.5, MUTED, "middle")
    s.text(r1, b1 + 36, "mode stiffness mu = dt * lambda", 11, MUTED, "end")
    s.text(l1 - 46, t1 - 10, "rho(T)", 11, MUTED, "start")

    # Curves
    n = 440
    pts_w05 = []
    pts_w10 = []
    pts_sc = []
    for j in range(n + 1):
        mu = xa + (xb - xa) * j / n
        r05 = picard_spectral_radius(0.5, mu)
        if r05 <= yb:
            pts_w05.append((sc(mu, xa, xb, l1, r1), sc(r05, ya, yb, b1, t1)))
        r10 = picard_spectral_radius(1.0, mu)
        if r10 <= yb:
            pts_w10.append((sc(mu, xa, xb, l1, r1), sc(r10, ya, yb, b1, t1)))
        rsc = scalar_factor_abs(0.5, mu)
        if rsc <= yb:
            pts_sc.append((sc(mu, xa, xb, l1, r1), sc(rsc, ya, yb, b1, t1)))

    s.path(pts_w10, MUTED, 1.8, "3 3")
    s.path(pts_sc, GREEN, 1.9, "6 4")
    s.path(pts_w05, BLUE, 2.7)

    # Key markers on omega = 0.5 curve
    x16, y16 = sc(16.0, xa, xb, l1, r1), sc(0.5, ya, yb, b1, t1)
    x18, y18 = sc(18.0, xa, xb, l1, r1), sc(1.0, ya, yb, b1, t1)
    s.line(x16, b1, x16, y16, BLUE, 1.0, "2 2")
    s.line(x18, b1, x18, y18, ORANGE, 1.2, "2 2")
    s.dot(x16, y16, BLUE)
    s.dot(x18, y18, ORANGE)
    s.text(x16 - 6, y16 + 18, "mu = 16 (defective -1/2)", 10.5, BLUE, "end")
    s.text(x18 + 6, y18 + 16, "mu_crit = 18", 11, ORANGE, "start", "bold")
    s.text(sc(0.3, xa, xb, l1, r1), sc(1.32, ya, yb, b1, t1), "w = 1", 9.8, MUTED)
    s.text(sc(0.3, xa, xb, l1, r1), sc(1.20, ya, yb, b1, t1), "(mu < 2)", 9.5, MUTED)
    s.text(sc(4.4, xa, xb, l1, r1) + 4, sc(1.34, ya, yb, b1, t1), "scalar 1-field (mu < 3)", 10, GREEN)

    # Panel B: Uniform N-pipe chain critical slot-Courant number
    l2, r2, t2, b2 = 595, 965, 56, 306
    na, nb, ca, cb = 1.0, 30.0, 0.0, 3.2
    s.text(l2 - 20, 28, "B. Uniform N-pipe chain critical slot-Courant number", 13, INK, weight="bold")

    for tv in (0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0):
        y = sc(tv, ca, cb, b2, t2)
        s.line(l2, y, r2, y, MUTED if tv == 0.0 else GRID, 1.2 if tv == 0.0 else 1.0)
        s.text(l2 - 8, y + 4, "%.1f" % tv, 11, MUTED, "end")
    for nv in (1, 3, 5, 10, 15, 20, 25, 30):
        x = sc(nv, na, nb, l2, r2)
        s.line(x, b2, x, b2 + 4, MUTED, 1.2)
        s.text(x, b2 + 18, "%d" % nv, 10.5, MUTED, "middle")
    s.text(r2, b2 + 36, "pipes in uniform chain (N)", 11, MUTED, "end")
    s.text(l2 - 44, t2 - 10, "Cr_slot", 11, MUTED, "start")

    # Asymptote 3 / sqrt(2)
    y_asym = sc(3.0 / math.sqrt(2.0), ca, cb, b2, t2)
    s.line(l2, y_asym, r2, y_asym, ORANGE, 1.2, "5 4")
    s.text(r2 - 4, y_asym - 6, "asymptote 3/sqrt(2) = 2.121", 10.5, ORANGE, "end")

    # Safe region below v3 Gershgorin local cap (alpha_eff = 0.75 -> mu <= 9 -> Cr_local = 1.5)
    y_loc = sc(1.5, ca, cb, b2, t2)
    s.rect(l2, y_loc, r2 - l2, b2 - y_loc, BAND)
    s.line(l2, y_loc, r2, y_loc, BLUE, 2.2)
    s.text(r2 - 6, y_loc + 15, "v3 local Gershgorin bound: Cr <= 1.50 (mu <= 9)", 10.5, BLUE, "end", "bold")

    # Exact chain stability curve N = 1..30
    pts_chain = [(sc(k, na, nb, l2, r2), sc(chain_cr_crit(k), ca, cb, b2, t2)) for k in range(1, 31)]
    s.path(pts_chain, ORANGE, 2.6)
    for k in (1, 3, 10, 30):
        s.dot(sc(k, na, nb, l2, r2), sc(chain_cr_crit(k), ca, cb, b2, t2), ORANGE, r=3.8)
    s.text(sc(3, na, nb, l2, r2) + 8, sc(chain_cr_crit(3), ca, cb, b2, t2) - 8,
           "N=3: Cr = %.2f" % chain_cr_crit(3), 10.5, INK)
    s.text(sc(1, na, nb, l2, r2) + 8, sc(chain_cr_crit(1), ca, cb, b2, t2) + 4,
           "N=1: Cr = 3.00", 10.5, INK)

    # Legend
    ly = 370
    s.line(64, ly, 96, ly, BLUE, 2.7)
    s.text(104, ly + 4, "Coupled Picard omega = 0.5 (T13.3a/b)", 11.5)
    s.line(356, ly, 388, ly, ORANGE, 2.6)
    s.text(396, ly + 4, "Chain stability threshold mu_max = 18", 11.5)
    s.line(666, ly, 698, ly, GREEN, 1.9, "6 4")
    s.text(706, ly + 4, "Uncoupled 1-field scalar (T13.3c)", 11.5)
    s.text(
        64,
        398,
        "Closed forms from manuscript Sections 2.3 and 2.4 (Lean T13.3a-c); no measured points drawn.",
        10.5,
        MUTED,
    )
    s.save("fig1_picard_spectrum.svg")


def fig2():
    w, h = 1000, 415
    s = Svg(
        w,
        h,
        "Two-branch getPressureStep limiter vs. naive square-root scaling",
        "Two-panel analytical figure for a surcharged node with friction-damped conduit and regulator conductance. "
        "Left: candidate step t/t_eq versus previous step t_last/t_eq showing shrinking linear branch and growing "
        "quadratic branch of twoBranchPressureStep compared to naive square-root scaling. Right: resulting nodal "
        "Picard budget ratio t*(d_cond(t)+d_reg)/budget showing naive square-root scaling exceeds 1.0 on shrinking "
        "steps with friction or regulators, whereas twoBranchPressureStep remains <= 1.0 everywhere (Lean T13.4e).",
    )

    # Canonical normalized test node: budget = 1.0, c = 1.0
    # Case 1 (blue): friction-damped conduit + regulator (f = 2.0, d_reg = 0.4)
    # Case 2 (green): pure frictionless conduit (f = 0.0, d_reg = 0.0)
    B = 1.0
    c1, f1, r1_reg = 1.0, 2.0, 0.4
    teq1 = eq_step(c1, f1, r1_reg, B)
    c2, f2, r2_reg = 1.0, 0.0, 0.0
    teq2 = eq_step(c2, f2, r2_reg, B)

    # Panel A: t / t_eq vs t_last / t_eq
    l1, r1, t1, b1 = 64, 482, 56, 306
    xa, xb, ya, yb = 0.1, 3.0, 0.0, 1.6
    s.text(l1 - 40, 28, "A. Candidate step t / t_eq vs. previous step t_last / t_eq", 13, INK, weight="bold")

    # Shade shrinking (t_last >= t_eq) vs growing (t_last < t_eq)
    x_eq = sc(1.0, xa, xb, l1, r1)
    s.rect(x_eq, t1, r1 - x_eq, b1 - t1, BAND)
    s.text((l1 + x_eq) / 2.0, t1 + 15, "growing branch", 10.5, MUTED, "middle")
    s.text((x_eq + r1) / 2.0, t1 + 15, "shrinking / holding branch (linear)", 10.5, BLUE, "middle", "bold")

    for tv in (0.0, 0.4, 0.8, 1.0, 1.2, 1.6):
        y = sc(tv, ya, yb, b1, t1)
        s.line(l1, y, r1, y, MUTED if tv in (0.0, 1.0) else GRID, 1.2 if tv in (0.0, 1.0) else 1.0,
               "5 4" if tv == 1.0 else None)
        s.text(l1 - 8, y + 4, "%.1f" % tv, 11, MUTED, "end")
    for tv in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0):
        x = sc(tv, xa, xb, l1, r1)
        s.line(x, b1, x, b1 + 4, MUTED, 1.2)
        s.text(x, b1 + 18, "%.1f" % tv, 10.5, MUTED, "middle")
    s.text(r1, b1 + 36, "previous step ratio t_last / t_eq", 11, MUTED, "end")
    s.text(l1 - 44, t1 - 10, "t / t_eq", 11, MUTED, "start")

    # Panel B: Budget ratio t * (d_cond(t) + d_reg) / B vs t_last / t_eq
    l2, r2, t2, b2 = 556, 968, 56, 306
    ya2, yb2 = 0.0, 1.9
    s.text(l2 - 20, 28, "B. Resulting Picard budget ratio (must stay <= 1.0)", 13, INK, weight="bold")

    y_safe = sc(1.0, ya2, yb2, b2, t2)
    s.rect(l2, y_safe, r2 - l2, b2 - y_safe, BAND)
    s.text(r2 - 6, sc(0.62, ya2, yb2, b2, t2), "safe region: budget ratio <= 1.0 (mu <= 9)", 10.5, BLUE, "end", "bold")

    for tv in (0.0, 0.5, 1.0, 1.5):
        y = sc(tv, ya2, yb2, b2, t2)
        s.line(l2, y, r2, y, MUTED if tv in (0.0, 1.0) else GRID, 1.3 if tv in (0.0, 1.0) else 1.0,
               "5 4" if tv == 1.0 else None)
        s.text(l2 - 8, y + 4, "%.1f" % tv, 11, MUTED, "end")
    for tv in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0):
        x = sc(tv, xa, xb, l2, r2)
        s.line(x, b2, x, b2 + 4, MUTED, 1.2)
        s.text(x, b2 + 18, "%.1f" % tv, 10.5, MUTED, "middle")
    s.text(r2, b2 + 36, "previous step ratio t_last / t_eq", 11, MUTED, "end")
    s.text(l2 - 44, t2 - 10, "ratio", 11, MUTED, "start")

    n = 290
    pA_2b_fric, pA_naive_fric, pA_2b_zero = [], [], []
    pB_2b_fric, pB_naive_fric, pB_2b_zero = [], [], []
    max_2b_ratio = 0.0
    max_naive_ratio = 0.0

    for j in range(n + 1):
        u = xa + (xb - xa) * j / n
        # Friction + regulator case
        tl1 = u * teq1
        dc1 = conduit_cond(c1, f1, tl1)
        t_2b1 = two_branch_step(B, tl1, dc1, r1_reg)
        t_nv1 = naive_sqrt_step(B, tl1, dc1, r1_reg)
        rat_2b1 = t_2b1 * (conduit_cond(c1, f1, t_2b1) + r1_reg) / B
        rat_nv1 = t_nv1 * (conduit_cond(c1, f1, t_nv1) + r1_reg) / B
        max_2b_ratio = max(max_2b_ratio, rat_2b1)
        max_naive_ratio = max(max_naive_ratio, rat_nv1)

        if t_2b1 / teq1 <= yb:
            pA_2b_fric.append((sc(u, xa, xb, l1, r1), sc(t_2b1 / teq1, ya, yb, b1, t1)))
        if t_nv1 / teq1 <= yb:
            pA_naive_fric.append((sc(u, xa, xb, l1, r1), sc(t_nv1 / teq1, ya, yb, b1, t1)))
        if rat_2b1 <= yb2:
            pB_2b_fric.append((sc(u, xa, xb, l2, r2), sc(rat_2b1, ya2, yb2, b2, t2)))
        if rat_nv1 <= yb2:
            pB_naive_fric.append((sc(u, xa, xb, l2, r2), sc(rat_nv1, ya2, yb2, b2, t2)))

        # Frictionless conduit-only case
        tl2 = u * teq2
        dc2 = conduit_cond(c2, f2, tl2)
        t_2b2 = two_branch_step(B, tl2, dc2, r2_reg)
        rat_2b2 = t_2b2 * (conduit_cond(c2, f2, t_2b2) + r2_reg) / B
        max_2b_ratio = max(max_2b_ratio, rat_2b2)
        pA_2b_zero.append((sc(u, xa, xb, l1, r1), sc(t_2b2 / teq2, ya, yb, b1, t1)))
        pB_2b_zero.append((sc(u, xa, xb, l2, r2), sc(rat_2b2, ya2, yb2, b2, t2)))

    s.path(pA_naive_fric, ORANGE, 2.2, "6 4")
    s.path(pA_2b_zero, GREEN, 2.0, "3 3")
    s.path(pA_2b_fric, BLUE, 2.7)
    s.dot(sc(1.0, xa, xb, l1, r1), sc(1.0, ya, yb, b1, t1), BLUE)
    s.text(sc(1.62, xa, xb, l1, r1), sc(1.36, ya, yb, b1, t1), "naive sqrt overshoots t_eq", 10.2, ORANGE, "middle", "bold")
    s.text(sc(2.22, xa, xb, l1, r1), sc(0.76, ya, yb, b1, t1), "two-branch stays <= t_eq", 10.2, BLUE, "middle")

    s.path(pB_naive_fric, ORANGE, 2.2, "6 4")
    s.path(pB_2b_zero, GREEN, 2.0, "3 3")
    s.path(pB_2b_fric, BLUE, 2.7)
    s.dot(sc(1.0, xa, xb, l2, r2), sc(1.0, ya2, yb2, b2, t2), BLUE)
    s.text(sc(1.70, xa, xb, l2, r2), sc(1.66, ya2, yb2, b2, t2),
           "naive sqrt violates budget (%.2fx)" % max_naive_ratio, 10.2, ORANGE, "middle", "bold")

    # Legend
    ly = 370
    s.line(64, ly, 96, ly, BLUE, 2.7)
    s.text(104, ly + 4, "Two-branch v3 (f = 2, d_reg = 0.4)", 11.5)
    s.line(356, ly, 388, ly, GREEN, 2.0, "3 3")
    s.text(396, ly + 4, "Two-branch v3 (f = 0, d_reg = 0)", 11.5)
    s.line(654, ly, 686, ly, ORANGE, 2.2, "6 4")
    s.text(694, ly + 4, "Naive sqrt scaling (f = 2, d_reg = 0.4)", 11.5)
    s.text(
        64,
        398,
        "Normalized node (budget = 1, c = 1; t_eq = %.3f for f=2, d_reg=0.4). Two-branch ratio <= 1.000 everywhere (Lean T13.4e)."
        % teq1,
        10.5,
        MUTED,
    )
    s.save("fig2_two_branch_limiter.svg")
    return teq1, max_2b_ratio, max_naive_ratio


if __name__ == "__main__":
    fig1()
    teq1, max_2b, max_nv = fig2()
    print("mu_crit(0.5)=%.4f  mu_crit(1.0)=%.4f  mu_scalar(0.5)=%.4f  rho(0.5,16)=%.4f  rho(0.5,18)=%.4f" % (
        2.0 * ((2.0 - 0.5) / 0.5) ** 2,
        2.0 * ((2.0 - 1.0) / 1.0) ** 2,
        2.0 / 0.5 - 1.0,
        picard_spectral_radius(0.5, 16.0),
        picard_spectral_radius(0.5, 18.0),
    ))
    print("Cr_chain(N=1)=%.4f  Cr_chain(N=3)=%.4f  Cr_chain(N=10)=%.4f  Cr_chain(N=30)=%.4f  Cr_chain(inf)=%.4f" % (
        chain_cr_crit(1), chain_cr_crit(3), chain_cr_crit(10), chain_cr_crit(30), 3.0 / math.sqrt(2.0),
    ))
    print("fig2_node: t_eq=%.4f  max_two_branch_ratio=%.6f  max_naive_sqrt_ratio=%.4f" % (teq1, max_2b, max_nv))
