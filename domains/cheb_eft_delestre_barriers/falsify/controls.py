"""Exact finite controls for the five model statements. Run with python -I -B."""

import random
from fractions import Fraction as Q
from itertools import product

rng = random.Random(20261226)


def rat(lo, hi, den=12):
    return Q(rng.randint(lo * den, hi * den), den)


def solve(a, b):
    """Exact Gauss-Jordan solve."""
    n = len(b)
    m = [list(map(Q, row)) + [Q(b[i])] for i, row in enumerate(a)]
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[p] = m[p], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n] for row in m]


def cheb(s, k):
    a, b = Q(1), 1 - Q(4, 3) * s
    if k == 0:
        return a
    for j in range(k - 1):
        a, b = b, (2 * (2 * j + 3) * (1 - 2 * s) * b - (2 * j + 1) * a) / (2 * j + 5)
    return b


def mesh(n, symmetric=True):
    w = [[Q(0)] * n for _ in range(n)]
    for i, j in product(range(n), repeat=2):
        if (i < j if symmetric else i != j) and rng.random() < 0.7:
            w[i][j] = rat(0, 9)
            if symmetric:
                w[j][i] = w[i][j]
    return w


def apply_a(s, w, v):
    n = len(v)
    return [s[i] * v[i] + sum(w[i][j] * (v[i] - v[j]) for j in range(n)) for i in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def smoother(s, w, r, k):
    n = len(r)
    d = [s[i] + sum(w[i]) for i in range(n)]
    a, b = [Q(0)] * n, [Q(2, 3) * r[i] / d[i] for i in range(n)]
    if k == 0:
        return a
    for j in range(k - 1):
        az = apply_a(s, w, b)
        a, b = b, [(2 * (2 * j + 3) * (b[i] + (r[i] - az[i]) / d[i])
                    - (2 * j + 1) * a[i]) / (2 * j + 5) for i in range(n)]
    return b


def chebyshev():
    # Rational points of the unit circle: sin = 2t/(1+t^2), cos = (1-t^2)/(1+t^2).
    for t in (Q(1, 5), Q(1, 2), Q(2, 3), Q(1), Q(7, 4), Q(-3, 5)):
        sn, cs = 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)
        s1, c1 = sn, cs
        s2, c2 = 2 * sn * cs, cs * cs - sn * sn
        for k in range(12):
            assert (2 * k + 1) * sn * cheb(sn * sn, k) == s1
            s1, c1 = s1 * c2 + c1 * s2, c1 * c2 - s1 * s2
    for k, m in product(range(1, 25), range(1, 41)):
        assert abs(cheb(Q(m, 40), k)) < 1
    assert cheb(Q(0), 3) == 1 and abs(cheb(Q(3, 2), 1)) == 1
    cases = 0
    for _ in range(60):
        n = rng.randint(1, 4)
        s, w = [rat(0, 3) + Q(1, 12) for _ in range(n)], mesh(n)
        d = [s[i] + sum(w[i]) for i in range(n)]
        v, t = [rat(-3, 3) for _ in range(n)], [rat(-3, 3) for _ in range(n)]
        if not any(v):
            continue
        av = apply_a(s, w, v)
        assert 0 < dot(v, av) < 2 * sum(d[i] * v[i] ** 2 for i in range(n))
        for k in range(1, 6):
            z = smoother(s, w, v, k)
            assert dot(t, z) == dot(smoother(s, w, t, k), v) and dot(v, z) > 0
            assert dot(av, smoother(s, w, av, k)) < 2 * dot(v, av)
            cases += 1
    # The bound 2 cannot be replaced by 1 for this pair.
    assert dot([1, -1], apply_a([Q(1)] * 2, [[0, 2], [2, 0]], [1, -1])) > 6
    print(f"T1: recurrence, open bracket and {cases} operator checks")


def rounding_rules():
    def digits(p):
        def fl(x):
            if x == 0:
                return Q(0)
            e = Q(1)
            while abs(x) >= 2 * e:
                e *= 2
            while abs(x) < e:
                e /= 2
            ulp = e / 2 ** (p - 1)
            return Q(round(x / ulp)) * ulp
        return Q(1, 2 ** p), Q(0), fl

    def grid(x):
        return Q(round(x * 64), 64)

    return [digits(3), digits(6), (Q(0), Q(1, 128), grid),
            (Q(1, 16), Q(0), lambda x: x * Q(17, 16)),
            (Q(1, 16), Q(0), lambda x: x * Q(15, 16))]


def compensated(fl, terms):
    s = c = Q(0)
    for p in terms:
        t = fl(s + p)
        c = fl(c + ((s - (t - (t - s))) + (p - (t - s))))
        s = t
    return fl(s + c)


def two_sum(fl, a, b):
    s = fl(a + b)
    bb = fl(s - a)
    aa = fl(s - bb)
    db, da = fl(b - bb), fl(a - aa)
    return s, fl(da + db)


def summation():
    cases = exact = inexact = 0
    for u, eta, fl in rounding_rules():
        def bound(n, m):
            return n * u * (1 + u) ** n * (m + n * eta) + n * eta
        kappa = 1 / (1 - u) ** 2
        tau = ((1 - u) * kappa * eta + eta) / (1 - u)
        for _ in range(400):
            x = rat(-40, 40, 97)
            assert abs(fl(x) - x) <= u * abs(x) + eta
            terms = [rat(-9, 9, 53) for _ in range(rng.randint(0, 6))]
            n, total = len(terms), sum(terms, Q(0))
            twice = bound(n, bound(n, sum(map(abs, terms), Q(0))))
            r = compensated(fl, terms)
            assert abs(r - total) <= u * abs(total) + (1 + u) * twice + eta
            rad = (abs(r) + eta) / (1 - u) + twice
            assert abs(total) <= rad <= fl(kappa * fl(rad) + tau)
            cases += 1
            a, b = fl(rat(-9, 9, 53)), fl(rat(-9, 9, 53))
            s = fl(a + b)
            bb = fl(s - a)
            if all(fl(y) == y for y in (s - bb, b - bb, a - (s - bb), a + b - s)):
                assert two_sum(fl, a, b) == (s, a + b - s)
                exact += 1
                inexact += bb != s - a
    fl = rounding_rules()[0][2]
    assert two_sum(fl, Q(7, 2), Q(14)) == two_sum(fl, Q(14), Q(7, 2)) == (16, Q(3, 2))
    assert fl(16 - Q(7, 2)) != 16 - Q(7, 2) and fl(Q(16) - 14) == 2
    assert compensated(fl, [Q(14), Q(7, 2), Q(-16)]) == Q(3, 2)

    def odd_rule(x):
        return x * Q(7, 6) if abs(x) == 6 else x * Q(5, 4) if abs(x) == 1 else x
    assert two_sum(odd_rule, Q(4), Q(2)) == (7, Q(-5, 4))
    for _ in range(100):
        n = rng.randint(1, 4)
        s, w = [rat(0, 3) + Q(1, 12) for _ in range(n)], mesh(n)
        a = [[(s[i] + sum(w[i])) if i == j else -w[i][j] for j in range(n)] for i in range(n)]
        b, approx = [rat(-5, 5) for _ in range(n)], [rat(-5, 5) for _ in range(n)]
        x, v = solve(a, b), solve(a, [rat(0, 3) + Q(1, 12) for _ in range(n)])
        r = [abs(b[i] - y) for i, y in enumerate(apply_a(s, w, approx))]
        eps = max(p / q for p, q in zip(r, apply_a(s, w, v)))
        assert all(abs(approx[i] - x[i]) <= eps * v[i] for i in range(n))
        eps = max(p / q for p, q in zip(r, s))
        assert all(abs(approx[i] - x[i]) <= eps for i in range(n))
    print(f"T2: {cases} rounded sums, 100 enclosures, {exact} exact TwoSum pairs "
          f"({inexact} with inexact b') and one failure")


def bed_step():
    def hydro(g, dx, zl, hl, zr, hr):
        z = max(zl, zr)
        return g * (max(0, zl + hl - z) ** 2 - max(0, zr + hr - z) ** 2) / (2 * dx)
    steep = mild = 0
    for _ in range(4000):
        g, dx, h, zr = rat(0, 9) + Q(1, 12), rat(0, 9) + Q(1, 12), rat(0, 2) + Q(1, 12), rat(-3, 3)
        dz, h2 = rat(0, 6), rat(0, 2) + Q(1, 12)
        slope, drive = g * h * dz / dx, hydro(g, dx, zr + dz, h, zr, h)
        if dz >= h:
            assert drive == g * h * h / (2 * dx) and slope == 2 * dz / h * drive
            steep += 1
        else:
            mild += 1
        if dz <= h:
            assert drive == slope - g * dz * dz / (2 * dx)
        if dz >= h2:
            assert hydro(g, dx, zr + dz, h, zr, h2) == g * h * h / (2 * dx)
        assert hydro(g, dx, zr + dz, h, zr, h + dz) == 0
    print(f"T3: {steep} steep and {mild} mild steps with still-water controls")


def rare_event():
    def mean(p, f):
        return dot(p, f)

    def var(p, f):
        return sum(a * (b - mean(p, f)) ** 2 for a, b in zip(p, f))

    def law(n):
        raw = [rng.randint(1, 30) for _ in range(n)]
        return [Q(a, sum(raw)) for a in raw]

    helped = hurt = 0
    for _ in range(3000):
        n = rng.randint(2, 5)
        p, q = law(n), law(n)
        if rng.random() < 0.6:
            p = [Q(1, n)] * n
        y, x = ([Q(rng.randint(0, 1)) for _ in range(n)] for _ in range(2))
        wy = [a / b * c for a, b, c in zip(p, q, y)]
        assert mean(q, wy) == mean(p, y)
        gain = var(p, y) - var(q, wy)
        assert gain == sum(a * (1 - a / b) * c for a, b, c in zip(p, q, y))
        if all(a <= b for a, b, c in zip(p, q, y) if c):
            assert gain >= 0
            assert (gain > 0) == any(a < b for a, b, c in zip(p, q, y) if c)
        both = mean(p, [a * b for a, b in zip(x, y)])
        if mean(p, x) == mean(p, y):
            worse = var(p, y) < var(p, [a - b for a, b in zip(y, x)])
            assert worse == (2 * both < mean(p, y) * (1 + mean(p, y)))
            helped, hurt = helped + (not worse), hurt + worse
        if any(x):
            eps, mx = Q(rng.randint(1, 12), 12), mean(p, x)
            mix = [(1 - eps) * (a * c / mx) + eps * a for a, c in zip(p, x)]
            assert min(mix) > 0 and sum(mix) == 1
            assert mean(mix, [(a / b * c) ** 2 for a, b, c in zip(p, mix, y)]) == \
                both / ((1 - eps) / mx + eps) + (mean(p, y) - both) / eps
    p = [Q(1, 400), Q(3, 400), Q(3, 400), Q(393, 400)]
    y, x = [1, 1, 0, 0], [1, 0, 1, 0]
    assert var(p, y) == Q(99, 10000) and var(p, [0, 1, -1, 0]) == Q(3, 200)
    assert var([Q(1, 4)] * 4, [4 * a * b for a, b in zip(p, y)]) == Q(3, 20000)
    mix = [Q(1, 2) * (a * c * 100) + Q(1, 2) * a for a, c in zip(p, x)]
    assert var(mix, [a / b * c for a, b, c in zip(p, mix, y)]) > Q(99, 10000)
    print(f"T4: matched means where the unit coefficient helps ({helped}) and hurts ({hurt})")


def volume_step():
    negative = 0
    for _ in range(300):
        n = rng.randint(1, 5)
        k, dt = mesh(n, symmetric=False), rat(0, 50) + Q(1, 12)
        old, qin = [rat(0, 5) for _ in range(n)], [rat(0, 5) for _ in range(n)]
        a = [[(1 + dt * sum(k[i][m] - (k[i][i] if m == i else 0) for m in range(n))) if i == j
              else -dt * k[j][i] for j in range(n)] for i in range(n)]
        rhs = [old[i] + dt * qin[i] for i in range(n)]
        new = solve(a, rhs)
        assert min(new) >= 0 and sum(new) == sum(rhs)
        negative += min(rhs[i] - dt * sum(k[i][j] * old[i] - k[j][i] * old[j]
                                          for j in range(n)) for i in range(n)) < 0
    print(f"T5: 300 implicit steps stay nonnegative where {negative} explicit steps do not")


if __name__ == "__main__":
    chebyshev()
    summation()
    bed_step()
    rare_event()
    volume_step()
