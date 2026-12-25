"""Exact rational model checks. Run with Python 3 without optimization."""
from fractions import Fraction as F
from itertools import product


def kink():
    # C8. Start on both sides of a kink and jump from tiny to stiff weights.
    states = list(product(map(F, (-10, -1, 0, 1, 10)), repeat=2))
    count = 0
    for w in (F(0), F(1, 10**6), F(1), F(10**6)):
        def solve(t):
            z = t / (w + (2 if t > 0 else 1))
            assert z + max(z, 0) + w * z == t
            return z

        def step(x):
            return solve(1 + w * x[1]), solve(-2 + w * x[0])

        for x, y in product(states, repeat=2):
            a, b = step(x), step(y)
            if all(i <= j for i, j in zip(x, y)):
                assert all(i <= j for i, j in zip(a, b))
            assert max(abs(i - j) for i, j in zip(a, b)) <= (
                w / (1 + w) * max(abs(i - j) for i, j in zip(x, y)))
            count += 1
    # Dropping continuity can leave a gap even with a lower secant slope.
    # z + indicator(z >= 0) + w*z misses 1/2 for all w >= 0.
    return count


def charge():
    count = 0
    for k in range(1, 7):
        v = [F(k)] + [F(1)] * k
        assert sum(1 + t / v[0] for t in v[1:]) == k + 1
        assert 1 + v[0] / v[1] == k + 1
        for x in product((-1, 0, 1), repeat=k + 1):
            assert sum((x[0] - t)**2 for t in x[1:]) <= (k + 1) * sum(t*t for t in x)
            count += 1
        # A tight eigenvector defeats a bound with one omitted edge.
        assert sum((k + 1)**2 for _ in range(k)) == (k + 1) * (k*k + k)
    return count


def pivot():
    count = 0
    for a, b, w, s in product(map(F, (0, 1, 3)), map(F, (0, 2)), map(F, (0, 4)),
                              (F(1, 10**6), F(2))):
        p = s + a + b
        for x, y, z in product((-2, 0, 1), repeat=3):
            t = s*z + a*(z-x) + b*(z-y)
            assert (t + a*x + b*y) / p == z
            left = 2*x + w*(x-y) + a*(x-z)
            right = 3*y + w*(y-x) + b*(y-z)
            edge = w + a*b/p
            assert (2 + a*s/p)*x + edge*(x-y) == left + a*t/p
            assert (3 + b*s/p)*y + edge*(y-x) == right + b*t/p
            assert left + right + t == 2*x + 3*y + s*z
            assert left + right + (a+b)*t/p == (2+a*s/p)*x + (3+b*s/p)*y
            if min(left+a*t/p, right+b*t/p) >= 0:
                assert min(x, y) >= 0
            count += 1
    return count


def modal():
    g, s = F(1, 20), F(3, 2)

    def poly(z):
        return z*z - (1 + g - 2*s)*z + g

    assert poly(-2) > 0 > poly(-1) and s < 2
    # Double root at -1 when gamma=1 and sigma=2. A growing solution.
    u, v = 0, -1
    for _ in range(100):
        u, v = v, -2*v - u
    assert u == 100
    return u


def chord():
    # Potential VÂ²/2, unit gravity and inertance. Solve for the mean discharge.
    count = 0
    for a, b, q, h, nu in product((3, 4), (3, 4), (-1, 0, 1),
                                  (F(0), F(1, 10**6), F(1, 4), F(1)), (0, 1, 10)):
        mid = (2*q + h*(a-b)) / (2 + h*nu + h*h)
        x, y, r = a - h*mid, b + h*mid, 2*mid - q
        assert x+y == a+b and min(x, y) >= 0
        assert r-q == h*((a+x)/2 - (b+y)/2 - nu*mid)
        assert (x*x + y*y + r*r - a*a - b*b - q*q)/2 == -h*nu*mid**2
        count += 1
    return count


def walk():
    count = 0
    for a, b, c, d in product((F(0), F(1, 4), F(2, 3), F(999, 1000)), repeat=4):
        if a+b >= 1 or c+d >= 1:
            continue
        t = a + b*c/(1-d)
        assert 0 <= t < 1
        r = k = F(1)
        for n in range(12):
            assert 0 <= t**n <= r
            r, k = a*r + b*k, c*r + d*k
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for test in (kink, charge, pivot, modal, chord, walk):
        print(test.__name__, test())
