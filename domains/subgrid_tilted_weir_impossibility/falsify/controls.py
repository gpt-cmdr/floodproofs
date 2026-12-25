"""Independent exact model controls. Run with Python 3 and assertions enabled."""

from fractions import Fraction as F
from math import factorial


def legendre(s, x):
    p, q = F(1), x
    for k in range(1, s):
        p, q = q, ((2 * k + 1) * x * q - k * p) / (k + 1)
    return q


def stages():
    for s in (2, 3, 4, 5, 8, 16, 32, 64):
        n = s * (s + 1)
        b, w = F(n - 2, 2 * n), F(4, n - 2)
        # Derivatives of the Legendre polynomial at one, independent of the recurrence.
        a = [F(1)] + [
            b * (w / 2) ** k * F(factorial(s + k), factorial(s - k) * factorial(k) ** 2)
            for k in range(1, s + 1)
        ] + [F(0)] * 2
        for z in (-F(3, 2), F(0), F(1, 64)):
            assert sum(v * z**i for i, v in enumerate(a)) == 1 - b + b * legendre(s, 1 + w * z)
        assert a[1:3] == [1, F(1, 2)]
        fourth = a[2] ** 2 - 2 * a[1] * a[3] + 2 * a[4]
        assert fourth == F(1, 4) - F(2 * (n - 6), 9 * (n - 2)) + F(
            (n - 6) * (n - 12), 36 * (n - 2) ** 2
        )
        assert fourth > F(1, 18)
        for y in (F(1, 2), F(1, 16), F(1, 1024)):
            re, im = 0, 0
            for v in reversed(a):
                re, im = v - im * y, re * y
            excess = re * re + im * im - 1
            assert 0 < excess < y**4
    print("RKL2: 8 stage counts, 24 Legendre comparisons, 24 exact imaginary-axis probes")


def decay():
    # Sample rational approximations from both sides of sqrt(2).
    lo, hi = F(14142135, 10**7), F(14142136, 10**7)
    assert lo**2 < 2 < hi**2
    for g in (1 - 1 / lo, 1 - 1 / hi):
        def ros(z):
            assert 1 - g * z >= 1
            return (1 + (1 - 2 * g) * z) / (1 - g * z) ** 2
        assert ros(0) == 1 and ros(-1) > 0
        assert F(-208, 1000) < ros(-8) < F(-206, 1000)
        assert F(-1, 1000) < ros(-10000) < 0
    print("ROS2: zero, mild decay, overshoot and stiff tail at two rational parameters")


def switch():
    def mul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(2))
                 for j in range(2)] for i in range(2)]

    def char(a, x):
        return (x - a[0][0]) * (x - a[1][1]) - a[0][1] * a[1][0]

    d = F(6, 5)
    for q in (1, F(99, 100)):
        e = [[q * (2 - d), -q], [q, 0]]
        b = [[2 * q / (1 + d), -q / (1 + d)], [q, 0]]
        assert char(e, 0) == q**2 and char(b, 0) == q**2 * F(5, 11)
        m = mul(b, mul(e, e))
        assert m[0][0] + m[1][1] == -F(82, 55) * q**3
        assert char(m, 0) == F(5, 11) * q**6
        assert char(m, -1) < 0 < char(m, -2)
    print("Switching: two products bracket an eigenvalue in (-2,-1)")


def strip():
    for g in (-1, 0, 1, 2):
        l, r = 3 - (1 + g), 3 + (1 + g)
        volume = l + r
        pressure = F(r**2 - l**2, 2)
        assert pressure - volume * g == volume
        if g == 0:
            assert pressure == volume != 0
    print("Strip: uniform sheet, lake and two tilted cases including a dry endpoint")


def crest():
    for c in (F(1, 1024), F(1), F(4)):
        a = c**2
        for i in range(101):
            f = F(i, 64)
            assert (f**2 / (1 + f**2 / 2)**3 == F(8, 27)) == (f == 1)
            assert f**2 / (1 + f**2 / 2)**3 <= F(8, 27)
            if f > 1:
                continue
            u = f * c
            l, r = u - c, u + 2 * c
            left = (r * (-a * u) + a * u**2 + a * c**2 / 2) / (r - l)
            head = a + u**2 / 2  # g = 1
            assert (a * u)**2 / head**3 == f**2 / (1 + f**2 / 2)**3
            hll = (r * a * u - l * r * a) / (r - l)
            assert hll - (a * u + left) == a * c / 2
            assert (left == 0) == (f == F(1, 4))
            assert (hll == a * u) == (f == 1)
    print("Crest: 303 capacity checks and 195 pairs of flux checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    stages()
    decay()
    switch()
    strip()
    crest()
