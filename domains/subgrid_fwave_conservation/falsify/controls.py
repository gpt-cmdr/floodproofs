"""Independent exact-rational controls for subgrid face and energy formulas."""

from fractions import Fraction as Q
from itertools import product


def donors(a, b, u, v, l, r):
    lo, hi = min(l, 0), max(r, 0)
    p = a * hi * (u - lo) / (hi - lo)
    q = b * (-lo) * (hi - v) / (hi - lo)
    flux = a*u if l >= 0 else b*v if r <= 0 else (
        r*a*u - l*b*v + l*r*(b-a)) / (r-l)
    assert -b*(hi-v) <= -q <= flux <= p <= a*(u-lo)
    assert p >= 0 and q >= 0 and flux == p-q
    return flux, p, q


def control():
    # A continuous interpolation through a width drop (slope 3 then 1).
    def area(x):
        return 3*max(x, 0) - 2*max(x-1, 0)

    def thrust(x):
        return (3*max(x, 0)**2 - 2*max(x-1, 0)**2)/2

    stages = list(map(Q, [-2, -1, 0, Q(1, 2), 1, 2, 3]))
    for a, b in product(stages, repeat=2):
        lo, hi = sorted((a, b))
        grid = sorted({lo, hi, *(v for v in (Q(0), Q(1)) if lo < v < hi)})
        integral = sum((area(i)+area(j))*(j-i)/2 for i, j in zip(grid, grid[1:]))
        mean = integral/(hi-lo) if hi > lo else area(a)
        assert area(lo) <= mean <= area(hi)
        assert thrust(b)-thrust(a) == mean*(b-a)
        if a == b or area(a) == area(b) == 0:
            assert (area(a), thrust(a)) == (area(b), thrust(b))
    assert 2*area(Q(1)) > area(Q(0))+area(Q(2))
    assert thrust(Q(2)) != thrust(Q(2)-1)  # mismatched face datum
    assert (2-1) + (-2+1) + 3 == 3  # two parallel faces plus a boundary
    assert (2-1) + (2+1) + 3 != 3  # wrong incidence

    speeds = list(map(Q, range(-3, 4)))
    count = 0
    for l, r, u, v in product(speeds, repeat=4):
        if not (l < r and l <= u and v <= r):
            continue
        for a, b in product(map(Q, (0, 1, 2)), repeat=2):
            flux, p, q = donors(a, b, u, v, l, r)
            assert donors(b, a, -v, -u, -r, -l) == (-flux, q, p)
            if l <= 0 <= r:
                jump = b*v-a*u
                momentum = b*v*v + b*b/2 - a*u*u - a*a/2
                wave = a*u + (r*jump-momentum)/(r-l)
                defect = momentum-(l+r)*jump+l*r*(b-a)
                assert (flux-wave)*(r-l) == defect
            count += 1
    flux, p, _ = donors(*map(Q, (1, 1, 2, 1, 1, 3)))
    assert flux == p == 2 > Q(3, 2)  # unclipped middle-branch estimate fails
    assert 2-flux == 0 and 2-(1+Q(1, 10**9))*flux < 0
    assert donors(Q(1), Q(0), Q(1), Q(0), Q(0), Q(3))[0] == 1
    assert 1 + (-3+Q(3, 2))/3 == Q(1, 2)  # incoming sonic trace

    # Two distinct edges on three cells, alternating damping support.
    def jump(v, i):
        return v[i+1]-v[i]

    def energy(z, x):
        return sum((a-b)**2 for a, b in zip(z, x)) + (
            jump(z, 0)**2 + jump(x, 0)**2)/2 + jump(z, 1)*jump(x, 1)

    def laplace(v, edge):
        out = [Q(0)]*3
        out[edge], out[edge+1] = -jump(v, edge), jump(v, edge)
        return out

    y, x = list(map(Q, (0, 1, 2))), list(map(Q, (2, 0, 1)))
    assert laplace(laplace(x, 0), 1) != laplace(laplace(x, 1), 0)
    for edge in (0, 1, 0, 1):
        rhs = [2*a-b-e+c for a, b, e, c in zip(x, y, laplace(x, 1), laplace(y, edge))]
        # Inverse of Id + L_0 + L_edge on the three-cell chain.
        rows = ((3, 2, 0), (2, 3, 0), (0, 0, 5)) if edge == 0 else (
            (5, 2, 1), (2, 4, 2), (1, 2, 5))
        z = [sum(a*b for a, b in zip(row, rhs))/sum(row) for row in rows]
        assert [a+b+c for a, b, c in zip(z, laplace(z, 0), laplace(z, edge))] == rhs
        d = [u-v for u, v in zip(z, y)]
        loss = jump(d, 0)**2/2 + jump(d, edge)**2
        assert energy(z, x)-energy(x, y) == -loss < 0
        y, x = x, z
    print(f"PASS {len(stages)**2} stage pairs, {count} oriented HLL cases and controls")


if __name__ == "__main__":
    control()
