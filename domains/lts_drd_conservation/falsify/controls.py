"""Exact finite controls for the six model statements. Run with python -I -B."""

from fractions import Fraction as Q
from itertools import product


def booked(level, r, schedule, dt):
    return sum(2**level * dt * schedule[m // 2**r]
               for m in range(2**r * len(schedule)) if m % 2**level == 0)


def clocks():
    cases = 0
    for top in range(5):
        for r in range(top + 1):
            q = [Q((-1)**b * (b + 1), 3) for b in range(2**(top - r))]
            dt = Q(5, 7)
            reference = dt * sum(q[m // 2**r] for m in range(2**top))
            for left, right in product(range(r + 1), repeat=2):
                assert booked(left, r, q, dt) == booked(right, r, q, dt) == reference
                cases += 1
    # A cell that runs slower than its face misses the sign reversal.
    assert booked(0, 0, [1, -1], 1) == 0
    assert booked(1, 0, [1, -1], 1) == 2
    print(f"T1: {cases} aligned schedules and a misaligned control")


def halos():
    edges = [(0, 1), (1, 2), (0, 1), (1, 1)]
    for raw in product(range(4), repeat=4):
        face = [min(raw[i], raw[j]) for i, j in edges]
        cell = [min((face[f] for f, e in enumerate(edges) if i in e), default=raw[i])
                for i in range(4)]
        assert all(max(cell[i], cell[j]) <= face[f] for f, (i, j) in enumerate(edges))
        assert all(c <= b <= 3 for c, b in zip(cell, raw))
        assert cell[3] == raw[3]
        work = sum(m % 2**level == 0 for level in cell for m in range(8))
        assert work == sum(2**(3 - level) for level in cell) <= 32
        assert (work < 32) == (max(cell) > 0)
    print("T2: 256 halo assignments with an isolated cell, parallel edges and a loop")


def redistribute(area, u, dv, membership, weights):
    cells = range(len(u))
    p = [[Q(b, sum(row)) for b in row] for row in membership]
    assert all(sum(row) == 1 for row in p)
    storage = [sum(area[i] * p[i][j] for i in cells) for j in cells]
    assert min(storage) > 0
    a = [[sum(p[i][j] * p[k][j] / storage[j] for j in cells)
          for k in cells] for i in cells]
    quad = sum(dv[i] * a[i][k] * dv[k] for i in cells for k in cells)
    assert quad == sum(sum(p[i][j] * dv[i] for i in cells)**2 / storage[j]
                       for j in cells) >= 0
    provisional = [u[i] + Q(dv[i], area[i]) for i in cells]
    volume = [sum(p[i][j] * area[i] * provisional[i] for i in cells) for j in cells]
    srd = [sum(p[i][j] * volume[j] / storage[j] for j in cells) for i in cells]
    drd = [u[i] + sum(a[i][k] * dv[k] for k in cells) for i in cells]
    e = [[area[i] * area[k] * a[i][k] * (u[k] - u[i]) for k in cells] for i in cells]
    for i, k in product(cells, repeat=2):
        assert a[i][k] == a[k][i] and e[i][k] == -e[k][i]
    blend = [drd[i] + sum(weights[i][k] * e[i][k] for k in cells) / area[i] for i in cells]
    assert all(srd[i] == drd[i] + sum(e[i]) / area[i] for i in cells)
    for result in (drd, srd, blend):
        assert sum(area[i] * (result[i] - u[i]) for i in cells) == sum(dv)
    assert min(volume) < 0 or min(srd) >= 0
    return provisional, volume, srd, drd, blend, quad


def controls():
    cells = range(3)
    weights = [[Q(i + k - 1, 2) for k in cells] for i in cells]
    for mask in product((0, 1), repeat=6):
        bits = iter(mask)
        membership = [[1 if i == j else next(bits) for j in cells] for i in cells]
        for dv in product((-1, 0, 2), repeat=3):
            redistribute([Q(1, 4), 1, 3], [1, 3, 5], dv, membership, weights)
        rest = redistribute([1, 2, 3], [4] * 3, [0] * 3, membership, weights)
        assert rest[2] == rest[3] == [4] * 3
    weights = [[Q(i + k + 1, 6) for k in cells] for i in cells]
    triple = redistribute([1] * 3, [1, 2, 3], [-1, 0, 1], [[1] * 3] * 3, weights)
    assert triple[2][1] == triple[3][1] == 2 and triple[4][1] == Q(19, 9)
    assert triple[5] == 0  # Nonzero vector in the kernel.
    print("T3–T4: 64 covers, 27 signed updates each, singular PSD case and nonuniform blend")

    def pair(area, dv):
        return redistribute(area, [1, 3], dv, [[1, 1]] * 2, [[1, 1]] * 2)

    _, _, srd, drd, _, _ = pair([1, 1], [2, 0])
    assert (srd[0] - 1) + (drd[1] - 3) == 3 != 2
    _, _, srd, drd, _, _ = pair([1, 1], [0, 0])
    assert srd == [2, 2] and srd[1] < 3 and drd == [1, 3]
    x, v, _, drd, _, _ = pair([Q(1, 4), 1], [0, -2])
    assert min(x) == 1 and min(v) == Q(5, 8) and drd[0] == Q(-3, 5)
    x, v, srd, _, _, _ = pair([Q(1, 4), 1], [-2, 0])
    assert x[0] == -7 and min(v) > 0 and srd == [1, 1]
    _, v, srd, _, _, _ = pair([1, 1], [-4, 0])
    assert v == srd == [0, 0]
    print("T4–T6: cell-wise mass defect, dry bed, negative DRD, negative sliver and zero merge")


if __name__ == "__main__":
    clocks()
    halos()
    controls()
