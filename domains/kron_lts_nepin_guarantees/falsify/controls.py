"""Exact arithmetic boundary controls for the six discrete models.

Run as a standalone file with the Python standard library. No engine is called.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def kron():
    """Exercise isolated, leaf and internal pivots, including small storage."""
    for s1, s2, edge in product((Q(1, 10**9), Q(1)), (Q(1), Q(10)), (0, 2)):
        s = [Q(2), s1, s2, Q(3)]
        w = [[Q(0) for _ in s] for _ in s]
        for i, value in enumerate((1, edge, 3)):
            w[i][i + 1] = w[i + 1][i] = Q(value)
        x = list(map(Q, (1, 2, 3, 4)))
        nodes = set(range(4))
        b = [s[i] * x[i] + sum(w[i][j] * (x[i] - x[j]) for j in nodes) for i in nodes]
        total = sum(s)
        loss = Q(0)
        rows = []

        def edges():
            return {(i, j) for i, j in combinations(sorted(nodes), 2) if w[i][j]}

        for p in (1, 2, 0, 3):
            before = edges()
            nodes.remove(p)
            d = s[p] + sum(w[p][i] for i in nodes)
            rows.append((p, d, b[p], {i: w[p][i] for i in nodes}))
            loss += s[p]**2 / d
            for i in nodes:
                s[i] += w[i][p] * s[p] / d
                b[i] += w[i][p] * b[p] / d
                for j in nodes:
                    if i != j:
                        w[i][j] += w[i][p] * w[p][j] / d
            assert len(edges() - before) <= 1 and len(edges()) <= len(before)
            assert sum(s[i] for i in nodes) + loss == total
            assert all(s[i] * x[i] + sum(w[i][j] * (x[i] - x[j]) for j in nodes) == b[i]
                       for i in nodes)
            y = {i: x[i] + (-1)**i for i in nodes}
            for k, diag, load, weights in reversed(rows):
                y[k] = (load + sum(v * y[j] for j, v in weights.items())) / diag
                assert abs(y[k] - x[k]) < 1


def clocks():
    """With two outgoing faces the same pre-update stock limits both."""
    for dt, stock in product((Q(1, 1000), Q(1), Q(8)), (0, 1, 3, 20)):
        v = [Q(stock), Q(0), Q(0)]
        pending = [Q(0)] * 3
        for m in range(4):
            due = [True, m % 2 == 1, m % 2 == 1]
            transfers = [(0, 1, 2 * dt), (0, 2, dt)] if m < 2 else [
                (1, 0, 2 * dt if due[1] else Q(0)), (2, 0, 2 * dt if due[2] else Q(0))]
            demand = [sum(a for i, _, a in transfers if i == c) for c in range(3)]
            alpha = [min(Q(1), value / d) if d else Q(1) for value, d in zip(v, demand)]
            old = v.copy()
            for i, j, a in transfers:
                v[i] -= alpha[i] * a
                pending[j] += alpha[i] * a
            for c in range(3):
                assert old[c] - v[c] == min(old[c], demand[c])
                if due[c]:
                    v[c] += pending[c]
                    pending[c] = Q(0)
                else:
                    assert old[c] == v[c]
            assert min(v + pending) >= 0 and sum(v + pending) == stock
        assert sum(v) == stock and not any(pending)
    raw = (3, 1)
    assert -sum(raw) + 2 * raw[-1] == -2


def waves():
    for g in (Q(1, 4), Q(2), Q(9, 4)):
        def energy(x, q):
            return x*x + q*q/(2*g) - x*q

        x, q = Q(1), Q(3 if g > 2 else 2)
        e = energy(x, q)
        if g == 2:
            assert e == 0
        for n in range(16):
            x -= q
            q += 2*g*x
            assert energy(x, q) == e
            if g > 2:
                assert x == (-2)**(n + 1)
            elif g < 2:
                assert x*x + q*q/(2*g) <= 2*e


def face():
    def area(x):
        return min(Q(1), Q(3, 2)*(x-1))

    def lag(x):
        return 2 / (1 + area(x))

    u = Q(4, 3)
    assert lag(1) == 2 and lag(2) == 1 and lag(u) == u
    for m in (3, 4, 10000):
        for x in [Q(1), u, Q(5, 3), Q(2)]:
            for _ in range(12):
                y = x - ((1 + area(x))*x - 2)/(2 + m)
                assert min(x, u) <= y <= max(x, u)
                assert abs(y-u) <= (1-Q(1, 2+m))*abs(x-u)
                x = y


def fork():
    def run(z, samples):
        for f in samples:
            z = (z[0] + z[1] + f, f)
        return z

    start = (0, 0)
    z = run(start, [2])
    assert run(z, [3]) == run(start, [2, 3]) == (7, 3)
    assert run((z[0], 0), [3]) == (5, 3)


def diffusion():
    for dt in (Q(1, 16), Q(1, 8), Q(1, 2)):
        load = 4 * dt * 4
        assert dt * 4 / 2 <= 1
        coarse, fine = 1 - load, load / 2
        assert coarse + 2*fine == 1
        assert (coarse < 0) == (load > 1)
        v = load / (1 + load + load / 2)
        left, right = 1 - v, v / 2
        assert 0 < right < left < 1 and left + 2*right == 1
        assert left - 1 + load*(left - right) == 0
        assert 2*right + load*(right - left) == 0


if __name__ == "__main__":
    for check in (kron, clocks, waves, face, fork, diffusion):
        check()
        print(check.__name__, "passed")
