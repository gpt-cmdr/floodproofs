"""Paired L2 boundary probes for `domains/fenchel_zero_solve_cert` Schur-Collatz certificates.

Each test pairs directly with a row in the Abstraction & Placeholder Ledger of
`FloodLeanFenchelZeroSolveCert/Spec/SchurCollatzSliverBound.lean`, exercising the
exact-arithmetic assumptions against FP64 and exact-rational boundary regimes.
Uses Python standard library only so it runs under `python -I -B -m unittest`.
"""

from __future__ import annotations

from fractions import Fraction
import random
import unittest


def _solve_exact(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination over Q; raises ZeroDivisionError if singular."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(n):
            if r == col or M[r][col] == 0:
                continue
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    return [M[i][n] / M[i][i] for i in range(n)]


def _solve_fp64(A: list[list[float]], b: list[float]) -> list[float]:
    """Partial-pivoting FP64 Gaussian elimination (zero external deps)."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) == 0.0:
            raise ZeroDivisionError("singular matrix")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            if fac == 0.0:
                continue
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return x


def _row_sum(A: list[list], i: int):
    return sum(A[i])


def _schur_collatz_independent(
    A: list[list], S: set[int], r: list, row_slacks: list | None = None
):
    """Exact mirror of `rhoWet A S r + deltaMax A S r` (0 over empty sets).

    `row_slacks` optionally supplies analytically assembled non-negative slacks
    `s_i = surf_i + stage_pdiag_i` (avoiding FP64 cancellation in `A_ii - sum w_ij`
    on strictly dry rows where `s_i == 0`).
    """
    n = len(A)
    if n == 0:
        return 0
    slacks = row_slacks if row_slacks is not None else [_row_sum(A, i) for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and A[i][j] > 0:
                raise ValueError("not a Z-matrix")
    for j in S:
        if A[j][j] <= 0:
            raise ValueError("nonpositive sliver diagonal")
        if slacks[j] < 0:
            raise ValueError("negative row slack on S")
        for m in S:
            if m != j and A[j][m] != 0:
                raise ValueError("S is not independent")
    wet = [k for k in range(n) if k not in S]
    for k in wet:
        if slacks[k] <= 0:
            raise ValueError("nonpositive wet row slack")

    delta = {j: abs(r[j]) / A[j][j] for j in S}
    delta_max = max(delta.values()) if S else 0
    if wet:
        rho_wet = max(
            (abs(r[k]) + sum(-A[k][j] * delta[j] for j in S)) / slacks[k]
            for k in wet
        )
    else:
        rho_wet = 0
    return rho_wet + delta_max


def _schur_collatz_cluster(A: list[list], S: set[int], r: list):
    """Exact mirror of `rhoWetCluster A S r + deltaMaxCluster A S r`."""
    n = len(A)
    if n == 0:
        return 0
    for j in S:
        if _row_sum(A, j) < 0:
            raise ValueError("negative row slack on S")
    gammas = {}
    for j in S:
        g = A[j][j] - sum(-A[j][m] for m in S if m != j)
        if g <= 0:
            raise ValueError("nonpositive exterior-to-S cluster margin")
        gammas[j] = g
    wet = [k for k in range(n) if k not in S]
    for k in wet:
        if _row_sum(A, k) <= 0:
            raise ValueError("nonpositive wet row slack")

    delta_max = max(abs(r[j]) / gammas[j] for j in S) if S else 0
    if wet:
        rho_wet = max(
            (abs(r[k]) + sum(-A[k][j] * delta_max for j in S)) / _row_sum(A, k)
            for k in wet
        )
    else:
        rho_wet = 0
    return rho_wet + delta_max


def _select_independent_slivers(A: list[list[float]], thresh: float) -> set[int]:
    """Deterministic 1-pass GPU selector: mark j iff s_j < thresh, A_jj > 0, and
    (s_j, j) is strictly minimal among graph neighbors with s_m < thresh."""
    n = len(A)
    slacks = [_row_sum(A, i) for i in range(n)]
    cands = {i for i in range(n) if slacks[i] < thresh and A[i][i] > 0.0}
    selected: set[int] = set()
    for j in cands:
        key_j = (slacks[j], j)
        if all(
            key_j < (slacks[m], m)
            for m in cands
            if m != j and (A[j][m] != 0.0 or A[m][j] != 0.0)
        ):
            selected.add(j)
    return selected


class SchurCollatzL2ProbesTests(unittest.TestCase):
    def test_dry_cell_inverse_positivity_and_disconnected_rejection(self) -> None:
        """L2 probe 1: coupled dry cell (s_0 = 0) has InvPos A and exact 1.0x bound;
        disconnected all-dry component is singular and rejected."""
        A_coupled = [
            [Fraction(100), Fraction(-100)],
            [Fraction(-100), Fraction(10100)],
        ]
        self.assertEqual(_row_sum(A_coupled, 0), 0)
        for col in range(2):
            e_vec = [Fraction(1 if i == col else 0) for i in range(2)]
            inv_col = _solve_exact(A_coupled, e_vec)
            self.assertTrue(all(v >= 0 for v in inv_col))

        r = [Fraction(1, 10000), Fraction(0)]
        e = _solve_exact(A_coupled, r)
        true_inf = max(abs(v) for v in e)
        bound = _schur_collatz_independent(A_coupled, {0}, r)
        self.assertEqual(bound, true_inf)

        A_dry_island = [
            [Fraction(50), Fraction(-50)],
            [Fraction(-50), Fraction(50)],
        ]
        with self.assertRaises(ZeroDivisionError):
            _solve_exact(A_dry_island, [Fraction(1), Fraction(-1)])

    def test_negative_row_slack_counterexample_and_rejection(self) -> None:
        """L2 probe 2: exact counterexample showing 0 <= rowSum A j on S is necessary,
        and verifying the certificate guard rejects negative row slack."""
        A = [
            [Fraction(1), Fraction(-2)],
            [Fraction(0), Fraction(1)],
        ]
        r = [Fraction(0), Fraction(1)]
        e = _solve_exact(A, r)
        self.assertEqual(e, [Fraction(2), Fraction(1)])
        naive_bound = abs(r[1]) / _row_sum(A, 1) + abs(r[0]) / A[0][0]
        self.assertEqual(naive_bound, Fraction(1))
        self.assertLess(naive_bound, max(abs(v) for v in e))
        self.assertEqual(_row_sum(A, 0), Fraction(-1))
        with self.assertRaisesRegex(ValueError, "negative row slack"):
            _schur_collatz_independent(A, {0}, r)

    def test_true_vs_recursive_residual_drift_margin(self) -> None:
        """L2 probe 3: FP64 true residual + Higham roundoff guard certifies ||e||_inf
        across Fo in [1, 1e9] while exposing unguarded drifted recursive residuals.

        The certified matrix is the exact assembly `A_q`, whose row sums equal `diag_storage`, so the
        theorem's row-sum hypotheses hold exactly. The stored FP64 matrix `A` rounds its diagonal and
        can have a slightly negative row sum on a dry row. The guard covers that rounding as well."""
        rng = random.Random(20261219)
        u = 2.0**-53
        n = 8
        certified = 0
        for _ in range(150):
            A = [[0.0] * n for _ in range(n)]
            diag_storage = []
            for i in range(n):
                if i == 0:
                    diag_storage.append(0.0 if rng.random() < 0.35 else 10.0 ** rng.uniform(-2.0, 1.0))
                else:
                    diag_storage.append(10.0 ** rng.uniform(2.0, 4.0))
            for i in range(n):
                for j in range(i + 1, n):
                    if j == i + 1 or rng.random() < 0.25:
                        w = 10.0 ** rng.uniform(0.0, 6.0)
                        A[i][j] = -w
                        A[j][i] = -w
                        A[i][i] += w
                        A[j][j] += w
            for i in range(n):
                A[i][i] += diag_storage[i]
            A_q = [[Fraction(v) for v in row] for row in A]
            for i in range(n):
                A_q[i][i] = Fraction(diag_storage[i]) - sum(A_q[i][j] for j in range(n) if j != i)
                self.assertEqual(_row_sum(A_q, i), Fraction(diag_storage[i]))

            x_true = [rng.uniform(10.0, 200.0) for _ in range(n)]
            b = [sum(A[i][j] * x_true[j] for j in range(n)) for i in range(n)]
            x_hat = [x_true[i] + rng.uniform(-1e-4, 1e-4) for i in range(n)]
            r_true = [b[i] - sum(A[i][j] * x_hat[j] for j in range(n)) for i in range(n)]
            r_safe = []
            for i in range(n):
                nnz_i = sum(1 for j in range(n) if A[i][j] != 0.0)
                ops = 2 * nnz_i + 2  # residual evaluation plus FP64 diagonal assembly
                gamma = ops * u / (1.0 - ops * u)
                abs_ax = sum(abs(A[i][j]) * abs(x_hat[j]) for j in range(n))
                r_safe.append(abs(r_true[i]) + gamma * (abs(b[i]) + abs_ax))

            S = _select_independent_slivers(A, thresh=50.0)
            if any(diag_storage[k] <= 0.0 for k in range(n) if k not in S):
                continue
            bound = _schur_collatz_independent(A, S, r_safe, row_slacks=diag_storage)
            # Exact reference error of x_hat, independent of the FP64 residual under test.
            x_q = [Fraction(v) for v in x_hat]
            r_q = [Fraction(b[i]) - sum(A_q[i][j] * x_q[j] for j in range(n)) for i in range(n)]
            true_inf = max(abs(v) for v in _solve_exact(A_q, r_q))
            self.assertLessEqual(true_inf, Fraction(bound) * (1 + Fraction(1, 10**12)))
            certified += 1
        self.assertGreaterEqual(certified, 100)

        A_drift = [[1000.0, -1000.0], [-1000.0, 2000.0]]
        r_true_d = [1e-3, 0.0]
        r_rec_stale = [1e-5, 0.0]
        true_err = max(abs(v) for v in _solve_fp64(A_drift, r_true_d))
        stale_cert = _schur_collatz_independent(A_drift, {0}, r_rec_stale)
        true_cert = _schur_collatz_independent(A_drift, {0}, r_true_d)
        self.assertLess(stale_cert, true_err)
        self.assertLessEqual(true_err, true_cert)

    def test_selector_independence_and_cluster_margin(self) -> None:
        """L2 probe 4: deterministic 1-pass selector always produces an independent set S;
        cluster certificate enforces gamma_j > 0 and rejects a dry-dry-wet chain with gamma_0 = 0."""
        rng = random.Random(42)
        for _ in range(100):
            n = 12
            A = [[0.0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.35:
                        w = rng.uniform(1.0, 500.0)
                        A[i][j] = -w
                        A[j][i] = -w
                        A[i][i] += w
                        A[j][j] += w
                A[i][i] += rng.choice([0.0, 1.0, 5.0, 200.0, 1000.0])
            S = _select_independent_slivers(A, thresh=20.0)
            for j in S:
                for m in S:
                    if j != m:
                        self.assertEqual(A[j][m], 0.0)
                        self.assertEqual(A[m][j], 0.0)

        A_chain = [
            [Fraction(100), Fraction(-100), Fraction(0)],
            [Fraction(-100), Fraction(200), Fraction(-100)],
            [Fraction(0), Fraction(-100), Fraction(10100)],
        ]
        with self.assertRaisesRegex(ValueError, "nonpositive exterior-to-S cluster margin"):
            _schur_collatz_cluster(A_chain, {0, 1}, [Fraction(1), Fraction(0), Fraction(0)])

        A_tri = [
            [Fraction(150), Fraction(-50), Fraction(-100)],
            [Fraction(-50), Fraction(150), Fraction(-100)],
            [Fraction(-100), Fraction(-100), Fraction(10200)],
        ]
        r_tri = [Fraction(1, 1000), Fraction(1, 1000), Fraction(0)]
        e_tri = _solve_exact(A_tri, r_tri)
        self.assertLessEqual(
            max(abs(v) for v in e_tri), _schur_collatz_cluster(A_tri, {0, 1}, r_tri)
        )

    def test_empty_sliver_and_all_sliver_boundary_cases(self) -> None:
        """L2 probe 5: S = empty reduces to row_sum_slack_bound; S = univ with s_i > 0 has rho_wet = 0;
        n = 0 empty system is trivially bounded."""
        A = [
            [Fraction(15), Fraction(-5)],
            [Fraction(-5), Fraction(25)],
        ]
        r = [Fraction(3), Fraction(-4)]
        e = _solve_exact(A, r)
        true_inf = max(abs(v) for v in e)

        row_slack_bound = max(abs(r[i]) / _row_sum(A, i) for i in range(2))
        self.assertEqual(_schur_collatz_independent(A, set(), r), row_slack_bound)
        self.assertLessEqual(true_inf, row_slack_bound)

        A_diag = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(20)]]
        e_diag = _solve_exact(A_diag, r)
        self.assertEqual(
            _schur_collatz_independent(A_diag, {0, 1}, r), max(abs(v) for v in e_diag)
        )
        self.assertLessEqual(true_inf, _schur_collatz_cluster(A, {0, 1}, r))

        self.assertEqual(_schur_collatz_independent([], set(), []), 0)
        self.assertEqual(_schur_collatz_cluster([], set(), []), 0)


if __name__ == "__main__":
    unittest.main()
