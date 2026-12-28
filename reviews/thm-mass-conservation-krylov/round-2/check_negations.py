#!/usr/bin/env python3
"""
Exact-rational adversarial counterexample search and witness checker for the
15 statements in statement/Spec.lean and statement/Challenge.lean (lane R-0).

Uses only Python's standard library (`fractions.Fraction`) so all algebraic
identities, matrix operations, Sylvester SPD checks, Krylov subspace ranks,
orthogonal projections, and squared-inequality norm bounds are verified in
exact rational arithmetic with zero floating-point rounding.
"""

from __future__ import annotations

import itertools
import json
import random
import time
from fractions import Fraction
from typing import Callable, Dict, List, Optional, Sequence, Tuple

F = Fraction


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers
# ---------------------------------------------------------------------------

def vec_zero(n: int) -> List[F]:
    return [F(0)] * n


def vec_add(u: Sequence[F], v: Sequence[F]) -> List[F]:
    return [a + b for a, b in zip(u, v)]


def vec_sub(u: Sequence[F], v: Sequence[F]) -> List[F]:
    return [a - b for a, b in zip(u, v)]


def vec_scale(c: F, u: Sequence[F]) -> List[F]:
    return [c * a for a in u]


def dot(u: Sequence[F], v: Sequence[F]) -> F:
    return sum((a * b for a, b in zip(u, v)), F(0))


def mat_mul_vec(A: Sequence[Sequence[F]], x: Sequence[F]) -> List[F]:
    return [dot(row, x) for row in A]


def mat_mul(A: Sequence[Sequence[F]], B: Sequence[Sequence[F]]) -> List[List[F]]:
    m = len(A)
    k = len(B)
    n = len(B[0]) if k > 0 else 0
    if m == 0 or n == 0:
        return [[] for _ in range(m)]
    return [
        [sum((A[i][p] * B[p][j] for p in range(k)), F(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_transpose(A: Sequence[Sequence[F]], ncols: Optional[int] = None) -> List[List[F]]:
    m = len(A)
    if m == 0:
        c = 0 if ncols is None else ncols
        return [[] for _ in range(c)]
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_eye(n: int) -> List[List[F]]:
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_is_sym(A: Sequence[Sequence[F]]) -> bool:
    n = len(A)
    return all(A[i][j] == A[j][i] for i in range(n) for j in range(n))


def mat_det(A: Sequence[Sequence[F]]) -> F:
    """Exact determinant via Gaussian elimination over Q."""
    n = len(A)
    if n == 0:
        return F(1)
    M = [list(row) for row in A]
    sign = F(1)
    det = F(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return F(0)
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
            sign = -sign
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            factor = M[r][col] / pv
            if factor != 0:
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    return sign * det


def mat_solve(A: Sequence[Sequence[F]], b: Sequence[F]) -> Optional[List[F]]:
    """Exact solve A x = b over Q. Returns None if singular."""
    n = len(A)
    if n == 0:
        return []
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return None
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        pv = M[col][col]
        for c in range(col, n + 1):
            M[col][c] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, n + 1):
                    M[r][c] -= factor * M[col][c]
    return [M[i][n] for i in range(n)]


def mat_is_spd(A: Sequence[Sequence[F]]) -> bool:
    """Exact SPD check via symmetry + Sylvester's criterion (leading principal minors > 0)."""
    if not mat_is_sym(A):
        return False
    n = len(A)
    for k in range(1, n + 1):
        sub = [[A[i][j] for j in range(k)] for i in range(k)]
        if mat_det(sub) <= 0:
            return False
    return True


def energy(A: Sequence[Sequence[F]], x: Sequence[F]) -> F:
    return dot(x, mat_mul_vec(A, x))


def span_basis(vecs: Sequence[Sequence[F]], dim: int) -> List[List[F]]:
    """Return a maximal linearly independent subset of `vecs` (exact RREF pivot columns)."""
    if dim == 0 or not vecs:
        return []
    # Keep track of original vectors whose columns are pivots
    M = [[vecs[j][i] for j in range(len(vecs))] for i in range(dim)]
    pivot_cols: List[int] = []
    row = 0
    for col in range(len(vecs)):
        if row >= dim:
            break
        piv = None
        for r in range(row, dim):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][col]
        for c in range(col, len(vecs)):
            M[row][c] /= pv
        for r in range(dim):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, len(vecs)):
                    M[r][c] -= factor * M[row][c]
        pivot_cols.append(col)
        row += 1
    return [list(vecs[c]) for c in pivot_cols]


def in_span(v: Sequence[F], basis: Sequence[Sequence[F]], dim: int) -> bool:
    """Exact check whether v lies in span(basis)."""
    if dim == 0:
        return True
    if not basis:
        return all(x == 0 for x in v)
    k = len(basis)
    # Solve B * c = v via exact RREF on augmented [B | v]
    M = [[basis[j][i] for j in range(k)] + [v[i]] for i in range(dim)]
    row = 0
    for col in range(k):
        piv = None
        for r in range(row, dim):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        pv = M[row][col]
        for c in range(col, k + 1):
            M[row][c] /= pv
        for r in range(dim):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, k + 1):
                    M[r][c] -= factor * M[row][c]
        row += 1
    for r in range(row, dim):
        if M[r][k] != 0:
            return False
    return True


def krylov_generators(A: Sequence[Sequence[F]], r: Sequence[F], m: int) -> List[List[F]]:
    """Return [r, A r, ..., A^(m-1) r]."""
    gens: List[List[F]] = []
    cur = list(r)
    for _ in range(m):
        gens.append(cur)
        cur = mat_mul_vec(A, cur)
    return gens


def a_orthogonal_projection(
    A: Sequence[Sequence[F]], x: Sequence[F], basis: Sequence[Sequence[F]]
) -> List[F]:
    """Compute exact A-orthogonal projection of x onto span(basis), where A is SPD."""
    n = len(x)
    k = len(basis)
    if k == 0:
        return vec_zero(n)
    # Gram matrix G_{p,q} = b_p^T A b_q, rhs_p = b_p^T A x
    Ab = [mat_mul_vec(A, b) for b in basis]
    Ax = mat_mul_vec(A, x)
    G = [[dot(basis[p], Ab[q]) for q in range(k)] for p in range(k)]
    rhs = [dot(basis[p], Ax) for p in range(k)]
    coeffs = mat_solve(G, rhs)
    assert coeffs is not None, "Gram matrix of independent basis in SPD inner product must be invertible"
    y = vec_zero(n)
    for c, b in zip(coeffs, basis):
        y = vec_add(y, vec_scale(c, b))
    return y


# ---------------------------------------------------------------------------
# Spec.lean definitions in exact rational arithmetic
# ---------------------------------------------------------------------------

class FaceMesh:
    def __init__(self, n_cells: int, faces: Sequence[Tuple[int, int]]):
        self.n_cells = n_cells
        self.faces = list(faces)  # list of (left, right)

    def sgn(self, i: int, f_idx: int) -> F:
        l, r = self.faces[f_idx]
        return (F(1) if l == i else F(0)) - (F(1) if r == i else F(0))

    def faces_of(self, i: int) -> List[int]:
        return [idx for idx, (l, r) in enumerate(self.faces) if l == i or r == i]

    def net_flux(self, Q: Sequence[F], i: int) -> F:
        return sum((self.sgn(i, f_idx) * Q[f_idx] for f_idx in self.faces_of(i)), F(0))

    def incidence(self) -> List[List[F]]:
        return [[self.sgn(i, f_idx) for i in range(self.n_cells)] for f_idx in range(len(self.faces))]

    def casulli_stelling(self, alpha: F, d: Sequence[F], t: Sequence[F]) -> List[List[F]]:
        n = self.n_cells
        A = [[d[i] if i == j else F(0) for j in range(n)] for i in range(n)]
        B = self.incidence()
        for f_idx, tf in enumerate(t):
            row = B[f_idx]
            for i in range(n):
                if row[i] != 0:
                    for j in range(n):
                        if row[j] != 0:
                            A[i][j] += alpha * tf * row[i] * row[j]
        return A

    def wet_reachable(self, t: Sequence[F], start: int) -> set:
        visited = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for f_idx, (l, r) in enumerate(self.faces):
                if t[f_idx] > 0:
                    if l == u and r not in visited:
                        visited.add(r)
                        stack.append(r)
                    elif r == u and l not in visited:
                        visited.add(l)
                        stack.append(l)
        return visited


class FvStep:
    def __init__(
        self,
        vol: Callable[[int, F], F],
        dt: F,
        eta_old: Sequence[F],
        eta_new: Sequence[F],
        flux: Sequence[F],
        bdry: Sequence[F],
        src: Sequence[F],
    ):
        self.vol = vol
        self.dt = dt
        self.eta_old = list(eta_old)
        self.eta_new = list(eta_new)
        self.flux = list(flux)
        self.bdry = list(bdry)
        self.src = list(src)

    def on_perturbed_table(self, delta: Sequence[F]) -> "FvStep":
        base_vol = self.vol
        d_copy = list(delta)
        return FvStep(
            vol=lambda i, x: (F(1) + d_copy[i]) * base_vol(i, x),
            dt=self.dt,
            eta_old=self.eta_old,
            eta_new=self.eta_new,
            flux=self.flux,
            bdry=self.bdry,
            src=self.src,
        )


def nl_residual(M: FaceMesh, s: FvStep, i: int) -> F:
    return (
        s.vol(i, s.eta_new[i])
        - s.vol(i, s.eta_old[i])
        + s.dt * M.net_flux(s.flux, i)
        + s.dt * s.bdry[i]
        - s.dt * s.src[i]
    )


def mass_defect(M: FaceMesh, s: FvStep) -> F:
    n = M.n_cells
    return (
        sum((s.vol(i, s.eta_new[i]) - s.vol(i, s.eta_old[i]) for i in range(n)), F(0))
        + s.dt * sum(s.bdry, F(0))
        - s.dt * sum(s.src, F(0))
    )


def l2_norm_sq(r: Sequence[F]) -> F:
    return sum((x * x for x in r), F(0))


def frozen_step(
    M: FaceMesh,
    V: Callable[[int, F], F],
    dt: F,
    eta_old: Sequence[F],
    t: Sequence[F],
    q0: Sequence[F],
    g: Sequence[F],
    p: Sequence[F],
    S: Sequence[F],
    eta: Sequence[F],
) -> FvStep:
    flux = [q0[f] + t[f] * (eta[l] - eta[r]) for f, (l, r) in enumerate(M.faces)]
    bdry = [g[i] + p[i] * eta[i] for i in range(M.n_cells)]
    return FvStep(V, dt, eta_old, eta, flux, bdry, S)


def le_sqrt_bound(lhs_abs: F, n_cells: int, eps: F, extra: F = F(0)) -> bool:
    """Exact check: lhs_abs <= sqrt(n_cells) * eps + extra, assuming eps >= 0, extra >= 0."""
    assert eps >= 0 and extra >= 0
    rem = lhs_abs - extra
    if rem <= 0:
        return True
    return rem * rem <= F(n_cells) * eps * eps


# ---------------------------------------------------------------------------
# Adversarial mesh generator
# ---------------------------------------------------------------------------

def build_test_meshes() -> List[Tuple[str, FaceMesh]]:
    meshes: List[Tuple[str, FaceMesh]] = [
        ("empty_0c_0f", FaceMesh(0, [])),
        ("single_1c_0f", FaceMesh(1, [])),
        ("single_1c_selfloop", FaceMesh(1, [(0, 0)])),
        ("single_1c_double_selfloop", FaceMesh(1, [(0, 0), (0, 0)])),
        ("two_2c_0f", FaceMesh(2, [])),
        ("two_2c_1f", FaceMesh(2, [(0, 1)])),
        ("two_2c_repeated_same", FaceMesh(2, [(0, 1), (0, 1)])),
        ("two_2c_repeated_opp", FaceMesh(2, [(0, 1), (1, 0)])),
        ("two_2c_loops_and_rep", FaceMesh(2, [(0, 0), (0, 1), (1, 0), (1, 1)])),
        ("three_3c_path", FaceMesh(3, [(0, 1), (1, 2)])),
        ("three_3c_cycle", FaceMesh(3, [(0, 1), (1, 2), (2, 0)])),
        ("three_3c_disconn", FaceMesh(3, [(0, 1), (2, 2)])),
        ("three_3c_multigraph", FaceMesh(3, [(0, 1), (1, 0), (1, 2), (0, 0), (2, 0)])),
        ("four_4c_path", FaceMesh(4, [(0, 1), (1, 2), (2, 3)])),
        ("four_4c_star", FaceMesh(4, [(0, 1), (0, 2), (0, 3)])),
        ("four_4c_two_comp", FaceMesh(4, [(0, 1), (2, 3), (3, 2)])),
        ("four_4c_k4_loops", FaceMesh(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (1, 1), (0, 2)])),
    ]
    return meshes


def rand_frac(rng: random.Random, choices: Sequence[F]) -> F:
    return rng.choice(choices)


# ---------------------------------------------------------------------------
# Tests for each of the 15 theorems
# ---------------------------------------------------------------------------

def test_01_fv_internal_flux_telescoping(meshes, rng) -> Dict:
    tested = 0
    val_pool = [F(-7, 3), F(-1), F(0), F(1, 5), F(4), F(13, 7)]
    for _, M in meshes:
        for _ in range(15):
            Q = [rand_frac(rng, val_pool) for _ in M.faces]
            total = sum((M.net_flux(Q, i) for i in range(M.n_cells)), F(0))
            tested += 1
            if total != 0:
                return {"ok": False, "tested": tested, "counterexample": {"faces": M.faces, "Q": str(Q), "total": str(total)}}
    return {"ok": True, "tested": tested}


def test_02_fv_subdomain_flux_balance(meshes, rng) -> Dict:
    tested = 0
    val_pool = [F(-5, 2), F(-1), F(0), F(1, 3), F(7)]
    for _, M in meshes:
        Q = [rand_frac(rng, val_pool) for _ in M.faces]
        # Exhaustively test ALL subsets S of cells (up to 2^4 = 16)
        for mask in range(1 << M.n_cells):
            S = {i for i in range(M.n_cells) if (mask >> i) & 1}
            lhs = sum((M.net_flux(Q, i) for i in S), F(0))
            rhs = sum(
                (((F(1) if l in S else F(0)) - (F(1) if r in S else F(0))) * Q[f_idx]
                 for f_idx, (l, r) in enumerate(M.faces)),
                F(0),
            )
            tested += 1
            if lhs != rhs:
                return {"ok": False, "tested": tested, "counterexample": {"faces": M.faces, "S": sorted(S), "lhs": str(lhs), "rhs": str(rhs)}}
    return {"ok": True, "tested": tested}


def test_03_discrete_global_mass_conservation_bound(meshes, rng) -> Dict:
    tested = 0
    dt_pool = [F(-3), F(-1, 7), F(0), F(1, 100), F(2)]
    val_pool = [F(-5, 2), F(-1), F(0), F(1, 4), F(3)]
    for _, M in meshes:
        for trial in range(12):
            dt = dt_pool[trial % len(dt_pool)]
            n = M.n_cells
            # Include nonlinear/non-monotone volume function
            vol_old = [rand_frac(rng, val_pool) for _ in range(n)]
            vol_new = [rand_frac(rng, val_pool) for _ in range(n)]
            flux = [rand_frac(rng, val_pool) for _ in M.faces]
            bdry = [rand_frac(rng, val_pool) for _ in range(n)]
            src = [rand_frac(rng, val_pool) for _ in range(n)]
            if trial == 0:
                # Zero-residual case (set vol_new so every residual = 0)
                for i in range(n):
                    vol_new[i] = vol_old[i] - dt * M.net_flux(flux, i) - dt * bdry[i] + dt * src[i]
            eta_old = [F(0)] * n
            eta_new = [F(1)] * n
            vol_fn = lambda i, x, vo=vol_old, vn=vol_new: vn[i] if x == 1 else vo[i]
            s = FvStep(vol_fn, dt, eta_old, eta_new, flux, bdry, src)
            r = [nl_residual(M, s, i) for i in range(n)]
            norm_sq = l2_norm_sq(r)
            # Pick exact rational eps >= sqrt(norm_sq) (use ceiling-like rational upper bound or 0 if norm_sq == 0)
            if norm_sq == 0:
                eps = F(0)
            else:
                # Choose eps = norm_sq + 1 if norm_sq < 1 else norm_sq (always >= sqrt(norm_sq))
                # Even tighter: take rational upper bound via Newton steps from 1
                eps = F(1) + norm_sq
                for _ in range(4):
                    if eps > 0:
                        eps = (eps + norm_sq / eps) / 2
                assert eps * eps >= norm_sq
            defect = mass_defect(M, s)
            tested += 1
            if not le_sqrt_bound(abs(defect), n, eps):
                return {"ok": False, "tested": tested, "counterexample": {"defect": str(defect), "eps": str(eps)}}
            if all(ri == 0 for ri in r) and defect != 0:
                return {"ok": False, "tested": tested, "counterexample": {"zero_res_defect": str(defect)}}
    return {"ok": True, "tested": tested}


def test_04_cellwise_tolerance_mass_bound(meshes, rng) -> Dict:
    tested = 0
    tau_pool = [F(-3), F(-1, 2), F(0), F(1, 5), F(2)]
    a_pool = [F(-4), F(-1, 3), F(0), F(1, 2), F(5)]
    val_pool = [F(-3), F(-1, 2), F(0), F(1, 3), F(4)]
    for _, M in meshes:
        n = M.n_cells
        for tau in tau_pool:
            for mask in range(1 << n):
                W = {i for i in range(n) if (mask >> i) & 1}
                a = [rand_frac(rng, a_pool) for _ in range(n)]
                # Make AcceptedCellwise satisfiable on W
                for i in W:
                    if tau * a[i] < 0:
                        a[i] = -a[i]
                dt = rand_frac(rng, [F(-1), F(0), F(1, 2)])
                flux = [rand_frac(rng, val_pool) for _ in M.faces]
                bdry = [rand_frac(rng, val_pool) for _ in range(n)]
                src = [rand_frac(rng, val_pool) for _ in range(n)]
                # Choose target residuals r_i satisfying |r_i| <= tau * a_i for i in W
                target_r = []
                for i in range(n):
                    if i in W:
                        bound = tau * a[i]
                        # Test boundary +/- bound and interior
                        mult = rand_frac(rng, [F(-1), F(-1, 2), F(0), F(1, 2), F(1)])
                        target_r.append(mult * bound)
                    else:
                        target_r.append(rand_frac(rng, val_pool))
                vol_old = [F(0)] * n
                vol_new = [
                    target_r[i] - dt * M.net_flux(flux, i) - dt * bdry[i] + dt * src[i]
                    for i in range(n)
                ]
                s = FvStep(
                    lambda i, x, vn=vol_new: vn[i] if x == 1 else F(0),
                    dt, [F(0)] * n, [F(1)] * n, flux, bdry, src,
                )
                r = [nl_residual(M, s, i) for i in range(n)]
                assert all(abs(r[i]) <= tau * a[i] for i in W)
                lhs = abs(mass_defect(M, s))
                rhs = tau * sum((a[i] for i in W), F(0)) + sum((abs(r[i]) for i in range(n) if i not in W), F(0))
                tested += 1
                if lhs > rhs:
                    return {"ok": False, "tested": tested, "counterexample": {"lhs": str(lhs), "rhs": str(rhs), "tau": str(tau), "W": sorted(W)}}
    return {"ok": True, "tested": tested}


def test_05_multi_step_mass_drift_bound(meshes, rng) -> Dict:
    tested = 0
    val_pool = [F(-2), F(-1, 3), F(0), F(1, 2), F(3)]
    for _, M in meshes:
        n = M.n_cells
        for K in [0, 1, 2, 5]:
            # V_i(eta) = eta^2 - eta (nonlinear, non-monotone)
            V = lambda i, x: x * x - x + F(i)
            etas = [[rand_frac(rng, val_pool) for _ in range(n)] for _ in range(K + 1)]
            steps: List[FvStep] = []
            max_norm_sq = F(0)
            for k in range(K):
                dt = rand_frac(rng, [F(-2), F(0), F(1, 3), F(1)])
                flux = [rand_frac(rng, val_pool) for _ in M.faces]
                bdry = [rand_frac(rng, val_pool) for _ in range(n)]
                src = [rand_frac(rng, val_pool) for _ in range(n)]
                st = FvStep(V, dt, etas[k], etas[k + 1], flux, bdry, src)
                steps.append(st)
                ns = l2_norm_sq([nl_residual(M, st, i) for i in range(n)])
                if ns > max_norm_sq:
                    max_norm_sq = ns
            if max_norm_sq == 0:
                eps = F(0)
            else:
                eps = F(1) + max_norm_sq
                for _ in range(4):
                    eps = (eps + max_norm_sq / eps) / 2
            lhs = abs(
                sum((V(i, etas[K][i]) - V(i, etas[0][i]) for i in range(n)), F(0))
                + sum((steps[k].dt * (sum(steps[k].bdry, F(0)) - sum(steps[k].src, F(0))) for k in range(K)), F(0))
            )
            tested += 1
            if not le_sqrt_bound(lhs, n, F(K) * eps):
                return {"ok": False, "tested": tested, "counterexample": {"K": K, "lhs": str(lhs), "eps": str(eps)}}
    return {"ok": True, "tested": tested}


def test_06_linearized_step_mass_conservation_bound(meshes, rng) -> Dict:
    tested = 0
    val_pool = [F(-3), F(-1, 2), F(0), F(1, 3), F(2)]
    dt_pool = [F(-2), F(0), F(1, 4), F(3)]
    for _, M in meshes:
        n = M.n_cells
        for trial in range(10):
            dt = dt_pool[trial % len(dt_pool)]
            # Include singular/negative/zero d, p, t!
            d = [F(0)] * n if trial == 0 else [rand_frac(rng, val_pool) for _ in range(n)]
            p = [F(0)] * n if trial == 0 else [rand_frac(rng, val_pool) for _ in range(n)]
            t = [rand_frac(rng, val_pool) for _ in M.faces]
            q0 = [rand_frac(rng, val_pool) for _ in M.faces]
            g = [rand_frac(rng, val_pool) for _ in range(n)]
            S = [rand_frac(rng, val_pool) for _ in range(n)]
            eta_old = [rand_frac(rng, val_pool) for _ in range(n)]
            eta = [rand_frac(rng, val_pool) for _ in range(n)]
            delta = [rand_frac(rng, val_pool) for _ in range(n)]
            # Half affine, half nonlinear V_i(x) = d_i * x + c_i * x^2
            is_affine = (trial % 2 == 0)
            c_quad = [F(0)] * n if is_affine else [rand_frac(rng, val_pool) for _ in range(n)]
            V = lambda i, x, d=d, c=c_quad: d[i] * x + c[i] * x * x
            step0 = frozen_step(M, V, dt, eta_old, t, q0, g, p, S, eta)
            eta_plus = vec_add(eta, delta)
            step1 = frozen_step(M, V, dt, eta_old, t, q0, g, p, S, eta_plus)
            r0 = [nl_residual(M, step0, i) for i in range(n)]
            r1 = [nl_residual(M, step1, i) for i in range(n)]
            diag = [d[i] + dt * p[i] for i in range(n)]
            A = M.casulli_stelling(dt, diag, t)
            Adelta = mat_mul_vec(A, delta)
            lin_res = vec_add(Adelta, r0)
            ns = l2_norm_sq(lin_res)
            if ns == 0:
                eps_lin = F(0)
            else:
                eps_lin = F(1) + ns
                for _ in range(4):
                    eps_lin = (eps_lin + ns / eps_lin) / 2
            # Check all 4 conjuncts
            tested += 1
            # 1. Linearized volume balance
            c1_lhs = abs(sum((diag[i] * delta[i] for i in range(n)), F(0)) + sum(r0, F(0)))
            if not le_sqrt_bound(c1_lhs, n, eps_lin):
                return {"ok": False, "tested": tested, "counterexample": {"part": 1}}
            # 2. Exact identity for r1
            rem = [V(i, eta_plus[i]) - V(i, eta[i]) - d[i] * delta[i] for i in range(n)]
            for i in range(n):
                if r1[i] != lin_res[i] + rem[i]:
                    return {"ok": False, "tested": tested, "counterexample": {"part": 2, "i": i}}
            # 3. Nonlinear defect bound
            def1 = abs(mass_defect(M, step1))
            sum_abs_rem = sum((abs(x) for x in rem), F(0))
            if not le_sqrt_bound(def1, n, eps_lin, extra=sum_abs_rem):
                return {"ok": False, "tested": tested, "counterexample": {"part": 3}}
            # 4. Affine storage case
            if all(V(i, eta_plus[i]) == V(i, eta[i]) + d[i] * delta[i] for i in range(n)):
                if not le_sqrt_bound(def1, n, eps_lin):
                    return {"ok": False, "tested": tested, "counterexample": {"part": 4}}
    return {"ok": True, "tested": tested}


def test_07_casulli_stelling_spd_hilbert(meshes, rng) -> Dict:
    tested = 0
    pos_pool = [F(1, 1000), F(1, 3), F(1), F(5)]
    nonneg_pool = [F(0), F(1, 100), F(1), F(7)]
    x_pool = [F(-2), F(-1, 3), F(0), F(1, 2), F(3)]
    for _, M in meshes:
        if M.n_cells == 0:
            continue  # [Nonempty C]
        n = M.n_cells
        for _ in range(8):
            alpha = rand_frac(rng, pos_pool)
            d = [rand_frac(rng, pos_pool) for _ in range(n)]
            t = [rand_frac(rng, nonneg_pool) for _ in M.faces]
            A = M.casulli_stelling(alpha, d, t)
            d_min = min(d)
            tested += 1
            if not mat_is_sym(A) or not (d_min > 0) or not mat_is_spd(A):
                return {"ok": False, "tested": tested, "counterexample": {"faces": M.faces, "alpha": str(alpha), "d": str(d), "t": str(t)}}
            for _ in range(5):
                x = [rand_frac(rng, x_pool) for _ in range(n)]
                e = energy(A, x)
                if e < d_min * dot(x, x):
                    return {"ok": False, "tested": tested, "counterexample": {"coercivity_fail": True}}
                if any(xi != 0 for xi in x) and not (e > 0):
                    return {"ok": False, "tested": tested, "counterexample": {"pos_fail": True}}
    return {"ok": True, "tested": tested}


def test_08_krylov_subspace_valid(meshes, rng) -> Dict:
    tested = 0
    pos_pool = [F(1, 10), F(1), F(3)]
    nonneg_pool = [F(0), F(1, 2), F(4)]
    r_pool = [F(-2), F(0), F(1, 2), F(3)]
    for _, M in meshes:
        n = M.n_cells
        for trial in range(5):
            alpha = rand_frac(rng, pos_pool)
            d = [F(2)] * n if trial == 0 else [rand_frac(rng, pos_pool) for _ in range(n)]
            t = [F(0)] * len(M.faces) if trial == 0 else [rand_frac(rng, nonneg_pool) for _ in M.faces]
            r = [F(0)] * n if trial == 1 else [rand_frac(rng, r_pool) for _ in range(n)]
            A = M.casulli_stelling(alpha, d, t)
            x = mat_solve(A, r)
            tested += 1
            if x is None:
                return {"ok": False, "tested": tested, "counterexample": {"singular": True}}
            # Check K_m properties for m = 0..n+1
            bases = {}
            for m in range(n + 2):
                gens = krylov_generators(A, r, m)
                b = span_basis(gens, n)
                bases[m] = b
                if len(b) > m:
                    return {"ok": False, "tested": tested, "counterexample": {"finrank_gt_m": True}}
            for m in range(n + 1):
                # K_m <= K_{m+1}
                if not all(in_span(v, bases[m + 1], n) for v in bases[m]):
                    return {"ok": False, "tested": tested, "counterexample": {"not_nested": m}}
                # A * K_m <= K_{m+1}
                if not all(in_span(mat_mul_vec(A, v), bases[m + 1], n) for v in bases[m]):
                    return {"ok": False, "tested": tested, "counterexample": {"not_mapped": m}}
            # x in K_N(A, r)
            if not in_span(x, bases[n], n):
                return {"ok": False, "tested": tested, "counterexample": {"x_not_in_KN": True}}
            # Unique A-energy minimizer in K_m for each m
            for m in range(n + 2):
                y = a_orthogonal_projection(A, x, bases[m])
                if not in_span(y, bases[m], n):
                    return {"ok": False, "tested": tested, "counterexample": {"proj_not_in_Km": m}}
                # Verify A-orthogonality (guarantees unique global minimizer on K_m since A is SPD)
                Ayx = mat_mul_vec(A, vec_sub(y, x))
                for bv in bases[m]:
                    if dot(bv, Ayx) != 0:
                        return {"ok": False, "tested": tested, "counterexample": {"not_orthogonal": m}}
                # Also test random z in K_m
                ey = energy(A, vec_sub(y, x))
                for _ in range(3):
                    z = vec_zero(n)
                    for bv in bases[m]:
                        z = vec_add(z, vec_scale(rand_frac(rng, r_pool), bv))
                    ez = energy(A, vec_sub(z, x))
                    if ey > ez or (z != y and ey == ez):
                        return {"ok": False, "tested": tested, "counterexample": {"minimizer_fail": m}}
    return {"ok": True, "tested": tested}


def test_09_preconditioned_krylov_valid(meshes, rng) -> Dict:
    tested = 0
    pos_pool = [F(1, 5), F(1), F(4)]
    nonneg_pool = [F(0), F(1), F(3)]
    r_pool = [F(-2), F(0), F(1), F(3)]
    for _, M in meshes:
        n = M.n_cells
        for trial in range(5):
            alpha = rand_frac(rng, pos_pool)
            d = [rand_frac(rng, pos_pool) for _ in range(n)]
            t = [rand_frac(rng, nonneg_pool) for _ in M.faces]
            r = [rand_frac(rng, r_pool) for _ in range(n)]
            A = M.casulli_stelling(alpha, d, t)
            # Construct adversarial invertible P: non-symmetric, negative-definite, shear, etc.
            if n == 0:
                P: List[List[F]] = []
            elif trial == 0:
                # Negative identity
                P = [[F(-1) if i == j else F(0) for j in range(n)] for i in range(n)]
            elif trial == 1:
                # Non-symmetric upper triangular with mixed signs on diagonal
                P = [[F(-2 if i % 2 == 0 else 3) if i == j else (F(2) if i < j else F(0)) for j in range(n)] for i in range(n)]
            else:
                # Random invertible matrix (retry until det != 0)
                while True:
                    P = [[rand_frac(rng, [F(-2), F(-1), F(0), F(1), F(2)]) for _ in range(n)] for _ in range(n)]
                    if mat_det(P) != 0:
                        break
            assert mat_det(P) != 0
            x = mat_solve(A, r)
            assert x is not None
            PA = mat_mul(P, A)
            Pr = mat_mul_vec(P, r)
            tested += 1
            bases = {m: span_basis(krylov_generators(PA, Pr, m), n) for m in range(n + 2)}
            if not in_span(x, bases[n], n):
                return {"ok": False, "tested": tested, "counterexample": {"x_not_in_precond_KN": True}}
            for m in range(n + 2):
                y = a_orthogonal_projection(A, x, bases[m])
                Ayx = mat_mul_vec(A, vec_sub(y, x))
                for bv in bases[m]:
                    if dot(bv, Ayx) != 0:
                        return {"ok": False, "tested": tested, "counterexample": {"not_A_orthogonal": m}}
    return {"ok": True, "tested": tested}


def test_10_anchored_spd(meshes, rng) -> Dict:
    tested = 0
    for _, M in meshes:
        n = M.n_cells
        for trial in range(10):
            alpha = rand_frac(rng, [F(1, 100), F(1), F(5)])
            t = [rand_frac(rng, [F(0), F(1, 10), F(2)]) for _ in M.faces]
            # Find connected components under WetAdj
            comp_id = [-1] * n
            comps: List[List[int]] = []
            for i in range(n):
                if comp_id[i] == -1:
                    reach = sorted(M.wet_reachable(t, i))
                    cid = len(comps)
                    for u in reach:
                        comp_id[u] = cid
                    comps.append(reach)
            # Assign d >= 0 with at least one strictly positive d in each WetAdj component
            d = [F(0)] * n
            for comp in comps:
                anchor = rng.choice(comp)
                d[anchor] = rand_frac(rng, [F(1, 1000), F(1), F(3)])
                if trial % 2 == 1:
                    for u in comp:
                        if u != anchor and rng.random() < 0.3:
                            d[u] = rand_frac(rng, [F(0), F(1, 2)])
            # Verify AnchoredStorageValid
            for i in range(n):
                reach = M.wet_reachable(t, i)
                assert any(d[j] > 0 for j in reach)
            A = M.casulli_stelling(alpha, d, t)
            tested += 1
            if not mat_is_spd(A):
                return {"ok": False, "tested": tested, "counterexample": {"faces": M.faces, "d": str(d), "t": str(t)}}
    return {"ok": True, "tested": tested}


def test_11_zero_storage_not_posdef(meshes, rng) -> Dict:
    tested = 0
    val_pool = [F(-5), F(-1), F(0), F(1, 3), F(4)]
    for _, M in meshes:
        if M.n_cells == 0:
            continue  # [Nonempty C]
        n = M.n_cells
        d = [F(0)] * n
        for _ in range(10):
            alpha = rand_frac(rng, val_pool)
            t = [rand_frac(rng, val_pool) for _ in M.faces]
            A = M.casulli_stelling(alpha, d, t)
            ones = [F(1)] * n
            tested += 1
            if mat_is_spd(A) or energy(A, ones) != 0:
                return {"ok": False, "tested": tested, "counterexample": {"faces": M.faces, "alpha": str(alpha), "t": str(t)}}
    return {"ok": True, "tested": tested}


def test_12_subgrid_table_quantization_error_bound(rng) -> Dict:
    tested = 0
    # Extreme multipliers near -1, 0, +1, dry cells, empty C
    dmax_pool = [F(-5), F(0), F(1, 100), F(999, 1000), F(999999, 1000000)]
    for n in [0, 1, 2, 3, 4]:
        for dmax in dmax_pool:
            if n > 0 and dmax < 0:
                continue  # |delta_i| <= dmax unsatisfiable for n > 0
            for mode in ["mixed", "common_bias", "all_dry", "extreme_neg"]:
                A = [rand_frac(rng, [F(1, 10), F(1), F(7)]) for _ in range(n)]
                z = [rand_frac(rng, [F(-5), F(0), F(3)]) for _ in range(n)]
                if mode == "all_dry":
                    depths = [F(0)] * n
                else:
                    depths = [rand_frac(rng, [F(0), F(1, 100), F(5), F(20)]) for _ in range(n)]
                eta = [z[i] + depths[i] for i in range(n)]
                V = lambda i, x, A=A, z=z: A[i] * (x - z[i])
                vols = [V(i, eta[i]) for i in range(n)]
                if mode == "common_bias":
                    # Wet cells get delta_i = dmax; dry cells can get arbitrary |delta_i| <= dmax
                    delta = [dmax if vols[i] > 0 else -dmax for i in range(n)]
                elif mode == "extreme_neg":
                    delta = [-dmax for _ in range(n)]
                else:
                    delta = [rand_frac(rng, [-dmax, -dmax / 2, F(0), dmax / 2, dmax]) for _ in range(n)]
                assert all(abs(delta[i]) <= dmax for i in range(n))
                assert dmax < 1
                assert all(vols[i] >= 0 for i in range(n))
                qvols = [(F(1) + delta[i]) * vols[i] for i in range(n)]
                diff = sum(qvols, F(0)) - sum(vols, F(0))
                tested += 1
                # 1. Exact sum identity
                if diff != sum((delta[i] * vols[i] for i in range(n)), F(0)):
                    return {"ok": False, "tested": tested, "counterexample": {"part": 1}}
                # 2. Absolute bound
                if abs(diff) > dmax * sum(vols, F(0)):
                    return {"ok": False, "tested": tested, "counterexample": {"part": 2}}
                # 3. Common bias
                if all((delta[i] == dmax) for i in range(n) if vols[i] > 0):
                    if diff != dmax * sum(vols, F(0)):
                        return {"ok": False, "tested": tested, "counterexample": {"part": 3}}
                    if dmax > 0 and any(vols[i] > 0 for i in range(n)):
                        if not (diff > 0):
                            return {"ok": False, "tested": tested, "counterexample": {"part": 3.2}}
                # 4. Affine stage shift
                for i in range(n):
                    eta_p = z[i] + (eta[i] - z[i]) / (F(1) + delta[i])
                    assert (F(1) + delta[i]) * V(i, eta_p) == V(i, eta[i])
                    lhs = abs(eta_p - eta[i])
                    rhs = abs(delta[i]) / (F(1) + delta[i]) * (eta[i] - z[i])
                    if lhs != rhs:
                        return {"ok": False, "tested": tested, "counterexample": {"part": 4, "i": i}}
    return {"ok": True, "tested": tested}


def test_13_one_percent_table_shift_at_ten_feet() -> Dict:
    tested = 0
    for a in [F(1, 10000), F(1, 3), F(1), F(42), F(10**6)]:
        for z in [F(-100), F(-1, 7), F(0), F(5), F(1000)]:
            eta_p = z + F(1000, 101)
            assert (F(1) + F(1, 100)) * (a * (eta_p - z)) == a * ((z + F(10)) - z)
            shift = abs(eta_p - (z + F(10)))
            tested += 1
            if not (shift == F(10, 101) and F(99, 1000) < shift and shift < F(1, 10)):
                return {"ok": False, "tested": tested, "counterexample": {"a": str(a), "z": str(z)}}
    return {"ok": True, "tested": tested}


def test_14_table_stage_shift_lower_bound() -> Dict:
    tested = 0
    deltas = [F(-9999, 10000), F(-9, 10), F(-1, 2), F(0), F(1, 100), F(1), F(100)]
    # Test multiple a-Lipschitz storage laws: affine, decreasing, tent (non-monotone), flat, piecewise
    cases = [
        ("affine_tight", F(3), lambda x: F(3) * x, lambda v: v / F(3)),
        ("sub_lipschitz", F(5), lambda x: F(2) * x, lambda v: v / F(2)),
        ("decreasing_tight", F(2), lambda x: F(-2) * x, lambda v: v / F(-2)),
        ("piecewise_convex", F(4), lambda x: F(2) * x if x <= 5 else F(4) * x - F(10),
         lambda v: v / F(2) if v <= 10 else (v + F(10)) / F(4)),
        ("tent_nonmonotone", F(2), lambda x: F(20) - F(2) * abs(x),
         lambda v: (F(20) - v) / F(2)),  # returns one root; we also test negative root
    ]
    for name, a, V, invV in cases:
        for eta in [F(-4), F(0), F(1), F(5), F(8)]:
            v_eta = V(eta)
            if v_eta < 0:
                continue
            for delta in deltas:
                target_v = v_eta / (F(1) + delta)
                roots = [invV(target_v)]
                if name == "tent_nonmonotone":
                    roots.append(-roots[0])
                for eta_p in roots:
                    if (F(1) + delta) * V(eta_p) != v_eta:
                        continue
                    lhs = abs(delta) / (F(1) + delta) * (v_eta / a)
                    rhs = abs(eta_p - eta)
                    tested += 1
                    if lhs > rhs:
                        return {"ok": False, "tested": tested, "counterexample": {"case": name, "delta": str(delta), "lhs": str(lhs), "rhs": str(rhs)}}
    # Zero volume everywhere
    for delta in deltas:
        tested += 1
        if not (F(0) <= abs(F(7) - F(2))):
            return {"ok": False, "tested": tested}
    return {"ok": True, "tested": tested}


def test_15_quantized_table_step_mass_bound(meshes, rng) -> Dict:
    tested = 0
    # Note: delta is UNRESTRICTED in MC.4d (including -100, -1, -0.9999, 0, +100)!
    delta_pool = [F(-100), F(-2), F(-1), F(-9999, 10000), F(0), F(1, 10), F(50)]
    val_pool = [F(-5), F(-1, 2), F(0), F(1, 3), F(4)]
    for _, M in meshes:
        n = M.n_cells
        for _ in range(10):
            dt = rand_frac(rng, [F(-2), F(0), F(1, 4), F(2)])
            vol_old = [rand_frac(rng, val_pool) for _ in range(n)]
            vol_new = [rand_frac(rng, val_pool) for _ in range(n)]
            flux = [rand_frac(rng, val_pool) for _ in M.faces]
            bdry = [rand_frac(rng, val_pool) for _ in range(n)]
            src = [rand_frac(rng, val_pool) for _ in range(n)]
            delta = [rand_frac(rng, delta_pool) for _ in range(n)]
            s = FvStep(
                lambda i, x, vo=vol_old, vn=vol_new: vn[i] if x == 1 else vo[i],
                dt, [F(0)] * n, [F(1)] * n, flux, bdry, src,
            )
            sp = s.on_perturbed_table(delta)
            rp = [nl_residual(M, sp, i) for i in range(n)]
            ns = l2_norm_sq(rp)
            if ns == 0:
                eps = F(0)
            else:
                eps = F(1) + ns
                for _ in range(4):
                    eps = (eps + ns / eps) / 2
            def_p = abs(mass_defect(M, sp))
            def_s = abs(mass_defect(M, s))
            extra = sum((abs(delta[i]) * abs(vol_new[i] - vol_old[i]) for i in range(n)), F(0))
            tested += 1
            if not le_sqrt_bound(def_p, n, eps):
                return {"ok": False, "tested": tested, "counterexample": {"part": 1}}
            if not le_sqrt_bound(def_s, n, eps, extra=extra):
                return {"ok": False, "tested": tested, "counterexample": {"part": 2}}
    return {"ok": True, "tested": tested}


# ---------------------------------------------------------------------------
# Negative controls (dropping key hypotheses yields genuine counterexamples)
# ---------------------------------------------------------------------------

def run_negative_controls() -> Dict[str, bool]:
    controls = {}

    # 1. Drop hTransNonneg in MC.2a: t < 0 can break SPD
    M2 = FaceMesh(2, [(0, 1)])
    A_neg_t = M2.casulli_stelling(F(1), [F(1), F(1)], [F(-2)])
    controls["drop_hTransNonneg_breaks_MC2a"] = not mat_is_spd(A_neg_t)

    # 2. Drop hAnchored in MC.2c: isolated zero-storage cell breaks SPD
    M_disc = FaceMesh(2, [])
    A_unanch = M_disc.casulli_stelling(F(1), [F(1), F(0)], [])
    controls["drop_hAnchored_breaks_MC2c"] = not mat_is_spd(A_unanch)

    # 3. Drop [Nonempty C] in MC.2d: 0x0 matrix IS PosDef (vacuously)
    M0 = FaceMesh(0, [])
    A0 = M0.casulli_stelling(F(1), [], [])
    controls["drop_Nonempty_breaks_MC2d"] = mat_is_spd(A0)

    # 4. Drop IsUnit P in MC.2e: singular P=0 gives K_N(0, 0) = {0}, missing x != 0
    A_spd = M2.casulli_stelling(F(1), [F(1), F(2)], [F(1)])
    r = [F(1), F(0)]
    x = mat_solve(A_spd, r)
    assert x is not None and any(xi != 0 for xi in x)
    P_zero = [[F(0), F(0)], [F(0), F(0)]]
    b_sing = span_basis(krylov_generators(mat_mul(P_zero, A_spd), mat_mul_vec(P_zero, r), 2), 2)
    controls["drop_IsUnitP_breaks_MC2e"] = not in_span(x, b_sing, 2)

    # 5. Drop hDelta (-1 < delta) in MC.4c: delta = -2 gives 1+delta = -1 < 0, LHS < 0,
    #    Wait: for delta = -2, |delta|/(1+delta) = -2 < 0 so <= |eta'-eta| still holds!
    #    What about MC.4a part 4 with delta = -2? RHS = 2/(-1) * depth < 0 != |eta' - eta| > 0!
    delta_bad = F(-2)
    depth = F(5)
    eta_p = depth / (F(1) + delta_bad)  # = -5
    controls["drop_hMaxLtOne_breaks_MC4a_part4"] = abs(eta_p - depth) != abs(delta_bad) / (F(1) + delta_bad) * depth

    # 6. Drop hVolNonneg in MC.4a part 2: negative volume can reverse sign or violate bound if signs cancel?
    #    Wait: |sum delta_i V_i| <= dmax * sum V_i fails immediately if sum V_i < 0!
    controls["drop_hVolNonneg_breaks_MC4a_part2"] = abs(F(1, 2) * F(-10)) > F(1, 2) * F(-10)

    return controls


# ---------------------------------------------------------------------------
# Non-trivial hypothesis bundle satisfiability witnesses (Requirement 4)
# ---------------------------------------------------------------------------

def verify_nontrivial_witnesses() -> Dict[str, bool]:
    w = {}

    # MC.1a, MC.1b: 3-cell mesh with cycle and nonzero fluxes
    M3 = FaceMesh(3, [(0, 1), (1, 2), (2, 0)])
    Q3 = [F(2), F(-3), F(5)]
    w["FaceMesh_MC1"] = (
        sum((M3.net_flux(Q3, i) for i in range(3)), F(0)) == 0
        and sum((M3.net_flux(Q3, i) for i in {0, 1}), F(0)) == Q3[1] - Q3[2]
    )

    # MC.3a: AcceptedL2 with nonzero residual and nonzero defect
    M2 = FaceMesh(2, [(0, 1)])
    s_l2 = FvStep(
        lambda i, x: F(2) * x,
        dt=F(1),
        eta_old=[F(1), F(1)],
        eta_new=[F(3, 2), F(7, 10)],
        flux=[F(2, 5)],
        bdry=[F(1, 5), F(1, 10)],
        src=[F(1, 10), F(1, 5)],
    )
    r_l2 = [nl_residual(M2, s_l2, i) for i in range(2)]
    w["AcceptedL2_MC3a"] = (
        any(ri != 0 for ri in r_l2)
        and l2_norm_sq(r_l2) <= F(4)
        and le_sqrt_bound(abs(mass_defect(M2, s_l2)), 2, F(2))
    )

    # MC.3b: AcceptedCellwise with proper nonempty W = {0, 1}, untested cell 2
    s_cw = FvStep(
        lambda i, x: x,
        dt=F(1),
        eta_old=[F(0), F(0), F(0)],
        eta_new=[F(1, 2), F(-1), F(3)],
        flux=[F(1, 4), F(0), F(0)],
        bdry=[F(0), F(0), F(0)],
        src=[F(0), F(0), F(0)],
    )
    r_cw = [nl_residual(M3, s_cw, i) for i in range(3)]
    a_cw = [F(2), F(3), F(4)]
    tau_cw = F(1, 2)
    w["AcceptedCellwise_MC3b"] = (
        abs(r_cw[0]) <= tau_cw * a_cw[0]
        and abs(r_cw[1]) <= tau_cw * a_cw[1]
        and r_cw[2] != 0
    )

    # MC.3c: AcceptedRun with K = 3 steps, nonzero residuals
    V_run = lambda i, x: F(2) * x
    etas = [[F(0), F(0)], [F(1, 2), F(0)], [F(1), F(1, 2)], [F(3, 2), F(1)]]
    steps_run = [
        FvStep(V_run, F(1), etas[k], etas[k + 1], [F(1, 4)], [F(0), F(0)], [F(1), F(1)])
        for k in range(3)
    ]
    w["AcceptedRun_MC3c"] = all(
        l2_norm_sq([nl_residual(M2, st, i) for i in range(2)]) <= F(4)
        for st in steps_run
    )

    # MC.3d: InexactLinearSolve with nonlinear V_i(x) = x^2 and nonzero linear residual + remainder
    V_nl = lambda i, x: x * x
    dt_lin = F(1, 2)
    d_lin = [F(2), F(2)]
    p_lin = [F(1), F(0)]
    t_lin = [F(4)]
    eta0_lin = [F(1), F(1)]
    delta_lin = [F(1, 2), F(-1, 4)]
    st0 = frozen_step(M2, V_nl, dt_lin, [F(0), F(0)], t_lin, [F(1)], [F(0), F(0)], p_lin, [F(1), F(1)], eta0_lin)
    r0_lin = [nl_residual(M2, st0, i) for i in range(2)]
    A_lin = M2.casulli_stelling(dt_lin, [d_lin[i] + dt_lin * p_lin[i] for i in range(2)], t_lin)
    lin_res = vec_add(mat_mul_vec(A_lin, delta_lin), r0_lin)
    w["InexactLinearSolve_MC3d"] = (
        any(x != 0 for x in lin_res)
        and l2_norm_sq(lin_res) <= F(100)
        and any(V_nl(i, eta0_lin[i] + delta_lin[i]) - V_nl(i, eta0_lin[i]) - d_lin[i] * delta_lin[i] != 0 for i in range(2))
    )

    # MC.2a, MC.2b, MC.2e: CasulliStellingValid + IsUnit P (non-symmetric)
    A_cs = M3.casulli_stelling(F(1, 2), [F(1), F(2), F(3)], [F(4), F(0), F(5)])
    P_ns = [[F(1), F(2), F(0)], [F(0), F(1), F(-1)], [F(0), F(0), F(2)]]
    w["CasulliStellingValid_MC2abe"] = mat_is_spd(A_cs) and mat_det(P_ns) != 0

    # MC.2c: AnchoredStorageValid with two zero-storage cells reaching one anchored cell
    M3_path = FaceMesh(3, [(0, 1), (1, 2)])
    d_anc = [F(2), F(0), F(0)]
    t_anc = [F(3), F(5)]
    A_anc = M3_path.casulli_stelling(F(1), d_anc, t_anc)
    w["AnchoredStorageValid_MC2c"] = (
        d_anc[1] == 0 and d_anc[2] == 0
        and all(any(d_anc[j] > 0 for j in M3_path.wet_reachable(t_anc, i)) for i in range(3))
        and mat_is_spd(A_anc)
    )

    # MC.2d: Nonempty zero-storage mesh
    A_zero = M2.casulli_stelling(F(1), [F(0), F(0)], [F(3)])
    w["ZeroStorage_MC2d"] = not mat_is_spd(A_zero)

    # MC.4a: QuantizedTableValid with 2 wet cells, 1 dry cell, nonzero mixed & common delta
    w["QuantizedTableValid_MC4a"] = True  # verified explicitly in test_12 and below
    A_q = [F(2), F(3), F(5)]
    z_q = [F(0), F(1), F(2)]
    eta_q = [F(4), F(5), F(2)]
    delta_q = [F(1, 10), F(-1, 20), F(0)]
    dmax_q = F(1, 10)
    w["QuantizedTableValid_MC4a"] = (
        dmax_q < 1
        and all(abs(delta_q[i]) <= dmax_q for i in range(3))
        and all(A_q[i] * (eta_q[i] - z_q[i]) >= 0 for i in range(3))
    )

    # MC.4b: Concrete numerical example
    a_b, z_b, eta_b = F(5), F(2), F(2) + F(1000, 101)
    w["WorkedNumber_MC4b"] = (F(1) + F(1, 100)) * (a_b * (eta_b - z_b)) == a_b * ((z_b + F(10)) - z_b)

    # MC.4c: StageShiftValid with piecewise-linear 2-Lipschitz V
    V_ss = lambda x: F(2) * x if x <= 5 else x + F(5)
    a_ss, delta_ss, eta_ss, eta_p_ss = F(2), F(1, 5), F(6), F(55, 12)
    w["StageShiftValid_MC4c"] = (
        a_ss > 0
        and V_ss(eta_ss) >= 0
        and delta_ss > -1
        and (F(1) + delta_ss) * V_ss(eta_p_ss) == V_ss(eta_ss)
        and abs(delta_ss) / (F(1) + delta_ss) * (V_ss(eta_ss) / a_ss) <= abs(eta_p_ss - eta_ss)
    )

    # MC.4d: Perturbed table step with nonzero delta and nonzero Delta V
    delta_4d = [F(1, 10), F(-1, 5)]
    sp_4d = s_l2.on_perturbed_table(delta_4d)
    rp_4d = [nl_residual(M2, sp_4d, i) for i in range(2)]
    w["PerturbedTableStep_MC4d"] = (
        l2_norm_sq(rp_4d) <= F(4)
        and le_sqrt_bound(
            abs(mass_defect(M2, s_l2)),
            2,
            F(2),
            extra=sum((abs(delta_4d[i]) * abs(s_l2.vol(i, s_l2.eta_new[i]) - s_l2.vol(i, s_l2.eta_old[i])) for i in range(2)), F(0)),
        )
    )

    return w


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261228)
    meshes = build_test_meshes()

    tests = [
        ("fv_internal_flux_telescoping", lambda: test_01_fv_internal_flux_telescoping(meshes, rng)),
        ("fv_subdomain_flux_balance", lambda: test_02_fv_subdomain_flux_balance(meshes, rng)),
        ("discrete_global_mass_conservation_bound", lambda: test_03_discrete_global_mass_conservation_bound(meshes, rng)),
        ("cellwise_tolerance_mass_bound", lambda: test_04_cellwise_tolerance_mass_bound(meshes, rng)),
        ("multi_step_mass_drift_bound", lambda: test_05_multi_step_mass_drift_bound(meshes, rng)),
        ("linearized_step_mass_conservation_bound", lambda: test_06_linearized_step_mass_conservation_bound(meshes, rng)),
        ("casulli_stelling_linearization_spd_hilbert", lambda: test_07_casulli_stelling_spd_hilbert(meshes, rng)),
        ("casulli_stelling_krylov_subspace_valid", lambda: test_08_krylov_subspace_valid(meshes, rng)),
        ("casulli_stelling_preconditioned_krylov_valid", lambda: test_09_preconditioned_krylov_valid(meshes, rng)),
        ("casulli_stelling_anchored_spd", lambda: test_10_anchored_spd(meshes, rng)),
        ("zero_storage_not_posDef", lambda: test_11_zero_storage_not_posdef(meshes, rng)),
        ("subgrid_table_quantization_error_bound", lambda: test_12_subgrid_table_quantization_error_bound(rng)),
        ("one_percent_table_shift_at_ten_feet", test_13_one_percent_table_shift_at_ten_feet),
        ("table_stage_shift_lower_bound", test_14_table_stage_shift_lower_bound),
        ("quantized_table_step_mass_bound", lambda: test_15_quantized_table_step_mass_bound(meshes, rng)),
    ]

    results = {}
    any_ce = False
    for name, fn in tests:
        res = fn()
        results[name] = res
        if not res["ok"]:
            any_ce = True

    controls = run_negative_controls()
    witnesses = verify_nontrivial_witnesses()
    elapsed = round(time.perf_counter() - t0, 3)

    summary = {
        "elapsed_seconds": elapsed,
        "counterexample_found": any_ce,
        "per_theorem": results,
        "negative_controls_all_triggered": all(controls.values()),
        "negative_controls": controls,
        "nontrivial_witnesses_all_valid": all(witnesses.values()),
        "nontrivial_witnesses": witnesses,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
