#!/usr/bin/env python3
"""
Targeted exact-rational stress tests for extreme regimes and bound tightness:
- Defective (non-diagonalizable Jordan block) P*A in MC.2e
- Extreme multipliers delta = -1 + 10^-12 in MC.4a, MC.4c and delta = -1, -10^6 in MC.4d
- Zero tolerance (eps = 0, tau = 0), negative dt = -10^6, singular/zero matrix A = 0 in MC.3d
- Exact equality (sharpness) checks for all inequality theorems
"""

from __future__ import annotations

import json
import time
from fractions import Fraction

from check_negations import (
    FaceMesh,
    FvStep,
    a_orthogonal_projection,
    dot,
    energy,
    frozen_step,
    in_span,
    krylov_generators,
    l2_norm_sq,
    le_sqrt_bound,
    mass_defect,
    mat_det,
    mat_mul,
    mat_mul_vec,
    mat_solve,
    nl_residual,
    span_basis,
    vec_add,
    vec_sub,
)

F = Fraction


def mat_inv(A):
    n = len(A)
    cols = []
    for j in range(n):
        e = [F(1) if i == j else F(0) for i in range(n)]
        c = mat_solve(A, e)
        assert c is not None
        cols.append(c)
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def check_defective_preconditioned_krylov() -> dict:
    """Construct P = J * A^{-1} so P*A = J is a single Jordan block (maximally defective)."""
    results = {}
    for n in [2, 3, 4]:
        faces = [(i, i + 1) for i in range(n - 1)] + [(0, 0)]
        M = FaceMesh(n, faces)
        A = M.casulli_stelling(F(1), [F(i + 1) for i in range(n)], [F(2)] * len(faces))
        Ainv = mat_inv(A)
        for lam in [F(1), F(-1), F(3, 2)]:
            J = [[lam if i == j else (F(1) if j == i + 1 else F(0)) for j in range(n)] for i in range(n)]
            P = mat_mul(J, Ainv)
            assert mat_det(P) != 0
            PA = mat_mul(P, A)
            assert PA == J
            # Test both cyclic vector and eigenvector r
            for r_name, r in [
                ("cyclic", [F(0)] * (n - 1) + [F(1)]),
                ("eigen", [F(1)] + [F(0)] * (n - 1)),
                ("mixed", [F(i + 1) * (F(-1) ** i) for i in range(n)]),
            ]:
                x = mat_solve(A, r)
                assert x is not None
                Pr = mat_mul_vec(P, r)
                bN = span_basis(krylov_generators(PA, Pr, n), n)
                assert in_span(x, bN, n), f"Failed membership for n={n}, lam={lam}, r={r_name}"
                for m in range(n + 2):
                    bm = span_basis(krylov_generators(PA, Pr, m), n)
                    y = a_orthogonal_projection(A, x, bm)
                    Ayx = mat_mul_vec(A, vec_sub(y, x))
                    assert all(dot(bv, Ayx) == 0 for bv in bm)
        results[f"jordan_block_n{n}"] = True
    return results


def check_extreme_multipliers_and_singular_mc3d() -> dict:
    out = {}

    # Extreme delta near -1 in MC.4a and MC.4c
    delta_ext = F(-1) + F(1, 10**12)
    dmax_ext = -delta_ext  # = 1 - 10^-12 < 1
    A_area, z, eta = F(3, 2), F(5), F(15)
    V = lambda x: A_area * (x - z)
    eta_p = z + (eta - z) / (F(1) + delta_ext)
    assert (F(1) + delta_ext) * V(eta_p) == V(eta)
    shift = abs(eta_p - eta)
    expected = abs(delta_ext) / (F(1) + delta_ext) * (eta - z)
    assert shift == expected
    assert abs(delta_ext) / (F(1) + delta_ext) * (V(eta) / A_area) <= shift
    out["extreme_delta_near_neg1_MC4ac"] = True

    # Extreme delta = -1 and -10^6 in MC.4d with zero tolerance eps = 0
    M = FaceMesh(3, [(0, 1), (1, 2), (2, 0), (1, 1)])
    dt = F(-10**6)
    flux = [F(3), F(-2), F(5), F(7)]
    bdry = [F(1), F(-1), F(0)]
    src = [F(0), F(0), F(0)]
    delta_bad = [F(-1), F(-10**6), F(10**6)]
    # Construct s so perturbed-table residual is identically zero (eps = 0)
    # Note for cell 0 with delta_0 = -1, (1 + delta_0) = 0, so residual on perturbed table is dt*(netFlux + bdry - src)
    # Set bdry_0 so netFlux_0 + bdry_0 - src_0 = 0
    bdry[0] = -M.net_flux(flux, 0) + src[0]
    vol_old = [F(10), F(20), F(30)]
    vol_new = [F(99), F(0), F(0)]  # cell 0 vol_new arbitrary since 1+delta_0 = 0!
    for i in [1, 2]:
        # (1 + delta_i) * (vol_new[i] - vol_old[i]) + dt * (netFlux + bdry - src) = 0
        vol_new[i] = vol_old[i] - (dt * (M.net_flux(flux, i) + bdry[i] - src[i])) / (F(1) + delta_bad[i])
    s = FvStep(lambda i, x: vol_new[i] if x == 1 else vol_old[i], dt, [F(0)] * 3, [F(1)] * 3, flux, bdry, src)
    sp = s.on_perturbed_table(delta_bad)
    rp = [nl_residual(M, sp, i) for i in range(3)]
    assert all(x == 0 for x in rp)
    assert mass_defect(M, sp) == 0
    extra = sum((abs(delta_bad[i]) * abs(vol_new[i] - vol_old[i]) for i in range(3)), F(0))
    assert abs(mass_defect(M, s)) <= extra
    out["extreme_delta_and_zero_eps_MC4d"] = True

    # Singular A = 0 matrix and dt = -10^6, epsLin = 0 in MC.3d
    d_zero = [F(0)] * 3
    p_zero = [F(0)] * 3
    t_zero = [F(0)] * 4
    q0 = [F(1), F(2), F(3), F(4)]
    g = [F(1), F(1), F(1)]
    S = [F(1), F(1), F(1)]
    # Make r0 = 0 identically by choosing V(i, eta) = V(i, etaOld) - dt * netFlux(q0, i)
    eta_old = [F(0)] * 3
    eta_cur = [F(1)] * 3
    delta_step = [F(5), F(-3), F(2)]
    base_diff = [-dt * M.net_flux(q0, i) for i in range(3)]
    V_nl = lambda i, x: F(0) if x == 0 else (base_diff[i] if x == 1 else base_diff[i] + F(i + 1) * x * x)
    st0 = frozen_step(M, V_nl, dt, eta_old, t_zero, q0, g, p_zero, S, eta_cur)
    r0 = [nl_residual(M, st0, i) for i in range(3)]
    assert all(x == 0 for x in r0)
    A_zero = M.casulli_stelling(dt, [F(0)] * 3, t_zero)
    assert all(all(c == 0 for c in row) for row in A_zero)
    # epsLin = 0 since A*delta + r0 = 0
    st1 = frozen_step(M, V_nl, dt, eta_old, t_zero, q0, g, p_zero, S, vec_add(eta_cur, delta_step))
    r1 = [nl_residual(M, st1, i) for i in range(3)]
    rem = [V_nl(i, eta_cur[i] + delta_step[i]) - V_nl(i, eta_cur[i]) - d_zero[i] * delta_step[i] for i in range(3)]
    assert r1 == rem
    assert abs(mass_defect(M, st1)) <= sum((abs(x) for x in rem), F(0))
    out["singular_zero_A_neg_dt_MC3d"] = True

    return out


def check_bound_tightness() -> dict:
    """Verify exact equality is attainable in inequality theorems."""
    tight = {}
    # MC.3a: uniform residuals r = [c, c, c, c] on N = 4 cells -> |defect| = 4c = sqrt(4) * (2c) = sqrt(N)*eps
    M4 = FaceMesh(4, [(0, 1), (1, 2), (2, 3)])
    s4 = FvStep(lambda i, x: F(3) if x == 1 else F(0), F(1), [F(0)] * 4, [F(1)] * 4, [F(0)] * 3, [F(0)] * 4, [F(0)] * 4)
    r4 = [nl_residual(M4, s4, i) for i in range(4)]
    assert r4 == [F(3)] * 4 and l2_norm_sq(r4) == F(36)  # eps = 6
    assert abs(mass_defect(M4, s4)) == F(12) == F(2) * F(6)  # sqrt(4) * 6 = 12
    tight["MC3a_equality_attained"] = True

    # MC.3b: all residuals positive, |r_i| = tau * a_i on W
    W = {0, 1}
    a = [F(2), F(3), F(1), F(1)]
    tau = F(1, 2)
    vals = [F(1), F(3, 2), F(4), F(5)]
    s_b = FvStep(lambda i, x: vals[i] if x == 1 else F(0), F(1), [F(0)] * 4, [F(1)] * 4, [F(0)] * 3, [F(0)] * 4, [F(0)] * 4)
    assert abs(mass_defect(M4, s_b)) == tau * (a[0] + a[1]) + vals[2] + vals[3]
    tight["MC3b_equality_attained"] = True

    # MC.2a coercivity: constant vector x = [1, 1, 1, 1] with uniform d = [2, 2, 2, 2]
    A4 = M4.casulli_stelling(F(5), [F(2)] * 4, [F(7), F(3), F(11)])
    ones = [F(1)] * 4
    assert energy(A4, ones) == F(2) * dot(ones, ones)
    tight["MC2a_coercivity_equality_attained"] = True

    # MC.4c: affine V(x) = a * x attains exact equality
    a_c, delta_c, eta_c = F(4), F(1, 3), F(12)
    eta_pc = eta_c / (F(1) + delta_c)
    assert abs(delta_c) / (F(1) + delta_c) * ((a_c * eta_c) / a_c) == abs(eta_pc - eta_c)
    tight["MC4c_equality_attained"] = True

    # MC.4d: eps = 0, uniform positive delta and positive Delta V attains exact equality
    delta_d = [F(1, 2)] * 4
    vol_new_d = [F(2)] * 4
    # Make perturbed-table residual = 0 via src = (1 + delta) * vol_new
    src_d = [F(3)] * 4
    s_d = FvStep(lambda i, x: vol_new_d[i] if x == 1 else F(0), F(1), [F(0)] * 4, [F(1)] * 4, [F(0)] * 3, [F(0)] * 4, src_d)
    assert mass_defect(M4, s_d.on_perturbed_table(delta_d)) == 0
    assert abs(mass_defect(M4, s_d)) == sum((abs(delta_d[i]) * abs(vol_new_d[i]) for i in range(4)), F(0))
    tight["MC4d_equality_attained"] = True

    return tight


def main() -> None:
    t0 = time.perf_counter()
    summary = {
        "elapsed_seconds": 0.0,
        "defective_preconditioned_krylov": check_defective_preconditioned_krylov(),
        "extreme_regimes": check_extreme_multipliers_and_singular_mc3d(),
        "tightness": check_bound_tightness(),
    }
    summary["elapsed_seconds"] = round(time.perf_counter() - t0, 3)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
