/*
 * fenchel_zero_solve_checker.c -- exact-integer O(n + m) Fenchel-Rockafellar zero-solve gap checker.
 *
 * FloodProofs L1.5c Proof-Carrying Trust Core, reference implementation.
 * SPDX-License-Identifier: MIT
 *
 * Pass structure (mirrors the left-to-right conjunction order of Lean `verifyZeroSolveGap`):
 *   0. argument / size / edge-index checks              (C-only; Lean `Fin` indices are total)
 *   1. every area A_i >= 1                               (Lean conjunct 1: 0 < area i)
 *   2. every conductance C_e >= 1                        (Lean conjunct 2: 0 < cond)
 *   3. divergence (B q)_i into div_scratch, then the exact telescoping identity sum_i (B q)_i = 0
 *   4. every dual forcing s_i = b_i - (B q)_i >= 0       (Lean conjunct 3)
 *   5. G_up = cell terms + edge terms, then G_up <= eps (Lean conjunct 4, sound upper bound)
 * Each pass is a single bounded for-loop over cells or edges: O(n + m) total, no recursion, no heap.
 */
#include "fenchel_zero_solve_checker.h"

/* ---- overflow-checked int64_t helpers: return 1 and store the result, or return 0 ---------- */

static int fzc_add(int64_t a, int64_t b, int64_t *r)
{
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return 0;
    }
    *r = a + b;
    return 1;
}

static int fzc_sub(int64_t a, int64_t b, int64_t *r)
{
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        return 0;
    }
    *r = a - b;
    return 1;
}

static int fzc_mul(int64_t a, int64_t b, int64_t *r)
{
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) {
                return 0;
            }
        } else {
            if (b < INT64_MIN / a) {
                return 0;
            }
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) {
                return 0;
            }
        } else {
            if (a != 0 && b < INT64_MAX / a) {
                return 0;
            }
        }
    }
    *r = a * b;
    return 1;
}

/* ceil(x / d) for x >= 0, d >= 1. No overflow: result <= x. */
static int64_t fzc_ceil_div_nonneg(int64_t x, int64_t d)
{
    int64_t qt = x / d;
    return (x % d != 0) ? qt + 1 : qt;
}

static void fzc_report_init(fzc_report *rep)
{
    rep->gap_upper = 0;
    rep->div_sum = 0;
    rep->first_bad = 0u;
}

fzc_status fzc_verify_zero_solve_gap(const fzc_instance *inst,
                                     const int64_t *eta_hat,
                                     const int64_t *q,
                                     int64_t eps_units,
                                     int64_t *div_scratch,
                                     fzc_report *report)
{
    size_t i;
    size_t e;
    size_t n;
    size_t m;
    int64_t total = 0;
    int64_t div_sum = 0;

    /* ---- pass 0: arguments, sizes, indices ------------------------------------------------ */
    if (report == NULL) {
        return FZC_ERR_NULL;
    }
    fzc_report_init(report);
    if (inst == NULL || eta_hat == NULL) {
        return FZC_ERR_NULL;
    }
    n = inst->n_cells;
    m = inst->n_edges;
    if (n > FZC_SIZE_MAX || m > FZC_SIZE_MAX) {
        return FZC_ERR_SIZE;
    }
    if (n > 0u && (inst->area == NULL || inst->bed == NULL || inst->rhs == NULL ||
                   div_scratch == NULL)) {
        return FZC_ERR_NULL;
    }
    if (m > 0u && (inst->edges == NULL || q == NULL)) {
        return FZC_ERR_NULL;
    }
    for (e = 0u; e < m; ++e) {
        if ((size_t)inst->edges[e].src >= n || (size_t)inst->edges[e].dst >= n) {
            report->first_bad = e;
            return FZC_ERR_INDEX;
        }
    }

    /* ---- pass 1: positive areas (Lean conjunct 1) ----------------------------------------- */
    for (i = 0u; i < n; ++i) {
        if (inst->area[i] <= 0) {
            report->first_bad = i;
            return FZC_REJECT_AREA;
        }
    }

    /* ---- pass 2: positive conductances (Lean conjunct 2) ---------------------------------- */
    for (e = 0u; e < m; ++e) {
        if (inst->edges[e].cond <= 0) {
            report->first_bad = e;
            return FZC_REJECT_COND;
        }
    }

    /* ---- pass 3: divergence (B q)_i and exact telescoping conservation -------------------- */
    for (i = 0u; i < n; ++i) {
        div_scratch[i] = 0;
    }
    for (e = 0u; e < m; ++e) {
        size_t s = (size_t)inst->edges[e].src;
        size_t d = (size_t)inst->edges[e].dst;
        /* Lean ratEdgeDiv: +q_e at src, -q_e at dst (a self-loop contributes 0). */
        if (!fzc_add(div_scratch[s], q[e], &div_scratch[s])) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_sub(div_scratch[d], q[e], &div_scratch[d])) {
            return FZC_ERR_OVERFLOW;
        }
    }
    for (i = 0u; i < n; ++i) {
        if (!fzc_add(div_sum, div_scratch[i], &div_sum)) {
            return FZC_ERR_OVERFLOW;
        }
    }
    report->div_sum = div_sum;
    if (div_sum != 0) {
        return FZC_ERR_CONSERVATION;
    }

    /* ---- pass 4: dual admissibility s_i = b_i - (B q)_i >= 0 (Lean conjunct 3) ------------ */
    for (i = 0u; i < n; ++i) {
        int64_t s;
        if (!fzc_sub(inst->rhs[i], div_scratch[i], &s)) {
            return FZC_ERR_OVERFLOW;
        }
        if (s < 0) {
            report->first_bad = i;
            return FZC_REJECT_DUAL;
        }
    }

    /* ---- pass 5a: cell terms  A d^2 + 2 s z - 2 eta s + ceil(s^2 / A) ---------------------- */
    for (i = 0u; i < n; ++i) {
        int64_t a = inst->area[i];
        int64_t z = inst->bed[i];
        int64_t eta = eta_hat[i];
        int64_t s;
        int64_t d;
        int64_t t1;
        int64_t t2;
        int64_t t3;
        int64_t t4;
        int64_t cell;

        if (!fzc_sub(inst->rhs[i], div_scratch[i], &s)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_sub(eta, z, &d)) {
            return FZC_ERR_OVERFLOW;
        }
        if (d < 0) {
            d = 0; /* Lean ratPsi: max 0 (x - z) */
        }
        if (!fzc_mul(d, d, &t1) || !fzc_mul(a, t1, &t1)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_mul(s, z, &t2) || !fzc_mul(2, t2, &t2)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_mul(eta, s, &t3) || !fzc_mul(2, t3, &t3)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_mul(s, s, &t4)) {
            return FZC_ERR_OVERFLOW;
        }
        t4 = fzc_ceil_div_nonneg(t4, a); /* s*s >= 0, a >= 1: rounds the fraction UP */
        if (!fzc_add(t1, t2, &cell) || !fzc_sub(cell, t3, &cell) || !fzc_add(cell, t4, &cell)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_add(total, cell, &total)) {
            return FZC_ERR_OVERFLOW;
        }
    }

    /* ---- pass 5b: edge terms  ceil((C (eta_src - eta_dst) - q)^2 / C) --------------------- */
    for (e = 0u; e < m; ++e) {
        int64_t c = inst->edges[e].cond;
        int64_t grad;
        int64_t r;
        int64_t r2;

        if (!fzc_sub(eta_hat[inst->edges[e].src], eta_hat[inst->edges[e].dst], &grad)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_mul(c, grad, &r) || !fzc_sub(r, q[e], &r)) {
            return FZC_ERR_OVERFLOW;
        }
        if (!fzc_mul(r, r, &r2)) {
            return FZC_ERR_OVERFLOW;
        }
        r2 = fzc_ceil_div_nonneg(r2, c);
        if (!fzc_add(total, r2, &total)) {
            return FZC_ERR_OVERFLOW;
        }
    }

    report->gap_upper = total;
    return (total <= eps_units) ? FZC_ACCEPT : FZC_REJECT_GAP;
}
