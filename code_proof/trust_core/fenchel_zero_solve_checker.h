/*
 * fenchel_zero_solve_checker.h -- exact-integer O(n + m) Fenchel-Rockafellar zero-solve gap checker.
 *
 * FloodProofs L1.5c Proof-Carrying Trust Core, reference implementation.
 * SPDX-License-Identifier: MIT
 *
 * C99 counterpart of the computable Lean checker `verifyZeroSolveGap` (statement FC.6, gap
 * definition FC.2, skipping soundness FC.3) in the frozen L1 domain `fenchel_zero_solve_cert`.
 * Strict C99, no heap, no floating point, no external dependencies. Every signed operation goes
 * through an overflow-checked helper; an overflow is reported, never wrapped.
 *
 * Fixed-point encoding (one shared grid 1/S, S >= 1, chosen by the caller and never passed in):
 *   real eta_i = eta_hat[i] / S      real z_i = bed[i] / S       real b_i = rhs[i] / S
 *   real q_e   = q[e] / S            area A_i = area[i]  (integer, >= 1)
 *   conductance C_e = edges[e].cond  (integer, >= 1)
 * With this encoding, 2 * S^2 * E_dual(eta, q) is the integer-plus-fractions quantity
 *   G = sum_i [ A_i d_i^2 + 2 s_i z_i - 2 eta_i s_i + s_i^2 / A_i ]
 *     + sum_e [ (C_e (eta_src - eta_dst) - q_e)^2 / C_e ]
 * where s_i = rhs_i - (B q)_i and d_i = max(0, eta_i - z_i), all in grid units. The checker
 * evaluates an integer UPPER bound G_up >= G by rounding each of the two fractional families up
 * (ceiling division), and compares G_up <= eps_units, where eps_units = 2 * S^2 * eps.
 *
 * Soundness direction (the only direction claimed): FZC_ACCEPT implies that the exact rational
 * Lean checker `verifyZeroSolveGap` returns true on the same instance rescaled by 1/S, because
 *   E_dual = G / (2 S^2) <= G_up / (2 S^2) <= eps_units / (2 S^2) = eps.
 * The converse does not hold: the C checker may reject (overflow, ceiling slack of at most
 * (n + m) grid units, or out-of-range indices) where the rational checker would accept.
 */
#ifndef FLOODPROOFS_FENCHEL_ZERO_SOLVE_CHECKER_H
#define FLOODPROOFS_FENCHEL_ZERO_SOLVE_CHECKER_H

#include <stddef.h>
#include <stdint.h>

/* Oriented active face: flux q_e > 0 flows from src to dst; cond is the integer conductance C_e. */
typedef struct {
    uint32_t src;
    uint32_t dst;
    int64_t cond;
} fzc_edge;

/* Read-only network instance (mirrors Lean `RatSubgridInstance n m` on the 1/S grid). */
typedef struct {
    size_t n_cells;
    size_t n_edges;
    const int64_t *area;   /* n_cells entries, A_i (integer)                  */
    const int64_t *bed;    /* n_cells entries, z_i in grid units              */
    const int64_t *rhs;    /* n_cells entries, b_i in grid units              */
    const fzc_edge *edges; /* n_edges entries                                 */
} fzc_instance;

typedef enum {
    FZC_ACCEPT = 0,           /* all four Lean conjuncts hold and G_up <= eps_units          */
    FZC_REJECT_AREA = 1,      /* some A_i <= 0            (Lean conjunct 1 false)              */
    FZC_REJECT_COND = 2,      /* some C_e <= 0            (Lean conjunct 2 false)              */
    FZC_REJECT_DUAL = 3,      /* some s_i < 0             (Lean conjunct 3 false)              */
    FZC_REJECT_GAP = 4,       /* G_up > eps_units         (gap bound not established)          */
    FZC_ERR_NULL = 5,         /* a required pointer is NULL                                    */
    FZC_ERR_SIZE = 6,         /* n_cells or n_edges exceeds FZC_SIZE_MAX                       */
    FZC_ERR_INDEX = 7,        /* an edge endpoint is >= n_cells                                */
    FZC_ERR_OVERFLOW = 8,     /* an intermediate value would leave int64_t                     */
    FZC_ERR_CONSERVATION = 9  /* sum_i (B q)_i != 0 (telescoping identity violated)            */
} fzc_status;

/* Largest accepted n_cells and n_edges (keeps indices in uint32_t and loops bounded). */
#define FZC_SIZE_MAX ((size_t)4294967295u)

/* Diagnostics written on every return path that reaches the corresponding pass. */
typedef struct {
    int64_t gap_upper;  /* G_up in units of 1 / (2 S^2); valid when status is ACCEPT or REJECT_GAP */
    int64_t div_sum;    /* sum_i (B q)_i; must be exactly 0                                         */
    size_t first_bad;   /* index of the first offending cell/edge for REJECT_* / ERR_INDEX          */
} fzc_report;

/*
 * Preconditions (checked unless stated otherwise):
 *   P1  inst, eta_hat, report non-NULL; if n_cells > 0 then area, bed, rhs, div_scratch non-NULL;
 *       if n_edges > 0 then inst->edges and q non-NULL
 *   P2  n_cells <= FZC_SIZE_MAX and n_edges <= FZC_SIZE_MAX
 *   P3  every edge endpoint < n_cells
 *   P4  (caller obligation, unchecked) div_scratch has n_cells writable elements and does not
 *       overlap report or any input. The report must also be disjoint from all inputs.
 * Postconditions:
 *   Q1  return value is FZC_ACCEPT only if every A_i >= 1, every C_e >= 1, every s_i >= 0 and
 *       G_up <= eps_units, with G_up >= G (exact), computed without any wrap-around
 *   Q2  sum_i (B q)_i == 0 whenever the checker reaches the gap pass
 *   Q3  no input array is modified; only div_scratch[0 .. n_cells) and *report are written
 * Cost: O(n_cells + n_edges) time, O(1) extra space beyond div_scratch, zero linear solves.
 */
fzc_status fzc_verify_zero_solve_gap(const fzc_instance *inst,
                                     const int64_t *eta_hat,
                                     const int64_t *q,
                                     int64_t eps_units,
                                     int64_t *div_scratch,
                                     fzc_report *report);

#endif /* FLOODPROOFS_FENCHEL_ZERO_SOLVE_CHECKER_H */
