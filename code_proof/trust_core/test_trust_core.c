/*
 * test_trust_core.c -- deterministic C99 smoke and contract tests for the L1.5c Trust Core.
 *
 * SPDX-License-Identifier: MIT
 *
 * Build and run (what gate/code_proof_gate.sh --compile does):
 *   gcc -std=c99 -Wall -Wextra -Werror -pedantic -O2 -o test_trust_core \
 *       test_trust_core.c rtz_q016_quantizer.c fenchel_zero_solve_checker.c
 *   ./test_trust_core
 * Exit status 0 iff every check passes. Output is one line per check group plus a summary line.
 *
 * These are L2-style tests (finite, executed on the compiled binary). They are evidence about the
 * tested inputs only and do not replace the L1.5c ProofCert theorems described in
 * SPEC_CONTRACTS.md.
 */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "fenchel_zero_solve_checker.h"
#include "rtz_q016_quantizer.h"

static unsigned long g_checks = 0ul;
static unsigned long g_failures = 0ul;

static void check(int cond, const char *what)
{
    ++g_checks;
    if (!cond) {
        ++g_failures;
        printf("  FAIL: %s\n", what);
    }
}

/* Deterministic 64-bit LCG (Knuth MMIX constants); unsigned arithmetic wraps by definition. */
static uint64_t g_lcg = 20261216u;
static uint64_t lcg_next(void)
{
    g_lcg = g_lcg * 6364136223846793005u + 1442695040888963407u;
    return g_lcg >> 11;
}

/* ------------------------------------------------------------------------------------------ */
/* RTZ quantizer tests                                                                         */
/* ------------------------------------------------------------------------------------------ */

/* Exact floor contract Q1 for one entry, checked with 64-bit unsigned products (no wrap here:
 * all values used by the tests are far below 2^47). */
static int rtz_floor_ok(uint64_t q, uint64_t mag, uint64_t diag, unsigned frac_bits)
{
    uint64_t lhs = q * diag;
    uint64_t mid = mag << frac_bits;
    uint64_t rhs = (q + 1u) * diag;
    return lhs <= mid && mid < rhs;
}

static void test_rtz_exhaustive_single_entry(void)
{
    int64_t d;
    int64_t o;
    unsigned long before = g_failures;
    for (d = 1; d <= 96; ++d) {
        for (o = -(d - 1); o <= d - 1; ++o) {
            uint16_t q16 = 0u;
            uint8_t q8 = 0u;
            uint8_t neg = 9u;
            uint32_t slack = 0u;
            uint64_t mag = (uint64_t)(o < 0 ? -o : o);
            rtz_status st = rtz_q016_quantize_row(d, &o, 1u, &q16, &neg, &slack);
            check(st == RTZ_OK, "rtz16 single entry accepted");
            check(rtz_floor_ok(q16, mag, (uint64_t)d, 16u), "rtz16 Q1 exact floor");
            check(neg == (uint8_t)(o < 0), "rtz16 Q2 sign");
            check(slack == 65536u - q16 && slack >= 1u, "rtz16 Q3 slack");
            st = rtz_q08_quantize_row(d, &o, 1u, &q8, &neg, &slack);
            check(st == RTZ_OK, "rtz8 single entry accepted");
            check(rtz_floor_ok(q8, mag, (uint64_t)d, 8u), "rtz8 Q1 exact floor");
            check(slack == 256u - q8 && slack >= 1u, "rtz8 Q3 slack");
        }
    }
    printf("[%s] rtz exhaustive single-entry rows, diag 1..96\n",
           g_failures == before ? "PASS" : "FAIL");
}

static void test_rtz_worked_example(void)
{
    const int64_t off[3] = { -3, 2, 1 };
    uint16_t q16[3];
    uint8_t q8[3];
    uint8_t neg[3];
    uint32_t slack = 0u;
    unsigned long before = g_failures;

    check(rtz_q016_quantize_row(7, off, 3u, q16, neg, &slack) == RTZ_OK, "worked row accepted");
    /* floor(3*65536/7)=28086, floor(2*65536/7)=18724, floor(65536/7)=9362 */
    check(q16[0] == 28086 && q16[1] == 18724 && q16[2] == 9362, "worked Q0.16 values");
    check(neg[0] == 1 && neg[1] == 0 && neg[2] == 0, "worked signs");
    check(slack == 65536u - (28086u + 18724u + 9362u), "worked Q0.16 slack");
    check(rtz_q08_quantize_row(7, off, 3u, q8, neg, &slack) == RTZ_OK, "worked Q0.8 accepted");
    /* floor(768/7)=109, floor(512/7)=73, floor(256/7)=36 */
    check(q8[0] == 109 && q8[1] == 73 && q8[2] == 36, "worked Q0.8 values");
    check(slack == 256u - (109u + 73u + 36u), "worked Q0.8 slack");
    printf("[%s] rtz worked example diag=7 off={-3,2,1}\n", g_failures == before ? "PASS" : "FAIL");
}

static void test_rtz_random_sdd_rows(void)
{
    int trial;
    unsigned long before = g_failures;
    for (trial = 0; trial < 20000; ++trial) {
        int64_t off[16];
        uint16_t q16[16];
        uint8_t neg[16];
        uint32_t slack = 0u;
        size_t len = (size_t)(lcg_next() % 16u) + 1u;
        uint64_t sum = 0u;
        uint64_t qsum = 0u;
        size_t j;
        int64_t diag;
        for (j = 0u; j < len; ++j) {
            int64_t mag = (int64_t)(lcg_next() % 1000000u);
            off[j] = (lcg_next() & 1u) ? -mag : mag;
            sum += (uint64_t)mag;
        }
        diag = (int64_t)sum + 1 + (int64_t)(lcg_next() % 1000u); /* strictly dominant */
        check(rtz_q016_quantize_row(diag, off, len, q16, neg, &slack) == RTZ_OK,
              "random SDD row accepted");
        for (j = 0u; j < len; ++j) {
            uint64_t mag = (uint64_t)(off[j] < 0 ? -off[j] : off[j]);
            check(rtz_floor_ok(q16[j], mag, (uint64_t)diag, 16u), "random Q1 exact floor");
            qsum += q16[j];
        }
        check(qsum <= 65535u && slack == 65536u - qsum, "random Q3 SDD kept");
    }
    printf("[%s] rtz 20000 deterministic random SDD rows\n", g_failures == before ? "PASS" : "FAIL");
}

static void test_rtz_rejections(void)
{
    int64_t off[2] = { 3, -4 };
    uint16_t q16[2] = { 7u, 7u };
    uint8_t neg[2] = { 7u, 7u };
    uint32_t slack = 12345u;
    int64_t big = RTZ_MAG_MAX + 1;
    int64_t minv = INT64_MIN;
    unsigned long before = g_failures;

    check(rtz_q016_quantize_row(7, off, 2u, q16, neg, &slack) == RTZ_ERR_NOT_SDD,
          "sum |o| == diag rejected (not strict)");
    check(q16[0] == 7 && q16[1] == 7 && neg[0] == 7 && slack == 12345u,
          "no partial output on rejection");
    check(rtz_q016_quantize_row(0, off, 2u, q16, neg, &slack) == RTZ_ERR_DIAG, "diag 0 rejected");
    check(rtz_q016_quantize_row(-5, off, 2u, q16, neg, &slack) == RTZ_ERR_DIAG, "diag < 0 rejected");
    check(rtz_q016_quantize_row(RTZ_MAG_MAX + 1, off, 2u, q16, neg, &slack) == RTZ_ERR_DIAG,
          "diag > 2^47 rejected");
    check(rtz_q016_quantize_row(RTZ_MAG_MAX, &big, 1u, q16, neg, &slack) == RTZ_ERR_RANGE,
          "|o| > 2^47 rejected");
    check(rtz_q016_quantize_row(RTZ_MAG_MAX, &minv, 1u, q16, neg, &slack) == RTZ_ERR_RANGE,
          "INT64_MIN rejected without negation");
    check(rtz_q016_quantize_row(9, NULL, 2u, q16, neg, &slack) == RTZ_ERR_NULL, "NULL off rejected");
    check(rtz_q016_quantize_row(9, off, RTZ_ROW_MAX + 1u, q16, neg, &slack) == RTZ_ERR_LENGTH,
          "len > 2^16 rejected");
    check(rtz_q016_quantize_row(9, NULL, 0u, NULL, NULL, &slack) == RTZ_OK && slack == 65536u,
          "empty row accepted with full slack");
    {
        /* Largest admissible magnitudes: |o| = 2^47 - 1 < diag = 2^47. */
        int64_t edge_o = RTZ_MAG_MAX - 1;
        uint16_t qe = 0u;
        uint8_t ne = 0u;
        check(rtz_q016_quantize_row(RTZ_MAG_MAX, &edge_o, 1u, &qe, &ne, &slack) == RTZ_OK,
              "extreme magnitude accepted");
        check(qe == 65535 && slack == 1u, "extreme magnitude floors to 65535 with slack 1");
    }
    printf("[%s] rtz precondition rejections and extremes\n", g_failures == before ? "PASS" : "FAIL");
}

/* ------------------------------------------------------------------------------------------ */
/* Fenchel zero-solve checker tests                                                            */
/* ------------------------------------------------------------------------------------------ */

/* Grid S = 100. Builds Lean `mkCascadeNetwork 3` (5 cells, 4 faces) on that grid:
 *   area_i = i + 1, bed_i = (4 - i)/2, cond_e = e + 2, q_ref_e = cond_e / 2,
 *   eta_ref_i = bed_i + 1, rhs_i = area_i * max(0, eta_ref_i - bed_i) + (B q_ref)_i. */
#define CASCADE_N 5
#define CASCADE_M 4
#define GRID_S 100

typedef struct {
    int64_t area[CASCADE_N];
    int64_t bed[CASCADE_N];
    int64_t rhs[CASCADE_N];
    int64_t eta_ref[CASCADE_N];
    int64_t q_ref[CASCADE_M];
    fzc_edge edges[CASCADE_M];
    fzc_instance inst;
} cascade;

static void build_cascade(cascade *c)
{
    int i;
    int e;
    int64_t div[CASCADE_N];
    for (i = 0; i < CASCADE_N; ++i) {
        c->area[i] = i + 1;
        c->bed[i] = (int64_t)(CASCADE_N - 1 - i) * GRID_S / 2;
        c->eta_ref[i] = c->bed[i] + GRID_S;
        div[i] = 0;
    }
    for (e = 0; e < CASCADE_M; ++e) {
        c->edges[e].src = (uint32_t)e;
        c->edges[e].dst = (uint32_t)(e + 1);
        c->edges[e].cond = e + 2;
        c->q_ref[e] = (int64_t)(e + 2) * GRID_S / 2;
        div[e] += c->q_ref[e];
        div[e + 1] -= c->q_ref[e];
    }
    for (i = 0; i < CASCADE_N; ++i) {
        c->rhs[i] = c->area[i] * (c->eta_ref[i] - c->bed[i]) + div[i];
    }
    c->inst.n_cells = CASCADE_N;
    c->inst.n_edges = CASCADE_M;
    c->inst.area = c->area;
    c->inst.bed = c->bed;
    c->inst.rhs = c->rhs;
    c->inst.edges = c->edges;
}

static void test_fzc_cascade5(void)
{
    cascade c;
    int64_t pred[CASCADE_N];
    int64_t scratch[CASCADE_N];
    fzc_report rep;
    fzc_status st;
    int i;
    unsigned long before = g_failures;
    /* eps = 1/250 on grid S = 100: eps_units = 2 * S^2 / 250 = 80. */
    const int64_t eps_units = (int64_t)2 * GRID_S * GRID_S / 250;

    build_cascade(&c);
    check(c.rhs[0] == 200 && c.rhs[1] == 250 && c.rhs[2] == 350 && c.rhs[3] == 450 &&
              c.rhs[4] == 250,
          "cascade rhs matches hand derivation");
    for (i = 0; i < CASCADE_N; ++i) {
        /* Lean mkCascadePred: eta_ref +/- 1/100, i.e. +/- 1 grid unit (even +, odd -). */
        pred[i] = c.eta_ref[i] + ((i % 2 == 0) ? 1 : -1);
    }
    st = fzc_verify_zero_solve_gap(&c.inst, pred, c.q_ref, eps_units, scratch, &rep);
    /* Exact: cells sum_i A_i * 1^2 = 15, faces sum_e 4 C_e = 56, total 71 (= 2 S^2 * 0.00355). */
    check(st == FZC_ACCEPT, "cascade5 predictor accepted at eps = 1/250 (FC.6b instance)");
    check(rep.gap_upper == 71, "cascade5 gap upper bound is exactly 71 units");
    check(rep.div_sum == 0, "cascade5 telescoping conservation");
    st = fzc_verify_zero_solve_gap(&c.inst, pred, c.q_ref, 70, scratch, &rep);
    check(st == FZC_REJECT_GAP && rep.gap_upper == 71, "cascade5 rejected at 70 units");
    st = fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, c.q_ref, 0, scratch, &rep);
    check(st == FZC_ACCEPT && rep.gap_upper == 0, "exact root has zero gap (FC.2b instance)");
    printf("[%s] fenchel cascade5 (Lean mkCascadeNetwork 3) on grid S=100\n",
           g_failures == before ? "PASS" : "FAIL");
}

static void test_fzc_rejections(void)
{
    cascade c;
    int64_t scratch[CASCADE_N];
    int64_t q_bad[CASCADE_M];
    fzc_report rep;
    int e;
    unsigned long before = g_failures;

    build_cascade(&c);
    c.area[2] = 0;
    check(fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, c.q_ref, 1000, scratch, &rep) ==
              FZC_REJECT_AREA && rep.first_bad == 2u,
          "zero area rejected (conjunct 1)");
    build_cascade(&c);
    c.edges[3].cond = 0;
    check(fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, c.q_ref, 1000, scratch, &rep) ==
              FZC_REJECT_COND && rep.first_bad == 3u,
          "zero conductance rejected (conjunct 2, Control C3 guard)");
    build_cascade(&c);
    for (e = 0; e < CASCADE_M; ++e) {
        q_bad[e] = c.q_ref[e];
    }
    q_bad[0] += 1000; /* pushes cell 0 dual forcing below zero */
    check(fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, q_bad, 1000000, scratch, &rep) ==
              FZC_REJECT_DUAL && rep.first_bad == 0u,
          "negative dual forcing rejected (conjunct 3)");
    build_cascade(&c);
    c.edges[1].dst = CASCADE_N;
    check(fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, c.q_ref, 1000, scratch, &rep) ==
              FZC_ERR_INDEX && rep.first_bad == 1u,
          "out-of-range edge endpoint rejected");
    build_cascade(&c);
    c.area[0] = INT64_MAX / 2;
    {
        int64_t eta[CASCADE_N];
        int i;
        for (i = 0; i < CASCADE_N; ++i) {
            eta[i] = c.eta_ref[i];
        }
        eta[0] = c.bed[0] + 1000000; /* A d^2 leaves int64_t */
        check(fzc_verify_zero_solve_gap(&c.inst, eta, c.q_ref, INT64_MAX, scratch, &rep) ==
                  FZC_ERR_OVERFLOW,
              "overflowing cell term reported, never wrapped");
    }
    build_cascade(&c);
    check(fzc_verify_zero_solve_gap(&c.inst, NULL, c.q_ref, 0, scratch, &rep) == FZC_ERR_NULL,
          "NULL eta rejected");
    check(fzc_verify_zero_solve_gap(&c.inst, c.eta_ref, c.q_ref, 0, scratch, NULL) == FZC_ERR_NULL,
          "NULL report rejected");
    printf("[%s] fenchel conjunct-order rejections and overflow guards\n",
           g_failures == before ? "PASS" : "FAIL");
}

static void test_fzc_ceiling_slack(void)
{
    /* One cell, no faces: A = 3, z = 0, b = 1, eta = 0.  Exact 2 S^2 E_dual = s^2 / A = 1/3,
     * so the sound upper bound is ceil(1/3) = 1 unit; eps 1 accepts, eps 0 rejects (as Lean does,
     * because the exact gap 1/3 > 0). */
    const int64_t area[1] = { 3 };
    const int64_t bed[1] = { 0 };
    const int64_t rhs[1] = { 1 };
    const int64_t eta[1] = { 0 };
    int64_t scratch[1];
    fzc_instance inst;
    fzc_report rep;
    unsigned long before = g_failures;

    memset(&inst, 0, sizeof inst);
    inst.n_cells = 1u;
    inst.n_edges = 0u;
    inst.area = area;
    inst.bed = bed;
    inst.rhs = rhs;
    inst.edges = NULL;
    check(fzc_verify_zero_solve_gap(&inst, eta, NULL, 1, scratch, &rep) == FZC_ACCEPT &&
              rep.gap_upper == 1,
          "ceiling of 1/3 is 1 unit, accepted at eps 1");
    check(fzc_verify_zero_solve_gap(&inst, eta, NULL, 0, scratch, &rep) == FZC_REJECT_GAP,
          "rejected at eps 0 (exact gap 1/3 > 0)");
    printf("[%s] fenchel sound ceiling rounding\n", g_failures == before ? "PASS" : "FAIL");
}

int main(void)
{
    test_rtz_exhaustive_single_entry();
    test_rtz_worked_example();
    test_rtz_random_sdd_rows();
    test_rtz_rejections();
    test_fzc_cascade5();
    test_fzc_rejections();
    test_fzc_ceiling_slack();
    printf("SUMMARY: %s (%lu checks, %lu failures)\n", g_failures == 0ul ? "PASS" : "FAIL",
           g_checks, g_failures);
    return g_failures == 0ul ? 0 : 1;
}
