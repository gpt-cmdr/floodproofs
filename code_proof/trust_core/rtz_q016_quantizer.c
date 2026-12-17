/*
 * rtz_q016_quantizer.c -- exact round-toward-zero row-normalized SDD quantizer (Q0.16 / Q0.8).
 *
 * FloodProofs L1.5c Proof-Carrying Trust Core, reference implementation.
 * SPDX-License-Identifier: MIT
 *
 * Design notes for the L1.5c (ProofCert / CompCert Csem) lane:
 *   - Two passes. Pass 1 validates every precondition and accumulates sum |o_j| exactly; it never
 *     writes an output. Pass 2 runs only after pass 1 succeeded, so an error leaves the caller's
 *     buffers untouched (no partial output).
 *   - All magnitudes are converted to uint64_t after the range check |o_j| <= 2^47, so negation of
 *     INT64_MIN can never occur and |o_j| << 16 <= 2^63 cannot overflow.
 *   - The running sum is bounded: len <= 2^16 and each term <= 2^47 give sum <= 2^63 < 2^64, and
 *     the loop exits early as soon as sum >= diag anyway.
 *   - Csem treats signed overflow as wrap-around rather than undefined behaviour, so a Csem
 *     "no UB" theorem alone would NOT rule out wrap-around. This file therefore avoids signed
 *     arithmetic on data values entirely after the range checks; the functional-correctness
 *     statement (SPEC_CONTRACTS.md, RTZ.Q1-Q3) is what pins the exact floor semantics.
 */
#include "rtz_q016_quantizer.h"

/* |x| as uint64_t for x in [-RTZ_MAG_MAX, RTZ_MAG_MAX]; caller has range-checked x. */
static uint64_t rtz_abs_checked(int64_t x)
{
    return (x < 0) ? (uint64_t)(-x) : (uint64_t)x;
}

/* Pass 1: validate preconditions P1-P5 without writing any output. */
static rtz_status rtz_validate(int64_t diag, const int64_t *off, size_t len,
                               const void *q_out, const uint8_t *neg_out)
{
    size_t j;
    uint64_t sum = 0u;
    uint64_t udiag;

    if (diag <= 0 || diag > RTZ_MAG_MAX) {
        return RTZ_ERR_DIAG;
    }
    if (len > RTZ_ROW_MAX) {
        return RTZ_ERR_LENGTH;
    }
    if (len > 0u && (off == NULL || q_out == NULL || neg_out == NULL)) {
        return RTZ_ERR_NULL;
    }
    udiag = (uint64_t)diag;
    for (j = 0u; j < len; ++j) {
        int64_t o = off[j];
        if (o < -RTZ_MAG_MAX || o > RTZ_MAG_MAX) {
            return RTZ_ERR_RANGE;
        }
        sum += rtz_abs_checked(o); /* sum <= j * 2^47 + 2^47 <= 2^63: no wrap */
        if (sum >= udiag) {
            return RTZ_ERR_NOT_SDD;
        }
    }
    return RTZ_OK;
}

rtz_status rtz_q016_quantize_row(int64_t diag, const int64_t *off, size_t len,
                                 uint16_t *q_out, uint8_t *neg_out, uint32_t *slack_out)
{
    size_t j;
    uint64_t udiag;
    uint64_t qsum = 0u;
    rtz_status st = rtz_validate(diag, off, len, (const void *)q_out, neg_out);

    if (st != RTZ_OK) {
        return st;
    }
    udiag = (uint64_t)diag;
    for (j = 0u; j < len; ++j) {
        uint64_t mag = rtz_abs_checked(off[j]); /* mag < diag by P5            */
        uint64_t q = (mag << 16) / udiag;        /* floor; mag << 16 <= 2^63    */
        /* q < 2^16 because mag < diag; the cast below is value-preserving. */
        q_out[j] = (uint16_t)q;
        neg_out[j] = (uint8_t)(off[j] < 0 ? 1u : 0u);
        qsum += q;                               /* qsum < 2^16 by Q3 argument  */
    }
    if (slack_out != NULL) {
        *slack_out = (uint32_t)(((uint64_t)1u << 16) - qsum);
    }
    return RTZ_OK;
}

rtz_status rtz_q08_quantize_row(int64_t diag, const int64_t *off, size_t len,
                                uint8_t *q_out, uint8_t *neg_out, uint32_t *slack_out)
{
    size_t j;
    uint64_t udiag;
    uint64_t qsum = 0u;
    rtz_status st = rtz_validate(diag, off, len, (const void *)q_out, neg_out);

    if (st != RTZ_OK) {
        return st;
    }
    udiag = (uint64_t)diag;
    for (j = 0u; j < len; ++j) {
        uint64_t mag = rtz_abs_checked(off[j]);
        uint64_t q = (mag << 8) / udiag;         /* q < 2^8 because mag < diag  */
        q_out[j] = (uint8_t)q;
        neg_out[j] = (uint8_t)(off[j] < 0 ? 1u : 0u);
        qsum += q;
    }
    if (slack_out != NULL) {
        *slack_out = (uint32_t)(((uint64_t)1u << 8) - qsum);
    }
    return RTZ_OK;
}
