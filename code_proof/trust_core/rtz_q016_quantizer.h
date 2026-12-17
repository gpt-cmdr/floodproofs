/*
 * rtz_q016_quantizer.h -- exact round-toward-zero (RTZ) row-normalized quantizer for one row of a
 * strictly diagonally dominant (SDD) integer matrix, emitting unsigned Q0.16 (or Q0.8) magnitudes.
 *
 * FloodProofs L1.5c Proof-Carrying Trust Core, reference implementation.
 * SPDX-License-Identifier: MIT
 *
 * Strict C99, no heap, no floating point, no external dependencies. Every arithmetic step is on
 * unsigned 64-bit values that are range-checked before use, so no operation can wrap or overflow.
 * Contracts (pre/postconditions) are stated in SPEC_CONTRACTS.md (section RTZ) and repeated below.
 *
 * Mathematical object. For a row with diagonal d > 0 and off-diagonal entries o_0 .. o_{len-1}:
 *     q_j   = floor(|o_j| * 2^F / d)           (F = 16 for Q0.16, F = 8 for Q0.8)
 *     neg_j = 1 if o_j < 0, else 0
 *     slack = 2^F - sum_j q_j
 * RTZ never increases a magnitude, so if the exact row is SDD (sum_j |o_j| < d), the quantized,
 * diagonal-normalized row is still SDD: sum_j q_j / 2^F < 1, i.e. slack >= 1.
 */
#ifndef FLOODPROOFS_RTZ_Q016_QUANTIZER_H
#define FLOODPROOFS_RTZ_Q016_QUANTIZER_H

#include <stddef.h>
#include <stdint.h>

/* Largest accepted |entry| and diagonal: 2^47, so |o| * 2^16 <= 2^63 fits in uint64_t. */
#define RTZ_MAG_MAX ((int64_t)140737488355328) /* 2^47 */

/* Largest accepted number of off-diagonal entries in one row: 2^16. */
#define RTZ_ROW_MAX ((size_t)65536)

typedef enum {
    RTZ_OK = 0,          /* outputs written; all postconditions hold                          */
    RTZ_ERR_NULL = 1,    /* a required pointer is NULL (len > 0 with NULL off/q_out/neg_out)  */
    RTZ_ERR_LENGTH = 2,  /* len > RTZ_ROW_MAX                                                  */
    RTZ_ERR_DIAG = 3,    /* diag <= 0 or diag > RTZ_MAG_MAX                                    */
    RTZ_ERR_RANGE = 4,   /* some |o_j| > RTZ_MAG_MAX (this also rejects INT64_MIN)             */
    RTZ_ERR_NOT_SDD = 5  /* sum_j |o_j| >= diag: row is not strictly diagonally dominant       */
} rtz_status;

/*
 * Q0.16 quantizer.
 *
 * Preconditions (checked; violation returns an error and writes NOTHING to any output):
 *   P1  0 < diag <= RTZ_MAG_MAX
 *   P2  len <= RTZ_ROW_MAX
 *   P3  len == 0, or off, q_out and neg_out are non-NULL arrays of at least len elements
 *   P4  for all j: |off[j]| <= RTZ_MAG_MAX
 *   P5  sum_j |off[j]| < diag (strict diagonal dominance, evaluated exactly)
 * Precondition NOT checked (caller obligation): all output buffers, including optional slack,
 * must be mutually disjoint and must not overlap off.
 *
 * Postconditions on RTZ_OK:
 *   Q1  for all j: q_out[j] * diag <= |off[j]| * 2^16 < (q_out[j] + 1) * diag     (exact floor)
 *   Q2  for all j: neg_out[j] == (off[j] < 0)
 *   Q3  sum_j q_out[j] <= 2^16 - 1, and *slack_out == 2^16 - sum_j q_out[j] >= 1  (SDD kept)
 *   Q4  off and diag are not modified (const)
 * slack_out may be NULL, in which case the slack is not reported.
 */
rtz_status rtz_q016_quantize_row(int64_t diag, const int64_t *off, size_t len,
                                 uint16_t *q_out, uint8_t *neg_out, uint32_t *slack_out);

/* Q0.8 variant: identical contract with 2^16 replaced by 2^8 and uint16_t by uint8_t. */
rtz_status rtz_q08_quantize_row(int64_t diag, const int64_t *off, size_t len,
                                uint8_t *q_out, uint8_t *neg_out, uint32_t *slack_out);

#endif /* FLOODPROOFS_RTZ_Q016_QUANTIZER_H */
