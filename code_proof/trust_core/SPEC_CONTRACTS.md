# L1.5c Trust Core — C99 Specification Contracts

**Status:** `HYPOTHESIS` (claim-status vocabulary, `AGENTS.md` §1.7). The C99 reference
implementations compile cleanly under `-std=c99 -Wall -Wextra -Werror -pedantic` and pass the
deterministic smoke tests in `test_trust_core.c` (that is `L2`-style evidence on finite inputs).
**No ProofCert theorem has been produced or replayed for either file yet.** Every ProofCert row in
`BINDINGS.sha256` is `PENDING`, and no public sentence may describe these files as proved.

This document is the contract between three artifacts that the opt-in gate
`gate/code_proof_gate.sh` binds by SHA-256:

```text
L1 Lean statement (domains/<name>/, frozen by spec/SHA256SUMS.txt, toolchain v4.36.0)
        ▲  refinement obligation R (this file, prose + exact formulas)
C99 source (code_proof/trust_core/*.c, *.h)
        ▲  ProofCert theorem (CompCert 3.17 Csem port, sidecar toolchain v4.35.0) — PENDING
```

Notation: `|x|` is the mathematical absolute value of an integer; all formulas are over the
mathematical integers ℤ (no wrap-around), which is exactly what the overflow guards in the C code
make true of every executed operation.

---

## 1. `RTZ` — Round-Toward-Zero Row-Normalized SDD Quantizer (`rtz_q016_quantizer.{h,c}`)

**L1 link point.** In `rtz_quantized_sdd_kron`, `RQ.1a–d` concern `quantRtz` applied to
a symmetric, nonnegative weight matrix with off-diagonal row sums below one. For
`w i j = |off[j]| / diag`, RTZ.Q1 makes `q_out[j] / 2^F` exactly `rtz F (w i j)`
with `F = 8` or `16`. The row checker enforces the row bound. The caller must establish
symmetry of the normalized weights and the M-matrix sign convention before using
the matrix conclusions. The sign output alone establishes neither property.
The hash binds the target statement. C refinement remains a proof obligation.

### Functions

| Function | Fraction bits `F` | Output type |
| :--- | :-: | :--- |
| `rtz_q016_quantize_row` | 16 | `uint16_t` (Q0.16, range `[0, 1)`) |
| `rtz_q08_quantize_row` | 8 | `uint8_t` (Q0.8, range `[0, 1)`) |

### Preconditions

| Id | Condition | Error |
| :--- | :--- | :--- |
| `RTZ.P1` | `0 < diag ≤ 2^47` | `RTZ_ERR_DIAG` |
| `RTZ.P2` | `len ≤ 2^16` | `RTZ_ERR_LENGTH` |
| `RTZ.P3` | `len = 0` or `off`, `q_out`, `neg_out` non-NULL with `≥ len` elements | `RTZ_ERR_NULL` |
| `RTZ.P4` | `∀ j, |off[j]| ≤ 2^47` (rejects `INT64_MIN` without negating it) | `RTZ_ERR_RANGE` |
| `RTZ.P5` | `Σ_j |off[j]| < diag` (strict diagonal dominance, evaluated exactly) | `RTZ_ERR_NOT_SDD` |
| `RTZ.P6` | *(unchecked, caller obligation)* the output buffers, optional slack and input array are pairwise disjoint | — |

### Postconditions

On **any error**, no output buffer and no `*slack_out` is written (two-pass design).

On `RTZ_OK`:

| Id | Condition |
| :--- | :--- |
| `RTZ.Q1` | `∀ j, q_out[j]·diag ≤ |off[j]|·2^F < (q_out[j] + 1)·diag` (exact floor of `|o_j|·2^F / d`) |
| `RTZ.Q2` | `∀ j, neg_out[j] = 1 ⇔ off[j] < 0` |
| `RTZ.Q3` | `Σ_j q_out[j] ≤ 2^F − 1` and, if requested, `*slack_out = 2^F − Σ_j q_out[j] ≥ 1` (quantized row stays SDD) |
| `RTZ.Q4` | `diag` and `off[]` are unchanged |

`RTZ.Q3` follows from `RTZ.Q1` and `RTZ.P5`: `Σ q_j · d ≤ Σ |o_j| · 2^F < d · 2^F`.

### Range argument (why no operation can overflow)

`|o_j| ≤ 2^47` gives `|o_j| << 16 ≤ 2^63 < 2^64`; the running sum is at most
`2^16 · 2^47 = 2^63 < 2^64`; `|o_j| < d` gives `q_j < 2^F`, so each narrowing cast is
value-preserving. Signed arithmetic is used only for comparisons and for negating a value already
known to lie in `[−2^47, 0)`.

---

## 2. `FZC` — Fenchel–Rockafellar Zero-Solve Gap Checker (`fenchel_zero_solve_checker.{h,c}`)

**L1 link point.** The frozen domain `fenchel_zero_solve_cert` defines `ratEdgeDiv`,
`ratPsi`, `ratPsiConj`, `ratDualGap` and `verifyZeroSolveGap`. The target soundness
theorem is `verifyZeroSolveGap_sound` (FC.6a). The C implementation must still
establish FZC.Q1 before it can rely on that theorem.

### Encoding

One shared grid `1/S` (`S ≥ 1`, chosen by the caller, not passed in):
`η_i = eta_hat[i]/S`, `z_i = bed[i]/S`, `b_i = rhs[i]/S`, `q_e = q[e]/S`; areas `A_i = area[i]`
and conductances `C_e = edges[e].cond` are integers. `eps_units = 2·S²·ε` must be an integer.

With `s_i = rhs_i − (Bq)_i`, `(Bq)_i = Σ_{e: src=i} q_e − Σ_{e: dst=i} q_e`, and
`d_i = max(0, η_i − z_i)` (all in grid units):

```text
2·S²·ratDualGap = G = Σ_i [ A_i d_i² + 2 s_i z_i − 2 η_i s_i + s_i² / A_i ]
                    + Σ_e [ (C_e (η_src − η_dst) − q_e)² / C_e ]
G_up            =     Σ_i [ A_i d_i² + 2 s_i z_i − 2 η_i s_i + ⌈s_i² / A_i⌉ ]
                    + Σ_e [ ⌈(C_e (η_src − η_dst) − q_e)² / C_e⌉ ]      ≥ G
```

### Preconditions

| Id | Condition | On violation |
| :--- | :--- | :--- |
| `FZC.P1` | `inst`, `eta_hat`, `report` non-NULL; arrays non-NULL when their length is `> 0` | `FZC_ERR_NULL` |
| `FZC.P2` | `n_cells, n_edges ≤ 2^32 − 1` | `FZC_ERR_SIZE` |
| `FZC.P3` | every edge endpoint `< n_cells` | `FZC_ERR_INDEX` |
| `FZC.P4` | *(unchecked)* `div_scratch` has `n_cells` writable elements and neither it nor `report` overlaps the other or any input | — |
| `FZC.P5` | every intermediate value fits in `int64_t` | `FZC_ERR_OVERFLOW` (reported, never wrapped) |

### Decision order (mirrors the left-to-right `&&` in `verifyZeroSolveGap`)

| Pass | Check | Lean conjunct | Result if false |
| :-: | :--- | :--- | :--- |
| 1 | `∀ i, A_i > 0` | `finAll (0 < area i)` | `FZC_REJECT_AREA` |
| 2 | `∀ e, C_e > 0` | `finAll (0 < cond)` | `FZC_REJECT_COND` |
| 3 | `Σ_i (Bq)_i = 0` | *(algebraic identity; implementation tripwire)* | `FZC_ERR_CONSERVATION` |
| 4 | `∀ i, s_i ≥ 0` | `finAll (0 ≤ rhs i − ratDiv inst q i)` | `FZC_REJECT_DUAL` |
| 5 | `G_up ≤ eps_units` | `decide (ratDualGap … ≤ eps)` | `FZC_REJECT_GAP` |

### Postconditions

| Id | Condition |
| :--- | :--- |
| `FZC.Q1` (soundness) | `FZC_ACCEPT` ⇒ `verifyZeroSolveGap inst_S eta_S q_S ε = true`, where `inst_S`, `eta_S`, `q_S` are the inputs divided by `S` |
| `FZC.Q2` | `report->gap_upper = G_up` whenever pass 5 runs; `report->div_sum = Σ_i (Bq)_i` whenever pass 3 runs |
| `FZC.Q3` | no input array is modified; only `div_scratch[0..n_cells)` and `*report` are written |
| `FZC.Q4` | `O(n_cells + n_edges)` time, no heap, no recursion, **zero** linear solves |

Establishing `FZC.Q1` would allow composition with `FC.6a` to obtain the `FC.3` energy-norm bound
`(1/2)‖η̂ − η*‖²_{L_C} ≤ ε` for any exact root `η*`. The converse of `FZC.Q1` is **not** claimed:
the checker may reject a candidate the rational checker accepts (overflow, out-of-range index, or
ceiling slack of at most `n_cells + n_edges` units of `1/(2S²)`).

### Worked instance (tested)

Lean `mkCascadeNetwork 3` / `mkCascadePred 3` on grid `S = 100`, `ε = 1/250` (`eps_units = 80`):
cells contribute `Σ_i A_i·1² = 15`, faces `Σ_e 4·C_e = 56`, so `G = G_up = 71 ≤ 80` →
`FZC_ACCEPT` (exact gap `71 / 20000 = 0.00355`). At `eps_units = 70` it is rejected; the exact
reference profile gives `G_up = 0`. This finite test leaves the general C refinement obligation open.

---

## 3. Planned third Trust Core item (not in this PR)

**Multirate flux-register accumulator** would target the frozen `algebraic_tnnmg_multirate` specification in `Spec/MultirateFluxRegister.lean`. No C implementation or binding is included.

---

## 4. What a future ProofCert theorem for these files would and would not cover

Taken from the upstream `code-proof` README and `skills/code-proof/SKILL.md` (retrieved
2026-12-16). A cert-lane theorem is relative to: the Lean port of CompCert 3.17 `Csem`, the libc
specifications, the C front end (`csyntax2sexp-rs`), the human-approved theorem statement, and any
SafeC edits. It does **not** cover: termination, stack overflow / stack limits, concurrency outside
the modelled boundary, or the correctness of the gcc / clang binary that actually runs.

Three consequences specific to this Trust Core:

1. **Signed overflow wraps in `Csem`.** A cert-lane "no undefined behaviour" theorem alone does not
   exclude wrap-around. The functional statements (`RTZ.Q1–Q3`, `FZC.Q1–Q2`) must be stated over ℤ
   so that a wrapped result would falsify them; the C guards exist so that they are provable.
2. **Termination is not proved by the cert lane.** Every loop here is a `for` over
   `[0, len)`, `[0, n_cells)` or `[0, n_edges)` with no other exit-affecting state; termination is
   argued in review and exercised by the smoke tests, not machine-checked.
3. **Shared array predicates are 32-bit.** The upstream ProofCert `ArrayAt` / `ArrayRO` predicates
   use `IsInt` (`−2^31 ≤ z ≤ 2^31 − 1`). Arrays of `int64_t` here will need project-local
   predicates; that is expected proof-engineering work, not a reason to narrow the C types.
