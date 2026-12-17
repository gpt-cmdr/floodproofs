# `code_proof/` — L1.5 Code-Proof Middle Layer (opt-in)

Design, governance, and the full trusted-base disclosure:
[`docs/L15_CODE_PROOF_LAYER.md`](../docs/L15_CODE_PROOF_LAYER.md).

| Path | What it is |
| :--- | :--- |
| [`PINS.toml`](PINS.toml) | Upstream URLs, licences, and commit pins (`code-proof`, `proofcert`, `leanified-hoare-logic`); sidecar toolchain `leanprover/lean4:v4.35.0` |
| [`AGENT_SKILL_SETUP.md`](AGENT_SKILL_SETUP.md) | How to install and run the upstream `code-proof` agent skill inside FloodProofs workflows |
| [`trust_core/`](trust_core/) | Strict C99 Proof-Carrying Trust Core reference implementations, smoke tests, contracts, and the SHA-256 binding manifest |
| [`trust_core/SPEC_CONTRACTS.md`](trust_core/SPEC_CONTRACTS.md) | Pre/postconditions and the refinement obligation to the frozen `L1` domains |
| [`trust_core/BINDINGS.sha256`](trust_core/BINDINGS.sha256) | C source ↔ contract ↔ `L1` statement ↔ ProofCert statement/proof binding (`PENDING` rows are never a pass) |

## Quick start (Linux, gcc, bash)

```bash
bash gate/code_proof_gate.sh --bindings --allow-pending --compile
# Optional: undefined-behaviour and address sanitizers on the smoke tests
CODE_PROOF_SANITIZE=1 bash gate/code_proof_gate.sh --compile
```

Expected: every C file compiles under `gcc -std=c99 -Wall -Wextra -Werror -pedantic`, the smoke
tests print `SUMMARY: PASS`, and the binding step lists the `PENDING` rows explicitly.

## Current status

| Routine | C99 build + smoke tests (`L2`-style) | ProofCert theorem (`L1.5c`) | Bound `L1` target |
| :--- | :--- | :--- | :--- |
| `fenchel_zero_solve_checker` | passing (see PR receipts) | not produced (`PENDING`) | `fenchel_zero_solve_cert` (FC.6a) |
| `rtz_q016_quantizer` | passing (see PR receipts) | not produced (`PENDING`) | `rtz_quantized_sdd_kron` (RQ.1) |

Claim status for both: `HYPOTHESIS`. Nothing in this directory is `KERNEL-VERIFIED`.

## Rules for adding a Trust Core routine

1. Strict C99, no heap, no recursion, no floating point, no external dependencies, no
   implementation-defined behaviour that the contract depends on.
2. Every signed operation either cannot overflow by a written range argument or goes through a
   checked helper that reports overflow. `Csem` wraps signed overflow, so "no UB" alone is not
   enough (see `SPEC_CONTRACTS.md` §4).
3. Validate before writing results. Document any scratch and diagnostic writes on rejection.
4. A header contract with numbered pre/postconditions, mirrored in `SPEC_CONTRACTS.md` with the
   exact `L1` definition names it refines.
5. A smoke test that rebuilds at least one `L1` witness instance from the same formulas as the Lean
   definition (principle *Derive*), plus rejection tests for every precondition.
6. A `BINDINGS.sha256` row for every artifact, refreshed with
   `bash gate/code_proof_gate.sh --print-hashes`.
