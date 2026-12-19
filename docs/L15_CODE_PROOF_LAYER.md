# L1.5 Code-Proof Middle Layer (opt-in)

**Document status:** design and governance specification, `HYPOTHESIS` under the fixed claim-status
vocabulary of [`AGENTS.md`](../AGENTS.md) §1.7. This layer adds tooling and contracts only. It
does **not** change `gate/gate.sh`, any frozen domain under `domains/`, the registry schema, or the
meaning of any existing `L1`–`L4` rung, and it does not upgrade the status of any existing claim.

**Retrieval date for every upstream fact below:** 2026-12-16. Upstream repositories move; re-read
them (and update [`code_proof/PINS.toml`](../code_proof/PINS.toml)) before relying on any pin.

---

## 1. Why a middle layer

`L1` proves a theorem about an exact-arithmetic **model** of a kernel. `L2` tests the **compiled
binary** on finitely many inputs. Between them sits a gap that neither rung closes: the source
code itself. A Lean model can be right while the C, Rust, or CUDA that claims to implement it has an
off-by-one loop bound, a wrapped integer, or a branch the model never had.

L1.5 targets that gap with machine-checked or machine-searched statements about **source code
semantics**, using Meta's December 2026 open-source release (`code-proof`, `proofcert`,
`leanified-hoare-logic`). It is a separate evidence lane that a claim may *carry*, not a rung a
claim *climbs*:

```text
 L1  Model-Proved      Lean v4.36.0 theorem about an exact model         (gate/gate.sh)
  │
  ├─ L1.5a  breeze     Leanified Hoare Logic bug search, minutes          (bug-finding only)
  ├─ L1.5b  flight     generated language semantics + differential test   (bug-finding, multi-function)
  └─ L1.5c  cert       ProofCert: CompCert 3.17 Csem, C only              (proof of UB-freedom + spec)
  │                    sidecar toolchain v4.35.0, bound to L1 by SHA-256  (gate/code_proof_gate.sh)
  ▼
 L2  Oracle-Tested     differential / failing-first tests on the binary
```

## 2. Upstream facts (verified, retrieval 2026-12-16)

| Repository | Lean toolchain | Licence | Role in L1.5 |
| :--- | :--- | :--- | :--- |
| [`facebookresearch/code-proof`](https://github.com/facebookresearch/code-proof) | `leanprover/lean4:v4.35.0` (`skills/code-proof/semantics/lean-toolchain`) | Apache-2.0; files translated from CompCert 3.17 under `skills/code-proof/proofcert/` are LGPL-2.1-or-later | Agent skill bundling the `breeze`, `flight` and `cert` lanes and `muta-assist` |
| [`facebookresearch/proofcert`](https://github.com/facebookresearch/proofcert) | `leanprover/lean4:v4.35.0` (README: "Lean core only — no external Lean dependencies") | Apache-2.0; CompCert-derived files LGPL-2.1-or-later (per-file list in `MANIFEST.tsv`) | `cert` lane verifier: no undefined behaviour + functional specification against CompCert 3.17 `Csem` ported to Lean |
| [`facebookresearch/leanified-hoare-logic`](https://github.com/facebookresearch/leanified-hoare-logic) | `leanprover/lean4:v4.35.0` | Apache-2.0 | `breeze` lane Lean package (LHL); concurrency library `LHLConc` |
| [`facebookresearch/lean-compcert`](https://github.com/facebookresearch/lean-compcert) | `leanprover/lean4:v4.36.0` | INRIA Non-Commercial License Agreement **only** | **Excluded.** Not used by L1.5 (see §8) |

Lane facts from the `code-proof` README, `skills/code-proof/SKILL.md`, `cert/CERT.md`,
`flight/FLIGHT.md`, `breeze/BREEZE.md`, `semantics/README.md` and
`semantics/tools/MUTA_ASSIST.md`:

| Lane | Upstream goal | Languages | Platform / prerequisites | Artifacts (under `.code-proof/<lane>/`) |
| :--- | :--- | :--- | :--- | :--- |
| `breeze` | "Find bugs" (minutes) | any (encoded into a small imperative Lean model) | bash, python3 ≥ 3.11, git, jq, Lean via elan | `INPUT.md`, `Verify.lean`, `LEDGER.md` (with `frozen: <hash>`), `REPORT.md`, `difftest/`, `replay_<sem>.*` |
| `flight` | "Find bugs across many functions and protocols" (days–weeks) | 15 bootstrapped semantics incl. C, C++, Rust, Python, PTX | as above + network on initial use, the pinned reference implementation, Go for pin tools | `STATUS.md`, `TRUST.md` |
| `cert` | "Prove absence of bugs" (days–weeks) | **C only** | **Linux x86_64**, gcc, rustc (builds the `csyntax2sexp-rs` exporter) | `check.sh` and proof tree |

`muta-assist` is **not** a separate repository (`github.com/facebookresearch/muta-assist` does not
exist). It lives at `skills/code-proof/semantics/tools/muta_assist.py`, mutates *seed programs*
(not the semantics), runs them through both the pinned reference compiler and the Lean semantics,
never calls a language model and never uses the network, and supports **C, C++ and Python on Linux
x86-64**.

Upstream maturity statements that bound what FloodProofs may claim:

- "Included flight semantics are bootstrapped examples, not complete language specs."
- Rust (reference `rustc 1.98.1`): "the least complete, provides only the divergences log"; its CI
  runs unit tests only, with **no differential harness yet**.
- PTX (PTX ISA 8.8): CI runs "the GPU-free gates". There is **no CUDA C++ flight language**.
- `code-proof` "has no sandbox of its own": Lean `#eval` and macros run code at elaboration time.

## 3. Toolchain compatibility and the sidecar strategy

FloodProofs pins **`leanprover/lean4:v4.36.0`** for every `L1` domain (`gate/gate.sh` step 1). All
three upstream repositories L1.5 uses pin **`leanprover/lean4:v4.35.0`**, and ProofCert additionally
requires that `verifier/lean-toolchain` agree with that pin. The two must never share a Lake
workspace or an `.olean` cache.

**Compatibility probe (batch node, 2026-12-16).** The FloodProofs `L1` image reports
`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7…)` and ships elan 4.5.0 with
**only** `leanprover/lean4:v4.36.0` installed. Live reads of the upstream pins returned
`leanprover/lean4:v4.35.0` for `code-proof`, `proofcert` (README) and `leanified-hoare-logic`, and
`v4.36.0` for the excluded `lean-compcert`. So ProofCert cannot run in the `L1` image as shipped,
and installing v4.35.0 into it would mix toolchains. The strategy:

1. **Separate sidecar image.** L1.5 runs in its own container image built from the upstream pins in
   [`code_proof/PINS.toml`](../code_proof/PINS.toml) (elan-installed v4.35.0, gcc, rustc, Go,
   python3 ≥ 3.11, jq), never inside the L1 v4.36.0 image. A future Lean bump on either side is a
   pin change in one place, not a merge of two workspaces.
2. **No cross-toolchain imports.** A ProofCert theorem never imports an `L1` domain module, and no
   `L1` domain imports ProofCert. The link between them is a written refinement obligation
   ([`SPEC_CONTRACTS.md`](../code_proof/trust_core/SPEC_CONTRACTS.md)) plus SHA-256 binding of both
   sides, checked by [`gate/code_proof_gate.sh`](../gate/code_proof_gate.sh).
3. **Receipts carry their toolchain.** A `cert` receipt that includes a `lean-toolchain` file must
   match the sidecar pin, or the gate fails.
4. **Batch nodes only.** `flight` and `cert` runs take days and gigabytes per Lean process; run them
   as batch jobs on Linux x86_64 nodes, never on an interactive workstation.

## 4. The three lanes

### L1.5a — `breeze`: rapid Hoare-logic bug hunting (pre-CI)

- **When:** during active kernel development, before a change is worth a batch job.
- **Input:** one function or small group, in any language.
- **Output label:** a breeze counterexample is a **reproduced defect** (it is replayed on the real
  code) and may open a Track 1 or Track 2 item. A clean breeze run is `HYPOTHESIS`-level evidence
  only: upstream states breeze and flight "primarily find bugs", and breeze does not cover
  termination.
- **Gate check:** `gate/code_proof_gate.sh --receipt <dir> --lane breeze` verifies the documented
  artifacts exist and that every ledger carries a `frozen:` hash.

### L1.5b — `flight` + `muta-assist`: multi-function semantics with differential validation

- **When:** a property spans several functions, shared state, or a protocol.
- **Target languages for FloodProofs:** C/C++ host code now; Rust and a restricted CUDA subset as a
  stated **target**, blocked upstream:
  - Rust: upstream has no differential harness yet, so a Rust flight run cannot be validated
    against `rustc` today. FloodProofs may record Rust flight findings as bugs to reproduce, never
    as semantics-validated results.
  - CUDA: there is no CUDA C++ flight language. The nearest route is the bootstrapped PTX ISA 8.8
    semantics applied to `nvcc`-emitted PTX for a single-thread, barrier-free kernel slice, with
    the GPU itself as the reference implementation. Nothing about warps, shared memory races, or
    scheduling is in scope.
  - `muta-assist` covers C, C++ and Python only; it cannot currently test the Rust or PTX
    semantics.
- **Output label:** bug-finding evidence. `TRUST.md` rows not marked `reviewed` by a named human
  are reported by the gate and may not back any public claim.

### L1.5c — `cert` (ProofCert / CompCert `Csem`): the Proof-Carrying Trust Core

- **When:** a small, sequential, integer-only C99 routine sits on a trust boundary — it decides
  whether an untrusted fast result is accepted. Candidates in this PR
  ([`code_proof/trust_core/`](../code_proof/trust_core/)):
  1. `fenchel_zero_solve_checker.c` — exact-integer `O(n + m)` Fenchel–Rockafellar duality-gap
     checker refining `verifyZeroSolveGap` (`FC.6`, with `FC.2`/`FC.3`) of the frozen domain
     `fenchel_zero_solve_cert`.
  2. `rtz_q016_quantizer.c` — exact round-toward-zero `Q0.16`/`Q0.8` row-normalized SDD quantizer,
     link point `RQ.1` of the frozen domain `rtz_quantized_sdd_kron`.
  3. *(planned, not in this PR)* multirate flux-register accumulator, link point
     `algebraic_tnnmg_multirate` `Spec/MultirateFluxRegister.lean`.
- **Why these:** each is a checker or an exact integer transform whose acceptance decision is what
  lets an untrusted GPU or mixed-precision result through. Proving the checker is worth more than
  proving the fast path.
- **Output label:** once a ProofCert theorem is replayed by the sidecar `check.sh` and bound by
  the gate with **no PENDING rows**, the routine may be described as "source-level UB-freedom and
  functional contract machine-checked against CompCert 3.17 `Csem` (ProofCert), relative to the
  trusted base in §6". Until then: `HYPOTHESIS`, with the C99 build and smoke tests as `L2`-style
  evidence.

## 5. How L1.5 evidence is reported

- L1.5 is reported **beside** the rung, never instead of it: e.g. `L1 + L2, L1.5c pending` or
  `L1 + L2 + L1.5c (ProofCert, bindings complete)`.
- No L1.5 result changes a registry-derived status. The registry has no L1.5 field in this PR;
  adding one is a separate, reviewed schema change.
- Every Track 2 or Track 3 artifact that cites L1.5 includes the "What L1.5 Code Proof Does NOT
  Prove" table below next to its "What Lean Does NOT Prove" table.

## 6. Trusted computing base

A `cert`-lane theorem is relative to (upstream `code-proof` README and `SKILL.md`):

| Trusted component | Why it is trusted |
| :--- | :--- |
| Lean port of CompCert 3.17 `Csem` | It *is* the semantics; where `Csem` departs from ISO C, the theorem follows `Csem` |
| libc specifications | Library calls are axiomatized by their specs |
| C front end (`csyntax2sexp-rs`) | Parses the source into the `Csem` AST; not verified |
| The theorem statement | Must be the intended one; requires human approval |
| SafeC edits | Rewrites `Csem` needs; tested, not proved equivalent |
| Lean kernel (v4.35.0) | As for every Lean proof |
| FloodProofs refinement obligation | `SPEC_CONTRACTS.md` links C to the `L1` statement in prose and formulas; lane `R-A` reviews it; it is not machine-checked |

## What L1.5 Code Proof Does NOT Prove

| Not proved | Why | What covers it instead |
| :--- | :--- | :--- |
| CUDA concurrency (warps, shared memory, barriers, atomics, scheduling) | No CUDA flight language; `cert` is sequential C; PTX semantics is bootstrapped and single-thread in scope here | `L2` differential runs, compute-sanitizer race/memcheck, determinism probes |
| Signed-integer overflow freedom (from "no UB" alone) | Signed overflow **wraps** in `Csem` rather than being undefined | Functional statements over ℤ plus explicit overflow guards in the C code |
| Termination | Upstream: "termination is not proved" (cert); breeze: "Not covered: termination" | Bounded `for` loops, review, `L2` tests |
| Stack overflow / stack limits | Upstream excludes stack limits; "the stack is still unbounded" | No recursion, no VLAs, review |
| Miscompilation by gcc, clang, LLVM, or `nvcc` backends | Upstream excludes "binary correctness under gcc or clang" and compiler binaries | `L2` tests on the shipped binary, `-O0`/`-O2` and sanitizer cross-builds |
| Hardware faults (bit flips, non-ECC memory, GPU errata) | Outside any source semantics | Redundant checks, ECC hardware, re-execution |
| Fidelity of the C contract to the `L1` theorem | The refinement obligation is prose + formulas | Lane `R-A` back-translation; future machine-checked refinement |
| Floating-point behaviour | The Trust Core is integer-only by design; no upstream statement on `Csem` float support was located | `L4` for float claims |
| Physical validity, solution accuracy, engineering adequacy | Outside code verification | ASME V&V 20 validation, licensed engineering judgement |
| Rust or CUDA semantics validated against `rustc` / `nvcc` | Upstream Rust semantics has no differential harness; `muta-assist` covers C/C++/Python only | Stated target; revisit when upstream lands it |

## 7. Authoring guide: four principles for L1 and L1.5 work

These four principles (Modularize, Memoize, Program, Derive) are Bram Cohen's (GitHub
[`@bramcohen`](https://github.com/bramcohen)). The maintainers confirmed him as the primary source
of the attribution on 2026-12-18. No public written source, such as a post, talk or paper, is
linked here yet. Until one is, Track 3 papers should credit the principles to Bram Cohen by name
as a maintainer-confirmed attribution (personal communication) and paraphrase them. They should
not quote the wording below as if it came from a publication. The elaborations under each
principle are FloodProofs's own.

1. **Modularize.** One small function per proof obligation; one domain per Lean package; one
   Trust Core routine per C file with its own header contract. Small units keep statements
   reviewable and keep `FORMAL_TREE_SHA256` receipts independent.
2. **Memoize.** Never redo settled work: freeze statements by SHA-256, reuse Mathlib and upstream
   lemmas instead of re-proving them, cache Lake builds per toolchain, and bind C to Lean by hash so
   an unchanged pair is not re-reviewed.
3. **Program.** Prefer a computable checker with a soundness theorem (`def verify… : Bool` plus
   `verify_sound`) over a statement only a human can apply. The Trust Core is that checker, written
   once in Lean (`L1`) and once in C99 (`L1.5c`).
4. **Derive.** Generate test instances and contracts from definitions instead of transcribing them
   by hand: the C smoke test rebuilds `mkCascadeNetwork 3` from the same formulas as the Lean
   definition, and `SPEC_CONTRACTS.md` states the C contract in the Lean definition's own terms.

## 8. Licensing and compliance

- FloodProofs vendors **no** upstream file. `code_proof/PINS.toml` records URLs and commit hashes
  only.
- `code-proof`, `proofcert`, and `leanified-hoare-logic` are Apache-2.0 with LGPL-2.1-or-later
  CompCert-derived files. Running them as external tools imposes no licence change on FloodProofs's
  MIT code.
- `lean-compcert` is INRIA **Non-Commercial** only. It must not be installed, imported, or used in
  any FloodProofs workflow, including the sidecar image.
- The upstream `LICENSE` files begin with a notice that the codebase "is not intended for use to
  train, fine-tune, distill, evaluate, or otherwise develop ML models". Using the skill to analyse
  FloodProofs source does not train or evaluate a model, but a human maintainer should confirm that
  reading before adoption, and L1.5 outputs must not be used as model-evaluation datasets.

## 9. Gate integration

[`gate/code_proof_gate.sh`](../gate/code_proof_gate.sh) is opt-in and wired into no existing
workflow:

```bash
bash gate/code_proof_gate.sh                              # bindings + strict C99 build + smoke tests
bash gate/code_proof_gate.sh --bindings --allow-pending   # development run; pending rows listed
CODE_PROOF_SANITIZE=1 bash gate/code_proof_gate.sh --compile
bash gate/code_proof_gate.sh --receipt .code-proof/cert/<name> --lane cert
```

A run with any `PENDING` binding fails unless `--allow-pending` is passed, and even then prints every
pending row: a pending binding is never a pass. See
[`code_proof/README.md`](../code_proof/README.md) and
[`code_proof/AGENT_SKILL_SETUP.md`](../code_proof/AGENT_SKILL_SETUP.md).

## 10. Open items

| Item | Owner | Blocking what |
| :--- | :--- | :--- |
| Independently review the `RTZ` contract with the frozen `RQ.1` statement (lane `R-A`) | referee | any L1.5c claim for the quantizer |
| Build and hash the v4.35.0 sidecar image from `PINS.toml` | maintainer | running `cert` / `flight` |
| ProofCert statements and proofs for both routines | prover (cross-family review) | `proofcert_*` bindings |
| Registry field for L1.5 evidence | maintainer | machine-readable L1.5 status |
| Human confirmation of the upstream LICENSE notice reading (§8) | maintainer | adoption |
