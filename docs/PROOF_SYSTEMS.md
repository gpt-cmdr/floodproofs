# Proof Systems: Declaration & Intake Review (Phase 1)

**Document status:** governance specification, `HYPOTHESIS` under the fixed claim-status vocabulary of
[`AGENTS.md`](../AGENTS.md) §1.7. Phase 1 changes wording, adds a required declaration, and adds an
intake-review checklist. It does **not** change `gate/gate.sh`, `.github/workflows/verify-domain.yml`,
any frozen domain under `domains/`, the registry schema, or the status of any existing claim.

---

## 1. Policy: permissive on method, strict on disclosure

Formal verification tools are changing fast. FloodProofs therefore welcomes machine-checked or
machine-searched evidence from **any** verification method — Lean, other proof assistants,
SMT-backed deductive verifiers, model checkers, verified compilers, and tools not yet listed here —
on two conditions:

1. **Declared.** Every formal claim carries a complete **Proof-System Declaration** (§2) that states
   the method, the tool and version, what the proof is about, and what must be trusted.
2. **Intake-reviewed.** Every formal claim passes the **Intake Review** (§4) before it receives a
   claim status above `SURVIVED-CONTROLS`.

The bar is transparency, not tool choice. A claim is never upgraded or downgraded because of the
tool's brand; it is labelled with exactly what was checked, by what, and how far it was replayed.

**Lean `v4.36.0` is the reference proof system.** It is the only system with an automated
FloodProofs gate today (`gate/gate.sh`, Tier A `bubblewrap --paranoid` + SLSA). Other systems are
admitted through declaration and intake review; their replay status (§3.3) says honestly whether
FloodProofs re-ran them.

## 2. Proof-System Declaration (required on every formal claim)

Put this block in the domain pack's `README.md`, the PR description, or the paper's
`CLAIM_MAP.md`. Write `Not applicable` or `Not known` rather than leaving a field out.

```yaml
proof_system_declaration:
  tool: "Lean 4"                      # name as the upstream project spells it
  version: "v4.36.0"                  # exact pin: toolchain file, tag, or commit hash
  upstream: "https://github.com/leanprover/lean4"
  licence: "Apache-2.0"
  maintenance_status: "maintained"    # maintained | research preview | unmaintained | Not known
  method_class: "kernel-checked proof assistant"   # see §3.1
  proof_target: "model"               # model | source | binary (see §3.2)
  checkers:                           # every program that accepted the proof, each listed separately
    - "official Lean kernel"
    - "lean4lean"                     # list each external checker; never write "N independent kernels"
  axioms_and_assumptions: "propext, Quot.sound, Classical.choice"
  escape_hatches_used: 0              # sorry / admit / Admitted / oops / assume / unchecked solver call ...
  trusted_base: "Lean kernel; Lean compiler for native_decide (not used)"
  known_soundness_issues: "Not known" # cite the tool's own threat model or bug list when it has one
  replay_command: "GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>"
  replay_status: "gate-replayed"      # gate-replayed | maintainer-replayed | supplied-not-replayed (§3.3)
```

## 3. Labels

### 3.1 Method class

| Method class | What checks the result | Status it can reach | Examples (classification confirmed at intake) |
| :--- | :--- | :--- | :--- |
| **Kernel-checked proof assistant** | A small proof-checking kernel re-checks a full proof term or derivation | `KERNEL-VERIFIED (EXACT ARITHMETIC)` | Lean 4, Rocq, Isabelle/HOL, HOL4, Agda, Metamath, AnTT |
| **Solver-backed deductive verifier** | Verification conditions discharged by SMT or other automated solvers | `REVIEWED`, with the method class stated | Dafny, Why3, Verus, F\*, SPARK, Frama-C WP |
| **Bounded or search-based checker** | Exhaustive search up to a stated bound, or bug search | `REVIEWED` (bounded result) or `REFUTED` (counterexample) | Kani, CBMC, `L1.5a`/`L1.5b` code-proof lanes |
| **Other / new method** | Stated in the declaration | Decided at intake; never higher than the closest row above | — |

`KERNEL-VERIFIED (EXACT ARITHMETIC)` keeps its meaning: an exact-arithmetic theorem accepted by a
proof-checking kernel. A solver-backed or bounded result is real evidence and is welcome, but it is
reported with its method class and does not use the kernel label. New status words for those
classes are a Phase 2 question, because the registry enforces the fixed vocabulary.

Every public label names the system, the target, and the replay status, for example:

```text
KERNEL-VERIFIED (EXACT ARITHMETIC) [Lean 4 v4.36.0 · target: model · gate-replayed · Tier A]
KERNEL-VERIFIED (EXACT ARITHMETIC) [Isabelle/HOL <release> · target: model · maintainer-replayed]
REVIEWED [Verus <commit> · solver-backed · target: source · supplied-not-replayed]
```

### 3.2 Proof target (a tag, not a rung)

| Tag | The theorem is about | Still required |
| :--- | :--- | :--- |
| `model` | An exact-arithmetic mathematical model of the code (today's `L1`) | `L2` engine tests; spec-fidelity review |
| `source` | The source code's semantics (the `L1.5` lane, or a verifier such as Verus or SPARK) | `L2` engine tests; the trusted compiler is named |
| `binary` | The compiled machine code, against a model of the processor and OS | `L2` engine tests; the processor/OS model is named as trusted |

The tag never replaces a rung. `L2` stays mandatory for any claim about a shipped engine, because a
proof covers only the code that was proved and the assumptions that were stated.

### 3.3 Replay status and trust tier

| Replay status | Meaning | Highest registry `trust_tier` |
| :--- | :--- | :--- |
| `gate-replayed` | Re-run by the FloodProofs CI gate | `tier_a_slsa` (Lean `v4.36.0` only today) |
| `maintainer-replayed` | A maintainer re-ran the declared `replay_command` in a sandbox and logged the output with SHA-256 | `sandbox_compiled` |
| `supplied-not-replayed` | Accepted as submitted; nobody at FloodProofs re-ran it | `supplied` |

### 3.4 `L4` and the proof target

`L4` (`Float-Verified`) has so far meant machine-checked IEEE-754 rounding bounds on an
exact-arithmetic **model** (Lean `Init.Data.Float.Model` or `FloatLib`). The bound then still has to
be trusted to carry over to whatever compiler and hardware run the engine. With a declared
verified-compiler toolchain, the same rung can be reached at target `binary`: the rounding bounds are
proved for the code the compiler emits, against a stated processor and OS model. Report it as
`L4 [target: binary]`.

Two limits always apply and go in the scope table:

- **Only the compiled kernel is covered.** An `L4 [target: binary]` proof covers the program that
  toolchain compiled, such as a reference kernel rewritten in that language. It says nothing about an
  upstream engine (HEC-RAS, SWMM, and others) built by a different compiler; `L2` differential tests
  against that engine remain the evidence for the engine itself.
- **The toolchain's trusted base is inherited.** Unverified checkers, a trusted front end, and a
  tested-but-unproved hardware model are named, as in §4 item 5.

## 4. Intake Review checklist

Run by a fresh-context reviewer from a different model family than the prover (see
[`adversarial-referee`](../.agents/skills/adversarial-referee/SKILL.md)). Record each item as
`pass`, `fail`, or `not attempted`, with a reason.

1. **Declaration complete.** Every §2 field is filled; versions are exact pins, not "latest".
2. **Statement review.** A plain-words restatement of each main theorem maps to the equation or rule
   it models. The reviewer reads the statement alone (§1b re-derivation) and checks it is not vacuous
   (a `Witness/`-style instance, or the tool's equivalent).
3. **Escape hatches and axioms.** Run the tool's own audit (for Lean, `gate/AxiomAudit.lean`; for
   others, the declared equivalent) and report the count. Any non-zero count caps the status at
   `SURVIVED-CONTROLS`.
4. **Replay attempt.** Re-run the `replay_command` in a sandbox with no network and no credentials
   (compiling or checking a proof runs code). Record `accept` / `reject` / `declined` / `not attempted`
   per checker, following the tri-state convention in [`METHODOLOGY.md`](../METHODOLOGY.md) §4.
5. **Trusted base read.** Read the tool's own threat model, soundness record, or known-issue list
   and copy the relevant limits into the claim's scope table. Unverified checkers, trusted
   front-ends, and unproved hardware or OS models are named explicitly.
6. **Maintenance check.** Record whether the tool is maintained. A research-preview or unmaintained
   tool is admitted, with that status in the label's declaration and the paper's scope table.
7. **No overstatement.** The claim's wording matches its method class, target, and replay status;
   "proved" is never used for a bounded or supplied-not-replayed result.

A claim that fails item 1, 3, or 7 is returned to the contributor; it is not rejected because of
the tool it uses.

## 5. Scope table

Every Track 2 PR and Track 3 paper carries a **"What the Proof Does NOT Prove"** table, naming the
proof system in its rows. The legacy heading **"What Lean Does NOT Prove"** remains valid for Lean
work and for every existing paper; `scripts/check_claim_map.py` accepts either.

## 6. Worked intake note: Rattle (December 2026)

Rattle is an **admitted** proof system: a Rattle/AnTT proof may support a FloodProofs claim today,
declared under §2 and labelled by target and replay status. No Rattle-based FloodProofs claim exists
yet. Facts below are from the upstream README at [`anthropics/rattle`](https://github.com/anthropics/rattle),
retrieved 2026-12-20.

| Field | Value |
| :--- | :--- |
| Method class | Kernel-checked proof assistant (AnTT) over a language with formal MIR semantics |
| Proof target | `binary` (x86-64 Linux, against a formal x86 and Linux model) |
| Licence / status | Apache-2.0; "Research preview. Not maintained and not accepting contributions." |
| Trusted base (upstream's own list) | Source-to-MIR front-end is trusted; AnTT is unverified; the x86/Linux model's match with real hardware is tested, not proved; known soundness holes exist |
| Floating-point evidence | Upstream's verified ray tracer: "Our proof bounds the IEEE 754 rounding error of each operation and then shows that the accumulated error stays within the tolerance", for vectorized single-precision code ([`rattle/examples/ray_tracer/README.md`](https://github.com/anthropics/rattle/blob/main/rattle/examples/ray_tracer/README.md)). Upstream also notes these theorems "do not bound the error of an individual image". |
| Replay status today | Not attempted |

A Rattle proof is labelled with its target and replay status, and its scope table lists each item
in the trusted-base row. Rattle-specific declaration rules:

- Pin the exact `anthropics/rattle` commit (full SHA). Upstream is unmaintained and may change without notice.
- The `replay_command` runs the proofs (`bazel test` on the proving target). A build made with
  `rattle build --unproved` is never evidence.
- Calls into C or other foreign code take their declared contract as an axiom; list each one, because
  the claim proves nothing past such a call.

Hydraulic prior art: [`SWMMBobSWMM6/swmm5-xsect-rattle`](https://github.com/SWMMBobSWMM6/swmm5-xsect-rattle)
(public, MIT, created 2026-12-19) ports EPA SWMM 5.2.4's circular cross-section lookup to Rattle, linked
publicly by Robert Dickinson. Its README reports a specification checked bit-for-bit against EPA's compiled C,
with the Rattle port "written, not yet compiled" and the program proofs not done (as of 2026-12-20).

Rattle is a toolchain that could reach `L4 [target: binary]` (§3.4) — machine-checked rounding bounds on emitted x86
code — which the ladder has so far reached only at target `model`. For FloodProofs that would mean a
reference hydraulic kernel written in Rattle, not a proof about an upstream engine. Upstream performance figures are
the project's own preliminary benchmarks and are unverified here.

## 7. Phase 2 (not in this change)

- A gate adapter for a second proof system (candidate: Rocq or Isabelle), reaching Tier B first.
- A pilot `L4 [target: binary]` reference kernel in a verified-compiler toolchain (candidate: Rattle; e.g. a single-precision Manning friction-slope evaluation with a stated tolerance), reported beside the Lean `L1` model of the same formula.
- Registry fields for `proof_system`, `method_class`, `proof_target`, and `replay_status`.
- A decision on status words for solver-backed and bounded results.
- Updating the preprints submission guide ("Ask about Lean") to "Ask about a machine-checked proof".
