---
name: lean-formalize-and-gate
description: Author L1 exact-arithmetic Lean 4 (v4.36.0) specs with a Turn-1 Statement-Only Stop, non-vacuity witnesses, Challenge/Solution separation, either-direction (*_neg) refutation packs, 3-tier proof automation (grind, LeanHammer/LLMlean, minimal harnesses), comparator.json, SHA256SUMS.txt, bubblewrap --paranoid verification (official kernel + 5 distributed external checkers), Tier A SLSA CI, proof-plan headers with first_unjustified_step, declared trusted Spec/ statement surface, the documented Tier A+ four-criterion target, and What Lean Does NOT Prove tables.
---

# Lean Formalize & Gate (`L1` Exact Arithmetic → Tier A SLSA Attestation) — FloodProofs v2.2

Use this skill for **Track 2** and **Track 3** formalizations. Every domain lives in its own isolated Lean `v4.36.0` package under `domains/<name>/` so freezing one domain never invalidates another domain's `FORMAL_TREE_SHA256`.

## 1. Strict `Challenge/` vs. `Solution/` Separation

Every domain package MUST separate the frozen specification from proofs:

```text
domains/<name>/
├── lean-toolchain               # pinned: leanprover/lean4:v4.36.0
├── lakefile.toml                # isolated package definition
├── lake-manifest.json           # pinned Mathlib / dependency commits
├── FloodLean<Name>/Spec/*.lean  # pure definitions only (FROZEN)
├── Challenge/*.lean             # exact theorem signatures with `sorry` (FROZEN)
├── Challenge.lean               # root import of Challenge/*
├── FloodLean<Name>/Witness/*.lean # MANDATORY non-vacuity witnesses
├── FloodLean<Name>/Proof/*.lean   # zero-sorry proofs of frozen theorems
├── Solution.lean                # root import of Proof/* + Witness/*
├── comparator.json              # exact theorem_names + permitted_axioms
└── spec/
    ├── headline.txt             # theorem, hypothesis bundle, witness triples
    └── SHA256SUMS.txt           # LF-normalized SHA-256 hashes of frozen files
```

### Non-Negotiable Spec Rules
1. **Mandatory non-vacuity witness (`Witness/*.lean`):** Every theorem with nontrivial hypotheses MUST have a concrete proved witness demonstrating that the hypothesis bundle is satisfiable (prevents proving `False → P`).
2. **Allowed axioms only:** `propext`, `Quot.sound`, `Classical.choice`. Zero `sorry`, zero `sorryAx`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `implemented_by` / `unsafe` / `partial`.
3. **Blind Back-Translation before proof freeze:** An independent reviewer from a different model family translates `Spec/` + `Challenge/` back to plain math and diffs line-by-line against the real C/C++/Rust/Fortran solver code.
4. **Hard budget cap:** If a proof lane fails `> 3` prover rounds or exceeds `15 min` gate wall-time, pause and escalate to a human maintainer rather than weakening the specification.
5. **Proof-plan header:** Every `Proof/*.lean` file opens with a doc comment stating (a) the proof strategy in ≤ 5 lines, (b) the lemma list with `proved | open` status, and (c) `first_unjustified_step:` — the earliest lemma or modelling step whose truth is not yet kernel-checked or source-anchored. On a failed prover round, classify each open lemma as **strategy-wrong** (rethink) or **too-coarse** (decompose further) before the next round. *(Adapted from the "name the first unjustified step" practice in Alpöge & Furman, arXiv:2608.13637, App. B.2, and the two-cause lemma-revision rule in Harmonic's Aristotle, arXiv:2510.01346.)*
   ```lean
   /-! Proof plan — <theorem id> (illustrative template)
   Strategy: bound Δt by slot celerity, then close the μ-inequality by monotonicity.
   Lemmas: slot_wave_speed_pos (proved) · <mu_bound_lemma> (open)
   first_unjustified_step: <mu_bound_lemma> assumes `L > 0` is carried by the validity hypothesis. -/
   ```
6. **Disprove-first budget & either-direction (`*_neg`) refutation packs:** Before investing prover rounds in a frozen `Challenge/` theorem, spend a small bounded budget trying to prove its negation or to build a counterexample instance (an exact-rational input or a control object `C1–C8`). A false engineering conjecture caught here costs minutes, not prover rounds. When a conjecture is false and you publish a kernel-verified refutation, draft its logical negation (`<name>_neg`) or an explicit counterexample existence theorem in `Challenge/`, run a fresh Turn-1 statement-only review and approval on that new refutation statement (Rule 10), **remove the false conjecture name from `comparator.json` and `spec/headline.txt`**, add the refutation name to `comparator.json`, ensure `spec/headline.txt` retains **at least one valid `<theorem> <hypothesis-bundle> <witness>` triple** after replacement (for a refutation-only pack, add the approved refutation triple so `gate/AxiomAudit.lean` never sees an empty `spec/headline.txt`), and **regenerate `spec/SHA256SUMS.txt`** so `gate/gate.sh` + `lake comparator --paranoid` attest the refutation through the same Tier A SLSA pipeline (matching the either-direction `proof` / `refutation` comparator design in CMU L3 Lab's `ReuF2F`, `arXiv:2610.27046`), and log the outcome in the Campaign Ledger.
7. **Declared trusted statement surface:** `Challenge/` files import project-local `Spec/` definitions (there is no upstream Mathlib definition of a culvert, slot, or limiter). Those `Spec/` files are therefore **trusted statement surface**, not proof surface — unlike a Mathlib-only challenge file. Freeze them in `spec/SHA256SUMS.txt`, list them as trusted in every receipt and public summary, prefer Mathlib definitions wherever one exists, and audit them for Lean total-function conventions (e.g. `x / 0 = 0` on reals) that silently change hydraulic meaning near dry or zero-width states (control `C3`).
8. **Placeholder blindness & the Abstraction & Placeholder Ledger:** *Lean finds defects only in what is modeled — never in what is left as an abstract parameter or a skipped branch.* A theorem over an abstract coefficient, a stubbed function, or a branch the model never enters says nothing about the real value or the real branch. Every `Spec/*.lean` header MUST therefore carry an **Abstraction & Placeholder Ledger** listing every (a) abstract input or opaque parameter, (b) skipped branch (e.g. a `continue` guard or early-return in the solver), and (c) startup or boundary override, each with its solver source pointer and its paired `L2` probe:
   ```lean
   /-! Abstraction & Placeholder Ledger — <spec id> (illustrative template)
   | Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
   | `cd` | abstract-input | `<file>:<line>` | `probe_cd_sweep` |
   | `if (h <= 0) continue` | skipped-branch | `<file>:<line>` | `probe_dry_guard` |
   -/
   ```
   **No abstract placeholder without a paired `L2` boundary probe.** A ledger row with an empty probe column blocks the `Spec/` freeze; lane `R-A` ([`adversarial-referee`](../adversarial-referee/SKILL.md) §1a) audits the ledger line by line.
9. **Paired sign/magnitude checks:** Every `L1` sign or monotonicity theorem MUST ship with a companion **step-magnitude or extreme-parameter `L2` probe** (for example `|Δy|` at small `dt`, tiny openings, near-zero depths), because a sign proof does not bound the size of a jump. Declare the pair in the proof-plan header and test it against control `C8` (startup / step growth).
10. **Two-Turn Statement-Only Stop:** Never ask an agent to author `Spec/` + `Challenge/` definitions and prove the `Challenge/` theorems in a single unreviewed turn. In **Turn 1**, draft `Spec/*.lean`, `Challenge/*.lean` (with `sorry`), the Abstraction & Placeholder Ledger, and **proved** non-vacuity witnesses in `Witness/*.lean` (so non-vacuity is demonstrated before approval, avoiding an `R-A` blocker) — **and stop before attempting any `Challenge/` proofs**. Have a human or cross-family referee audit every definition and Lean total-function edge case (e.g., `x / 0 = 0`, `0 * Real.log 0 = 0`) and run Blind Back-Translation *before* issuing **Turn 2** to prove the frozen statements. If Turn 2 instead uncovers a counterexample and writes a new `*_neg` refutation statement, that new statement requires its own fresh Turn-1 review and explicit approval before freezing or proving. *(Adapted from Sean Welleck's CMU tutorial, "Lean for Machine Learning Researchers", Dec 2026.)*

## 2. Claim-Ladder Discipline (`L1–L4`)

Declare the exact rung on every theorem and table:

- **`L1` (`Model-Proved`):** Exact real-arithmetic Lean `v4.36.0` theorem passing `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`.
- **`L2` (`Oracle-Tested`):** `L1` + compiled-engine differential/unit tests matching the frozen spec.
- **`L3` (`Trace-Replayed`):** `L2` + exact rational execution traces replayed through `lean --run`.
- **`L4` (`Float-Verified`):** `L1` + machine-checked IEEE-754 floating-point error bounds. When targeting `L4`, leverage Lean `v4.36.0` `Init.Data.Float.Model` and/or `FloatLib` (`arXiv:2609.19352`) rather than hand-waving rounding error.

## 2a. Proof-Automation Stack & Blueprint Discipline

To stay within the `<= 3` prover-round and `15 min` gate budget cap without weakening specs, work up a three-tier automation stack (adapted from Sean Welleck & CMU L3 Lab, Dec 2026):

1. **Tier 1 — Built-in domain tactics (zero extra dependencies; default first reach):** Prefer Lean 4's built-in `grind` tactic alongside `omega`, `linarith`, `ring`, and `positivity` to close routine algebraic, congruence, and case-split subgoals cleanly inside our pinned `v4.36.0` toolchain.
2. **Tier 2 — Optional single-proof helpers (drafting only):** Premise-selection hammers such as [`LeanHammer`](https://cmu-l3.github.io/lean-hammer/) and interactive tactic assistants such as [`LLMlean`](https://github.com/cmu-l3/llmlean) (`llmqed` / `llmstep` / proof optimization) may be used during exploratory drafting. Final committed `Proof/*.lean` files MUST NOT import external LLM helper packages and must compile cleanly against pinned `lean-toolchain` + `lake-manifest.json` alone.
3. **Tier 3 — Agentic formalization & fair benchmarking:** Use a general-purpose coding agent with terminal + `lake comparator` feedback for full domain packs, or a minimal standardized harness such as [`Leanimum-agent`](https://github.com/cmu-l3/Leanimum-agent) (`arXiv:2610.27046`) when running apples-to-apples comparisons across Builder models.
4. **Lightweight Blueprint dependency list (multi-lemma packs):** For domain packs with `> 10` theorems or deep lemma chains, include a compact `Blueprint` dependency list or DAG (`Spec def -> helper lemma -> headline theorem`) in the domain `README.md` or root `Proof/` doc comment so reviewers can trace which open lemmas block each headline claim.

## 3. Running the 7-Step Gate & Tier A SLSA Attestation

1. **Freeze hashes:** Update `domains/<name>/spec/SHA256SUMS.txt` (LF-normalized) and `domains/<name>/comparator.json` with every frozen theorem name.
2. **Tier B (local fast witness — always set `GATE_PARANOID=1` for direct `gate.sh` calls and pass `domains/<name>`, e.g. `domains/swmm`, never bare `swmm`):**
   ```bash
   GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
   # or via native Linux bubblewrap wrapper / Docker (paranoid enabled by default):
   bash gate/runners/local_bwrap.sh --domain domains/swmm
   bash gate/runners/docker.sh --domain domains/swmm
   ```
   Confirm `GATE_SH_VERSION=3`, `mode=bubblewrap`, `rebuilt=1`, `0` `Sandbox disabled` warnings, `leanchecker` pass, and `lake comparator --paranoid` pass (official Lean kernel + 5 distributed external checkers `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` — 6 checks; checker diversity varies: `lean4lean` derives from the C++ kernel and is not fully independent, while `con-leche`/`con-ron` come with a formal soundness proof relative to set theory). Report "official kernel + N external checkers", never "N independent kernels".
3. **Tier A (required for public PRs, releases, and papers):** Run `.github/workflows/verify-domain.yml` on GitHub Actions Linux (`ubuntu-24.04`) with `bubblewrap --paranoid` and `actions/attest-build-provenance@v2` (SLSA Build Provenance). Public label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`TIER A — PUBLIC ATTESTED`).
4. **Tier A⁺ four-criterion standard (*documented target* — headline claims / Track 3):** `gate/gate.sh` and `verify-domain.yml` do **not** yet implement the steps below; until they do, never label a result Tier A⁺. The target, adapted from the Xena Project four questions (12 Nov 2026) and the Lean FRO & Mathlib Initiative joint statement (21 Nov 2026) — see [`METHODOLOGY.md`](../../../METHODOLOGY.md) §4:
   1. **Statement vetted:** emit `statement_dossier.md` — every headline theorem printed with `set_option pp.all true`, its transitive trusted `Spec/` definitions, a plain-language back-translation, and an explicit non-claims list — and have a named human vet it.
   2. **Reproducible compile:** from a clean sandboxed build, produce NDJSON exports of `Solution` and `Challenge` and publish their **inert-export SHA-256**; an independent environment must reproduce the same hashes.
   3. **Two independent statement comparisons on the exports:** `lake comparator` with `--challenge-from-export` / `--solution-from-export`, **and** `con-leche --compare`.
   4. **Multi-checker validity on the inert export:** following the Lean Kernel Arena convention, record every checker separately as `accept` (exit `0`) | `reject` (exit `1`) | `declined` (exit `2`, checker cannot handle this proof). A `declined` checker is not a pass and does not count toward diversity.
   ```bash
   # Illustrative only — confirm the exporter invocation and con-leche --compare availability for the pinned toolchain first.
   lake comparator --paranoid --json \
     --challenge-from-export=challenge.ndjson --solution-from-export=solution.ndjson > comparator-report.json
   con-leche --compare challenge.ndjson solution.ndjson
   sha256sum challenge.ndjson solution.ndjson statement_dossier.md
   ```
   **Summary ≤ log:** any public verification sentence must be backed line-for-line by the gate log (if a checker ran on `.olean` files rather than the export, or a step used a stub, say so).

## 4. Mandatory `"What Lean Does NOT Prove"` Table

Copy and customize this table into every domain `README.md`, Track 2 PR, and Track 3 paper:

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 floating-point rounding & cancellation | No | `L2` compiled-engine tests (or `L4` via `Init.Data.Float.Model` / `FloatLib`) |
| Guard tolerances & floor clamps (`FUDGE`, `MinRouteStep`, wet/dry cutoffs) | No (outside modeled branch) | Explicit hypothesis boundary + `L2` boundary unit tests |
| Unmodeled solver branches & outer nonlinear loops | No | Stage 2 Blind Back-Translation diff against engine source |
| Informal paper/textbook derivation steps & proof-path equivalence | No | Lean checks only that the formal proof establishes the formal statement — not that an informal prose argument is valid, nor that the formal proof followed the same steps (e.g., an agent may take a different algebraic route or rely on total-function conventions like `x / 0 = 0`). `CLAIM_MAP.md` provides claim-to-evidence traceability and `R-0` independently re-derives a key result; auditing informal derivation steps requires a separate derivation review. |
| Convergence on arbitrary real-world meshes | No | Stage 4 empirical `ledger.json` (all runs disclosed) |
| Physical validation, PE seal, or regulatory approval | No | Validation is outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
