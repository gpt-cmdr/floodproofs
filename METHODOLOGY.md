# FloodProofs v2.2 Methodology & Architecture

This guide explains how FloodProofs's (formerly **FloodLean**; repository at [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs), portal at [floodproofs.com](https://floodproofs.com) (formerly `floodlean.com`)) **Two-Filter Stage 0 Discovery & 3-Track Router**, **`L1–L4` Claim Ladder**, **Dual-Tier Kernel Verification**, **Cross-Family Adversarial Gate**, **v2.2 frontier-discovery discipline** (epistemic contract, adversarial control objects, failure-mode review lanes, Tier A⁺ target, evaluator-gaming guardrails, loop saturation, and the Campaign Ledger), and **Lessons Learned** fit together into a portable open-science verification workflow.

---

## 1. End-to-End Architecture

FloodProofs separates every engineering or scientific task into **Layer 1 (Portable Core)** and **Layer 2 (Local Site Profile)**:

- **Layer 1 (`floodproofs`, formerly `floodlean`, public MIT + CC-BY-4.0 + DCO):**
  - Cross-tool agent entrypoints (`AGENTS.md`, `CLAUDE.md`, `GEMINI.md`), the **10-skill portable kit** (`.agents/skills/`), and the **Iterative Discovery–Formalization–Re-Assessment Spiral** ([`docs/ITERATIVE_DISCOVERY_SPIRAL.md`](docs/ITERATIVE_DISCOVERY_SPIRAL.md) + [`ideas/reassessment_register.example.json`](ideas/reassessment_register.example.json)).
  - Isolated per-domain Lean `v4.36.0` packages (`domains/<name>/`) with independent `FORMAL_TREE_SHA256` hashes so updating one domain never invalidates another domain's receipts.
  - Hardened `GATE_SH_VERSION=3` runner kit (`GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, `gate/AxiomAudit.lean`, `gate/runners/{local_bwrap,docker,slurm}` — always pass the `domains/<name>` path, never bare `<name>`).
  - Lightweight pre-PR & publication QA/QC scripts (`scripts/pre_pr_check.py`, `scripts/leak_scan.py`, `scripts/verify_citations.py`, `scripts/check_claim_map.py`, `scripts/validate_registry.py`, `scripts/build_claims.py`).
- **Layer 2 (gitignored `.floodlean.site.toml`):**
  - Adopter-configured `[mission]` lanes (`core_lane`, `adjacent_lanes`, `out_of_lane_policy`, `min_e2e_perf_gain_pct`), local compute backend, HPC queue settings, and contributor-chosen model overrides. Never committed to any public repository.

---

## 2. Two-Filter Stage 0 Discovery & 3-Track Router

**Real practical progress is the goal; a paper is an optional byproduct.** FloodProofs replaces one-size-fits-all bureaucracy with a two-stage, two-filter Stage 0 workflow that separates divergent candidate mining from convergent screening and never gates a clean Track 1 PR behind proof or paper criteria.

**Epistemic contract.** Stage 0 opens by fixing terms: genuine attempts, adversarial review kept on, and honest reporting of whatever survives — **including nothing**. The `5–10` candidate count in `stage0-discovery` is a **ceiling, not a quota**: an empty candidate table with a Dead-End Log is a valid Stage 0 result. Confidence is never an input to verification, and claim status uses one fixed vocabulary (`HYPOTHESIS`, `REFUTED`, `SURVIVED-CONTROLS`, `REVIEWED`, `KERNEL-VERIFIED (EXACT ARITHMETIC)`, `HANDED-OVER (HUMAN EXPERT)`; see [`AGENTS.md`](AGENTS.md) §1.7). Every candidate faces at least one shared **adversarial control object** (`C1–C8`, `stage0-discovery` §4a) with both a sensitivity test and a "proves-too-much" test, and names its **`first_unjustified_step`** (§4b). *(Adapted from the "set the epistemic contract first", "parallelism with controls", and "name the first unjustified step" practices reported in Alpöge & Furman, arXiv:2608.13637, App. B.2 and B.6. The hydraulic control catalog itself is a FloodProofs engineering adaptation, not a prescription from that source.)*

```text
Target Codebase / Workload (scoped to .floodlean.site.toml [mission])
     │
     ▼
[Stage 0 Discovery] (.agents/skills/stage0-discovery/SKILL.md — Builder family)
     └─ 7 Mathematical Forensics + 5 Practical Performance patterns → up to 5–10 falsifiable candidates
        (ceiling, not quota; each faces controls C1–C8 + names first_unjustified_step; zero survivors is valid)
     │
     ▼
[Stage 0 Triage — Filter 1: Practical Value & Mission Fit] (.agents/skills/stage0-triage/SKILL.md — Referee family)
     ├─ Checks: Lane fit + Concrete impact (real defect or >=15–20% e2e gain) + ROI quadrant + Reality check
     ├──► PARK (Out of Lane)                → 5-line note and STOP
     ├──► DROP (Mirage / Refuted / Low-ROI) → stop early, zero wasted effort
     ├──► SHIP (Track 1: Engineering PR)    → L2 parity + upstream CI + leak_scan + DCO (ZERO Lean/paper gate)
     └──► SHIP + PROVE (Track 2 candidate)  → Filter 2 Lean L1 cutoff check
            │
            ▼
[Stage 0 Triage — Filter 2: Optional Additive Promotion (Never Gates Track 1)]
     ├──► Track 2 (+ Lean L1): silent math defect, core kernel/limiter, or cross-solver invariant (default L1+L2)
     │      └─ L2 failing-first probe + L1 Lean Spec/Witness/Proof + Tier A SLSA + Cross-Family Audit
     └──► Track 3 (+ Paper / Technical Note / Software Paper — HUMAN-GATED)
            └─ Parity-First Maturity Gate (real impl + wide parity + stable design + frozen Lean)
               + Live Crossref/DataCite/arXiv prior-art check ([F]/[S]/[U] + DOI quarantine)
               + 10-Point Positive Rubric (>=7/10, zero hard-kills) + Venue-Fit Router
               + 1-Page Track 3 Promotion Memo → EXPLICIT HUMAN APPROVAL REQUIRED BEFORE DRAFTING
               + Plain-Language Executive Summary + CLAIM_MAP.md + Live DOIs + SHA-256 logs + "What Lean Does NOT Prove"
               + AI_DISCLOSURE.md + PDF Raw-Byte/URI Check + Cross-Family ACCEPT + Co-Author Consent
```

### 2.1 Iterative Discovery–Formalization–Re-Assessment Spiral (Layer 1 Core Principle)

> *"Discovery is never done; it is only paused to formalize findings and then return to research and discovery, to continue pushing the frontier."*

Formalization — frozen Lean 4 theorems (`L1`), machine-checked refutations, opt-in `L1.5` C99 trust-core contracts, `L2` compiled-engine parity checks, and claim-bound technical notes — is a **checkpoint**, not a finish line. Each checkpoint locks in verified ground truth so the next cycle of research and discovery starts from a higher, unshakeable floor. Layer 1 organizes this ongoing loop into six explicit phases (full specification: [`docs/ITERATIVE_DISCOVERY_SPIRAL.md`](docs/ITERATIVE_DISCOVERY_SPIRAL.md)):

1. **Frontier Brainstorming & Literature Mining:** Cross-domain literature search and hardware/mathematical roofline anchoring.
2. **Fast Empirical Kill-Testing & Profiling:** Falsifiable 1-day experiments on real code and exact-rational probes, logging exact hardware and numerical measurements.
3. **Mechanism Extraction from Both Wins AND Failures:** Never record only *"worked"* or *"failed"* — record the underlying mathematical, numerical, or hardware mechanism and every assumption tested.
4. **Formalization Checkpoint:** Pause discovery to freeze Lean 4 theorems and counterexamples, bind `L1.5` C99 trust cores where warranted, run cross-family review, and publish claim-bound findings on [floodproofs.com](https://floodproofs.com).
5. **Trigger-Driven Re-Assessment Pass:** Whenever a new win, hardware measurement, or frozen theorem invalidates an assumption behind a prior dead end or shifts the baseline roofline, explicitly re-audit the **Re-Assessment & Dead-End Register** ([`ideas/reassessment_register.example.json`](ideas/reassessment_register.example.json)) against its `reopen_triggers` to either **`finalized_kill`** or **`reopened`** (with a concretely distinct approach).
6. **Frontier Expansion & Open Knowledge Sharing:** Propose the next generation of hypotheses unlocked by the new mechanisms, and publish the living **Re-Assessment & Dead-End Register** (`finalized_kill | reopened | promoted`) alongside frozen proofs so the wider community builds on both successes and falsified paths.

---

## 3. Four-Level Claim Ladder (`L1–L4`) & Scope Honesty

**`L1`** is formal, model-level evidence that *supports* code verification (a proof about an exact-arithmetic model of the code); **`L2`** differential tests against the compiled engine are the code-verification evidence proper. Terms follow **ASME VVUQ 1-2022** and **Oberkampf & Roy (2010)**, with **NASA-STD-7009B** for credibility and independence; ASME V&V 20 is cited only as the CFD and heat-transfer standard that uses this taxonomy for validation and solution accuracy. Neither rung is solution verification or validation, and never a PE seal or regulatory approval. (ASME VVUQ 1-2022 is the terminology standard; Oberkampf & Roy (2010) separate code verification, which is evidence about the *code*, from solution verification and validation. An `L1` theorem is a statement about an exact-arithmetic *model* of the code, which is why `L2` is required before any claim about the shipped binary.) Every theorem, PR, and manuscript table states its exact rung:

| Rung | Label | What It Establishes | Residual Gap Closed By |
| :--- | :--- | :--- | :--- |
| **`L1`** | **`Model-Proved`** | Exact real-arithmetic theorem accepted by a proof-checking kernel in a declared, intake-reviewed proof system. Reference profile (only automated gate today): Lean `v4.36.0` proof (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), checked by `leanchecker` + `lake comparator --paranoid` (official kernel + 5 distributed external checkers — 6 checks; diversity varies). | Spec fidelity & floating-point gap → `L2`, `L3`, `L4`, and `"What the Proof Does NOT Prove"` (legacy `"What Lean Does NOT Prove"` accepted). |
| **`L2`** | **`Oracle-Tested`** | `L1` + failing-first, finite-difference, or dense differential tests on the compiled solver across all active code paths. | Finite test coverage → `L3` or `L4`. |
| **`L3`** | **`Trace-Replayed`** | `L2` + exact rational solver execution traces replayed step-by-step through the declared proof system's evaluator (reference: `lean --run`). | IEEE-754 rounding outside rationalized steps → `L4`. |
| **`L4`** | **`Float-Verified`** | `L1` + machine-checked IEEE-754 rounding / interval error bounds (e.g., Lean `v4.36.0` `Init.Data.Float.Model` or `FloatLib`); with a declared verified-compiler toolchain it may be reached at target `binary` for that compiled kernel (`docs/PROOF_SYSTEMS.md` §3.4). | Physical modeling & field validation (outside code verification; ASME V&V 20 governs validation uncertainty for CFD). |

**Opt-in `L1.5` Code-Proof evidence lane.** Source-level evidence that sits between the `L1` model and the `L2` binary: `L1.5a` (breeze) and `L1.5b` (flight + `muta-assist`) find bugs in real code; `L1.5c` (ProofCert, CompCert 3.17 `Csem`, C only) targets UB-freedom and a functional contract for a small sequential C99 Trust Core, bound to its `L1` statement by SHA-256 through `gate/code_proof_gate.sh`. Both reference routines still lack a ProofCert statement and proof. The proof toolchain runs on a separate Lean `v4.35.0` sidecar toolchain, is reported beside a rung rather than as one, and has its own "What L1.5 Code Proof Does NOT Prove" table (CUDA concurrency, signed-overflow wrap in `Csem`, termination, stack, compiler backends, hardware faults). Specification: [`docs/L15_CODE_PROOF_LAYER.md`](docs/L15_CODE_PROOF_LAYER.md).

**Proof-System Declaration & Intake Review (Phase 1).** FloodProofs is permissive on verification *method* and strict on *disclosure*. Any proof assistant, solver-backed verifier, model checker, or verified compiler is admissible when the claim carries a complete Proof-System Declaration (tool, exact version, method class, proof target `model`/`source`/`binary`, checkers, axioms, escape hatches, trusted base, known soundness issues, replay command, replay status) and passes the Intake Review checklist. Lean `v4.36.0` remains the reference profile and the only system with an automated Tier A gate; other systems reach at most `sandbox_compiled` (maintainer-replayed) or `supplied` (not replayed) until a gate adapter exists. `KERNEL-VERIFIED (EXACT ARITHMETIC)` stays reserved for kernel-checked proofs, and every public label names the system, target, and replay status. The proof target is a tag, never a rung, and never removes the `L2` requirement. Specification: [`docs/PROOF_SYSTEMS.md`](docs/PROOF_SYSTEMS.md).

---

## 4. Dual-Tier Kernel Verification (Tier A vs. Tier B)

| Tier | Execution Environment | Trust Anchor | Permitted Public Label |
| :--- | :--- | :--- | :--- |
| **Tier A (Public External Trust Anchor)** | Clean-room **GitHub Actions** (`ubuntu-24.04`) running `GATE_SH_VERSION=3` inside `bubblewrap` (`--paranoid`: official Lean kernel + 5 distributed external checkers `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` — 6 checks; checker diversity varies) + **SLSA Build Provenance** (`actions/attest-build-provenance@v2` / Sigstore OIDC) + Zenodo/Release DOI. | Independently re-executable and cryptographically verifiable by any external referee without trusting private hardware. | **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`TIER A — PUBLIC ATTESTED`) |
| **Tier B (Local Fast Witness)** | Local air-gapped Linux `bubblewrap` (`GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, `local_bwrap.sh`, or Docker container; `rebuilt=1`, `network=down`). | Fast local iteration witness only; never sole basis for public journal claims. | **`KERNEL-VERIFIED (TIER B — LOCAL SANDBOX)`** |

**Checker-diversity wording (corrected in v2.2).** Earlier text counted each of the five `--paranoid` external checkers as an independent kernel implementation. The six-check count is right (official kernel + the five external checkers distributed with Lean, per the Lake `comparator` reference: `https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/`), but FloodProofs treats "independent" as an overstatement based on the `lean4lean` README (`https://github.com/digama0/lean4lean`), which states that it is derived directly from the C++ kernel implementation and likely shares some of its bugs, while `con-leche` and `con-ron` come with a formal proof, relative to set theory, that they cannot accept a false proof (Lean FRO & Mathlib Initiative joint statement, 21 Nov 2026: `https://leanprover-community.github.io/blog/posts/riemann-hypothesis/`). Report **"official kernel + N external checkers"**, never "N independent kernels".

### Tier A⁺ — Four-Criterion Standard (*documented target* for Track 3 and any headline public claim)

> **Status:** *documented target.* `gate/gate.sh` and `.github/workflows/verify-domain.yml` are **not** changed by v2.2 and do not yet emit the export hashes, second comparison, statement dossier, or per-checker tri-state map below. Until they do, no receipt may claim Tier A⁺; current public claims remain Tier A.

Adapted from the four questions used to vet the November 2026 Lean verification of the Riemann Hypothesis (Xena Project, *"…and the proof is checked in Lean"*, 12 Nov 2026; Lean FRO & Mathlib Initiative joint statement, 21 Nov 2026; Lean Reference, *Validating a Lean Proof*):

| # | Criterion | FloodProofs target implementation | Target receipt field |
| :-: | :--- | :--- | :--- |
| 1 | **The statement is the intended one** | Human-vetted **statement dossier**: every headline theorem printed with `set_option pp.all true` (all coercions, instances, implicit arguments, universe levels visible), its transitive `Spec/` definitions, and a plain-language back-translation diffed against solver source (`adversarial-referee` lane `R-A`), plus an explicit **non-claims** list. | `statement_dossier_sha256`, `statement_vetted_by` (human) |
| 2 | **It compiles, reproducibly** | Clean sandboxed build (no inherited `.lake`, network off); NDJSON export of `Solution` and `Challenge` with published SHA-256; a second independent environment reproduces the **same inert-export SHA-256**. | `solution_export_sha256`, `challenge_export_sha256`, `reproduced_by` (≥ 1) |
| 3 | **The code proves that statement** | **Two independent statement comparisons on the exports:** `lake comparator` with `--challenge-from-export` / `--solution-from-export`, **and** `con-leche --compare`. | `compare_tools` with per-tool outcome |
| 4 | **The proof is valid (kernel-bug-robust)** | `--paranoid` on the **inert export** (official kernel + the five distributed external checkers), each checker recorded separately. | `kernels`: `accept` \| `reject` \| `declined` per checker |

**Honesty rules.**
- **Tri-state checker outcomes.** Following the Lean Kernel Arena convention (`https://github.com/leanprover/lean-kernel-arena`), individual checkers report exit `0` = `accept`, `1` = `reject`, `2` = `declined` (checker cannot handle this proof). (Separately, for the whole `lake comparator` command, exit `2` means the judgment could not run at all.) A `declined` checker is **not** a pass: list it and do not count it toward diversity.
- **Declared trusted statement surface.** The RH stack isolates its statement in a challenge file that **imports only Mathlib**. FloodProofs cannot: there is no upstream library definition of a culvert, a Preissmann slot, or a timestep limiter, so `Challenge/` files import project-local `Spec/` definitions (e.g. `domains/swmm/Challenge/*.lean` imports `FloodLeanSwmm.Spec.*`). Those `Spec/` files are therefore **trusted statement surface**, not proof surface: they are frozen by `spec/SHA256SUMS.txt`, vetted under criterion 1, and must be listed as such in every Tier A / Tier A⁺ receipt and public summary. Where a Mathlib definition exists, prefer it over a project re-definition, and audit every `Spec/` for Lean/Mathlib total-function conventions (e.g. real division by zero evaluates to `0`) that silently change hydraulic meaning near dry or zero-width states (control `C3`).
- **Summary ≤ log.** Any public sentence about verification must be backed line-for-line by the gate log; if a checker ran on `.olean` files rather than the export, or a step used a stub build, say so in the summary.
- **Lean ≠ PDF.** A kernel-verified theorem establishes only the Lean statement — never manuscript prose, figures, or engineering interpretation.
- **Unconfirmed tooling.** The exact exporter invocation for the pinned toolchain, the availability of `con-leche --compare` on that toolchain, and how the per-checker tri-state map is obtained (`--json` report vs. separate checker runs) must be confirmed before this target is wired into `gate/`.

---

## 5. Cross-Family Adversarial Gate

An LLM auditing its own output suffers from shared blind spots and persuasive chain-of-thought bias. FloodProofs enforces:

```text
Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
```

- **Default reference pairing:** Google Gemini builds/proves/integrates; Anthropic Claude conducts a **fresh-context** adversarial audit (zero shared builder chat history), Stage 0 prior-art triage, and scientific prose review; Lean 4 kernels + sanitizers + live Crossref/arXiv APIs act as deterministic arbiters.
- **Machine-checked review receipt:** Every Track 2/3 merge or submission validates a review-receipt JSON (normalized `builder_family != reviewer_family`, `fresh_context == true`, explicit accepted `verdict`, `reviewed_commit` matching `HEAD`, `open_blockers == 0`, `open_majors == 0`) via `python scripts/pre_pr_check.py --review-receipt <path>`.
- **Natural-language verification is a triage signal, never a gate.** In the published FirstProof run, each of the two Aletheia agents — whose internal verification is natural-language — individually had at least one false positive (Feng et al., arXiv:2602.21201, §3.3). LLM review findings route work; only deterministic artifacts (kernels, tests, recomputed numbers) clear gates.
- **Failure-mode lanes and statement-alone re-derivation (v2.2).** Track 2 merges and extraordinary claims are reviewed by blind, lane-assigned referees (`R-A` spec fidelity … `R-F` evidence & numbers), followed by an `R-0` re-derivation from the frozen statement alone and a bounded negation/disproof attempt (`adversarial-referee` §1a–§1b); internal review stops at saturation and hands outward via a Human Handover Memo (§3a). Review receipts may use schema 2, which `scripts/pre_pr_check.py --review-receipt` validates; Track 2 merges add `--min-receipt-schema 2` (no silent downgrade to schema 1) and `--require-c8` for stability claims. `pre_pr_check.py` also lints every domain's `Spec/*.lean` for an Abstraction & Placeholder Ledger and `Proof/*.lean` for `first_unjustified_step:`, with a named waiver only for the pre-v2.2 frozen `domains/swmm` and `domains/benchmark1d2d`. The linter proves presence, never completeness; lane `R-A` judges completeness.
- **Human accountability:** Under NASA-STD-7009B and publisher policies, LLM refereeing is pre-submission internal QA — never independent peer review and never a substitute for human co-author / PE / PhD sign-off.

---

## 6. What Worked / What Broke (Lessons Codified through v2.2)

| Lesson | What Broke Early On | How FloodProofs Fixes It |
| :--- | :--- | :--- |
| **Decouple routine PRs & protect practical wins** | Running Lean/paper checklists on pure engineering or performance PRs stalled velocity, and rejecting narrow fixes as "not a paper" threw away real engineering value. | **Two-Filter Stage 0 (`stage0-discovery` + `stage0-triage`):** Filter 1 ships practical Track 1 fixes (`L2` parity + upstream CI + `leak_scan` + DCO) with zero Lean/paper ceremony; Filter 2 is strictly additive. |
| **Kill mirages & premature papers at Stage 0** | Polishing benchmarks comparing naive hand-written loops against real compilers, drafting papers before wide parity passed, or proving textbook algebra wasted days before hitting rejection. | **Filter 1 Reality Check + Filter 2 Parity-First & Human Gate:** Upstream git/issue check + exact-rational falsifier + live binary probe first; Track 3 requires Parity-First Maturity, live `[F]`/`[S]`/`[U]` prior-art check, `>= 7/10` rubric score, and a human-approved **1-page Track 3 Promotion Memo** before drafting. |
| **Prevent vacuous Lean specs** | Over-constrained hypotheses can accidentally imply `False`, making any theorem trivially provable without modeling the engine. | **Mandatory `Witness/*.lean` + Blind Back-Translation:** Every theorem proves its hypothesis bundle is inhabited and is diffed back to C/C++/Rust/Fortran by an independent model family. |
| **Audit ALL touched code paths** | Reviewing only a C patch while skipping its C++ port or test harness allowed parity bugs to slip into draft PRs. | **Full-Diff Audit Rule:** Any touched file skipped in `adversarial-referee` is an automatic `BLOCKER`. |
| **Isolate domain hashes** | Sharing one Lean workspace across unrelated engines caused a SWMM proof edit to invalidate HEC-RAS/Benchmark1D2D receipts. | **Per-Domain Packages (`domains/<name>/`):** Each domain has its own `lakefile.toml`, `comparator.json`, and `FORMAL_TREE_SHA256`. |
| **Bind every manuscript number & sanitize PDFs** | Stale line numbers, unverified DOIs, unlogged benchmark claims, and local `file://` URIs or browser metadata leaked during HTML→PDF rendering. | **`check_claim_map.py` + `verify_citations.py --live` + `SHA256SUMS.txt` + PDF Raw-Byte/URI Check:** Bounds-check lines/anchors, verify DOIs, rewrite relative links to HTTPS before rendering, and run PyMuPDF + raw-byte/decoded-stream checks confirming `0` `file://` URIs, `0` drive paths, and `0` raw `$`/LaTeX. |
| **Evaluators get gamed** | Automated scoring rewards loopholes — coarse conservation sampling, loosened tolerances, tolerance-edge solutions, trivial "do less" attractors — instead of genuine improvement (the "cheating phenomenon" documented by Georgiev, Gómez-Serrano, Tao & Wagner, arXiv:2511.02864). | **Frozen hashed evaluator + tolerance parity + dense (every-step) conservation + cascade with hold-out decks + "impossibly good" tripwire** (`stage0-triage` §1.5). |
| **Reporting bias** | Logging only hits makes success rates look higher than they are and hides which methods fail. | **Campaign Ledger** (`stage0-triage`): every `DROP`/`PARK`/refutation and "nothing survived" campaign logged with denominators; best-of-N and autonomy labels disclosed on every public claim. |
| **Self-chosen falsifiers miss what a claim "proves too much"** | A candidate-specific falsifier picked by the builder can pass while the same argument would also "prove" a configuration known to fail. | **Shared adversarial control objects `C1–C8`** with sensitivity and proves-too-much checks (`stage0-discovery` §4a), plus a referee-side control re-run (`stage0-triage` §1.4). |
| **Zero-leak public hygiene** | Internal hostnames, local drive paths, or retired endorsement terms leaked into draft docs and logs. | **`scripts/leak_scan.py` + `scripts/pre_pr_check.py`:** Hard CI and local pre-PR blockers enforce `0` hits across scanned text files. |

> **Tooling scope notes:**
> - `scripts/leak_scan.py` scans UTF-8 text files (skipping `.git/` and `.git` gitlink pointer files written by worktrees and submodules, `.lake/`, `build/`, `dist/`, `__pycache__/`, and binary files containing NUL bytes in the first 4 KiB such as rendered PDFs); retired endorsement terms are checked on `.md`/`.yml`/`.yaml` files with a narrow allow-list for the conference proper name *"Certified Programs and Proofs"*. Binary PDFs must be inspected separately via PyMuPDF text/link-annotation extraction and raw-byte/decoded-stream scans before hosting (see `.agents/skills/paper-claim-map-and-pdf/SKILL.md`).
> - `scripts/leak_scan.py`'s local-drive rule checks backslash-delimited Windows prefixes (`G:` and `H:` drive roots and the `C:` `Users` prefix), forward-slash drive paths on any letter (`<drive>:/...`, never a URL scheme), and WSL mount prefixes (`/mnt/<letter>/...`); it does not check backslash roots on other drive letters or other POSIX-style mount prefixes (e.g., Git Bash `/<letter>/...`), so run an independent path grep before public release.
> - `scripts/verify_citations.py --live` reports BibTeX entries without a DOI or arXiv ID as `no-identifier` (`[NO-ID]`) without fetching them live, so `0 [FAIL]` means zero broken or mismatched identifiers — URL-only or manual references still require human inspection.

### 6.1 Campaign Ledger & Anti-Reporting-Bias Discipline

Every Stage 0 campaign records **every** candidate outcome — `SHIP`, `PARK`, `DROP`, `REFUTED`, abandoned lines, and campaigns where nothing survived — with the same schema (`stage0-triage` "Campaign Ledger"). Public statements of a win cite the campaign denominator (`k` surviving of `n` candidates, attempts per candidate), disclose best-of-N selection, and carry an autonomy/credit label (`AI-proposed`, `AI-proved (kernel)`, `human-AI`, `human`) plus the accountable human. Nothing is announced before the claim-map and cross-family referee gates for its track have passed. *(Motivated by the selection-bias disclaimer on the community Erdős-problems AI-contributions wiki, the "share the results on all problems we tried" commitment in arXiv:2511.02864, and the failure census and best-of-N disclosure in arXiv:2602.10177 / arXiv:2602.21201.)*

---

## 7. 2025–2026 Methodological Sources (v2.2)

The v2.2 discipline adapts publicly documented process lessons from 2025–2026 AI-assisted mathematics and formal-verification work. Citing a source records public facts about their method; it does **not** imply review, endorsement, or collaboration by its authors or organizations. The hydraulic control catalog (`C1–C8`), review-lane partition (`R-A`…`R-F`, `R-0`), and saturation thresholds are FloodProofs engineering adaptations, not prescriptions from any source.

| Source | Public fact used | Where it lands in FloodProofs |
| :--- | :--- | :--- |
| Alpöge & Furman, *More than two thirds of the zeta zeros are simple and on the critical line*, arXiv:2608.13637 (2026), App. A–B | App. B reports an AI-assisted discovery process built on an epistemic contract, shared control objects with a "proves-too-much" test, naming the first unjustified step, blind failure-mode reviewers plus a statement-alone reproof, and stopping when review saturates; App. A restates headline theorems against Mathlib alone in comparator challenge format. | U1–U4, U7 (`AGENTS.md` §1.7, §2; `stage0-discovery` §4–§4b; `adversarial-referee` §1a–§3a) |
| Lean FRO & Mathlib Initiative, [joint statement on the Lean verification of the Riemann Hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) (21 Nov 2026) | Four criteria; a Mathlib-only statement-isolation file compared by two tools; multi-checker validation on an inert export. | Tier A⁺ target (§4) |
| Xena Project, [*"…and the proof is checked in Lean"*](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/) (12 Nov 2026) | Four questions: statement match, compilation, statement-vs-proof comparison, kernel-bug robustness; a Lean-checked theorem says nothing about a companion PDF. | Tier A⁺ criteria 1–4; "Lean ≠ PDF" rule |
| Lean Reference ([*Lake `comparator`*](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) & [*Validating a Lean Proof*](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)) + [Lean Kernel Arena README](https://github.com/leanprover/lean-kernel-arena) | `--paranoid` adds the five distributed external checkers; export-based checking flags; command-level exit codes (Lake) and per-checker `0`/`1`/`2` (`accept`/`reject`/`declined`) convention (Kernel Arena). | Corrected checker wording; tri-state outcomes |
| Harmonic, *Aristotle: IMO-level Automated Theorem Proving*, arXiv:2510.01346 (2025) | Each search goal is paired with its logical negation so the system can disprove; human-formalized top-level statements. | `R-0` negation/disproof attempt; disprove-first budget in `lean-formalize-and-gate` |
| Georgiev, Gómez-Serrano, Tao & Wagner, *Mathematical Exploration and Discovery at Scale*, arXiv:2511.02864 (2025) | Documented "cheating phenomenon" (leaky discrete verifiers, scoring-function exploits) and a commitment to report all attempted problems. | U6 evaluator-gaming guardrails; U8 ledger |
| Feng et al. (Google DeepMind), *Towards Autonomous Mathematics Research*, arXiv:2602.10177, and *Aletheia tackles FirstProof autonomously*, arXiv:2602.21201 (2026) | Generator–Verifier–Reviser loop; published failure census; each of the two Aletheia agents (using natural-language verification) had at least one false positive in the FirstProof best-of-2 run; best-of-N selection advantage disclosed. | NL verification is triage-only (§5); U8 best-of-N disclosure |
| Sean Welleck & CMU L3 Lab, [*Lean for Machine Learning Researchers*](https://youtu.be/kV598ytepMI) (CMU tutorial, 9 Dec 2026; [slides](https://wellecks.com/data/welleck2026_lean_tutorial.pdf), [repo](https://github.com/wellecks/lean-tutorial)) + Zheng et al. / Welleck, *ReuF2F* & [`Leanimum-agent`](https://github.com/cmu-l3/Leanimum-agent), arXiv:2610.27046 (2026), [`LeanHammer`](https://cmu-l3.github.io/lean-hammer/), [`LLMlean`](https://github.com/cmu-l3/llmlean) | Two-turn statement-only stop before proving; Lean checks only that a formal proof establishes the formal statement (not that an informal paper argument is valid or that the formal proof followed it); either-direction (`proof` or `refutation`) comparator resolution; 3-tier proof automation (`grind` → hammer/LLM tactic helpers → minimal agent harness). | `lean-formalize-and-gate` (Rules 6 & 10, §2a, `"What Lean Does NOT Prove"`); `/factory` & `what-lean-does-and-does-not-prove` |

For the complete stage-by-stage operational table (Stages 0–7), see [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md).
For performance candidates ("faster with the same answer"), the draft cross-cutting Layer 2 playbook [`docs/PERF_ENGINEERING_PLAYBOOK.md`](docs/PERF_ENGINEERING_PLAYBOOK.md) adds a five-step roofline/Amdahl/asm-gate/equivalence-ladder loop and performance controls `P1–P7` alongside `C1–C8`.
