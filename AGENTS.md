# AGENTS.md — FloodProofs v2.2 Portable Open-Science Verification Framework

Canonical operating contract for all AI coding agents and human contributors working in **FloodProofs** — formerly **FloodLean**, hosted at [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs) and [floodproofs.com](https://floodproofs.com) (formerly `floodlean.com`) — or adopting the FloodProofs kit in a downstream repository. Keep `CLAUDE.md` and `GEMINI.md` as thin pointers to this file so instructions never drift.

---

## 1. Mission & Hard Invariants

FloodProofs provides an engine-agnostic formal verification, differential engine testing, adversarial cross-family review, and claim-bound publication harness for computational science and engineering. Lean 4 (`v4.36.0`) is the reference proof system and the only one with an automated FloodProofs gate; other proof systems and verification methods are welcome when declared and intake-reviewed ([`docs/PROOF_SYSTEMS.md`](docs/PROOF_SYSTEMS.md)).

1. **Terminology & Liability Framing (ASME VVUQ 1-2022 / Oberkampf & Roy 2010 / NASA-STD-7009B):**
   - Required public label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)`**. `L1` is formal model-level evidence that *supports* code verification; `L2` differential tests against the compiled engine are the code-verification evidence proper. **Never** solution verification, physical validation, a Professional Engineer (PE) seal, or regulatory approval. Cite ASME V&V 20 only where validation or solution accuracy is discussed.
   - Never use retired blanket-endorsement words blocked by [`scripts/leak_scan.py`](scripts/leak_scan.py) or [`scripts/lint_docs.py`](scripts/lint_docs.py).
2. **Four-Level Claim Ladder (`L1–L4`) — mandatory on every theorem, PR, and paper table:**
   - **`L1` (`Model-Proved`):** Exact-arithmetic theorem accepted by a proof-checking kernel in a declared, intake-reviewed proof system. Reference profile (the only automated gate today): Lean `v4.36.0` theorem (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), replayed by `leanchecker` and `lake comparator --paranoid` (official Lean kernel + 5 distributed external checkers `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` — 6 checks; checker diversity varies, see [`METHODOLOGY.md`](METHODOLOGY.md) §4).
   - **`L2` (`Oracle-Tested`):** `L1` (or mathematical spec) + compiled-engine differential, finite-difference, or failing-first unit tests confirming implementation parity.
   - **`L3` (`Trace-Replayed`):** `L2` + instrumented engine execution emitting exact rational traces replayed directly through the declared proof system's evaluator (reference: `lean --run`).
   - **`L4` (`Float-Verified`):** `L1` + machine-checked IEEE-754 rounding/interval bounds (e.g., Lean `v4.36.0` `Init.Data.Float.Model` or `FloatLib`, or the declared system's floating-point model). State the proof target: with a declared verified-compiler toolchain, `L4 [target: binary]` bounds rounding in the emitted machine code of that compiled kernel only, never an upstream engine built by another compiler ([`docs/PROOF_SYSTEMS.md`](docs/PROOF_SYSTEMS.md) §3.4).
   - **Proof-System Declaration & Intake Review (every formal claim):** Any verification method is admissible — other proof assistants, solver-backed verifiers, model checkers, verified compilers — provided the claim carries a complete **Proof-System Declaration** (tool, exact version, method class, proof target `model`/`source`/`binary`, checkers, axioms, escape hatches, trusted base, known soundness issues, replay command, replay status) and passes the **Intake Review** checklist. Every public label names the system, target, and replay status (e.g., `KERNEL-VERIFIED (EXACT ARITHMETIC) [Lean 4 v4.36.0 · target: model · gate-replayed · Tier A]`). `KERNEL-VERIFIED (EXACT ARITHMETIC)` stays reserved for kernel-checked proofs; solver-backed and bounded results are reported with their method class. The proof target is a tag, never a rung: `L2` stays mandatory for claims about a shipped engine. See [`docs/PROOF_SYSTEMS.md`](docs/PROOF_SYSTEMS.md).
   - **Opt-in `L1.5` Code-Proof evidence lane (not a rung):** source-level evidence between `L1` and `L2` from the upstream `code-proof` skill — `L1.5a` breeze / `L1.5b` flight (bug-finding) and `L1.5c` ProofCert cert lane (C only, sidecar Lean `v4.35.0`, never mixed with the `v4.36.0` gate). Reported beside the rung, never instead of it; it changes no registry status. See [`docs/L15_CODE_PROOF_LAYER.md`](docs/L15_CODE_PROOF_LAYER.md), including its "What L1.5 Code Proof Does NOT Prove" table, and `gate/code_proof_gate.sh`.
3. **Mandatory Scope Boundary & Plain-Language Executive Summary:**
   - Every Track 2 PR and Track 3 paper MUST include an explicit **"What the Proof Does NOT Prove"** table naming the proof system (floating-point rounding, guard clamps, unmodeled branches, solver convergence, physical validation, and the declared trusted base). The legacy heading **"What Lean Does NOT Prove"** remains valid for Lean work and existing papers.
   - Every Track 3 paper or technical note MUST open with a **`## Plain-Language Executive Summary`** (250–400 words, placed immediately before `## Abstract`), written for practicing hydraulic and civil engineers with zero proof-assistant or CS jargon, covering: (a) what happens in the model that matters in practice, (b) why it happens in one intuitive physical picture, (c) what practitioners should check or do differently, and (d) what was and was not tested/proved. Enforced deterministically by [`scripts/check_claim_map.py`](scripts/check_claim_map.py).
4. **Zero-Leak Hygiene:** Never commit internal hostnames, private IP addresses, local drive paths, private repository URLs, credentials, or personal account identifiers. Verify with `python scripts/leak_scan.py` (`0` hits).
5. **DCO & Human Identity Separation:** Every commit MUST carry a DCO `Signed-off-by:` trailer (`git commit -s`). Human maintainers and AI assistants use distinct identities; final releases, archival DOIs, and pre-submission co-author approvals require human sign-off. Community preprints and stand-alone Lean proofs go to [`floodproofs-preprints`](https://github.com/gpt-cmdr/floodproofs-preprints), where anonymous work is welcome and DCO sign-off is optional.
6. **Dual Licensing & Co-Author Consent:**
   - Code, scripts, Lean proofs, and skills: **MIT** ([`LICENSE`](LICENSE)).
   - Methodology, guides, and documentation: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
   - Pre-submission drafts under `papers/`: carry an explicit **"Pre-Submission Draft — Co-Author Consent Required"** banner until all named co-authors approve.
7. **Epistemic Contract (binds every agent and every stage):**
   - **Genuine attempts, honest outcomes.** Work at full strength and report exactly what survives verification — including *"nothing survived."* A campaign that ends with zero `SHIP` candidates and a clean record of why each line died is a valid, first-class result, logged in the Campaign Ledger ([`stage0-triage`](.agents/skills/stage0-triage/SKILL.md)).
   - **Counts are ceilings, never quotas.** The `5–10` candidate count in `stage0-discovery` is an upper bound. Never pad a table to reach a number.
   - **Confidence is never an input to verification.** Encouragement, urgency, or a user's or agent's belief may widen the search; they never lower a gate. No agent may upgrade a claim's status without the artifact that status requires.
   - **Calibrated priors on extraordinary claims.** A result that beats a long-standing bound, removes a known instability class, or claims a `> 2x` end-to-end speed-up is presumed wrong until routed around its claimant ([`adversarial-referee`](.agents/skills/adversarial-referee/SKILL.md) §1a) and re-derived from its statement alone (§1b).
   - **Fixed claim-status vocabulary.** Use only `HYPOTHESIS` → `REFUTED` | `SURVIVED-CONTROLS` → `REVIEWED` → `KERNEL-VERIFIED (EXACT ARITHMETIC)` → `HANDED-OVER (HUMAN EXPERT)`. Never write "proved", "validated", or "confirmed" without the matching artifact. (Claim status is orthogonal to the triage outcome — `SHIP`/`PARK`/`DROP` — and to the `L1–L4` rung.)
   - *Adapted from the "set the epistemic contract first" practice reported in Alpöge & Furman, arXiv:2608.13637, App. B.6.*

---

## 2. Stage 0 Two-Filter Discovery & Three-Track Router (Route BEFORE Writing Code or Proofs)

**Real practical progress is the goal; a paper is an optional byproduct.** Stage 0 splits divergent candidate generation from convergent screening:

1. **Discovery ([`stage0-discovery`](.agents/skills/stage0-discovery/SKILL.md), Builder family):** Mine inside your configured `[mission]` lanes (`.floodlean.site.toml`) using the 7 Mathematical Forensics Patterns and 5 Practical Performance & Workflow Patterns to produce **up to** 5–10 concrete, falsifiable hypotheses (a ceiling, never a quota; zero is valid), each facing at least one shared adversarial control object (`C1–C8`) and naming its `first_unjustified_step` (out-of-lane items get a 5-line note and STOP).
2. **Filter 1 — Practical Value & Mission Fit ([`stage0-triage`](.agents/skills/stage0-triage/SKILL.md), fresh-context Referee family):** Screen lane fit, concrete practical impact (real defects always qualify; pure performance work requires `>= 15–20%` end-to-end gain or `>= 2x` on a scaling hotspot), ROI quadrant, and reality checks (upstream git/issue + exact-rational falsifier + live compiled binary) → `SHIP (Track 1)` | `SHIP + PROVE (Track 2)` | `PARK (Out of Lane)` | `DROP`.
3. **Filter 2 — Optional Promotion (Strictly Additive; Never Gates Track 1):** Reserve `L1` proofs (Lean by default, or another declared proof system) (`Track 2`) for silent mathematical defects, core solver kernels/limiters/preconditioners, or cross-solver invariants. Promote to `Track 3` **only** after passing the **Parity-First Maturity Gate**, live `[F]`/`[S]`/`[U]` prior-art check, 10-point positive rubric (`>= 7/10`, zero hard-kills), Venue-Fit Router, and a **1-page Track 3 Promotion Memo** that a **human explicitly approves before any manuscript or PDF drafting begins**.
4. **Saturation & Human Handover:** When internal review saturates — two consecutive quiet fresh lane-assigned passes, an irreducible disagreement, or the hard budget cap — stop iterating and hand the result outward via the **Human Handover Memo** ([`adversarial-referee`](.agents/skills/adversarial-referee/SKILL.md) §3a). Handover to a named human expert or upstream maintainer is a planned stage, not a failure; further passes by similar models add no independent evidence.
5. **Iterative Discovery–Formalization–Re-Assessment Spiral (Layer 1 Principle):** *Discovery is never done — it only pauses to formalize.* Treat every formalization checkpoint (frozen Lean 4 theorems, machine-checked refutations, `L1.5` C99 trust cores, and claim-bound notes) as a locked floor for the next discovery cycle. Always extract the underlying mathematical or hardware `mechanism` and `assumptions_tested` from both wins and failures, attach explicit `reopen_triggers` to dead ends in the living **Re-Assessment & Dead-End Register** (`finalized_kill | reopened | promoted`, [`ideas/reassessment_register.example.json`](ideas/reassessment_register.example.json)), and run a trigger-driven re-assessment pass whenever a new win or theorem shifts the baseline roofline or invalidates a prior dead-end assumption (full 6-phase spec: [`docs/ITERATIVE_DISCOVERY_SPIRAL.md`](docs/ITERATIVE_DISCOVERY_SPIRAL.md)). Re-opening a dead end never lowers verification gates and never edits a frozen `domains/<name>/` pack in place.

**Stage 0 hardening rules (field-tested on upstream peer feedback):**

- **`C8` — Startup (`t = 0`) & Step-Growth Control:** the shared control catalog is `C1–C8`; `C8` stresses initially surcharged starts, dry-start filling, `MinRouteStep` vs. fixed-step startup, and abrupt step-growth jumps (`dt_next / dt_prev`).
- **Paired sign/magnitude checks:** every `L1` sign or monotonicity theorem pairs with a step-magnitude or extreme-parameter `L2` probe (`|Δy|` at small `dt`, tiny openings, near-zero depths) — a sign proof does not bound jump magnitude.
- **Placeholder blindness:** A proof (in Lean or any other system) finds defects only in what is modeled, never in what is left as an abstract parameter or skipped branch. Every `Spec/` header carries an **Abstraction & Placeholder Ledger**; no abstract placeholder without a paired `L2` boundary probe; lane `R-A` audits it.
- **Single-Variable Residual Isolation:** after any fix that leaves an empirical residual, vary exactly one diagnostic knob (`MINIMUM_STEP`, fixed small step throughout, initial state) before changing or replacing the primary fix.
- **Sibling-Operator Sweep:** a branch-boundary or continuity defect in one operator triggers a grep-and-test of every sibling operator sharing the transition pattern, logged in one sibling matrix — while still shipping small, independent upstream PRs.
- **Upstream naming & maintainer data:** read the upstream `CITATION.cff` verbatim before naming a project; tag numbers, diagnostics, or trade-offs originating in a maintainer's PR review `MAINTAINER-ATTRIBUTION-HOLD` and hold them from any external journal/preprint (including arXiv) submission until the maintainer gives explicit written consent.
- **Journal-grade rigor, self-published default:** every paper draft keeps full journal rigor (`CLAIM_MAP.md`, live DOIs, SHA-256 receipts, cross-family referee audit) but defaults to a **self-published living technical report**; no formal journal or arXiv submission without explicit human + collaborator approval.

| Track | When to Choose | Required Gates | Explicitly NOT Required |
| :--- | :--- | :--- | :--- |
| **Track 1 — Engineering PR** | Routine bug fix, refactor, performance optimization (`>= 15–20%` e2e gain), build/CI cleanup, or API improvement without formal-proof claims. | Failing-first / differential parity tests (`L2`) + upstream CI + `scripts/leak_scan.py` + DCO `Signed-off-by:`. | **Zero Lean gate. Zero paper gate.** Filter 2 never stalls a clean Track 1 PR. |
| **Track 2 — Verified Bug Fix / Numerical Invariant** | Silent mathematical defect, core solver kernel/limiter/preconditioner, or reusable cross-solver invariant backed by machine-checked proof (default `L1 + L2`). | 1. Failing-first real-engine probe (`L2`).<br>2. Exact Lean 4 `Spec/` + `Challenge/` + non-vacuity `Witness/` + `Proof/` (`L1`), or the equivalent in another proof system with a complete Proof-System Declaration.<br>3. Tier A `bubblewrap --paranoid` + SLSA CI (`verify-domain.yml`) for Lean; for other systems, the Intake Review with replay status stated (`docs/PROOF_SYSTEMS.md`).<br>4. Fresh-context cross-family adversarial audit (`0` open Blockers, `0` open Majors). | Paper manuscript or Zenodo preprint (stay Track 2 proudly unless human-approved for Track 3). |
| **Track 3 — Academic Paper / Technical Note (Human-Gated)** | Publishable research finding, technical note, software paper, or formal-methods paper promoted via Filter 2. | 1. **Parity-First Maturity Gate** (real implementation, wide representative parity, stable upstream design, frozen Lean theorems).<br>2. **Live prior-art check (`[F]`/`[S]`/`[U]` + DOI quarantine) + 10-point rubric (`>= 7/10`, zero hard-kills) + Human-approved 1-page Track 3 Promotion Memo BEFORE drafting.**<br>3. All Track 2 gates (when formal proofs are claimed).<br>4. Line-anchored `CLAIM_MAP.md` (`scripts/check_claim_map.py`) + live DOI/arXiv check (`scripts/verify_citations.py --live`).<br>5. Mandatory **`Plain-Language Executive Summary`** for practicing engineers (before the technical Abstract), SHA-256 raw log manifests (`SHA256SUMS.txt`), explicit `"What the Proof Does NOT Prove"` table (legacy `"What Lean Does NOT Prove"` accepted), and `AI_DISCLOSURE.md` (Elsevier/AGU/ASCE/ITP 2027).<br>6. Mandatory PDF raw-byte & URI link check (`0` `file://` URIs, `0` drive paths, `0` raw `$`/LaTeX).<br>7. Fresh-context cross-family adversarial `ACCEPT` (`0` Blockers/Majors) + explicit written consent from all named co-authors. | — |

---

## 3. Default Multi-Model Reference Recipe (with Provider Overrides)

FloodProofs is engineered around **role-specialized, cross-family separation** backed by deterministic machine checkers:

| Role | Default Reference Pairing | Core Responsibility |
| :--- | :--- | :--- |
| **Builder / Prover / Integrator** | **Google Gemini** | Stage 0 divergent discovery (`stage0-discovery`), high-throughput implementation, Lean 4 theorem proving, heavy C/C++/Rust/Python builds, differential test harnesses, and systems integration. |
| **Adversarial Referee** | **Anthropic Claude** | Fresh-context, zero-shared-history adversarial code, math, and manuscript refereeing (`BLOCKER`/`MAJOR`/`MINOR`, independent recomputation, `ACCEPT`/`REVISE`/`REJECT`). |
| **Two-Filter Triage & Scientific Writing** | **Anthropic Claude** | Fresh-context Stage 0 Two-Filter Screening (`stage0-triage`), literature/prior-art synthesis, Track 3 Promotion Memos, clear technical prose, and venue-policy checks. |
| **Deterministic Machine Gates** | **Non-LLM Kernels & APIs** | Lean `v4.36.0` multi-checker `bubblewrap --paranoid` (official kernel + 5 distributed external checkers) + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential probes, live Crossref/DataCite/arXiv APIs. |

**Provider Overrides:** Contributors may substitute any model families or open-weights providers (e.g., OpenAI Codex, local models, or reversed Gemini/Claude roles) in a gitignored `.floodlean.site.toml`, provided **strict family independence is preserved**:

```text
Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
```

Never let the same model family self-approve its own proof specification, upstream PR, or manuscript.

---

## 3a. LLM Forward Civil Engineering & Bare-Metal RustGIS Guidance

Originating in **William M. Katzenmeyer, P.E., C.F.M.**'s *LLM Forward Civil Engineering* practice ([`ATTRIBUTION.md`](ATTRIBUTION.md)), these engineering rules govern all Track 1 and Track 2 work on hydraulic and geospatial workflows:

1. **Generalizable, inspectable APIs over narrow bolted-on demos:** Build small, composable, open-source primitives that expose underlying solver parameters and limits to power users (preferring CLI execution and direct text/HDF I/O over opaque GUI or COM wrappers). Deliverables should, where a public example exists, be re-runnable on public example projects and QA/QC-able by clients and reviewers.
2. **Bare-metal profiling & the Rust / Terrio GDAL-replacement loop:** Before rewriting a slow GIS, raster, or HDF path, follow this exact loop (preserving the reference tool as the parity oracle):
   > *"Performance profile (CPU, Memory, I/O) the most expensive operations in this repository, then recommend rewrites in Rust using Terrio instead of GDAL. Profile all improvements and validate it against the original before making recommendations. Then review it with me and assess whether it would be valuable as an upstream contribution."*
   - Measure wall-clock, peak RSS, and I/O first; skip rewrites when profiling shows the bottleneck is external storage latency or a solver-internal step.
   - Validate numerical equivalence (stated tolerance), nodata/CRS/schema parity, and CPU/memory/I/O improvement against the original (`GDAL`, `RASMapper`, or reference Python) before recommending adoption or upstream contribution.
3. **Core-count benchmarking & Courant-governed timestep discipline:** Never assume "All Cores" is optimal — measure single-run (`k = 1`) and concurrent batch (`k > 1`) scaling on target hardware (`UNET D1/D2 Cores`, `PS Cores`, physical cores vs. HT/efficiency cores). Audit Courant stability (`dt_max = C * dx / V`), cell-size range, and terrain/land-cover points per cell face before leaning on adaptive timesteps.
4. **Avoiding the Bitter Lesson via verified physics acceleration:** Rather than replacing governing physics with opaque ML surrogates or leaving legacy solvers unoptimized, use LLM-driven profiling, hardware-native rewrites, and deterministic verification to make **physics-based calculation itself faster and more compute-efficient** — scaling general methods (ensembles, parameter sweeps, automated qualification) and generating faster, physically consistent inputs for downstream AI/ML prediction, while keeping physics, deterministic kernels, and licensed P.E. responsible charge non-negotiable.
5. **Surface and formalize "taught workarounds":** Turn oral-tradition modeling workarounds (flat-bottom LiDAR channels, Courant budgeting, core-count tuning, HDF overrides) into named, documented rules with explicit evidence levels, originator credit, automated tests, and (where justified) Lean `L1` invariants.
6. **4-Step Fundamental-Bound Challenge Protocol (First-Principles Optimization & Verification):** When an agent or legacy stack hits an apparent performance, architectural, or formal-verification ceiling, challenge it with the adversarial question: *"Is there some fundamental physical or mathematical bounding constraint here? If not, find a way. Maybe find a way despite that constraint, with a reformulated approach."* Execute four auditable steps (see [`stage0-discovery`](.agents/skills/stage0-discovery/SKILL.md) §3b):
   1. **Classify the Limit & Measure Distance to Bound:** Separate *true physical or mathematical lower bounds* (memory bandwidth, planar-separator exact Cholesky fill $\Omega(N \log N)$ / flops $O(N^{3/2})$, explicit CFL, IEEE-754 ULP, Shannon entropy) from *legacy software artifacts* (C++ wrapper overhead, unbatched Python loops, closed-source black-box specs).
   2. **Proves-Too-Much Check:** Verify the proposed bound or optimization does not silently fail on adversarial controls `C1–C8`.
   3. **Route-Around Formulation:** Even at an apparent fundamental bound, ask what mathematical reformulation bypasses it (e.g., AMG $O(N)$ or BLR/H-matrix vs. exact Cholesky $O(N^{3/2})$; implicit/subgrid vs. explicit CFL; one-way subdomain breakouts vs. monolithic 2D mesh; machine-extracted Rust↔Lean specs vs. hand-transcribed specs).
   4. **3-Day Falsification Kill-Test:** Pre-register exact numeric kill criteria and parity bounds before writing production code.

---

## 4. Canonical 10-Skill Portable Kit

Load the matching skill from `.agents/skills/<name>/SKILL.md` before executing its stage:

| Skill | Path | Use When |
| :--- | :--- | :--- |
| **`stage0-discovery`** | [`.agents/skills/stage0-discovery/SKILL.md`](.agents/skills/stage0-discovery/SKILL.md) | Mining a codebase inside configured `[mission]` lanes via 7 Mathematical Forensics + 5 Practical Performance patterns to hand up to 5–10 falsifiable, control-tested candidates (or an honest Dead-End Log) to `stage0-triage`. |
| **`stage0-triage`** | [`.agents/skills/stage0-triage/SKILL.md`](.agents/skills/stage0-triage/SKILL.md) | Running Two-Filter Screening: Filter 1 practical value/mission/ROI/reality checks (Track 1/2) and Filter 2 additive Lean `L1` / human-gated Track 3 promotion (Parity-First Maturity Gate + 10-point rubric + 1-page Promotion Memo). |
| **`lean-formalize-and-gate`** | [`.agents/skills/lean-formalize-and-gate/SKILL.md`](.agents/skills/lean-formalize-and-gate/SKILL.md) | Writing `Spec/`/`Challenge/`/`Witness/`/`Proof/`, `comparator.json`, `SHA256SUMS.txt`, running `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm` and Tier A SLSA CI. |
| **`empirical-diff-probe`** | [`.agents/skills/empirical-diff-probe/SKILL.md`](.agents/skills/empirical-diff-probe/SKILL.md) | Building `L2` failing-first real-engine probes, matched-tolerance benchmarks, sanitizer/PTX audits, and SHA-256 raw log manifests. |
| **`adversarial-referee`** | [`.agents/skills/adversarial-referee/SKILL.md`](.agents/skills/adversarial-referee/SKILL.md) | Running a fresh-context cross-family audit with blind failure-mode lanes (`R-A`…`R-F`), `R-0` statement-alone re-derivation, independent recomputation, severity ledger, loop-saturation handover, and review-receipt JSON (schema 1 or 2). |
| **`paper-claim-map-and-pdf`** | [`.agents/skills/paper-claim-map-and-pdf/SKILL.md`](.agents/skills/paper-claim-map-and-pdf/SKILL.md) | Producing `CLAIM_MAP.md`, live DOI receipts, `AI_DISCLOSURE.md`, pre-submission draft headers, clean PDFs with raw-byte/URI link checks, and `REVIEW_GUIDE.md`. |
| **`upstream-pr-etiquette`** | [`.agents/skills/upstream-pr-etiquette/SKILL.md`](.agents/skills/upstream-pr-etiquette/SKILL.md) | Preparing minimal, respectful upstream PRs with DCO/CLA discipline, `leak_scan.py`, honest caveats, and human+agent handoff. |
| **`idea-intake`** | [`.agents/skills/idea-intake/SKILL.md`](.agents/skills/idea-intake/SKILL.md) | 30-second zero-friction capture of a hunch, anomaly, screenshot, or paper clue into a validated `IDEA-NNNN` record via `scripts/idea_backlog.py add`. |
| **`funnel-harvester`** | [`.agents/skills/funnel-harvester/SKILL.md`](.agents/skills/funnel-harvester/SKILL.md) | Scheduled or on-demand idea mining across mission repos, issues/PRs, regressions, literature (`[F]`/`[S]`/`[U]`), and `wanted.json` boards (ceiling of 3–5 deduplicated cards). |
| **`wave-director`** | [`.agents/skills/wave-director/SKILL.md`](.agents/skills/wave-director/SKILL.md) | Pulling top ranked `IDEA-NNNN` items, running parallel `C1-C8` fast-kill probes, routing survivors to fresh-context cross-family referees, and logging `DROP` denominators under a `<= 3` round cap. |

---

## 5. Mandatory Pre-PR Command

Before opening any pull request or requesting adversarial review, run the single-command local gate:

```bash
python scripts/pre_pr_check.py
# With live Crossref/arXiv DOI check, paper validation, and adversarial receipt check:
python scripts/pre_pr_check.py --live-dois --paper papers/<slug> --review-receipt <receipt.json>
# Run the 7-step Lean verification gate directly on a domain path with paranoid multi-checker replay (always pass domains/<name>, not bare <name>):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
```

Keep per-domain Lean packages (`domains/<name>/`) isolated: never edit another domain's files when working on a single domain, so unrelated `FORMAL_TREE_SHA256` receipts remain intact. For full architectural details, provenance lineage, and GitHub agent-to-agent collaboration rules, see [`METHODOLOGY.md`](METHODOLOGY.md), [`ATTRIBUTION.md`](ATTRIBUTION.md), [`QUICKSTART_FOR_AGENTS.md`](QUICKSTART_FOR_AGENTS.md), and [`AGENT_COLLAB.md`](AGENT_COLLAB.md).
