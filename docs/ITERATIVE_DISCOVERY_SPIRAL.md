# Iterative Discovery–Formalization–Re-Assessment Spiral (Layer 1 Core Principle)

**Scope:** Portable Layer 1 research-and-verification doctrine for **FloodProofs** ([`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs), [floodproofs.com](https://floodproofs.com); **CC-BY-4.0** docs / **MIT** templates & code).

---

## 1. Core Doctrine: Discovery Is Never Done — It Only Pauses to Formalize

> *"Discovery is never done; it is only paused to formalize findings and then return to research and discovery, to continue pushing the frontier."*

In computational flood science, numerical analysis, and AI-assisted research, formal verification is often misunderstood as a terminal archive placed at the end of a project. In the FloodProofs Knowledge Factory, formalization plays the opposite role: it is a **checkpoint**, not a finish line.

- **Formalization locks in ground truth:** Freezing exact-arithmetic Lean 4 theorems (`L1`), machine-checked counterexamples, opt-in `L1.5` C99 trust-core bindings, compiled-binary differential probes (`L2`), and claim-bound technical reports turns fragile intuition into an unshakeable floor.
- **Checkpoints raise the starting floor for the next discovery cycle:** Once a mechanism is proved or decisively falsified, the next wave of frontier exploration no longer has to guess whether that foundation holds — and can immediately ask what previously closed paths are now unlocked by the new mechanism or shifted roofline.
- **Sharing both wins and dead ends multiplies community velocity:** Publishing frozen proofs right beside the living **Re-Assessment & Dead-End Register** on [floodproofs.com](https://floodproofs.com) lets other researchers and coding agents build directly on confirmed invariants without repeating falsified paths — and lets anyone trigger a disciplined re-assessment when an underlying assumption changes.

```text
  Cycle k+1 (Higher Verified Floor)
        ▲
        │  [6] Frontier Expansion & Open Knowledge Sharing
        │      (new hypotheses + living register published on floodproofs.com)
        │                          ▲
  [1] Frontier Brainstorming       │  [5] Trigger-Driven Re-Assessment Pass
      & Literature Mining          │      (re-audit Dead-End Register when a win
      (cross-domain + roofline)    │       or theorem shifts assumptions/roofline:
        │                          │       Finalize Kill OR Re-Open New Approach)
        ▼                          │
  [2] Fast Empirical Kill-Testing  │  [4] Formalization Checkpoint (PAUSE)
      & Profiling                  │      (freeze Lean 4 theorems + counterexamples,
      (1-day falsifiable probes,   │       bind L1.5 C99 trust cores, publish
       exact hardware/math logs)   │       claim-bound records)
        │                          ▲
        └────► [3] Mechanism Extraction from Wins AND Failures ─────┘
               (never log only "worked/failed" — record the exact
                mathematical/physical mechanism & assumptions tested)
```

---

## 2. The Six-Phase Iterative Spiral

Layer 1's four operational habits (*01 Capture & Frame*, *02 Screen & Stress-Test*, *03 Deterministic Verification*, *04 Independent Challenge & Ship*) execute **inside** this six-phase frontier spiral. Rather than terminating after Stage 04 ships an artifact, the factory feeds verified mechanisms and logged failures back into re-assessment and the next generation of hypotheses.

| Phase | Name | Primary Discipline | Concrete Output |
| :---: | :--- | :--- | :--- |
| **01** | **Frontier Brainstorming & Literature Mining** | Cross-domain literature search, source reading, and hardware/mathematical roofline anchoring (separating fundamental bounds from legacy overhead). | Source-anchored `IDEA-NNNN` hypotheses with `first_unjustified_step` and roofline distance estimates. |
| **02** | **Fast Empirical Kill-Testing & Profiling** | Time-boxed (typically 1-day) falsifiable experiments on real compiled code and exact-rational probes; pre-register numeric pass/kill criteria and controls (`C1–C8` or Layer 2 domain pack). | Hashed raw benchmark, hardware, and numerical parity logs — zero sunk-cost rationalization on misses. |
| **03** | **Mechanism Extraction from Both Wins AND Failures** | Never record only *"worked"* or *"failed."* Extract the underlying mathematical, numerical, or hardware mechanism, the exact assumptions tested, and the failure boundary. | Structured mechanism notes feeding both formal specs (for wins) and the Dead-End Register (for failures). |
| **04** | **Formalization Checkpoint** | **Pause discovery** to lock in ground truth: freeze Lean 4 theorems and counterexamples (`L1`), bind `L1.5` C99 trust cores where warranted, enforce cross-family review (`Builder != Reviewer != Checker`), and publish claim-bound findings on [floodproofs.com](https://floodproofs.com). | Frozen `domains/<name>/` pack, `L1.5` contract binding, review receipt, Split Ledger entry, or claim-bound note. |
| **05** | **Trigger-Driven Re-Assessment Pass** | Whenever a new win, hardware measurement, or frozen theorem invalidates an assumption behind a prior dead end or shifts the baseline roofline, explicitly re-audit the Dead-End Register against its `reopen_triggers`. | Updated register verdict for each affected entry: **`finalized_kill`** or **`reopened`** (with a concretely different approach). |
| **06** | **Frontier Expansion & Open Knowledge Sharing** | Propose the next generation of hypotheses unlocked by the newly locked mechanisms, and publish the living **Re-Assessment & Dead-End Register** alongside frozen proofs so the wider community starts from the higher floor. | Next-cycle `IDEA-NNNN` frontier queue + public register snapshot on [floodproofs.com](https://floodproofs.com). |

### How the 6 Phases Map to the 10-Skill Portable Kit

- **Phases 01–02:** [`idea-intake`](../.agents/skills/idea-intake/SKILL.md), [`funnel-harvester`](../.agents/skills/funnel-harvester/SKILL.md), [`stage0-discovery`](../.agents/skills/stage0-discovery/SKILL.md), [`wave-director`](../.agents/skills/wave-director/SKILL.md), [`empirical-diff-probe`](../.agents/skills/empirical-diff-probe/SKILL.md).
- **Phase 03:** [`stage0-triage`](../.agents/skills/stage0-triage/SKILL.md) (mechanism extraction, `first_unjustified_step`, Campaign Ledger denominators).
- **Phase 04:** [`lean-formalize-and-gate`](../.agents/skills/lean-formalize-and-gate/SKILL.md), [`adversarial-referee`](../.agents/skills/adversarial-referee/SKILL.md), [`paper-claim-map-and-pdf`](../.agents/skills/paper-claim-map-and-pdf/SKILL.md), [`upstream-pr-etiquette`](../.agents/skills/upstream-pr-etiquette/SKILL.md), and opt-in `L1.5` contracts ([`docs/L15_CODE_PROOF_LAYER.md`](L15_CODE_PROOF_LAYER.md)).
- **Phases 05–06:** Trigger-driven re-assessment of [`ideas/reassessment_register.example.json`](../ideas/reassessment_register.example.json) (or the team's local register) feeding fresh `IDEA-NNNN` records back into [`scripts/idea_backlog.py`](../scripts/idea_backlog.py).

---

## 3. Re-Assessment & Dead-End Register Specification (`floodproofs-reassessment-register/1`)

A Dead-End Log that only records *"dropped"* prevents duplicate work today, but it cannot tell future waves **when a past dead end becomes viable again** because a new theorem, reformulation, or hardware fix removed the original bottleneck.

The **Re-Assessment & Dead-End Register** upgrades dead-end accounting into a living trigger-driven structure.

### 3.1 Allowed Verdicts

| Verdict | Meaning | Required Fields |
| :--- | :--- | :--- |
| **`finalized_kill`** | Mechanism and counterexample confirmed; path remains closed under current assumptions unless an explicit `reopen_triggers` condition fires. | `mechanism`, `assumptions_tested`, `reopen_triggers`, `evidence_checkpoint`. |
| **`reopened`** | A documented `reopen_triggers` condition fired (e.g., baseline roofline shifted or a blocking assumption was removed); re-entered Phase 01/02 with a explicitly distinct approach. | All above + updated `reassessment_note` and `next_frontier_hypotheses`. |
| **`promoted`** | Passed Phase 04 Formalization Checkpoint (frozen Lean 4 theorem, `L1.5` trust core, verified `L2` fix, or claim-bound note) and unlocked follow-on frontier hypotheses. | All above + `evidence_checkpoint` pointing to frozen artifact + `next_frontier_hypotheses`. |

### 3.2 Canonical JSON Schema (`floodproofs-reassessment-register/1`)

Worked example file: [`ideas/reassessment_register.example.json`](../ideas/reassessment_register.example.json).

```json
{
  "schema": "floodproofs-reassessment-register/1",
  "doctrine": "Discovery is never done; it is only paused to formalize findings and then return to research and discovery, to continue pushing the frontier.",
  "updated_at": "2026-12-17",
  "entries": [
    {
      "id": "REASSESS-0001",
      "title": "Short descriptive title of the hypothesis or numerical path",
      "hypothesis": "Falsifiable statement of the original idea tested",
      "phase_logged": "05_reassessment",
      "mechanism": "Underlying mathematical, numerical, or hardware mechanism extracted from measurement or proof",
      "assumptions_tested": [
        "Explicit assumption A that governed the original outcome",
        "Explicit assumption B (e.g., hardware roofline or matrix property)"
      ],
      "measurements": "Exact hardware/numerical observation or counterexample bound (never vague prose)",
      "verdict": "reopened",
      "reopen_triggers": [
        "Concrete condition whose occurrence invalidates an assumption above and warrants re-audit"
      ],
      "evidence_checkpoint": {
        "kind": "empirical_probe | lean_l1 | l15_trust_core | refutation_note",
        "ref": "Immutable commit, frozen domain path, or public receipt identifier",
        "summary": "What is locked in and what remains unproved"
      },
      "reassessment_note": "Why the verdict was set to finalized_kill, reopened, or promoted",
      "next_frontier_hypotheses": [
        "Next-cycle hypothesis unlocked by this mechanism or checkpoint"
      ],
      "updated_at": "2026-12-17"
    }
  ]
}
```

### 3.3 Lightweight Markdown Template (Drop-In for PRs & Wave Logs)

```markdown
## Re-Assessment & Dead-End Register Entry

- **ID:** `REASSESS-NNNN`
- **Hypothesis:** <1-sentence falsifiable claim>
- **Verdict:** `finalized_kill` | `reopened` | `promoted`
- **Mechanism Extracted:** <exact mathematical, numerical, or hardware cause>
- **Assumptions Tested:** <bulleted list of assumptions active during the test>
- **Exact Measurements / Counterexample:** <reproducible numbers or exact-rational witness>
- **Re-Open Triggers:** <specific theorem, roofline shift, or reformulation that would re-open this path>
- **Evidence Checkpoint:** `<kind>` — `<path/commit/receipt>` (plus explicit scope boundary)
- **Next Frontier Hypotheses:** <what this checkpoint unlocks for Cycle k+1>
```

---

## 4. Worked Generic Numerical Examples

The tracked example register ([`ideas/reassessment_register.example.json`](../ideas/reassessment_register.example.json)) illustrates all three verdicts using domain-general numerical mechanisms:

1. **Sparse Cholesky Subnormal Traps Shifting Direct/Iterative Crossover (`reopened`):**
   - *Mechanism:* IEEE-754 subnormal underflow inside sparse Cholesky back-substitution inflated factorization latency by 3–6× on matrices with near-zero off-diagonal tails, making direct solvers look non-competitive against iterative Krylov solvers at medium problem sizes.
   - *Trigger fired:* Enabling hardware flush-to-zero (FTZ/DAZ) or symmetric diagonal equilibration eliminated the subnormal stall and shifted the measured direct/iterative roofline crossover upward — triggering a Phase 05 re-assessment pass that **re-opened** direct-factorization reuse candidates with a new equilibrated baseline.
2. **RTZ Fixed-Point Quantization Preserving SDD M-Matrix Invariance (`promoted`):**
   - *Mechanism:* Round-to-zero (RTZ) fixed-point quantization of nonnegative off-diagonal weights cannot increase off-diagonal row sums, preserving strict diagonal dominance (SDD) and M-matrix positivity, whereas round-to-nearest can break row dominance by rounding weights upward.
   - *Formalization checkpoint:* Frozen in Lean 4 (`domains/rtz_quantized_sdd_kron`) and paired with a sequential C99 trust-core routine (`code_proof/trust_core/rtz_q016_quantizer.c`), **promoting** the invariant and unlocking next-frontier quantized coarse-grid preconditioners.
3. **Unguarded Coarse-Grid Temporal Extrapolation Under Steep Localized Nonlinearity (`finalized_kill`):**
   - *Mechanism:* Extrapolating global coarse-grid temporal increments across steep localized wetting or regime-switch fronts induces overshoot and 2-cycle stalling because the coarse operator omits high-frequency localized curvature.
   - *Verdict:* **`finalized_kill`** for unguarded global coarse-grid extrapolation, with explicit `reopen_triggers` requiring either localized adaptive sub-stepping or residual-gated dual-certificate rejection before any variant may re-enter Phase 02.

---

## 5. Scope Honesty: What the Spiral Does NOT Claim

- **Re-opening a dead end never lowers verification gates.** A `reopened` entry re-enters Phase 01/02 as an unverified `HYPOTHESIS` and must still clear Layer 2 domain controls, deterministic checkers, and fresh-context cross-family review (`Builder != Reviewer != Checker`).
- **Checkpoints never silently mutate frozen proofs.** Returning to discovery after Phase 04 never edits a frozen `domains/<name>/` pack in place; new theorems live in a new isolated domain package or versioned release so prior `FORMAL_TREE_SHA256` receipts remain intact.
- **No endorsement or regulatory claim.** As with all FloodProofs Layer 1 tooling, spiral checkpoints support mathematical and numerical code verification (`L1–L4` / opt-in `L1.5`), never physical field validation, regulatory approval, or a Professional Engineer (P.E.) seal.
