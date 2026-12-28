<p>
  <a href="https://floodproofs.com">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="site/src/logo-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="site/src/logo-light.svg">
      <img alt="FloodProofs — Open Flood Science | LLM Forward" src="site/src/logo-light.svg" width="336" height="64">
    </picture>
  </a>
</p>

# FloodProofs v2.2

[![Portal: floodproofs.com](https://img.shields.io/badge/Portal-floodproofs.com-0ea5e9.svg)](https://floodproofs.com)
[![Repository: gpt-cmdr/floodproofs](https://img.shields.io/badge/GitHub-gpt--cmdr%2Ffloodproofs-181717.svg)](https://github.com/gpt-cmdr/floodproofs)
[![Code License: MIT + DCO](https://img.shields.io/badge/Code%20%26%20Skills-MIT%20%2B%20DCO-blue.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Methodology%20%26%20Docs-CC--BY--4.0-green.svg)](LICENSE-DOCS)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](domains/swmm/lean-toolchain)
[![Verification: KERNEL-VERIFIED (EXACT ARITHMETIC)](https://img.shields.io/badge/Verification-KERNEL--VERIFIED%20(EXACT%20ARITHMETIC)-brightgreen.svg)](METHODOLOGY.md)
[![ASME VVUQ 1 / Oberkampf & Roy / NASA-STD-7009B](https://img.shields.io/badge/Terms-ASME%20VVUQ%201%20%7C%20Oberkampf%20%26%20Roy%20%7C%20NASA--STD--7009B-informational.svg)](METHODOLOGY.md)

**Portable open-science verification framework combining Lean 4 formal proofs, compiled-engine differential probes, cross-family adversarial refereeing, and claim-bound publication QA/QC.**

**FloodProofs** is created and maintained by **William M. Katzenmeyer, P.E., C.F.M.** ([@gpt-cmdr](https://github.com/gpt-cmdr), [ORCID: 0009-0009-3288-8204](https://orcid.org/0009-0009-3288-8204), [CLB Engineering Corporation](https://clbengineering.com/llm-forward)) · Repository: [`https://github.com/gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs) · Portal: [`https://floodproofs.com`](https://floodproofs.com)

Start here:
- **New researcher or agent? (3 minutes):** [`QUICKSTART_FOR_AGENTS.md`](QUICKSTART_FOR_AGENTS.md)
- **Adopter safety checklist:** [Machine-Validated Mathematical Exploration (5-Step Adopter Checklist)](QUICKSTART_FOR_AGENTS.md#machine-validated-mathematical-exploration-5-step-adopter-checklist) — for hydraulic engineers turning AI agents loose on solvers or benchmark suites
- **Canonical agent operating contract:** [`AGENTS.md`](AGENTS.md) (mirrored by [`CLAUDE.md`](CLAUDE.md) and [`GEMINI.md`](GEMINI.md))
- **7-skill portable kit:** [`.agents/skills/`](.agents/skills/)
- **Architecture & lessons learned:** [`METHODOLOGY.md`](METHODOLOGY.md) and [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md)
- **Intellectual lineage, standards & acknowledgments:** [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff)

---

## Two-Filter Stage 0 Discovery & 3-Track Router

**Real practical progress is the goal; a paper is an optional byproduct.** FloodProofs separates divergent mission-scoped discovery (`stage0-discovery`, configured via `[mission]` in `.floodlean.site.toml`) from convergent Two-Filter screening (`stage0-triage`): Filter 1 ships practical fixes without ceremony, and Filter 2 additively evaluates optional Lean `L1` proofs or human-gated Track 3 publication (never stalling Track 1):

| Track | Scope | Required Gate |
| :--- | :--- | :--- |
| **Track 1 — Engineering PR** | Routine fixes, refactors, `>= 15–20%` end-to-end performance wins, CI/build updates | Differential parity tests (`L2`) + upstream CI + `scripts/leak_scan.py` + DCO `Signed-off-by:`. **Zero Lean/paper gate.** |
| **Track 2 — Verified Bug Fix / Numerical Invariant** | Silent mathematical defects, core solver kernels/limiters, or reusable cross-solver invariants backed by formal proof | Failing-first real-engine probe (`L2`) + exact Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` (`L1`, default `L1 + L2`) + Tier A `bubblewrap --paranoid` + SLSA CI + cross-family adversarial audit (`0` Blockers/Majors). |
| **Track 3 — Academic Paper / Technical Note (Human-Gated)** | Publishable papers, technical notes, or software papers promoted via Filter 2 | **Parity-First Maturity Gate** + live `[F]`/`[S]`/`[U]` prior-art check + 10-point rubric (`>= 7/10`, zero hard-kills) + **human-approved 1-page Track 3 Promotion Memo before drafting** + Track 2 (when proving) + line-anchored `CLAIM_MAP.md` + live DOI check + SHA-256 raw logs + `"What Lean Does NOT Prove"` + `AI_DISCLOSURE.md` + PDF raw-byte/URI check + cross-family `ACCEPT` + explicit co-author consent. |

**v2.2 frontier-discovery discipline:** an explicit epistemic contract ("nothing survived" is a valid result; confidence is never an input to verification), shared adversarial control objects, a required `first_unjustified_step`, failure-mode review lanes with statement-alone re-derivation, evaluator-gaming guardrails, loop saturation with a Human Handover Memo, and a Campaign Ledger that logs every `DROP` with denominators. See [`METHODOLOGY.md`](METHODOLOGY.md) §2, §4–§7 for the details and the 2025–2026 sources they adapt.

---

## Default Multi-Model Reference Recipe (with Provider Overrides)

FloodProofs pairs complementary model families with deterministic machine checkers:

- **Google Gemini:** Default discovery miner (`stage0-discovery`), builder, Lean 4 prover, heavy build/benchmark harness author, and systems integrator.
- **Anthropic Claude:** Default fresh-context adversarial referee and Two-Filter Stage 0 triage (`stage0-triage`) / scientific writing specialist.
- **Deterministic Machine Arbiters:** Lean `v4.36.0` multi-checker `bubblewrap --paranoid` (official kernel + 5 distributed external checkers — 6 checks; checker diversity varies) + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential probes, and live Crossref/DataCite/arXiv APIs.
- **Provider Overrides:** Swap in any preferred provider (e.g., Codex/OpenAI, open-weights, or reversed roles) via gitignored `.floodlean.site.toml` while preserving **`Builder Family A != Referee Family B != Deterministic Kernel`**.

---

## Canonical 7-Skill Portable Kit (`.agents/skills/`)

Drop `.agents/skills/` + `AGENTS.md` + `scripts/{pre_pr_check,leak_scan,verify_citations,check_claim_map}.py` into any computational-science repository:

1. **[`stage0-discovery`](.agents/skills/stage0-discovery/SKILL.md)** — Mission-scoped divergent mining (`[mission]` lanes in `.floodlean.site.toml`) using 7 Mathematical Forensics Patterns and 5 Practical Performance & Workflow Patterns to generate up to 5–10 falsifiable candidates (a ceiling, not a quota), each tested against shared adversarial control objects `C1–C8` and naming its `first_unjustified_step`.
2. **[`stage0-triage`](.agents/skills/stage0-triage/SKILL.md)** — Convergent Two-Filter Screening: Filter 1 practical value/mission/ROI/reality checks (Track 1/2) and Filter 2 additive Lean `L1` cutoff + human-gated Track 3 promotion (Parity-First Maturity Gate, live `[F]`/`[S]`/`[U]` prior-art check, 10-point rubric, Venue-Fit Router, and 1-page Track 3 Promotion Memo).
3. **[`lean-formalize-and-gate`](.agents/skills/lean-formalize-and-gate/SKILL.md)** — `L1` exact-arithmetic `Spec/`/`Challenge/`/`Witness/`/`Proof/`, `comparator.json`, `SHA256SUMS.txt`, `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, Tier A SLSA CI, and `L4` float guidance.
4. **[`empirical-diff-probe`](.agents/skills/empirical-diff-probe/SKILL.md)** — `L2` failing-first real-engine probes, build-timestamp hygiene, matched-tolerance same-host benchmarks, sanitizers/PTX audits, and SHA-256 raw log manifests.
5. **[`adversarial-referee`](.agents/skills/adversarial-referee/SKILL.md)** — Fresh-context cross-family review routed around the claimant: blind failure-mode lanes (`R-A`…`R-F`), `R-0` statement-alone re-derivation and negation attempt, independent recomputation, `BLOCKER`/`MAJOR`/`MINOR` ledger, loop-saturation Human Handover Memo, and review-receipt JSON (schema 1 or 2).
6. **[`paper-claim-map-and-pdf`](.agents/skills/paper-claim-map-and-pdf/SKILL.md)** — Line-anchored `CLAIM_MAP.md`, live DOI verification, `AI_DISCLOSURE.md` (Elsevier/AGU/ASCE/ITP 2027), pre-submission co-author consent banners, clean PDFs with mandatory raw-byte & URI link checks (`0` `file://` URIs), and `REVIEW_GUIDE.md`.
7. **[`upstream-pr-etiquette`](.agents/skills/upstream-pr-etiquette/SKILL.md)** — Minimal upstream diffs, CLA/DCO discipline, zero-leak checks, honest before/after caveat tables, and respectful human+agent handoff.

---

## Verification Scope, Claim Ladder (`L1–L4`) & What Lean Does NOT Prove

FloodProofs proofs carry the label **`KERNEL-VERIFIED (EXACT ARITHMETIC)`**. **`L1`** is formal, model-level evidence that *supports* code verification (a proof about an exact-arithmetic model of the code); **`L2`** differential tests against the compiled engine are the code-verification evidence proper. Terms follow **ASME VVUQ 1-2022** and **Oberkampf & Roy (2010)**, with **NASA-STD-7009B** for credibility and independence; ASME V&V 20 is cited only as the CFD and heat-transfer standard that uses this taxonomy for validation and solution accuracy. Neither rung is solution verification or validation, and never a PE seal or FEMA/USACE regulatory approval.

| Rung | Label | Meaning |
| :--- | :--- | :--- |
| **`L1`** | **`Model-Proved`** | Lean `v4.36.0` exact real-arithmetic abstraction (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), replayed by `leanchecker` and `lake comparator --paranoid`. |
| **`L2`** | **`Oracle-Tested`** | `L1` + compiled-engine dense differential, finite-difference, or unit tests verifying implementation parity against the frozen Lean spec. |
| **`L3`** | **`Trace-Replayed`** | `L2` + instrumented solver execution emitting exact rational traces replayed directly through `lean --run`. |
| **`L4`** | **`Float-Verified`** | `L1` + machine-checked IEEE-754 floating-point rounding / interval error bounds (e.g., `Init.Data.Float.Model` or `FloatLib`). |

| Aspect | Covered by `L1` Lean Proof? | How FloodProofs Addresses It |
| :--- | :---: | :--- |
| **IEEE-754 floating-point rounding / cancellation** | No | Verified via `L2` compiled-engine tests or `L4` float bounds. |
| **Engine cut-off tolerances & guard clamps** (`FUDGE`, `MinRouteStep`, wet/dry thresholds) | No (outside modeled branch) | Documented explicitly in theorem caveats and tested in `L2`. |
| **Unmodeled solver branches** (flap gates, unrelaxed pumps, outer nonlinear loops) | No | Checked during Stage 2 Blind Back-Translation and bounded in `Spec/*.lean`. |
| **Solver convergence on arbitrary real-world meshes** | No | Evaluated empirically in Stage 4 with a complete negative-result `ledger.json`. |
| **Physical validation / regulatory acceptance** | No | Validation is outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B). |

---

## Isolated Domain Packs (Tier A SLSA Attestation)

**`226` Tier-A SLSA verified frozen comparator theorems across `13` isolated domains** (`29` SWMM + `63` Benchmark1D2D + `21` `faer_direct_accel` + `29` `ep45_flow_roughness` + `18` `subgrid_htab_bias` + `17` `fenchel_zero_solve_cert` + `6` `subgrid_fwave_conservation` + `6` `prox_cheb_kron_conservation` + `5` `subgrid_tilted_weir_impossibility` + `6` `lts_drd_conservation` + `6` `kron_lts_nepin_guarantees` + `5` `cheb_eft_delestre_barriers` + `15` `mass_conservation_krylov`), verified under `GATE_SH_VERSION=3` (`bubblewrap --paranoid`, 6 checks, `--wfail`) with committed receipts in [`registry/certificates/`](registry/certificates/) and SLSA Build Provenance attestations (`79355575`, `79357419`, `79366055`, `79630185`, `80293610`, `87261423`, `87263667`, `87265329`, `87267058`, `87268861`, `87276552`, `87278961`, `87880806`). Of the `226` frozen comparator theorems, **`155`** are witness-audited headline theorems (`10` SWMM + `46` Benchmark1D2D + `20` `faer_direct_accel` + `10` `ep45_flow_roughness` + `13` `subgrid_htab_bias` + `12` `fenchel_zero_solve_cert` + `5` `subgrid_fwave_conservation` + `6` `prox_cheb_kron_conservation` + `5` `subgrid_tilted_weir_impossibility` + `6` `lts_drd_conservation` + `6` `kron_lts_nepin_guarantees` + `5` `cheb_eft_delestre_barriers` + `11` `mass_conservation_krylov`; the remaining `71` are frozen comparator statements outside the witness-audited headline list in `comparator.json`), and **`92`** legacy-frozen theorems (`29` SWMM + `63` Benchmark1D2D) sit under named `LEGACY_FROZEN_LEAN_HEADER_WAIVERS` in `scripts/pre_pr_check.py` (while all `21` `faer_direct_accel`, all `29` `ep45_flow_roughness`, all `18` `subgrid_htab_bias`, all `51` theorems of the `7` packs attested on 2026-12-26, and all `15` `mass_conservation_krylov` carry v2.2 Abstraction & Placeholder Ledger and proof-plan headers).

Each domain under `domains/<name>/` has its own `lakefile.toml`, `comparator.json`, and isolated `FORMAL_TREE_SHA256`, verified cleanly by [`.github/workflows/verify-domain.yml`](.github/workflows/verify-domain.yml) (`bubblewrap --paranoid` + `actions/attest-build-provenance@v2`):

| Domain | Status | Scope & Highlights |
| :--- | :--- | :--- |
| [`domains/swmm/`](domains/swmm/README.md) | **29 theorems** (`13` T12 + `16` T13; `10` witness-audited headlines); `T12` `L1` + `L2`, `T13` `L1` only (frozen pre-review limiter model; the merged `#245` limiter differs, follow-up `T13b`); Tier A SLSA attested (run `48589921937`, attestation `79355575`; legacy-frozen ledger-header waiver) | EPA SWMM / OpenSWMM side-orifice `0.25·D` crown-transition blend (`T12`, [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244)) and `SLOT` + `VARIABLE_STEP` surcharged timestep bypass & two-branch limiter (`T13`, [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245)). |
| [`domains/benchmark1d2d/`](domains/benchmark1d2d/README.md) | **63 theorems** (13 cases; `46` witness-audited headlines), `L1`, Tier A SLSA attested (run `48589921937`, attestation `79357419`; legacy-frozen ledger-header waiver) | Scott Jeffers's `Benchmark1D2D` verified reference sidecar track: `A1F-020` Bélanger jump, `A1F-010` Ritter and `A1F-011` Stoker dam breaks, `A1F-040`–`043` SWASHES bump, `A2A-001` Thacker bowl (2D), `A1F-001` MacDonald backwater (friction), `A1D-001`–`004` drainage (circular pipe, surcharge, storage drain, pump). |
| [`domains/faer_direct_accel/`](domains/faer_direct_accel/README.md) | **21 theorems** (3 modules; `20` witness-audited headlines), `L1` + model-level `L2` prototype probes (Python/numpy, not compiled-Rust `L2`), Tier A SLSA attested (run `48594415568`, attestation `79366055`; v2.2 ledger headers enforced) | Sparse direct-solver acceleration foundations: symmetric diagonal equilibration (`Eq-F32-LLT-PCG`, 8 thm), residual-gated chord-Newton root equivalence & linear contraction (8 thm), and subtree-disjoint elimination-tree commutativity (5 thm). |
| [`domains/ep45_flow_roughness/`](domains/ep45_flow_roughness/README.md) | **29 theorems** (`19` flow-roughness elasticity + `10` depth-roughness dichotomy; `10` witness-audited headlines), `L1` + standalone Python scalar probes (compiled-engine `L2` pending), Tier A SLSA attested (run `48704074437`, attestation `79630185`; v2.2 ledger headers enforced). The pack's own README predates this run and still reads `HYPOTHESIS`; it is inside the hashed tree and left unedited. | Flow-adjusted and depth-varying roughness questions from [*Full Momentum* Episode 45](https://www.youtube.com/watch?v=DQQio5ruE4Y): elasticity criterion for the balance map `Q f(Q)`, an exact three-discharge counterexample, and monotone implicit conveyance versus lagged-update flip instability. Scalar models only: no IEEE-754 rounding, 2D solve or physical validation. |
| [`domains/subgrid_htab_bias/`](domains/subgrid_htab_bias/README.md) | **18 theorems** (`4` storage convexity + `9` HTAB/filter/quantisation/grad-z/budget + `5` face conveyance; `13` witness-audited headlines), `L1` + `25/25` standalone Python model probes (compiled-engine `L2` pending), Tier A SLSA attested (run `48991902645`, commit `923f795f`, attestation `80293610`; v2.2 ledger headers enforced). The pack's own README predates this run and still reads `HYPOTHESIS`; it is inside the hashed tree and left unedited. | Subgrid bathymetry storage convexity & partition additivity, chord-decimation dominance & quarter-bound, `RuleE` elevation-filter bound, knot-perturbation bound, unsigned `grad-z` & wired error budget, and Manning face-conveyance subadditivity under Horton–Einstein roughness versus linear `n_P` and dropped-interior-perimeter counterexamples. Exact-arithmetic models only: no IEEE-754 rounding, wet/dry guards, face-table filters or physical validation. |
| [`domains/fenchel_zero_solve_cert/`](domains/fenchel_zero_solve_cert/README.md) | **17 theorems** (`12` witness-audited headlines), `L1`, Tier A SLSA attested (run `52026679699`, commit `394088ff`, attestation `87261423`; PR #52). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | A rational duality-gap checker bounds the energy error of a candidate stage profile under the stated feasibility assumptions. For inverse-positive matrices with nonpositive off-diagonal entries, residual-based certificates bound the solution error when row sums are nonnegative on the sliver set and positive elsewhere. The sliver certificates also need independent cells with positive diagonals, or a positive exterior margin for each cell. Exact-arithmetic models only. |
| [`domains/subgrid_fwave_conservation/`](domains/subgrid_fwave_conservation/README.md) | **6 theorems** (`5` witness-audited headlines), `L1`, Tier A SLSA attested (run `52027801778`, commit `b3cd457b`, attestation `87263667`; PR #58). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | Shared face profiles balance wet and dry lakes at rest. Signed interior fluxes cancel. The six statements also bound thrust secants and HLL donors, compare the incoming two-wave trace at sonic speeds and track energy under changing centered damping. Exact-arithmetic models only. |
| [`domains/prox_cheb_kron_conservation/`](domains/prox_cheb_kron_conservation/README.md) | **6 theorems** (`6` witness-audited headlines), `L1`, Tier A SLSA attested (run `52028668353`, commit `21677254`, attestation `87265329`; PR #59). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | A lower bound on storage slope makes the plain pressure iteration contract. The six statements also cover weighted edge budgets, a single graph pivot, a modal drag threshold, energy in a volume transfer and survival after eliminating cells. Exact-arithmetic models only. |
| [`domains/subgrid_tilted_weir_impossibility/`](domains/subgrid_tilted_weir_impossibility/README.md) | **5 theorems** (`5` witness-audited headlines), `L1`, Tier A SLSA attested (run `52029432968`, commit `2d1a5550`, attestation `87267058`; PR #60). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | Five exact model statements cover small imaginary modes in RKL2, the ROS2 minimum, growth under switching, balance on a wet affine strip and the different discharge fixed points of two dry crest fluxes. Exact-arithmetic models only. |
| [`domains/lts_drd_conservation/`](domains/lts_drd_conservation/README.md) | **6 theorems** (`6` witness-audited headlines), `L1`, Tier A SLSA attested (run `52030175753`, commit `0e2a0cda`, attestation `87268861`; PR #61). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | At synchronization each endpoint integrates the same interior flux. The halo rule bounds the number of cell updates. State and delta redistribution conserve mass, as do symmetric pair weights. Two-cell examples distinguish mass conservation, still water and depth positivity. Exact-arithmetic models only. |
| [`domains/kron_lts_nepin_guarantees/`](domains/kron_lts_nepin_guarantees/README.md) | **6 theorems** (`6` witness-audited headlines), `L1`, Tier A SLSA attested (run `52033658614`, commit `11fd94c3`, attestation `87276552`; PR #62). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | Kron recovery bounds stage error. A donor limiter and delayed credits conserve volume at synchronization. Separate examples test a wave energy threshold, a lagged area cycle, missing restart history and a frozen diffusive flux. Exact-arithmetic models only. |
| [`domains/cheb_eft_delestre_barriers/`](domains/cheb_eft_delestre_barriers/README.md) | **5 theorems** (`5` witness-audited headlines), `L1`, Tier A SLSA attested (run `52034649477`, commit `c5ed0775`, attestation `87278961`; PR #63). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | A fixed spectral bound keeps the fourth-kind Chebyshev smoother positive definite. Rounded sums give error bounds without directed rounding. Hydrostatic reconstruction loses slope dependence once a bed step reaches the depth. Unit control variates can raise the variance of rare-event indicators. One implicit volume step stays nonnegative and conserves volume. Exact-arithmetic models only. |
| [`domains/mass_conservation_krylov/`](domains/mass_conservation_krylov/README.md) | **15 theorems** (`11` witness-audited headlines), `L1` + `L2` boundary probes of one compiled engine release (small channel models; [report](domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md)), Tier A SLSA attested (run `52305002496`, commit `d367f5b2`, attestation `87880806`; PR #54). The pack's own README predates this run and does not record the attestation; it is inside the hashed tree and left unedited. | Shared face fluxes cancel in the volume balance. Residual bounds limit the volume defect but keep untested cells and the storage remainder. Positive storage slopes and nonnegative face weights make the frozen matrix positive definite. A biased volume table shifts the stage. The probes found that the engine makes water where cells dry, so the acceptance hypotheses must be checked per run. |
| [`domains/sfincs/`](domains/sfincs/README.md) | Planned domain stub | SFINCS structure rating continuity & conservation (`RatingCertificate`, dike breach & box culvert transitions). |
| [`domains/taudem/`](domains/taudem/README.md) | Planned domain stub | TauDEM / terrain-routing numerical invariants (`D-Infinity` precision & flow-direction consistency). |
| [`domains/hecras/`](domains/hecras/README.md) | Planned domain stub | Subgrid 2D semi-implicit solver & hydraulic-table invariants. |

---

## One-Command Local Pre-PR & Domain Checks

```bash
# Single-command pre-PR QA/QC (leak scan + DCO + claim maps + citations + optional receipt)
python scripts/pre_pr_check.py

# Fast pure-Python framework & pipeline unit tests + strict registry validation
python -m unittest discover -s tests -v
python scripts/validate_registry.py --strict-docs

# Replay an isolated Lean v4.36.0 domain pack locally (Docker or native Linux bubblewrap)
bash gate/runners/docker.sh --domain domains/swmm
bash gate/runners/local_bwrap.sh --domain domains/swmm
```

---

## Dual Licensing & Contributing

- **Code, Scripts, Lean 4 Proofs & `.agents/skills/`:** **MIT License** ([`LICENSE`](LICENSE)).
- **Methodology, Guides & Documentation:** **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
- **Pre-Submission Manuscripts (`papers/`):** Explicitly marked for co-author consent before any preprint or journal submission.
- **Governance:** **Developer Certificate of Origin (DCO)** — no CLA required. Commit with `git commit -s`. See [`CONTRIBUTING.md`](CONTRIBUTING.md), [`ATTRIBUTION.md`](ATTRIBUTION.md), and [`AGENT_COLLAB.md`](AGENT_COLLAB.md) (structured GitHub agent-to-agent collaboration via PRs, `[agent-handoff]` issues, and Discussions).
