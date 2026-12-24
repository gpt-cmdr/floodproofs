# AI Assistance Disclosure (`papers/multi_storm_ensemble_batched_engine`)

Prepared in alignment with 2026–2027 editorial transparency standards for Elsevier, AGU, ASCE, and ITP computational-science venues.

## 1. Human Authorship and Accountability

- **No AI co-authors:** No generative AI system or coding agent is listed as an author. The named human author (William M. Katzenmeyer, P.E., C.F.M., ORCID `0009-0009-3288-8204`) holds full scientific, technical, and legal accountability for every mathematical statement, scope boundary, and manuscript claim prior to any external release or submission.
- **Pre-submission status:** This directory is a **Pre-Submission Draft** held under co-author review and consent. No formal journal submission, arXiv/EarthArXiv posting, or archival DOI minting may occur without explicit human sign-off.

## 2. Tools, Model Families, and Deterministic Verification Separation

| Role | System / Tool | Exact Scope of Contribution | Independent Verification Arbiter |
| :--- | :--- | :--- | :--- |
| **Mathematical Formalization & Drafting (Builder)** | Google Gemini (agentic coding session) | Drafted Lean `v4.36.0` specifications, proofs, witnesses (`domains/ensemble_batched_precond`), vector SVG architecture/scaling diagrams, manuscript prose, `CLAIM_MAP.md`, and `REVIEW_GUIDE.md`. | Lean `v4.36.0` official kernel + 5 external proof checkers (`leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) + deterministic Python CI checks (`pre_pr_check.py`, `check_claim_map.py`, `leak_scan.py`, `verify_citations.py`). |
| **Empirical Section Transcription & Drafting (Builder, 2026-12-18 revision)** | Anthropic Claude (agentic coding session) | Transcribed the measured CPU `E-MM-PCG` and GPU `Ensemble-AGMG-B` linear-solve results (manuscript Sections 5.1–5.3) from internal benchmark job logs, drafted the kill-test scorecard and scope-boundary updates, and updated `CLAIM_MAP.md` and `REVIEW_GUIDE.md`. No Lean statement, proof, or witness was changed. | Human author check against the raw job logs; deterministic CI checks. Because Anthropic Claude has now served as a Builder for this paper, the cross-family Referee for the empirical sections must come from a family independent of all builders or be a human reviewer. |
| **Full-Run Benchmark, Volume-Balance, and Comparison Sections (Builder, 2026-12-23 revision)** | Anthropic Claude (agentic coding sessions) | Compiled manuscript Sections 6–9, Tables 5–12, and Figure 3 from internal benchmark receipts and audit reports, which were themselves produced with AI assistance; revised the `EN.5b`, clustering, envelope, and iteration-bound wording after automated review comments; checked new DOIs against Crossref. No Lean statement, proof, or witness was changed. | Human author check against the raw receipts is **pending**; deterministic CI checks. |
| **Follow-Up Results and Review Fixes (Builder, 2026-12-24 revision)** | Anthropic Claude (agentic coding session) | Added results from unreleased engine revisions (Sections 6.5, 6.6, 7.3, and 9) and the simulated-speed calculation (Section 8.1) from internal receipts; corrected Figure 1; logged the kill-test failure in the campaign ledger; revised comments in the two Lean `Proof/` files and the domain README after automated review. No Lean statement, definition, proof step, or frozen file was changed, and the full gate was replayed. | Human author check against the raw receipts is **pending**; Lean gate replay; deterministic CI checks. |
| **Benchmark synthesis (Builder, 2026-12-24)** | OpenAI Codex | Updated the full-output scorecard, ledger, cloud table, advisor results, hardware interpretation, explicit comparison and claim map from archived summaries and CSV data. | Human review of raw receipts remains pending. |
| **Deterministic Machine Checkers (Non-LLM)** | Lean `v4.36.0`, `lake comparator --paranoid`, `AxiomAudit.lean`, `scripts/pre_pr_check.py`, `site/verify_site.py` | Independently verified all 12 frozen theorems (`0 sorry`, 3-axiom standard allowlist only, 6 non-vacuity witnesses, 0 warnings), line/anchor integrity of `CLAIM_MAP.md`, executive-summary word-count gate, citation syntax, and zero-leak hygiene. | Reproducible offline via one-command replay in `REVIEW_GUIDE.md` and GitHub Actions CI (`verify-domain.yml`, `ci.yml`). |
| **Independent Cross-Family Audit (Referee)** | Fresh-context model family independent of all builders and/or human hydraulic reviewer | **Pending human-initiated pre-submission audit** prior to any journal or preprint submission (strictly separate model family from Builder: `Builder Family A != Referee Family B != Deterministic Kernel`). | Schema-2 review receipt validated by `scripts/pre_pr_check.py --review-receipt` (required before external submission). |

## 3. Archival Provenance and Peer-Review Boundaries

- **Archival DOI requirement:** Before submission to any journal requiring archival software citations (AGU, Elsevier, ACM), a release snapshot of `gpt-cmdr/floodproofs` including `domains/ensemble_batched_precond` and this paper package will be archived to a permanent Zenodo DOI rather than relying solely on a mutable GitHub branch URL.
- **External peer-review boundary:** Any AI-assisted adversarial refereeing described in FloodProofs is strictly for pre-submission internal quality assurance on the authors' own work. Generative AI is never used to conduct confidential external peer review of other authors' manuscripts.
- **Honest separation of evidence:** `manuscript.md` separates five kinds of evidence:
  - machine-checked `L1` exact-arithmetic theorems (`EN.1`–`EN.6`);
  - measured compiled-kernel linear-solve benchmarks (Sections 5.1–5.2), which are not yet publicly reproducible and are not end-to-end runs or stage parity;
  - measured end-to-end failures of an unreleased shared-hierarchy prototype (Section 5.3), with deviations from the registered protocol,
  - measured full runs of the existing public engine (Sections 6, 7.3, and 9), which does not implement the proposed design and whose logs are not public;
  - unmeasured analytical roofline projections (Section 5.5, `PENDING-L2`).

  None of the five is presented as another.
