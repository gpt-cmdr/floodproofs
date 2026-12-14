# AI-Assisted Methods Disclosure & Human Authorship Statement

**Manuscript:** *FloodProofs: Machine-Validated Mathematical Exploration in Pursuit of Better Flood Science — A Staged Evidence-Governance Architecture for Machine-Checked and Agent-Audited Verification of Hydraulic Solver Code*  
**Author:** William M. Katzenmeyer, P.E., C.F.M. (ORCID [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204), CLB Engineering Corporation, [`https://clbengineering.com/llm-forward`](https://clbengineering.com/llm-forward))  
**Disclosure Policy Alignment:** Elsevier, AGU, ASCE, and ITP 2027 AI-use disclosure standards  
**Publication Status:** Self-published living technical report draft (planned hosting at `floodproofs.com`), carrying a `MAINTAINER-ATTRIBUTION-HOLD` boundary; no external journal or arXiv submission without explicit human author and relevant collaborator written consent.

---

## 1. Human Authorship, Attribution, and Responsible Charge

1. **Single human author; zero AI co-authors.** William M. Katzenmeyer, P.E., C.F.M. is the sole author of this manuscript and the creator and maintainer of FloodProofs (`gpt-cmdr/floodproofs`). No AI system, large language model (LLM), or automated agent is listed as an author or co-author.
2. **Human decision and merge authority.** Every architectural decision, scope boundary, upstream contribution target, Stage 0 promotion gate, privacy/IP firewall boundary, public repository merge, and publication decision was directed and authorized by the human author.
3. **Engineering accountability.** Under statutory licensure and professional engineering ethics, an AI tool cannot hold responsible charge or accept professional liability. Neither this paper nor any FloodProofs Lean 4 proof constitutes a Professional Engineer (P.E.) seal, physical validation, solution verification, or regulatory approval.

---

## 2. Model Families, Roles, and Deterministic Arbiters Used

In accordance with FloodProofs's cross-family separation principle (`Builder Family A != Referee Family B != Deterministic Kernel`), distinct AI model families were used in bounded, non-authoritative assistant roles during the development of FloodProofs v2.2 and the preparation of this manuscript package:

| Role | Model Family / Tooling | Scope of Assistance (Builder vs. Referee Separated Per Audit) | Non-LLM Deterministic Arbiter |
| :--- | :--- | :--- | :--- |
| **Builder, Prover, Integrator & Draft Synthesis** | **Google Gemini** (`Gemini 4 Neon`, Google) | Stage 0 discovery mining, Lean 4 `v4.36.0` proof drafting (`domains/swmm`, `domains/faer_direct_accel`), Rust solver benchmarking (`faer` Sprints 1–2), **Audit 27 Round 2 & Round 3 closure fixes** (closing Round 1 and Round 2 findings in `gate/gate.sh` v3, `pre_pr_check.py`, `check_claim_map.py`, and tests), and drafting/revising this Track 3 manuscript package from verified primary artifacts. | Lean `v4.36.0` kernel + 5 external checkers (`lake comparator --paranoid`), `bubblewrap`, GitHub Actions SLSA attestations, `unittest` (`61/61`), `pre_pr_check.py`, `check_claim_map.py`, `verify_citations.py`, `leak_scan.py`, `cargo test` (`52/52`). |
| **Phase A Gate & Script Hardening Builder** | **Anthropic Claude** (`Claude Sonnet 5.5`, Anthropic) | **Audit 27 Round 1 builder:** implemented FloodProofs v2.2 Phase A gate and script hardening (`gate/gate.sh` v3, `scripts/pre_pr_check.py`, `scripts/validate_registry.py`, `scripts/leak_scan.py`, `scripts/check_claim_map.py`, and `tests/test_floodlean_meta_invariants.py`), plus full-text prior-art audit of six 2026 arXiv neighbors. | Same deterministic arbiters above (`61/61` unit/property tests, `validate_registry.py --strict-docs`, `leak_scan.py`, `pre_pr_check.py`). |
| **Fresh-Context Adversarial Referee (Audit 27 Round 1)** | **Google Gemini** (`Gemini 4 Neon`, Google) | **Audit 27 Round 1 referee** (auditing Claude Sonnet 5.5's Phase A hardening): caught the `-- /- ... -- -/` comment-stripping bypass, prose-only `"What Lean Does NOT Prove"` check, and zero-row ledger header bypass, issuing `REVISE-BEFORE-PUSH`. | Same deterministic arbiters above; cross-family separation (`Builder Anthropic != Referee Google`). |
| **Fresh-Context Adversarial Referee & Triage (Stage 0, Audit 26, Audit 27 R2–R3, Audit 29)** | **Anthropic Claude** (`Claude Fable 5.2`, `Claude Sonnet 5.5`, Anthropic) | Fresh-context Stage 0 Two-Filter triage and Promotion Memo (`5/10` → `8/10`), Audit 26 static Lean review, **Audit 27 Round 2 & Round 3 referee** (auditing Gemini 4 Neon's closure commits: caught the `/-/- -/` depth-0 Lean 4 comment-lexer bypass in Round 2 and issued `ACCEPT-FOR-PUSH` in Round 3), and **Audit 29** fresh-context manuscript package audit (auditing Gemini 4 Neon's Paper 8 package). | Same deterministic arbiters above; cross-family separation (`Builder Google != Referee Anthropic`); review-receipt JSON (`schema: 2`) validated by `scripts/pre_pr_check.py`. |
| **Deterministic Verification & Citation Infrastructure** | **Non-LLM Software** | `leanprover/lean4:v4.36.0`, `leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, Linux `bubblewrap`, GitHub Actions `actions/attest-build-provenance@v2` (Sigstore OIDC), Python 3 stdlib scripts, Crossref/OpenAlex/arXiv/GitHub APIs, Rust `1.99.1` / `faer-fast 0.24.401`. | Ground-truth arbiter for all compiled proofs, receipts, SHA-256 digests, and bibliographic identifiers. |

*Note on third-party public work cited:* External repositories and benchmarks cited in this manuscript disclose their own AI assistance independently (e.g., Robert E. Dickinson's public `dickinsonre/swmm5-xsect-lean` README discloses end-to-end drafting with Anthropic Claude Opus 5.5 at the owner's request; Scott Jeffers's `domains/benchmark1d2d` PR `#2` was reviewed cross-family by Google Gemini against Anthropic Claude).

---

## 3. What AI Assistance Did NOT Do

1. **No AI system acted as an external peer reviewer.** All cross-family adversarial reviews (Audits 01–27, R-01–R-03, Stage 0 Re-Score, and Audit 29) are **pre-submission internal quality assurance**, never independent peer review under NASA-STD-7009B or journal editorial standards.
2. **No LLM confidence score cleared a gate.** Every numerical claim in `manuscript.md` is bound in `CLAIM_MAP.md` to exact line ranges and verifiable public commits, CI run IDs, SLSA attestations, SHA-256 receipts, benchmark CSVs/reports, or live-verified bibliographic records.
3. **No AI system bypassed consent or privacy walls.** No private direct message is quoted or attributed; client project data, commercial product internals, internal hostnames, local drive paths, and maintainer-held upstream PR review diagnostics were excluded and scanned with `scripts/leak_scan.py`.

---

## 4. Reproducibility & Audit Trail

- **Public framework freeze anchor:** `gpt-cmdr/floodproofs` `main` @ `c2efc35b68aacf9db3ef3f8f94f819794ea975cf` (`15/15` registry items, `113/113` Tier-A SLSA `kernel-verified` theorems, `3` committed Tier-A receipts, `61/61` unit tests passing, `0` leaks).
- **Companion engine hygiene anchor:** `gpt-cmdr/ras-commander-fast-unsteady` `feat/p06-gpu-dw-amg` @ `ab9d56c8fb8865e42949e31392d6aa3f6a5b4c16` (`PR #33` merged, `0` leaks, `6/6` CI green).
- **Manuscript QA scripts:** `check_claim_map.py`, `verify_citations.py`, and `leak_scan.py` (all stdlib-only Python 3 under `python -I -B`).
