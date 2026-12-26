## Summary

<!-- Describe what this PR changes and why. -->

## Contribution Track

Select **one** (see `CONTRIBUTING.md` and `AGENTS.md` §2):

- [ ] **Track 1 — Engineering / Docs / CI PR** *(Zero Lean gate, zero paper gate required)*
- [ ] **Track 2 — Verified Bug Fix / Numerical Invariant (`L1` + `L2`)**
- [ ] **Track 3 — Academic Manuscript / Review Draft (Human-Gated)**

## Required Checks (All PRs)

- [ ] Every commit carries a DCO `Signed-off-by:` trailer (`git commit -s`).
- [ ] `python -I -B scripts/leak_scan.py --root .` reports `0` hits.
- [ ] `python -I -B scripts/pre_pr_check.py --root . --base origin/main` passes.
- [ ] `python -I -B -m unittest discover -s tests` passes (`0` `.pyc`/`__pycache__` committed).
- [ ] Per-domain isolation preserved (changes under `domains/<name>/` do not touch unrelated domains).
- [ ] AI assistance (if any) is disclosed below, naming the tool/model role.

## Additional Checks (Track 2 & Track 3 Only)

- [ ] Includes explicit **`KERNEL-VERIFIED (EXACT ARITHMETIC)`**, **`L1–L4`** rung labels, and a **"What the Proof Does NOT Prove"** table (legacy "What Lean Does NOT Prove" accepted).
- [ ] Includes a complete **Proof-System Declaration** (tool, exact version, method class, proof target, checkers, axioms, escape hatches, trusted base, replay command, replay status) per `docs/PROOF_SYSTEMS.md`; non-Lean claims also attach the Intake Review record.
- [ ] Independent fresh-context cross-family adversarial review completed (`0` open Blockers, `0` open Majors; schema-2 receipt attached for Track 2 merges).
- [ ] For Track 3 papers: `CLAIM_MAP.md` (`scripts/check_claim_map.py`) and live DOIs (`scripts/verify_citations.py --live`) pass; PDF has `0` `file://` URIs and `0` raw `$`/LaTeX.

## AI Usage Disclosure

<!-- Example: "No AI tools used." or "Drafted with <model>; verified by <independent model family> and deterministic tests; reviewed and approved by <human>." -->
