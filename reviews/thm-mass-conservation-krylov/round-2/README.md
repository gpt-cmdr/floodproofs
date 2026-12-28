# Round 2: source mapping and boundary probes

This round closes round-1 finding M1, which asked for a source mapping, executed boundary probes and an independent review of both. An Anthropic model built the evidence. Google Gemini reviewed it in fresh contexts. The builder wrote this page, the ledger and the receipt; the reports are the referee's own text.

**Outcome: 0 open blockers, 0 open majors, 0 open minors.** M1 is resolved.

| Pass | Commit | R-A, spec fidelity | R-B and R-F, wet/dry and evidence |
| :--- | :--- | :--- | :--- |
| 1 | `e050995` | [REVISE](pass-1-r-a.md): 3 majors, 2 minors | [REVISE](pass-1-r-b-r-f.md): 2 blockers, 3 majors, 1 minor |
| 2 | `95b46e4` | [CLEAR](pass-2-r-a.md): 2 minors | [REVISE](pass-2-r-b-r-f.md): 1 major, 1 minor |
| 3 | `812a366` | [CLEAR](pass-3-r-a.md): no findings | [CLEAR](pass-3-r-b-r-f.md): no findings |

[R-0](r-0.md) derived the 15 statements from the Spec and Challenge alone, tried to negate each one and found no counterexample. It ran beside pass 1. Only comments in the Spec have changed since. To rerun its checks, run `python -B check_negations.py` and `python -B check_extremes_and_tightness.py` in this folder.

[ledger.json](ledger.json) lists all 16 findings with the response to each. [review_receipt.json](review_receipt.json) is the schema-2 receipt.

## What the review does not cover

- The probes use small models and one engine release. They are evidence at L2, not a proof about the engine.
- Where cells dry, the engine made water in several cases. The [probe report](../../../domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md) gives the amounts and causes. The theorems hold under their hypotheses, and the engine does not always meet them.
- The referee's reports cite engine files relative to the engine's own repository, sometimes under `engine/`. `raw/` means the unpublished raw records, whose hashes are in `RAW_SHA256SUMS.txt`.
- No human expert has reviewed this item.
