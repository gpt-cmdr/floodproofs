# Review Guide: Multi-Storm Flood Ensembles on One GPU

**Draft title:** *Multi-Storm Flood Ensembles on One GPU: Machine-Checked Preconditioning Theory, Quiet-Host Benchmarks of `fast-unsteady` v0.6.0 Against HEC-RAS 7.0.2, and What Did Not Work*

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)

> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.

## Package Inventory

| File | Purpose |
| :--- | :--- |
| [`manuscript.md`](./manuscript.md) | Editable source of truth |
| [`CLAIM_MAP.md`](./CLAIM_MAP.md) | Line- and heading-anchored evidence status of each claim |
| [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) | AI assistance and role-separation disclosure |
| [`references.bib`](./references.bib) | Bibliography |
| [`data/`](./data/README.md) | Numbers behind Tables 2–7 and Figures 3–6 |
| [`figures/make_figures.py`](./figures/make_figures.py) | Draws Figures 3–6 from `data/` (Python standard library only) |
| [`figures/fig1_ensemble_batched_architecture.svg`](./figures/fig1_ensemble_batched_architecture.svg) | Shared-preconditioner design, with failed and unbuilt parts dashed |
| [`figures/fig2_spectral_minimax_and_clustering.svg`](./figures/fig2_spectral_minimax_and_clustering.svg) | Exact condition-number curves |
| [`figures/fig3_speedup_by_model.svg`](./figures/fig3_speedup_by_model.svg) | Speedup by case |
| [`figures/fig4_cost_per_100_storms.svg`](./figures/fig4_cost_per_100_storms.svg) | Cost per 100 storm windows |
| [`figures/fig5_guadalupe.svg`](./figures/fig5_guadalupe.svg) | Guadalupe time and memory |
| [`figures/fig6_campaign_cost.svg`](./figures/fig6_campaign_cost.svg) | Storm campaign cost |
| [`../../domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) | Frozen Lean `v4.36.0` pack (12 theorems, 6 witnesses, `0 sorry`) |
| [`../../domains/mass_conservation_krylov/`](../../domains/mass_conservation_krylov/) | Mass-balance pack (15 theorems, Tier A) and the `v0.6.0` probe records |

---

## Option A: Human Reviewer Checklist (15–20 Minutes)

1. **Read the Plain-Language Executive Summary (`manuscript.md` lines 13–27).** Is it clear to a practicing engineer, and are the failures as easy to find as the speedups?
2. **Audit the frozen Lean statements** in `domains/ensemble_batched_precond/Challenge/EnsembleBatchedPrecond.lean`:
   - `EN.1` and `EN.2b` separate the general bound `≤ R` from the endpoint and one-sided bound `≤ √R`.
   - `EN.3` and `EN.5` are matrix-level counterexamples without hypotheses.
   - `EN.4` holds for all storms at once.
   - `EN.6a` covers a scalar range only.
3. **Check the benchmark claims (Sections 6–8):**
   - every timing, memory, and cost figure comes from the two quiet cloud sessions, and none from a shared computer;
   - MIDG02 campaign totals are labeled projected, with the number of storms run;
   - batches in Table 3 are described as repeats of one storm;
   - Guadalupe is described as ten models with no flow between them, and its 2.36 ft difference and unknown cause are stated;
   - Mode 2 is never called a parity engine, and its use of Native boundary stages is disclosed;
   - Section 6.1 says that Native wrote DSS files and `v0.6.0` did not;
   - no accuracy claim against Native is made for the 32 Kalamazoo storms;
   - no speedup against Native is claimed for either storm set.
4. **Check the volume-balance section (Section 9).** The theorems bound the defect only where every cell was tested, and the water-creation defects are stated plainly.
5. **Check Section 10.** It concedes where explicit schemes should be preferred and does not suggest agency acceptance.

---

## Option B: Five-Minute Deterministic Verification (Coding Agent or Local Shell)

Run from the root of `gpt-cmdr/floodproofs`:

```bash
# 1. Pre-PR verification (leak scan, DCO, claim maps, offline citations, registry, Lean headers)
python -I -B scripts/pre_pr_check.py --paper papers/multi_storm_ensemble_batched_engine

# 2. Live Crossref/DataCite/arXiv DOI check (requires outbound HTTPS)
python -I -B scripts/verify_citations.py --live papers/multi_storm_ensemble_batched_engine/references.bib

# 3. Full Python test suite and site build/verification
python -I -B -m unittest discover -s tests -v
python -I -B site/build_site.py && python -I -B site/verify_site.py

# 4. Full 7-step Lean v4.36.0 verification with 6-checker paranoid replay
#    Native Linux with bwrap:
GATE_PARANOID=1 bash gate/gate.sh --domain domains/ensemble_batched_precond
#    Or with Docker:
GATE_PARANOID=1 bash gate/runners/docker.sh --domain domains/ensemble_batched_precond
# Expected final receipts:
#   FORMAL_TREE_SHA256_FINAL=639f824646e3f6feb6c38b3a681bf306251c383c3c1df9a48493ee663e5115d4
#   COMPARATOR_THEOREMS_SHA256=9fe3c4ddd73ccb5016308018193634b4cd6fd3a411ce36124a245bf563968ba4
#   GATE PASS
```

---

## Open Human Decisions Required Before External Release

1. **Independent review.** Commission an adversarial review by a human or by a model family that did not build this paper, and record a schema-2 receipt validated with `scripts/pre_pr_check.py --review-receipt <receipt.json> --min-receipt-schema 2`.
2. **Raw records.** Decide whether to publish the session logs, per-run commands, merge script, storm-generation scripts, and prepared inputs (Section A.5). Without them a reader cannot reproduce each row exactly.
3. **Tier A attestation** for `ensemble_batched_precond`, or keep the `HYPOTHESIS` label.
4. **Engine defects.** Decide whether to release before the conservation defects of Section 9.2 and the WA2 and Guadalupe differences are fixed or explained.
5. **Model provenance.** Add the source page for WA2, and compare the prepared plan files with the published copies of the eBFE models.
6. **Authors, venue, and archival DOI.** Confirm before removing the draft banner.
7. **Acknowledgment.** Reviewers are thanked without names. Obtain written permission before adding any name.

---

## Honest Limits of This Draft

- The 12 theorems are exact-arithmetic statements. They do not cover floating-point arithmetic or compiled code, and `v0.6.0` does not use the design they support.
- Most `v0.6.0` timings are single runs of short windows on one VM type. Some windows are almost dry.
- Native and CPU costs charge a 30-vCPU VM for an 8-core job, so they are upper bounds.
- Native wrote DSS files that `v0.6.0` cannot write. That time was not measured, so the speedups are not for identical output.
- The author maintains the benchmarked engine. This is not an independent evaluation.
- No explicit third-party solver and no HEC-RAS 2025 run is included.
- No rendered PDF is committed in this draft PR.
