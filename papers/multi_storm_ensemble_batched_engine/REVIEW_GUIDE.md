# Review Guide: Multi-Storm Ensemble Batched Preconditioning and Shared-Hierarchy Coarsening

**Draft title:** *Multi-Storm Ensemble Batched Preconditioning and Shared-Hierarchy Coarsening for Semi-Implicit 2D Subgrid Diffusion-Wave Hydrodynamics: Machine-Checked Lean 4 Theory, Analytical Roofline Blueprint, and Measured Linear-Solve and Full-Run Ensemble Benchmarks*

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)

> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.

## Package Inventory

| File | Purpose |
| :--- | :--- |
| [`manuscript.md`](./manuscript.md) | Editable Markdown source of truth (Plain-Language Executive Summary, Abstract, `EN.1`–`EN.6`, Architecture, Roofline Projections, What Lean Does NOT Prove) |
| [`CLAIM_MAP.md`](./CLAIM_MAP.md) | Line- and heading-anchored binding of every `L1` theorem (`EN.1a`–`EN.6d`) and every `PENDING-L2` analytical roofline projection |
| [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) | 2026–2027 editorial AI assistance and role-separation disclosure |
| [`references.bib`](./references.bib) | Verified BibTeX bibliography |
| [`figures/fig1_ensemble_batched_architecture.svg`](./figures/fig1_ensemble_batched_architecture.svg) | CSP-safe vector architecture diagram (shared `AoSoA-32×B`, `E-MM-PCG`, `Ensemble-AGMG-B8`, double-buffered 1D–2D overlap) |
| [`figures/fig2_spectral_minimax_and_clustering.svg`](./figures/fig2_spectral_minimax_and_clustering.svg) | CSP-safe vector scaling chart comparing `(1+R)/2`, `√R`, `R^(1/4)`, and `R^(1/6)` across `R ∈ [1, 100]` |
| [`figures/fig3_cost_time_pareto.svg`](./figures/fig3_cost_time_pareto.svg) | Measured cost against batch wall time (Table 6), written by [`figures/make_fig3_pareto.py`](./figures/make_fig3_pareto.py) |
| [`figures/fig4_swe_cost_time_pareto.svg`](./figures/fig4_swe_cost_time_pareto.svg) | Full shallow-water cost against batch wall time (Section 6.8), written by [`figures/make_fig4_swe_pareto.py`](./figures/make_fig4_swe_pareto.py) |
| [`../../domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) | Frozen Lean `v4.36.0` proof pack (`12` frozen theorems, `6` non-vacuity witnesses, `0 sorry`) |

---

## Option A: Human Reviewer Checklist (15–20 Minutes)

1. **Read the Plain-Language Executive Summary (`manuscript.md` lines 13–25).** Is the hydraulic intuition clear to practicing engineers with zero formal-methods jargon, and are the untested roofline projections clearly distinguished from the verified math?
2. **Audit the frozen Lean statements (`domains/ensemble_batched_precond/Challenge/EnsembleBatchedPrecond.lean`).** Check that:
   - `EN.1` (`ensemble_geometric_mean_spectral_equiv`) and `EN.2b` (`monotone_return_period_sqrt_kappa`) explicitly distinguish general box condition number `≤ R` from monotone-endpoint / one-sided `≤ √R`.
   - `EN.3` (`arithmetic_mean_linear_degradation`) and `EN.5` (`dry_edge_zero_envelope_precond_blowup`, `dry_edge_non_envelope_coarse_blowup`) are genuine matrix-level hypothesis-free counterexamples.
   - `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`) covers symmetry, SDD M-matrix, SPD, exact coarse Laplacian column conservation `1ᵀ (Pᵀ T^(s) P) = 0ᵀ`, total storage conservation, and constant near-nullspace simultaneously across all `B` storms.
   - `EN.6` (`log_cluster_partition_bound`, `verifyEnsembleCert_sound`, `returnPeriod4_checker_verified`, `returnPeriod4_geom_beats_arith_bound`) connects the `G`-cluster log bound and sound computable `Rat` checker on a concrete 4-cell, 4-storm coupled watershed.
3. **Check epistemic boundaries (`manuscript.md` Sections 5–9 & 11; `CLAIM_MAP.md` Sections 3–5).** Confirm the following:
   - no unmeasured roofline number is presented as measured;
   - the measured Section 5.1–5.2 numbers are scoped to single linear systems;
   - the Section 6 full runs are presented as results of a different engine, not of the proposed design, and the Cummins2D onset case is labeled as sparse (0.8% wet);
   - volume balance is described as residual-bounded, never as exact, and stage differences are reported next to it (Section 7.3);
   - Section 8 concedes where explicit solvers are likely faster, and does not suggest agency acceptance of this engine;
   - cost ratios are never called speedups, and each headline ratio is split into throughput, price, and core packing (Section 6.9, Table 9d);
   - diffusion-wave ratios (3.1–5.0× on CPU) are kept apart from full shallow-water ratios (1.3–3.0×);
   - the unmeasured Wine overhead is stated wherever cloud Native ratios are summarized (Section 6.10);
   - the MIDG02 `L2` failure and the open GPU `Stage per Face` defect are stated next to the full shallow-water costs (Section 6.8);
   - results from unreleased revisions (`2031d805`, `f93ce415`, `c7142edf`, `40105d21`, `50a8e035`, `fb4e3862`) are labeled as such and never credited to `0.4.0-exp`;
   - the negative results (the failed `advise` blind test, the breach cases that do not run or miss `L2`, FP32 multigrid, stage extrapolation, CPU `E-MM-PCG` below the direct baseline, GPU at 292k cells below `2.5×`, no gain on non-monotone CPU ensembles) are stated as plainly as the positive ones.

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

1. **Tier A SLSA attestation:** Verify the GitHub Actions `verify-domain.yml` Tier A clean-room `bubblewrap --paranoid` run on this PR and on `main` after merge before upgrading the domain label from `HYPOTHESIS` to `KERNEL-VERIFIED (EXACT ARITHMETIC)` with a Tier A certificate.
2. **Independent cross-family adversarial review:** Commission a fresh-context review from a family independent of all builders or a human reviewer (lanes `R-A`–`R-F` + `R-0`) and record a schema-2 review receipt validated with `scripts/pre_pr_check.py --review-receipt <receipt.json> --min-receipt-schema 2`.
3. **Empirical kill-test completion:** Sections 5.1–5.2 report the first measured CPU and GPU linear-solve results. Section 5.3 adds a full-output prototype. Check the four scoped failures against Table 4.
   - CPU `E-MM-PCG`: **FAIL in the tested configuration** (4 threads, $G = 1$, single linear solves) against the per-storm direct baseline; the pre-registered 8-core, $G = 2$, full-run configuration is **NOT TESTED**;
   - GPU throughput **FAIL** at 0.59–1.12× against concurrent independent sessions.
   - Full-run VRAM **FAIL** on DMF_1 B8 (5,718 MiB and allocation failure).
   - Stage parity **FAIL** against independent sessions (up to 3.751 ft).

   Decide whether to hold external release until a public, reproducible suite with $G \ge 2$ clustering and stage parity is run. All four tested failures are logged in `registry/campaign_ledger.json` as `ensemble-batched-precond-kill-test`.
4. **Co-authorship, venue, and archival DOI:** Confirm final author list, target venue (default: self-published living technical report), and Zenodo archival DOI before removing the pre-submission draft banner.
5. **Acknowledgment:** The Acknowledgments section thanks a reviewer without naming them. Obtain that person's written permission before adding a name.
6. **Open technical items from Sections 6–9:** a Wine-against-Windows control on identical hardware, the GPU `Stage per Face` defect on dry outfalls, the 44 missing SWE-ELM reference-line datasets, a public release of the boundary-stage fix (`2031d805`), the lossless table layout (`f93ce415`), and the revisions behind Section 6.8, a full-output H100 batch, repeats of the single-run cloud points, and an independent blind test of `advise` v2.
7. **Model provenance:** Section 6.1 calls Cummins2D a public FEMA eBFE model on the author's identification. Check the plan file used here against the published copy, or keep the caveat.

---

## Honest Limits of This Draft

- All 12 theorems are `L1` exact-arithmetic proofs over `ℝ` and `Rat`; IEEE-754 floating-point rounding (`L4`), dynamic wet-union edge activation (`wLo = 0 < wHi`), and compiled-engine `L2` differential parity are outside `L1`.
- The measured results in Sections 5.1–5.2 are single-linear-system benchmarks:
  - CPU: synthetic grid systems;
  - GPU: two non-public captured systems, anonymized by cell count;
  - both ran development revisions of the engine, and their logs are not public, so they are not yet publicly reproducible;
  - neither is an end-to-end run or stage parity.
- The Section 6 full runs are mostly single runs on rented machines, at list prices, with the exceptions to "full output" listed in Section 6.1. No explicit solver was run for Section 8; Table 11a and the simulated-speed table are calculations.
- Every cloud Native run used Wine. Its overhead against Windows on the same hardware has not been measured.
- Every throughput (`storms/hr`), full-run VRAM footprint (`~3.4 GB`), arithmetic-intensity lift (`8×`), and 50-storm Atlas 14 wall-time estimate in Section 5.5 is still an unmeasured analytical Roofline projection (`PENDING-L2`).
- No rendered PDF (`manuscript.pdf`) is committed in this draft PR; PDF rendering and PyMuPDF raw-byte/URI audits will run only after human review and co-author sign-off.
