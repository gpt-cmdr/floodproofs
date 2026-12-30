# Reviewing the Stage C draft

Start with the [manuscript](manuscript.md), [claim map](CLAIM_MAP.md) and [data dictionary](data/README.md). [SHA256SUMS.txt](SHA256SUMS.txt) pins the public review files. The [AI disclosure](AI_DISCLOSURE.md) records assistance and the outstanding independent review.

## Reproduce the public checks

Run from the repository root with Python 3.12 or newer. The figure and numerical checks use the standard library.

```sh
python papers/multi_storm_ensemble_batched_engine/verify_numbers.py
python scripts/check_claim_map.py papers/multi_storm_ensemble_batched_engine
python scripts/pre_pr_check.py --paper papers/multi_storm_ensemble_batched_engine
python site/build_site.py
python site/verify_site.py
pytest tests/test_site_build.py
```

The verifier recomputes means, paired overheads, campaign costs, nominal cell-step rates, per-phase ratios and real-time factors. It checks each result sentence at the manuscript lines recorded in the map, checks the ledger, protocol boundaries and all three tables, then regenerates all six SVGs in a temporary directory. To redraw in place, run `python papers/multi_storm_ensemble_batched_engine/figures/make_figures.py`. All text digests use LF endings.

## Check against the original records

A reviewer with a copy of the four archives can append `--sources NATIVE C1 C2 C3` to the numerical command, replacing each argument with its directory. Supply the native OCI corpus, OCI CPU track, Lambda Mode 1 track and Lambda Mode 2b track in that order. Each directory needs its original `SHA256SUMS`, summary and referenced files. This mode is read-only and never launches a solve.

[The importer](stage_c.py) checks the files it reads against their manifests and rebuilds every public CSV row in memory. The archive manifest hashes are pinned in [sources.csv](data/sources.csv). The check includes the original process JSON, compact and full grades, warning sidecars, plugin audits and explicit payload records. It compares saved dataset digests, numeric attributes and receipt counters across devices. It cannot recreate absent HDF files or independently reproduce the hydraulic experiments.

## Decisions before wider distribution

- Check the human review of the original records and confirm input provenance, including the WA2 source and the prepared public-model variants. Decide which inputs and raw records can be published.
- Keep the native and A100 storm totals labelled as projections. Decide whether identical ensemble DSS output is needed for a matched production comparison.
- Review the breach, pit cells, inactive boundary faces and corrected outlets before using a timing to select a solver. The Linux loss switch fixed the tested CPU case only.
- Treat the explicit timings as cross-physics context only. No official Windows GPU comparison or hydraulic grade accompanies these large windows.
- Review the [frozen Lean statements](../../domains/ensemble_batched_precond/spec/SHA256SUMS.txt) independently of the measurements. Local replay status carries no Tier A attestation for this pack.
- Obtain independent scientific review and author approval before venue submission or archival release. The unannounced living preprint is already on GitHub for technical review. Withhold reviewer names, affiliations and private comments pending written permission.
