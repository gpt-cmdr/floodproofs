# Stage C benchmark data

These extracts accompany the [draft](../manuscript.md). The timing population consists of quiet OCI VM.Standard.E5.Flex runs of native HEC-RAS 7.0.2 and `fast-unsteady` v0.7.0, plus quiet Lambda A10 and A100 SXM4 runs of that release. Each machine ran a single solve or batch at a time. No earlier engine timings enter the extracts. All dates below are UTC.

## Provenance

| Source | Measurement | Scope |
| :--- | :--- | :--- |
| Native, 2026-12-28/29 | OCI EPYC 9J14 | Flagships, DSS controls, storm samples |
| C1, 2026-12-30 | OCI CPU | Published Linux CLI, default and forced solver runs, stopping policy and grades |
| C2, 2026-12-30 | Lambda Mode 1 | Release tag built with `--locked --release --features release,gpu-amg` and device-specific CUDA plugins |
| C3, 2026-12-30 | Lambda Mode 2b | Published Linux CLI and `ras2025-explicit` plugin, default graphs off |

[Release source](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/tree/e6fd5c8aa7b6b4181ac049bff0941779f5e54db2) · Linux archive SHA-256 `e10f1ff09f86c00b6af5381e018ec95f734d60f8516bd943723688ffdd37ed3a` · native executable SHA-256 `7ff8ae6c02a7df733f8943e9e80849b83042bf5c4e30d79e178e12617dd678b6`.

[sources.csv](sources.csv) pins each original SHA-256 manifest and counts the files read by [stage_c.py](../stage_c.py). The original logs, full model files and solver outputs are outside this repository. The [public manifest](../SHA256SUMS.txt) hashes the extracts with LF line endings. See the [review guide](../REVIEW_GUIDE.md) for both verification modes.

## Files and denominators

| CSV | Row definition |
| :--- | :--- |
| [native](native.csv) | Native process. Excludes subwindows inside longer runs. Tags starting `native-` identify the C1 outlet controls. Only the 16-core control supplies a missing baseline. |
| [cpu](cpu.csv) | One C1 run. `cores` is requested, `threads` reported. The shipped DW default comes from the faer row and SWE from the default Jacobi-PCG row. Follow and Linux-loss controls remain separate. |
| [single_storm](single_storm.csv) | One case and core count. Native and CPU are means of all included repeats. GPU timings appear once per case against the eight-core baseline. An edited-input CPU ratio is retained for audit only. The GPU headline ratio for that edit stays blank. Section 5.3 computes a separate diagnostic ratio and flags the stage failure. |
| [convergence](convergence.csv) | First converged and follow runs paired by case and solver on eight cores. `exact` means `--follow-ras-exactly`. |
| [mode1](mode1.csv) | One GPU campaign process including automatic host routing, policy controls, FP32 iterative refinement and selective refresh. Only `group=corpus` enters the primary comparison. Common controls appear once. |
| [guadalupe](guadalupe.csv) | Individual process timings for the original and `nodeidx1` inputs. Includes alternate CPU solvers and native controls. Figure 4 uses the eight-core default and baseline, plus each GPU's default. |
| [dss](dss.csv) | Timestamp span of the Galveston system-call trace and the interval between first and last DSS file activity. |
| [midg02_native](midg02_native.csv) | Four native Monte Carlo observations. Each window spans 30 simulated hours. |
| [midg02_storms](midg02_storms.csv) | One A10 member, with finite-stage check and exit warning. No timing is summed per member. |
| [midg02_batches](midg02_batches.csv) | One process per batch. A100 repeats the first ten A10 members. Each member omitted DSS, warning 4. |
| [midg02_campaign](midg02_campaign.csv) | Time, rate and cost by platform. Native and A100 totals are projected. Only A10 covered all 100 members. |
| [kalamazoo32](kalamazoo32.csv) | Four native six-hour forks sampled from 32. No full-set release timing is available. |
| [mode2](mode2.csv) | Selected C3 processes including small controls, CPU runs and refusals. `8base` is a separate shortened window. A refusal has no solve rate or device-memory measurement. |
| [mode2_areas](mode2_areas.csv) | Nominal step counts and water balance by independent area of the Guadalupe flow case. |
| [mode2_pairs](mode2_pairs.csv) | One numerical payload comparison. The separate whole-file hash can include different device labels. |

## Interpreting the records

Case keys encode the plan, equation, nominal step and duration. The prefixes `be`, `chip`, `cum`, `egb`, `gal`, `guad`, `kz`, `mid`, `mun`, `tuo`, `upgu3` and `wa2` refer to BaldEagle, Chippewa, Cummins, EastGalvBay, Galveston, Guadalupe, Kalamazoo, MIDG02, Muncie, Tuolumne, UPGU3 and WA2. The Guadalupe composite keeps the original models hydraulically disconnected. The publication of model identifiers does not include the prepared inputs.

A blank indicates an unavailable, inapplicable or withheld comparison. Time is in seconds unless marked hours. Stage differences are in feet. Host resident memory and device usage are distinct. Divide MiB by 1,024 for GiB. C3 samples device-wide usage including the idle baseline. The formulas below distinguish process wall time, measured phases and simulated duration.

### Input provenance

Public third-party models (Bucket A) are never re-hosted; they are downloaded directly from their official public portals (using `RasExamples.extract_project` for USACE 6.x examples, the HEC-RAS 2025 `globalmanifest.json` S3 portal for 2025 examples, `doi:10.5066/P13CPA5B` for USGS Kalamazoo, and the FEMA Region 6 eBFE public S3 URLs / `RasEbfeModels` helpers listed below) and then verified or merged deterministically via [`benchmarks/reproduce_corpus.py`](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/main/benchmarks/reproduce_corpus.py) (also archived at `scripts/reproduce_corpus.py` inside `reproducibility_companion.tar.gz` in [doi:10.5281/zenodo.25829787](https://doi.org/10.5281/zenodo.25829787)) and `ras-commander` [`examples/702_fast_unsteady_benchmark_corpus.ipynb`](https://github.com/gpt-cmdr/ras-commander/pull/1141). The sole Bucket B deposit — `Cummins2D` (`1,511,766` cells, built in-house from 100% public U.S. federal/state datasets because official FEMA HUC8 `12090301` is 1D-only) — is archived at Zenodo ([doi:10.5281/zenodo.25829787](https://doi.org/10.5281/zenodo.25829787), CC-BY-4.0) alongside `ras-commander` [`examples/241_greenfield_2d_model_builder.ipynb`](https://github.com/gpt-cmdr/ras-commander/pull/1141).

| Models | Publisher and public reference | License and redistribution |
| :--- | :--- | :--- |
| BaldEagle (`p01`, `p06`, `p19`) and Chippewa (`p02`) | USACE Hydrologic Engineering Center [HEC-RAS 6.x examples](https://www.hec.usace.army.mil/software/hec-ras/download.aspx) (`RasExamples.extract_project`) | US Government Public Domain (Bucket A — download & scripted rebuild) |
| Iao, Escondida, Muncie 2025, Tulsa Culverts, Berryessa and Tuolumne River | USACE Hydrologic Engineering Center [HEC-RAS 2025 public manifest](https://s3.hecdev.net/ras-public-examples/globalmanifest.json) and [v0.7.0 example notes](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/docs/ras2025-explicit.md) | US Government Public Domain (Bucket A — download from S3 manifest & scripted backport/migration) |
| Kalamazoo (`p44`, `p52`, 32 warm-up forks) | USGS ScienceBase [doi:10.5066/P13CPA5B](https://doi.org/10.5066/P13CPA5B) (Roland et al., 2025) | CC0 1.0 Public Domain (Bucket A — download from ScienceBase & deterministic seed-`20261226` forks) |
| Amite WA2 (`08070202`), UPGU1–4 (`12100201`), MIDG01–06 (`12100202`, 291-storm campaign), Galveston (`12040204`), EastGalvBay (`12040202`) and DMF_1 (`12050004`) | FEMA Region 6 eBFE public S3 deliveries (`08070202_Amite/Models/Input.zip` + `Output/WA2.zip`, `12100201_UpperGuadalupe`, `12100202_MiddleGuadalupe`, `12040204_WestGalvestonBay`, `12040202_EastGalvestonBay`, `12050004_DoubleMountainForkBrazos`) via `RasEbfeModels` | US Government Public Domain (Bucket A — download from FEMA S3 & scripted rebuild; zero third-party DOI re-upload) |
| Guadalupe 5.37M composite (`UPGU1–4` + `MIDG01–06`) | Deterministic merge on the `335 × 167` 30-arcsec union rain grid via `benchmarks/reproduce_corpus.py merge-guadalupe` (`Node Index = 1` default keeping all 152 Normal Depth lines active; `--legacy-node-index-bug` opt-in solely to reproduce the legacy `v0.6.0` hash `e7c2d1b9...`) | Derived from US Government Public Domain FEMA Region 6 eBFE inputs (Bucket A) |
| Cummins2D (`1,511,766` cells, HUC8 `12090301`) | CLB Engineering Corporation greenfield 2D model built from 100% public inputs (USGS 3DEP / TxGIO 1 m DEM in EPSG:6578, TauDEM breaklines, NLCD 2021, USDA SSURGO composite CN, NOAA Atlas 14, adjacent FEMA eBFE Austin–Travis Lakes A10 face transfers; official FEMA `12090301` is 1D-only). Documented in `ras-commander` [`examples/241_greenfield_2d_model_builder.ipynb`](https://github.com/gpt-cmdr/ras-commander/pull/1141) and archived at Zenodo [doi:10.5281/zenodo.25829787](https://doi.org/10.5281/zenodo.25829787). | CC-BY-4.0 (Bucket B — development/benchmarking model, not an official FEMA eBFE deliverable) |

### Stage timings

For each input we divide the mean native time by the mean engine time for the same phase. Use the eight-core `single_storm` membership rules, with `group=corpus` on the named GPU. For native runs `init_s` ends at entry to unsteady computations and `time_loop_s` times that loop. The C1 controls have no such phase breakdown. For CPU and Mode 1, `setup_s` sums [nonoverlapping receipt fields](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-cli/src/timing.rs) for startup, bundle open, admission, geometry read, model build and session. The [session](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-2d/src/phases.rs) includes solver setup, initial conditions and ramp-up. `loop_s` is the unsteady loop. HDF input and output, DSS 7 where written, teardown and other overhead remain in `wall_s`. Setup plus loop alone cannot recover wall time. Never substitute `gpu_solve_s` for elapsed loop time.

For the four eight-core SWE-ELM comparisons, `native.csv` gives duration from step size and count, ramp intervals from the first progress fraction checked against the negative simulation clock, and starting volume, boundary inflow and precipitation excess from volume accounting (acre-feet). No negative clock or 2D initial-conditions ramp occurs on the two rain benchmarks. Kalamazoo has 10,800 nominal ramp intervals. The Mode 1 A100 device counter reports 11,699 SWE steps including 900 in the loop. The 10,799 difference is a device count, with no claim that each nominal ramp interval produced a device step. The 78.04 s session sits inside 78.18 s of setup.

### Mode 2b timing and controls

For each area multiply **all mesh cells** by **accepted global steps** including warm-up. Sum these products to get `cell_steps`. Divide by `solve_s` and one million for `m_cell_steps_s`, a nominal rate. [Global steps](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-swe-mode2/src/ras2025/run.rs) omit local substeps and retries. [Without rain](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/docs/ras2025-explicit.md) only wet cells and three halo rings are active, while plans with rain compute every cell. Nominal rates therefore cannot be read as counts of physical updates. Real-time factors divide `duration_s` by `total_wall_s` unless explicitly labelled solve-only.

C3 used the `ras2025` plugin. The C2 build audit also lists separate `mode2` and `mode2_lts` plugins. They are not evidence of C3 activation. The [GPU source](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-gpu-dw-cuda/cuda/ras2025_lts.cu) implements up to four coupled levels. The importer links the prepared HDF attributes to `source_sha256` and publishes `time_stepping`, `barrels` and `diffusion`. `LtsLevels3` is a requested setting. The receipts count accepted global steps and volumes, with no per-level update counts in this extract. The abbreviated `8base` file has a separate hash and no inferred settings. A refusal retains plan settings only.

Tulsa includes 17 culvert barrels. The [Muncie stage-boundary example](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/docs/ras2025-explicit.md#L331) uses diffusion and `GlobalStepping`. The input settings and successful runs do not measure individual feature costs or flows through each barrel. MIDG02 rain, Cummins and Galveston have positive `rain_ft3`. MIDG02 flow and the ten independent Guadalupe areas have zero rain. Divide cubic feet by 43,560 for acre-feet. The cross-physics rainfall ratios divide this uninfiltrated volume by native `excess_acft`. The synthetic flow-only MIDG02 input has no native rain comparison.

The Tuolumne HDF window and recorded run span 86,400 s. The earlier corpus manifest lists 43,200 s for the same input hash (`manifest_s`). We use the executed window. Ratios use unrounded timings. For the cross-physics notes only, solve seconds are first displayed to milliseconds and rounded half up to hundredths (81.67460645 → 81.675 → 81.68 and 18.824857145 → 18.825 → 18.83). Other displayed times round directly from the records.

### Grades and costs

The compact OCI stage test and full Lambda reference test use different native files. Blank grades denote no comparison. A reported `not graded` remains in the full report denominator. The C1 count includes a separately graded one-core repeat. The A10 and A100 Mode 1 tests use the stage comparator. Read the CPU accuracy tier separately from these measured agreements.

For each campaign platform divide summed process seconds by observed storm count, multiply by 100 and divide by 3,600. Multiply by the hourly rate for USD per 100 storms. The native campaign rate is USD 0.368/h for eight OCPUs. The larger allocation for C1 eight-core measurements and native Guadalupe cost USD 0.736/h. The Lambda rates are USD 1.29/h and USD 1.99/h. None of these estimates includes idle time, provisioning or storage.

To reproduce C2, ratios use the reported native estimate rounded to one decimal hour and costs rounded to cents. For the A100 check, using unrounded observations instead yields 28.79× for time and 5.32× for cost. Neither precision choice resolves the larger sampling uncertainty or the difference in output coverage.
