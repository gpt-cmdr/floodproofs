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
| [single_storm](single_storm.csv) | One case and core count. Native and CPU are means of all included repeats. GPU timings appear once per case against the eight-core baseline. An edited-input CPU ratio is retained for audit only. The GPU ratio for that edit is withheld. |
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
| [mode2_areas](mode2_areas.csv) | Work and water balance by independent area of the Guadalupe flow case. |
| [mode2_pairs](mode2_pairs.csv) | One numerical payload comparison. The separate whole-file hash can include different device labels. |

## Interpreting the records

Case keys encode the plan, equation, nominal step and duration. The prefixes `be`, `chip`, `cum`, `egb`, `gal`, `guad`, `kz`, `mid`, `mun`, `tuo`, `upgu3` and `wa2` refer to BaldEagle, Chippewa, Cummins, EastGalvBay, Galveston, Guadalupe, Kalamazoo, MIDG02, Muncie, Tuolumne, UPGU3 and WA2. The Guadalupe composite keeps the original models hydraulically disconnected. The publication of model identifiers does not include the prepared inputs.

A blank indicates an unavailable, inapplicable or withheld comparison. Time is in seconds unless marked hours. Stage differences are in feet. Host resident memory and device usage are distinct. Divide MiB by 1,024 for GiB. C3 samples device-wide usage including the idle baseline. For a single area, multiply cell count by accepted steps including warm-up. For multiple areas sum these products. Divide by solve seconds and one million for `m_cell_steps_s`.

The compact OCI stage test and full Lambda reference test use different native files. Blank grades denote no comparison. A reported `not graded` remains in the full report denominator. The C1 count includes a separately graded one-core repeat. The A10 and A100 Mode 1 tests use the stage comparator. Read the CPU accuracy tier separately from these measured agreements.

For each campaign platform divide summed process seconds by observed storm count, multiply by 100 and divide by 3,600. Multiply by the hourly rate for USD per 100 storms. The native campaign rate is USD 0.368/h for eight OCPUs. The larger allocation for C1 eight-core measurements and native Guadalupe cost USD 0.736/h. The Lambda rates are USD 1.29/h and USD 1.99/h. None of these estimates includes idle time, provisioning or storage.

To reproduce C2, ratios use the reported native estimate rounded to one decimal hour and costs rounded to cents. For the A100 check, using unrounded observations instead yields 28.79× for time and 5.32× for cost. Neither precision choice resolves the larger sampling uncertainty or the difference in output coverage.
