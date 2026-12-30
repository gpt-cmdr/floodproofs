# Claim map for multi-storm flood ensembles

[Manuscript](manuscript.md) · [Reproduction guide](REVIEW_GUIDE.md) · [File digests](SHA256SUMS.txt)

## Stage C evidence

The measurements compare `fast-unsteady` v0.7.0 (`e6fd5c8`) with native HEC-RAS 7.0.2 on quiet cloud instances. L2 denotes a finite differential test. Cost estimates scale measured wall time and include no inference about field accuracy. The [source index](data/sources.csv) identifies the four input manifests. File digests below and in `SHA256SUMS.txt` bind the public extracts.

| Claim | Manuscript lines | Result | Evidence | CSV files |
| :--- | :--- | :--- | :--- | :--- |
| `CPU` | `L27-L27`, `L162-L162` | The default CPU solver beat native in 23/24 settings at eight cores including `guad-dw-20m-nodeidx1` (22/23 without it) and 14/14 at one core (13/13 excluding Chippewa). | Measured | [single_storm](data/single_storm.csv) |
| `P19` | `L162-L162` | BaldEagle p19 (3,439 cells) was the only loss, 0.85× at eight requested cores versus 2.72× at one. The eight-core request used 4 threads. | Measured | [cpu](data/cpu.csv) · [single_storm](data/single_storm.csv) |
| `GPU` | `L164-L164` | A10 ran faster in 19/23 settings and passed stage in 20/23. A100 ran faster in 13/13 settings and passed stage in 10/13. | Measured | [mode1](data/mode1.csv) · [single_storm](data/single_storm.csv) |
| `DSS` | `L150-L150` | All 144/144 OCI CPU runs wrote HDF and DSS and exited 0. The Galveston trace spans 0.525 s of DSS activity in 159 s (0.33%). | Measured | [cpu](data/cpu.csv) · [dss](data/dss.csv) |
| `STOP` | `L156-L156` | Across 13 CPU pairs the default retry policy cost 5–21% more time. 100% of those default runs ended with zero unsettled steps. | Measured | [convergence](data/convergence.csv) · [cpu](data/cpu.csv) |
| `GRADE` | `L170-L170` | CPU stage passed in 69/75 graded runs (26 bitwise). Full L2 passed in 20/23 reports. | L2 | [cpu](data/cpu.csv) |
| `P01` | `L172-L172` | The unqualified 72 h breach missed stage by up to 5.56 ft. 9,560 cells exceeded tolerance after retries and 2,340 in follow mode. | L2 | [cpu](data/cpu.csv) |
| `PITS` | `L173-L173` | MIDG02 diffusion wave missed in 4 cells (faer, 3.01 ft) and 3 cells (mkl, 1.24 ft). | L2 | [cpu](data/cpu.csv) |
| `CN` | `L174-L174` | UPGU3 diffusion wave missed by up to 0.0121 ft on CPU. The Linux loss setting gave bitwise CPU stage equality but left an A10 maximum of 0.021362 ft. | L2 | [cpu](data/cpu.csv) · [mode1](data/mode1.csv) |
| `GUAD` | `L180-L180` | Unedited Guadalupe (5,365,818 cells) took 500.93 s on native, 147.72 s on CPU (3.39×) and 59.79 s on A10 (8.38×). The matched 16-core ratio was 4.09×. | Measured | [single_storm](data/single_storm.csv) · [guadalupe](data/guadalupe.csv) |
| `EDIT` | `L182-L182` | The edited A10 run took 63.60 s and used 19.4 GiB of host memory versus 55.6 GiB for native. Its maximum stage difference was 0.191833 ft. | Measured | [guadalupe](data/guadalupe.csv) · [mode1](data/mode1.csv) |
| `START` | `L182-L182` | Startup alone took 458 s of the edited native run's 884.92 s. A later C1 control took 882.51 s. | Measured | [native](data/native.csv) |
| `STAGES` | `L192-L199` | Plan / engine, Setup incl. ramp (s), Unsteady loop (s), Wall (s). Kalamazoo / CPU, 329.17 / 206.03 (1.60×), 16.82 / 12.01 (1.40×), 346.17 / 218.12 (1.59×). Kalamazoo / A100, 329.17 / 78.18 (4.21×), 16.82 / 2.35 (7.15×), 346.17 / 80.79 (4.28×). Guadalupe / CPU, 82.24 / 22.96 (3.58×), 410.64 / 120.11 (3.42×), 500.93 / 147.72 (3.39×). Guadalupe / A10, 82.24 / 11.23 (7.32×), 410.64 / 44.50 (9.23×), 500.93 / 59.79 (8.38×). Guadalupe edited / CPU, 458.07 / 22.97 (19.94×), 418.57 / 121.57 (3.44×), 884.92 / 149.54 (5.92×). Guadalupe edited / A10, 458.07 / 11.37 (40.29×), 418.57 / 46.88 (8.93×), 884.92 / 63.60 (13.91×). | Measured timings | [native](data/native.csv) · [cpu](data/cpu.csv) · [mode1](data/mode1.csv) · [guadalupe](data/guadalupe.csv) · [single_storm](data/single_storm.csv) |
| `RAMP` | `L201-L201` | Kalamazoo used a 6 h ramp (10,800 nominal 2 s intervals) before the 30 min window. The Mode 1 A100 session, including ramp-up, took 78.04 s. Its GPU counter records 10,799 steps outside the 900-step loop. Saved stages passed. | Measured timings | [native](data/native.csv) · [mode1](data/mode1.csv) · [mode2](data/mode2.csv) |
| `MC` | `L209-L209` | A10 completed 100/100 storms in 26,848.262 s of summed batch time. Peak device memory was 6,737 MiB (6.58 GiB). | Measured | [midg02_batches](data/midg02_batches.csv) · [midg02_storms](data/midg02_storms.csv) |
| `COST` | `L27-L27`, `L219-L219` | A10 cost USD 9.62 per 100 storms at 13.41 storms/h. Native projects to USD 33.29 from 4 storms. The 10-storm A100 check projects to USD 6.25 at 31.83 storms/h. | Includes projections | [midg02_native](data/midg02_native.csv) · [midg02_campaign](data/midg02_campaign.csv) |
| `RATIOS` | `L219-L219` | Native-to-GPU time and cost ratios were 12.13× and 3.46× for A10, 28.80× and 5.33× for A100. | Includes projections | [midg02_campaign](data/midg02_campaign.csv) |
| `KZ` | `L227-L227` | The 4 native Kalamazoo forks project to 4.9 h and USD 1.80 for 32 storms. | Includes projections | [kalamazoo32](data/kalamazoo32.csv) |
| `LTS` | `L233-L233` | All 7 complete Figure 6 plans requested `LtsLevels3` with zero warm-up and dry starts. C3 controls included Tulsa with 17 culvert barrels and Muncie with turbulent diffusion and `GlobalStepping`. | Run settings | [mode2](data/mode2.csv) |
| `BITS` | `L237-L237` | Mode 2b matched bit for bit in 16/16 CPU–GPU pairs (8 models at 1 and 8 threads) and 11/11 A10–A100 pairs. | L2 | [mode2_pairs](data/mode2_pairs.csv) |
| `FLOW` | `L239-L239` | At 507,853 cells, MIDG02 reached 466.7 million nominal cell-steps/s with flow forcing and 53.7 million with rain on A100. | Measured | [mode2](data/mode2.csv) |
| `AREAS` | `L241-L241` | The 10-area Guadalupe flow case reached 378.5 million nominal cell-steps/s on A100. Solve time was 16.83 s within 56.77 s end to end. That is 71.3× real time for the solve alone. Peak device memory was 2,892.4375 MiB (2.82 GiB). | Measured | [mode2](data/mode2.csv) · [mode2_areas](data/mode2_areas.csv) |
| `RT` | `L249-L257` | A100 plan, Cells, Window, Wall (s), Real time. Tuolumne, 25,462, 24 h, 80.19, 1,077×. Kalamazoo, 48,124, 30 min, 7.22, 249×. MIDG02 rain, 507,853, 36 min, 85.83, 25.2×. MIDG02 flow, 507,853, 36 min, 13.35, 162×. Galveston, 533,639, 6 min, 21.25, 16.9×. Cummins, 1,511,766, 10 min, 25.64, 23.4×. Guadalupe 10-area, 5,365,818, 20 min, 56.77, 21.1×. | Measured timings | [mode2](data/mode2.csv) |
| `CUMRAIN` | `L261-L261` | Cummins took 591.32 s on native and 25.64 s on A100 overall (23.1×). The native loop took 565.63 s and the explicit solve 14.27 s (39.6×). Uninfiltrated rain was 5.0× the native curve-number excess. | Measured timings | [native](data/native.csv) · [mode2](data/mode2.csv) · [single_storm](data/single_storm.csv) |
| `CUMM1` | `L261-L261` | On Cummins, Mode 1 A100 passed the stage test in 44.09 s (13.41× overall) and in 29.32 s (20.17×) with FP32 iterative refinement. | Measured timings | [single_storm](data/single_storm.csv) · [mode1](data/mode1.csv) |
| `MIDRAIN` | `L262-L262` | MIDG02 rain took 398.12 s on native and 85.83 s on A100 overall (4.64×). The native loop took 386.64 s and the explicit solve 81.68 s (4.73×). Uninfiltrated rain was 2.73× the native curve-number excess. | Measured timings | [native](data/native.csv) · [mode2](data/mode2.csv) · [single_storm](data/single_storm.csv) |
| `KZDRY` | `L264-L264` | Kalamazoo started dry in Mode 2b. Native initialized for 329.17 s including the ramp. Inflow during the window was 82.64 ac-ft on native and 1,111.2 ac-ft in Mode 2b. The 16.82 s loop and 6.70 s solve give a 2.51× timing ratio only. | Measured timings | [native](data/native.csv) · [mode2](data/mode2.csv) |
| `GAL` | `L264-L264` | Galveston used a 41,995 ac-ft native hotstart (38.11 s initialization, 118.81 s loop, 157.65 s wall). Mode 2b started dry (18.83 s solve, 21.25 s wall). | Measured timings | [native](data/native.csv) · [mode2](data/mode2.csv) |

## Protocol and scope

| Topic | Manuscript lines | Source and limit |
| :--- | :--- | :--- |
| Release, price and sampling | `L138-L144` | [Tagged source](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/README.md), [methods](data/README.md), [companion](https://github.com/gpt-cmdr/floodproofs-preprints/blob/08b6a678b01b203fc31e1a60338cf86ce6bdb448/papers/gpu-semi-implicit-2d-diffusion-wave/manuscript.md) and [SWE-ELM admission](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-2d/src/route/admission.rs). CPU and GPU builds differ. |
| Instruction scope | `L146-L150` | [Release notes](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/CHANGELOG.md) and [CI](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/.github/workflows/ci.yml). The plugin counts, loader failures and DSS controls come from unpublished archives. |
| Stopping and grades | `L152-L156` | [CPU runs](data/cpu.csv). Stage and full reports use different native output sets. Boundary-face details in Section 5.1 are archive-only. |
| Outlet controls | `L176-L186` | [Run detail](data/guadalupe.csv). The original and edited plans have separate references. |
| Stage timings | `L188-L201` | [Nonoverlapping CLI phase definitions](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-cli/src/timing.rs), [session including ramp](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-2d/src/phases.rs) and [timing conventions](data/README.md). Edited GPU timings failed the stage test. |
| Batch output, Table 1 | `L205-L223` | [Concurrent sessions](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-cli/src/ensemble.rs), [layout test](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/docs/gpu-dw-vram.md), [classifier](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-bundle/src/hdf.rs), [unconditional DSS omission](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-cli/src/dss_out.rs) and [campaign](data/midg02_campaign.csv). |
| Explicit timing | `L229-L264` | [Mode 2b scope, wet cells, three rings and Muncie](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/docs/ras2025-explicit.md), [four-level limit and kernels](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-gpu-dw-cuda/cuda/ras2025_lts.cu), [global counter](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-swe-mode2/src/ras2025/run.rs) and [area records](data/mode2_areas.csv). Nominal cell-steps/s sums mesh cells × accepted global steps per area, including warm-up, divided by solve seconds. Local substeps are excluded. No hydraulic grade or official Windows comparison. |
| Prototype, limits | `L35-L35`, `L266-L276` | [Historical verdicts](../../registry/campaign_ledger.json), [compiled prototype](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-gpu-dw-cuda/cuda/build_plugin.sh) and [envelope helper](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-gpu-dw-cuda/src/ensemble.rs) (Section 3.3). The released batch runs independent sessions. |

## Exact-arithmetic claims

The ensemble pack carries `HYPOTHESIS` in its [domain README](../../domains/ensemble_batched_precond/README.md) and has local replay evidence. The [campaign ledger](../../registry/campaign_ledger.json) records the prototype experiment. There is no separate registry item or certificate for this pack. The Lean statements neither establish measured speedups nor certify the code. The [frozen manifest](../../domains/ensemble_batched_precond/spec/SHA256SUMS.txt) fixes the definitions and challenge.

Frozen SHA-256 anchors in `domains/ensemble_batched_precond/spec/SHA256SUMS.txt`:
- `Challenge/EnsembleBatchedPrecond.lean`: `6ad3385bdad0f2e74d7cf25610b88f6d0dc79970292ca30ad91a06d29a340bd7`
- `FloodLeanEnsembleBatchedPrecond/Spec/Common.lean`: `c7ac7b2fc9275e438de3ca55c0444ec3410b55f7fee430013a6c046eb437a9b5`
- `FloodLeanEnsembleBatchedPrecond/Spec/EnsembleBatchedPrecond.lean`: `59d1f5f481d8d1cb54eb25df1a6b8347d58d9bc403b06f4c9a7366add1ee4a37`
- `comparator.json`: `504ac6c6f935acbaff2fae59c478fac2326504881b2e6ecc548caa08985dba88`
- `spec/headline.txt`: `0ec60d92ac9dc0058369eacddaeef1c7fb5208327199808a45d1d70e99c10576`

| Claim ID | Manuscript Lines | Theorem ID & Frozen Lean Declaration | Claim Level | Backing Artifact & Challenge Line | Manuscript Anchor |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `C-EN1` | `L70-L82` | `EN.1a` `ensemble_geometric_mean_spectral_equiv` (`EnsembleBoxValid` + `ensembleBoxValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:19` (`6ad3385b...`) | [§3.1](manuscript.md#31-geometric-mean-uniform-spectral-equivalence-en1) |
| `C-EN2A` | `L87-L92` | `EN.2a` `geometric_mean_unique_minimax` (`PositiveRangeValid` + `positiveRangeValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:39` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN2B` | `L93-L97` | `EN.2b` `monotone_return_period_sqrt_kappa` (`MonotoneEndpointsValid` + `monotoneEndpointsValid_witness`, endpoints only. The one-sided extension is outside Lean.) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:51` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3A` | `L101-L102` | `EN.3a` `arithmetic_mean_linear_degradation` (test-vector ratios, `∀ R > 1`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:72` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3B` | `L101-L102` | `EN.3b` `arithmetic_mean_suboptimal_witness_R100` (two coordinate vectors, `50.5` vs `10` at `R = 100`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:89` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN4` | `L111-L116` | `EN.4` `shared_boolean_P_m_matrix_and_mass_conservation` (`SharedHierarchyValid` + `sharedHierarchyValid_witness`, any surjective grouping) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:111` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5A` | `L119-L119` | `EN.5a` `dry_edge_zero_envelope_precond_blowup` (`1 + 2W`; `2,000,001` at `W = 10^6`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:130` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5B` | `L120-L126` | `EN.5b` `dry_edge_non_envelope_coarse_blowup` (counterexample: for one aggregation that splits the wet edge, two-grid error `≥ W / 4`, vs `0` when the edge stays inside a group; not a proof that every non-envelope template fails) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:148` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN6A` | `L103-L105`, `L132-L133` | `EN.6a` `log_cluster_partition_bound` (`LogClusterValid` + `logClusterValid_witness`, `R^(1/(2G))`; scalar range only, not a partition of arbitrary storm matrices) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:169` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6B` | `L134-L134` | `EN.6b` `verifyEnsembleCert_sound` (`RatEnsembleCertValid` + `ratEnsembleCertValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:189` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6C` | `L134-L134` | `EN.6c` `returnPeriod4_checker_verified` (`norm_num` evaluation on `mkReturnPeriodEnsemble`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:208` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6D` | `L134-L134` | `EN.6d` `returnPeriod4_geom_beats_arith_bound` (geometric endpoint bound `κ ≤ 10` and arithmetic ratio `50.5` at `e₀, e₃`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:216` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |

## Data fingerprints

| File | SHA-256 |
| :--- | :--- |
| [convergence.csv](data/convergence.csv) | `8385d515d4d964693d61e933842a06ea8eb3047a13e37a86f534ae6b187618e0` |
| [cpu.csv](data/cpu.csv) | `2595f0b7a906544ba7bf89cf0a932bcbb528378d4c972c2ea9ce71751cc4bdc7` |
| [dss.csv](data/dss.csv) | `7f096f2c701e1b721e20c0c0d27b6c6cebf6671e7bd2426111ec9eea338ee6d1` |
| [guadalupe.csv](data/guadalupe.csv) | `9c4429697bcd5b073b73ac45801402b3a105c8d92bd20b28e3b0055de3714c8b` |
| [kalamazoo32.csv](data/kalamazoo32.csv) | `c091bfe82cc8b36b486e5ef3bdb15b70d23c268e9113bfee97fa224064f738c6` |
| [midg02_batches.csv](data/midg02_batches.csv) | `75f21819fb91260aacb17c2fff118a7f12cb727312a53981a7f021caf3f6e102` |
| [midg02_campaign.csv](data/midg02_campaign.csv) | `f0d13d89eac036b42949b6cc9871aea6a49bde2a3cdae61eeca0b9cca2d3dbcd` |
| [midg02_native.csv](data/midg02_native.csv) | `cc733dfa2d1150f01394346df2c3a842723f1a367d9ba13666a1e817b75ba599` |
| [midg02_storms.csv](data/midg02_storms.csv) | `a23b53fb9d12bc2514834e9a87de1518916d76b115dbce3aff65f7a1912ce630` |
| [mode1.csv](data/mode1.csv) | `bcf5b5eda2f9d64e17840828f6b7d3a82b5b87bfbea1bc775b9eab1d7b9c41cd` |
| [mode2.csv](data/mode2.csv) | `cca674676efa9e649ab4cd2bfee75854f2c3c0602acd420d57f7263073e07324` |
| [mode2_areas.csv](data/mode2_areas.csv) | `320db502373fef14dc8e7fcc757dd1b62b77616a7b192f1f9cb79238697040e1` |
| [mode2_pairs.csv](data/mode2_pairs.csv) | `2033692d83e9b6d55c8e2e8e1febc814f88911647b21edaf743b3848a0636b5e` |
| [native.csv](data/native.csv) | `995cd48986ec4797fe5b61322abb31e68556865e9f289c1a1ffff405151fecf7` |
| [single_storm.csv](data/single_storm.csv) | `22c8215a48ea4272db7b94e4eaf05afdd4dc1641e55a0332b299425666d72be5` |
| [sources.csv](data/sources.csv) | `4ecdfd062d082ad4a525e5440449132a9351e97cbafb0600e07a22df3de73912` |
