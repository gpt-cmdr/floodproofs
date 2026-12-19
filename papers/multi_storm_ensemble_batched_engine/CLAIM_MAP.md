# Claim Map: Multi-Storm Ensemble Batched Preconditioning and Shared-Hierarchy Coarsening (`papers/multi_storm_ensemble_batched_engine`)

Binds every theorem claim, algebraic derivation, and analytical roofline projection in [`manuscript.md`](./manuscript.md) to its exact line range, heading anchor, claim-ladder rung (`L1–L4`), and backing artifact SHA-256 inside `gpt-cmdr/floodproofs`.

**Verification status and label:**
- `L1` exact-arithmetic Lean `v4.36.0` proofs in `domains/ensemble_batched_precond` passed local Slurm 6-checker `GATE_PARANOID=1` replay (`FORMAL_TREE_SHA256 = 71ffb77d25521bbb8816876d3857ec6b9561c92bec45ed6674bfad3423f599ae`, `COMPARATOR_THEOREMS_SHA256 = 9fe3c4ddd73ccb5016308018193634b4cd6fd3a411ce36124a245bf563968ba4`, `0 sorry`, 3-axiom standard allowlist, 238 audited declarations, 6 non-vacuity witnesses). Public tier remains `HYPOTHESIS` until GitHub Actions `verify-domain.yml` completes Tier A `bubblewrap --paranoid` + SLSA attestation on `main`.
- **Hard separation of evidence:**
  - Sections 5.1–5.3 of the manuscript report **measured** compiled-kernel single-linear-system benchmarks (Section 4 of this map). They are tagged `MEASURED (linear-solve; not end-to-end; not publicly reproducible until engine release)`.
  - Every full-run throughput (`storms/hr`), full-run VRAM footprint, arithmetic-intensity lift, and study wall-time number in Section 5.5 remains tagged **`Analytical Roofline Projection (unmeasured; PENDING-L2)`** (Section 3 of this map).
  - Lean 4 proves neither kind.
- Nothing in this package constitutes compiled-code parity (`L2`), floating-point verification (`L4`), physical field validation, a Professional Engineer seal, or regulatory approval (ASME VVUQ 1-2022; Oberkampf & Roy, 2010; NASA-STD-7009B).

---

## 1. Lean `v4.36.0` Exact-Arithmetic Claims (`domains/ensemble_batched_precond`, `L1`)

Frozen SHA-256 anchors in `domains/ensemble_batched_precond/spec/SHA256SUMS.txt`:
- `Challenge/EnsembleBatchedPrecond.lean`: `6ad3385bdad0f2e74d7cf25610b88f6d0dc79970292ca30ad91a06d29a340bd7`
- `FloodLeanEnsembleBatchedPrecond/Spec/Common.lean`: `c7ac7b2fc9275e438de3ca55c0444ec3410b55f7fee430013a6c046eb437a9b5`
- `FloodLeanEnsembleBatchedPrecond/Spec/EnsembleBatchedPrecond.lean`: `59d1f5f481d8d1cb54eb25df1a6b8347d58d9bc403b06f4c9a7366add1ee4a37`
- `comparator.json`: `504ac6c6f935acbaff2fae59c478fac2326504881b2e6ecc548caa08985dba88`
- `spec/headline.txt`: `0ec60d92ac9dc0058369eacddaeef1c7fb5208327199808a45d1d70e99c10576`

| Claim ID | Manuscript Lines | Theorem ID & Frozen Lean Declaration | Claim Level | Backing Artifact & Challenge Line | Manuscript Anchor |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `C-EN1` | `L75-L96` | `EN.1a` `ensemble_geometric_mean_spectral_equiv` (`EnsembleBoxValid` + `ensembleBoxValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:19` (`6ad3385b...`) | [§3.1](manuscript.md#31-geometric-mean-uniform-spectral-equivalence-en1) |
| `C-EN2A` | `L102-L106` | `EN.2a` `geometric_mean_unique_minimax` (`PositiveRangeValid` + `positiveRangeValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:39` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN2B` | `L108-L114` | `EN.2b` `monotone_return_period_sqrt_kappa` (`MonotoneEndpointsValid` + `monotoneEndpointsValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:51` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3A` | `L116-L116` | `EN.3a` `arithmetic_mean_linear_degradation` (hypothesis-free, `∀ R > 1`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:72` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3B` | `L116-L120` | `EN.3b` `arithmetic_mean_suboptimal_witness_R100` (`50.5` vs `10` at `R = 100`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:89` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN4` | `L124-L131` | `EN.4` `shared_boolean_P_m_matrix_and_mass_conservation` (`SharedHierarchyValid` + `sharedHierarchyValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:111` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5A` | `L133-L134` | `EN.5a` `dry_edge_zero_envelope_precond_blowup` (`1 + 2W`; `2,000,001` at `W = 10^6`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:130` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5B` | `L135-L139` | `EN.5b` `dry_edge_non_envelope_coarse_blowup` (two-grid error `≥ W / 4` vs `0` for max-envelope) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:148` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN6A` | `L143-L145` | `EN.6a` `log_cluster_partition_bound` (`LogClusterValid` + `logClusterValid_witness`, `R^(1/(2G))`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:169` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6B` | `L147-L147` | `EN.6b` `verifyEnsembleCert_sound` (`RatEnsembleCertValid` + `ratEnsembleCertValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:189` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6C` | `L147-L147` | `EN.6c` `returnPeriod4_checker_verified` (`norm_num` evaluation on `mkReturnPeriodEnsemble`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:208` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6D` | `L147-L147` | `EN.6d` `returnPeriod4_geom_beats_arith_bound` (4-cell, 4-storm coupled watershed: `κ ≤ 10` vs `50.5`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:216` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |

---

## 2. Verification Provenance and Scope-Boundary Claims

| Claim ID | Manuscript Lines | Claim Summary | Status | Backing Artifact | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-VER-01` | `L289-L314` | Local Slurm `GATE_PARANOID=1` replay (`GATE_SH_VERSION=3`): 12 frozen theorems, 6 non-vacuity witnesses, 238 audited declarations, 0 failures, 5 replayed modules, all 6 checkers passing (`FORMAL_TREE_SHA256 = 71ffb77d...`, `COMPARATOR_THEOREMS_SHA256 = 9fe3c4dd...`). Tier A SLSA attestation pending CI on PR/main. | Local Paranoid Replay (`HYPOTHESIS`) | `domains/ensemble_batched_precond/spec/SHA256SUMS.txt` + `comparator.json` (`504ac6c6...`) | [§6](manuscript.md#6-lean-v4360-verification-architecture-and-artifact-provenance) |
| `C-VER-02` | `L317-L330` | Explicit "What Lean Does NOT Prove" boundary: omits IEEE-754 rounding (`L4`), dynamic wet/dry edge activation when `wLo = 0 < wHi`, intermediate non-uniform storms exceeding `√R` up to `R`, multi-step PCG/AMG iteration counts, the measured Section 5.1–5.3 linear-solve numbers, hardware throughput projections, compiled-engine `L2` parity, and physical validation / P.E. seal. | Scope Statement | `domains/ensemble_batched_precond/README.md` + `Spec/*.lean` Abstraction Ledgers | [§7](manuscript.md#7-what-lean-does-not-prove) |

---

## 3. Proposed Systems Architecture and Analytical Roofline Projections (Unmeasured; `PENDING-L2`)

**Every row below is an analytical design or Roofline projection, NOT proved by Lean 4.** Where a measured result in Section 4 of this map now bears on a row, the row says so and points to the measured claim. The projection itself stays unmeasured.

| Claim ID | Manuscript Lines | Projection / Design Claim | Evidence Status | Falsification Kill-Test | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-ARCH-01` | `L155-L159` | Shared-geometry `AoSoA-32×B` state layout (`z[cell][0..7]`) broadcasts static mesh/HTAB reads across $B = 8$ lanes and projects $\approx 3.4\text{ GB}$ GPU VRAM for 8 simultaneous 980k-cell storms (vs $\approx 14.4\text{ GB}$ duplicated). | **Analytical Roofline Projection (unmeasured; `PENDING-L2`)** | Kill-test full-run VRAM criterion: **NOT TESTED**. Separate observation: the linear solver alone uses 1,409 MiB for 8 storms at 980k cells (`C-MEAS-GPU-01`). The `AoSoA-32×B` assembly layout itself is unbuilt. | [§4.1](manuscript.md#41-shared-geometry-aosoa-32b-memory-layout-and-bandwidth-sharing) |
| `C-ARCH-02` | `L161-L166` | `E-MM-PCG` packs $B_g$ storm residuals into BLAS-3 multi-RHS `TRSM`/`GEMM` backsolves, projecting arithmetic intensity increase from $\approx 0.25$ to $\approx 2.0\text{ FLOP/B}$ (`8×`) and enabling AVX-512 / FP64 Tensor-Core utilization. | **Analytical Roofline Projection (unmeasured; `PENDING-L2`)**; adverse signal from `C-MEAS-CPU-01` in a different configuration | Kill-test CPU criterion ($\ge 3.0\times$): **FAIL in the tested configuration** (4 threads, $G = 1$, single linear solves; `0.10–0.915×`). The pre-registered 8-core, $G = 2$, full-run configuration is **NOT TESTED** (`C-MEAS-KILL-01`). | [§4.2](manuscript.md#42-geometric-mean-e-mm-pcg-with-blas-3-trsmgemm-and-tensor-core-backsolves) |
| `C-ARCH-03` | `L168-L172` | Shared frozen-$\mathbf{P}$ `Ensemble-AGMG-B8` shares CSR/coarse indices across $B = 8$ storms with interleaved `[nnz][8]` values and fused batched kernels to amortize kernel launches by $8\times$. | Design claim, **partly measured** (`C-MEAS-GPU-01`: `6.7–7.5×` fewer launches for $B = 8$; the interleaved layout's gain over blocked comes from coalescing, not launches) | Kill-test full-run GPU storms/hr criterion ($\ge 2.5\times$): **NOT TESTED**. Separate solve-phase observation: `2.58–3.32×` at 980k cells, `1.35–1.64×` at 292k cells. | [§4.3](manuscript.md#43-shared-frozen-mathbfp-ensemble-agmg-b8-and-launch-floor-amortization) |
| `C-ARCH-04` | `L174-L176` | Double-buffered `B_A`/`B_B` cross-storm overlap hides CPU 1D/structure/IO time behind GPU 2D stepping using minimal-cut pinned interface buffers (`200–5,000` cells, `< 0.5%` of mesh). | **Proposed Architecture (unmeasured; `PENDING-L2`)** | Coupled 1D–2D multi-structure ensemble benchmark (`PENDING-L2`) | [§4.4](manuscript.md#44-double-buffered-1d2d-cross-storm-overlap-and-minimal-cut-interface) |
| `C-ROOF-01` | `L268-L285` | Table 1 projected ensemble throughput (`~82–112 storms/hr` 8c CPU; `~54–72` 6 GB GPU; `~400–554` A100; `~840–1,200` H100) and 50-storm Atlas 14 study durations (`~2.5–56 min`), with measurement annotations (`L282-L285`). | **Analytical Roofline Projection (unmeasured; `PENDING-L2`)**; 8-core CPU row unverified, with an adverse signal from `C-MEAS-CPU-01` in a different configuration | Pre-registered kill-test (`L264-L266`); scorecard in `C-MEAS-KILL-01`. The ledger entry is deferred until engine release because ledger scope excludes private-workspace campaigns. | [§5.5](manuscript.md#55-analytical-roofline-projections-unmeasured-pending-l2) |

---

## 4. Measured Compiled-Kernel Linear-Solve Benchmarks (`MEASURED`; Not End-to-End; Not Publicly Reproducible Until Engine Release)

**Every row below is measured wall-clock, iteration, residual, VRAM, or launch data from internal benchmark job logs.** These are single Newton linear-system benchmarks: not end-to-end flood runs, not stage parity, not `L2` engine parity, and not proved by Lean 4. The CPU systems are synthetic. The GPU systems are two non-public captured production systems, identified only by cell count. The engine revisions are unreleased.

| Claim ID | Manuscript Lines | Measured Claim | Evidence Status | Backing Record | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-MEAS-CPU-01` | `L185-L212` | CPU `E-MM-PCG` on synthetic 100k/292k/980k grid systems (4 threads, $G = 1$, tolerance `1e-10`):<br>• monotone $R = 100$: geometric mean 26 max PCG iterations against 55–57 for the arithmetic mean (`2.12–2.19×`);<br>• `mixed` ensembles: no gain (±4%);<br>• never beats per-storm supernodal direct (`0.10–0.915×`);<br>• at 980k cells: factorization 264–308 ms, grouped 8-column backsolve 22–28 ms per storm, break-even near 11 PCG iterations. | `MEASURED` (synthetic; linear-solve) | Internal job `117257`, engine revision `e699697` (unreleased) | [§5.1](manuscript.md#51-measured-cpu-e-mm-pcg-synthetic-grid-systems-4-threads) |
| `C-MEAS-GPU-01` | `L214-L248` | GPU `Ensemble-AGMG-B`, $B = 8$ interleaved against 8 sequential own-hierarchy $B = 1$ solves on GTX 1660 Ti and Quadro P2200:<br>• 980k cells: `2.58–3.32×` per storm;<br>• 292k cells: `1.35–1.64×`;<br>• blocked layout at 980k cells: `1.19–1.38×`;<br>• 1,409 MiB solver VRAM;<br>• launches `6.7–7.5×` fewer, setup about 7× faster;<br>• bitwise identical to same-hierarchy $B = 1$, at most `2.7e-13` from own-hierarchy $B = 1$, all residuals `< 1e-12`;<br>• the 80.3%-dry storm converged on the wet envelope hierarchy. | `MEASURED` (captured non-public systems; linear-solve, solve phase) | Internal jobs `117443`–`117448`, engine revision `b532cb8` (unreleased) | [§5.2](manuscript.md#52-measured-gpu-ensemble-agmg-b-captured-292k--and-980k-cell-systems) |
| `C-MEAS-KILL-01` | `L250-L262` | Kill-test scorecard:<br>• CPU $\ge 3.0\times$: **FAIL in the tested configuration** (4 threads, $G = 1$, single linear solves); the 8-core, $G = 2$, full-run configuration is **NOT TESTED**;<br>• GPU full-run $\ge 2.5\times$: **NOT TESTED** (solve phase: above `2.5×` at 980k cells, below it at 292k cells);<br>• full-run VRAM $\le 3.6$ GB: **NOT TESTED** (the solver alone uses 1,409 MiB);<br>• stage parity: **NOT TESTED**;<br>• protocol: **DEVIATION** (synthetic or non-public systems, CPU $G = 1$ and 4 threads). | `MEASURED` verdicts against the pre-registered criteria | `C-MEAS-CPU-01`, `C-MEAS-GPU-01` | [§5.3](manuscript.md#53-pre-registered-kill-test-scorecard) |
| `C-MEAS-SUM-01` | `L21-L21`, `L27-L27` | Plain-language summary and abstract statements of the measured CPU and GPU results above. | `MEASURED` (restates `C-MEAS-*`) | `C-MEAS-CPU-01`, `C-MEAS-GPU-01`, `C-MEAS-KILL-01` | [Abstract](manuscript.md#abstract) |
