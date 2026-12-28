# Claim Map: Multi-Storm Flood Ensembles on One GPU (`papers/multi_storm_ensemble_batched_engine`)

Binds the claims in [`manuscript.md`](./manuscript.md) to a line range, heading anchor, evidence status, and backing record.

**How to read the evidence status:**
- `L1` means an exact-arithmetic Lean `v4.36.0` proof. The 12 theorems of `domains/ensemble_batched_precond` passed a local six-checker replay and are still `HYPOTHESIS` (`FORMAL_TREE_SHA256 = 639f824646e3f6feb6c38b3a681bf306251c383c3c1df9a48493ee663e5115d4`, `COMPARATOR_THEOREMS_SHA256 = 9fe3c4ddd73ccb5016308018193634b4cd6fd3a411ce36124a245bf563968ba4`). The 15 theorems of `domains/mass_conservation_krylov` hold a Tier A attestation.
- `MEASURED` means a run of the published engine `v0.6.0` or of HEC-RAS 7.0.2. All timing, memory, and cost figures come from two quiet cloud sessions on one VM type.
- **Projected** means scaled from a stated number of measured storms.
- "L2 pass" in the manuscript is a benchmark grade defined in its Section 6.3. It is a differential test between two programs, not a proof.
- Nothing here is physical field validation, a Professional Engineer seal, or regulatory approval (ASME VVUQ 1-2022; Oberkampf & Roy, 2010; NASA-STD-7009B).

---

## 1. Lean `v4.36.0` Exact-Arithmetic Claims (`domains/ensemble_batched_precond`, `L1`)

The two `Spec/` files below are trusted statement surface: their hashes fix what was proved, not whether the definitions model a hydraulic solver correctly.

Frozen SHA-256 anchors in `domains/ensemble_batched_precond/spec/SHA256SUMS.txt`:
- `Challenge/EnsembleBatchedPrecond.lean`: `6ad3385bdad0f2e74d7cf25610b88f6d0dc79970292ca30ad91a06d29a340bd7`
- `FloodLeanEnsembleBatchedPrecond/Spec/Common.lean`: `c7ac7b2fc9275e438de3ca55c0444ec3410b55f7fee430013a6c046eb437a9b5`
- `FloodLeanEnsembleBatchedPrecond/Spec/EnsembleBatchedPrecond.lean`: `59d1f5f481d8d1cb54eb25df1a6b8347d58d9bc403b06f4c9a7366add1ee4a37`
- `comparator.json`: `504ac6c6f935acbaff2fae59c478fac2326504881b2e6ecc548caa08985dba88`
- `spec/headline.txt`: `0ec60d92ac9dc0058369eacddaeef1c7fb5208327199808a45d1d70e99c10576`

| Claim ID | Manuscript Lines | Theorem ID & Frozen Lean Declaration | Claim Level | Backing Artifact & Challenge Line | Manuscript Anchor |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `C-EN1` | `L89-L110` | `EN.1a` `ensemble_geometric_mean_spectral_equiv` (`EnsembleBoxValid` + `ensembleBoxValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:19` (`6ad3385b...`) | [§3.1](manuscript.md#31-geometric-mean-uniform-spectral-equivalence-en1) |
| `C-EN2A` | `L116-L120` | `EN.2a` `geometric_mean_unique_minimax` (`PositiveRangeValid` + `positiveRangeValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:39` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN2B` | `L122-L128` | `EN.2b` `monotone_return_period_sqrt_kappa` (`MonotoneEndpointsValid` + `monotoneEndpointsValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:51` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3A` | `L130-L130` | `EN.3a` `arithmetic_mean_linear_degradation` (hypothesis-free, `∀ R > 1`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:72` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN3B` | `L130-L134` | `EN.3b` `arithmetic_mean_suboptimal_witness_R100` (`50.5` vs `10` at `R = 100`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:89` (`6ad3385b...`) | [§3.2](manuscript.md#32-monotone-return-period-quadratic-minimax-optimality-en2-and-arithmetic-mean-counterexample-en3) |
| `C-EN4` | `L138-L145` | `EN.4` `shared_boolean_P_m_matrix_and_mass_conservation` (`SharedHierarchyValid` + `sharedHierarchyValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:111` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5A` | `L147-L148` | `EN.5a` `dry_edge_zero_envelope_precond_blowup` (`1 + 2W`; `2,000,001` at `W = 10^6`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:130` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN5B` | `L149-L155` | `EN.5b` `dry_edge_non_envelope_coarse_blowup` (counterexample: for one aggregation that splits the wet edge, two-grid error `≥ W / 4`, vs `0` when the edge stays inside a group; not a proof that every non-envelope template fails) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:148` (`6ad3385b...`) | [§3.3](manuscript.md#33-shared-max-envelope-boolean-prolongation-and-exact-volume-conservation-en4-with-dry-edge-blowup-counterexamples-en5) |
| `C-EN6A` | `L159-L161` | `EN.6a` `log_cluster_partition_bound` (`LogClusterValid` + `logClusterValid_witness`, `R^(1/(2G))`; scalar range only, not a partition of arbitrary storm matrices) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:169` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6B` | `L163-L163` | `EN.6b` `verifyEnsembleCert_sound` (`RatEnsembleCertValid` + `ratEnsembleCertValid_witness`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:189` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6C` | `L163-L163` | `EN.6c` `returnPeriod4_checker_verified` (`norm_num` evaluation on `mkReturnPeriodEnsemble`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:208` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |
| `C-EN6D` | `L163-L163` | `EN.6d` `returnPeriod4_geom_beats_arith_bound` (4-cell, 4-storm coupled watershed: `κ ≤ 10` vs `50.5`) | `L1` | `Challenge/EnsembleBatchedPrecond.lean:216` (`6ad3385b...`) | [§3.4](manuscript.md#34-g-cluster-logarithmic-partitioning-and-computable-exact-rational-verification-en6) |

---

## 2. Verification Provenance and Scope Boundaries

| Claim ID | Manuscript Lines | Claim | Evidence Status | Backing Record | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-VER-01` | `L600-L626` | Local `GATE_PARANOID=1` replay (`GATE_SH_VERSION=3`): 12 frozen theorems, 6 non-vacuity witnesses, 238 audited declarations, 0 failures, 5 replayed modules, 6 checkers. Repository totals: 531 theorems in 28 domains, 226 Tier A theorems in 13 packs. | `HYPOTHESIS` for this pack; Tier A pending | `domains/ensemble_batched_precond/spec/SHA256SUMS.txt`; repository `README.md`; `site/verify_site.py` | [§11](manuscript.md#11-lean-v4360-verification-architecture-and-artifact-provenance) |
| `C-VER-02` | `L630-L645` | Explicit boundary of what the Lean proofs do not cover, including every measured number and the hypotheses of the mass bounds. | Scope statement | ASME VVUQ 1-2022; Oberkampf & Roy (2010); NASA-STD-7009B | [§12](manuscript.md#12-what-lean-does-not-prove) |

---

## 3. Shared-Preconditioner Design: Failed Kill-Test

| Claim ID | Manuscript Lines | Claim | Evidence Status | Backing Record | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-KT-01` | `L162-L189` | All four pre-registered kill-test criteria failed in the tested configurations, and the exact public protocol was not run. Speed and memory figures from those shared computers are withheld. | `FAIL` (four of four); protocol deviation stated | `registry/campaign_ledger.json` (`ensemble-batched-precond-kill-test`); logs held internally | [§4](manuscript.md#4-the-shared-preconditioner-design-and-its-failed-kill-test) |

---

## 4. Engine and Benchmark Claims

| Claim ID | Manuscript Lines | Claim | Evidence Status | Backing Record | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-ENG-01` | `L193-L234` | `v0.6.0` shares geometry in memory, copies byte-identical warm-ups, offers three output levels, and collects peaks in one campaign file. The in-memory mapping hand-off is not in this version. | Public source and release; output sizes `MEASURED` | `v0.6.0` source and documentation; `data/kalamazoo32.csv` | [§5](manuscript.md#5-what-engine-v060-does) |
| `C-BEN-01` | `L238-L275` | One VM type, two sessions, list price, whole-command timer, strict L2 grade, and the split between measured and projected results. | Protocol statement | Session records (held internally); Appendix A digests | [§6](manuscript.md#6-benchmark-protocol) |
| `C-BEN-02` | `L281-L314` | GPU engine faster than 8-core Native in 14 of 16 cases (1.4–19.2×); CPU engine in 15 of 18 (1.3–6.7×). Slower cases are named. | `MEASURED` (`v0.6.0` session, quiet cloud VM); `MEASURED` (native session, quiet cloud VM) | `data/single_storm.csv`, `figures/fig3_speedup_by_model.svg` | [§7.1](manuscript.md#71-one-storm-at-a-time) |
| `C-BEN-03` | `L316-L356` | Cost per 100 storm windows for Native, CPU, GPU, GPU batches, and Mode 2. Batches repeat one storm; Native and CPU costs are upper bounds. | `MEASURED` (`v0.6.0` session, quiet cloud VM); cost computed at \$1.29/h | `data/single_storm.csv`, `figures/fig4_cost_per_100_storms.svg` | [§7.2](manuscript.md#72-cost-per-100-storms) |
| `C-BEN-04` | `L358-L385` | Guadalupe, 5,365,818 cells: 87.3 s against 495.9 s; 9.4 GiB GPU memory plus 20.7 GiB host memory against 55.5 GiB; 99.82% of wet cell-rows within 0.01 ft; largest difference 2.36 ft; cause not found; no flow between the ten merged models. | `MEASURED` (`v0.6.0` session, quiet cloud VM); `MEASURED` (native session, quiet cloud VM); misses L2 | `data/guadalupe.csv`, `figures/fig5_guadalupe.svg` | [§7.3](manuscript.md#73-guadalupe-537-million-cells) |
| `C-BEN-05` | `L387-L412` | Mode 2: up to 1,049.5 million effective updates per second; mass closure `2e-14` or better in 190 records; median stage difference 0.0002–0.14 ft; 99th percentile up to 2.0 ft. Five of seven cases read boundary stages from the Native result. | `MEASURED` (`v0.6.0` session, quiet cloud VM); not a parity engine | `data/mode2.csv` | [§7.4](manuscript.md#74-the-explicit-engine) |
| `C-BEN-06` | `L414-L442` | MIDG02, 291 storms: \$12.17 per 100 (parity) and \$4.47 per 100 (Mode 2). | **Projected** from 102 and 91 measured storms | `data/midg02_campaign.csv`, `figures/fig6_campaign_cost.svg` | [§7.5](manuscript.md#75-a-291-storm-campaign-on-midg02) |
| `C-BEN-07` | `L444-L462` | Kalamazoo, 32 storms: shared warm-up 2.44× faster, \$0.61 per 100, 32 of 32 files with identical data. No Native result exists for these storms. | `MEASURED` (`v0.6.0` session, quiet cloud VM), 32 of 32 | `data/kalamazoo32.csv`, `figures/fig6_campaign_cost.svg` | [§7.6](manuscript.md#76-sharing-a-warm-up-32-kalamazoo-storms) |
| `C-BEN-08` | `L464-L474` | CUDA Graphs and NEPIN-Face are not worth building for speed. Kron-PCR is worth at most 1.4× on Guadalupe. | `MEASURED` (`v0.6.0` session, quiet cloud VM); the Kron-PCR ceiling is **arithmetic** on replayed systems | Session records (held internally) | [§7.7](manuscript.md#77-three-ideas-re-tested) |
| `C-ACC-01` | `L478-L510` | L2 passes: 11 of 18 CPU cases, 10 of 16 GPU cases. Every miss, refusal, and known cause is listed. | `MEASURED` (`v0.6.0` session, quiet cloud VM); `MEASURED` (native session, quiet cloud VM) | `data/single_storm.csv`; session records (held internally) | [§8](manuscript.md#8-accuracy-map) |

---

## 5. Volume Balance, Solver Choice, Limits, and Provenance

| Claim ID | Manuscript Lines | Claim | Evidence Status | Backing Record | Manuscript Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C-VOL-01` | `L516-L535` | The summed volume defect of an accepted step equals the summed residual. Bounds `MC.1`–`MC.3` assume every cell was tested. | `L1`, Tier A | `domains/mass_conservation_krylov/` | [§9.1](manuscript.md#91-what-is-conserved) |
| `C-VOL-02` | `L537-L555` | `v0.6.0` created 10,540 ft³ over 2,617,728 ft³ moved when cells dried with θ = 0.6, and returned a dry mesh with a withdrawal unsolved. | `MEASURED` (probes on small channels, CPU diffusion wave; no timing used) | `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md` | [§9.2](manuscript.md#92-what-the-probes-found-in-v060) |
| `C-VOL-03` | `L557-L566` | A 1% volume error at 10 ft shifts stage by 10/101 ft (`MC.4b`). Merging tables within 1% saved little under a strict rule and moved water under a loose one. | `L1`, Tier A for `MC.4b`; table study `MEASURED` with `0.4.0-exp` (no timing used) | `domains/mass_conservation_krylov/`; study records held internally | [§9.3](manuscript.md#93-merging-similar-subgrid-tables) |
| `C-EXP-01` | `L570-L596` | Where explicit schemes should be preferred, what the cited convergence theory assumes, and why agreement with HEC-RAS 7.0.2 is not agency acceptance. | Literature and data already listed above | `references.bib`; `data/single_storm.csv` | [§10](manuscript.md#10-explicit-and-semi-implicit-solvers) |
| `C-LIM-01` | `L649-L669` | Benchmark limits, open engineering items, and deferred comparisons, including HEC-RAS 2025. | Scope statement | None | [§13](manuscript.md#13-limits-and-future-work) |
| `C-PROV-01` | `L683-L769` | Software and input digests, input changes, construction of derived cases, and what is not yet public. | Provenance record | Digests in the appendix | [Appendix A](manuscript.md#appendix-a-provenance-and-reproducibility) |
