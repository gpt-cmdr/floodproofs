> **UNANNOUNCED LIVING PREPRINT — REVIEW DRAFT**
> Published on GitHub for technical review; remains unannounced with reviewer names withheld pending written permission.

# Multi-storm flood ensembles on one GPU

**Quiet-cloud benchmarks of `fast-unsteady` v0.7.0 against HEC-RAS 7.0.2 and a separate study of shared preconditioning**

Prepared by William M. Katzenmeyer, P.E., C.F.M. · ORCID `0009-0009-3288-8204`
Living technical report · Track 3 · Draft for review · 2026-12-30 UTC

[Claim map](CLAIM_MAP.md) · [Review guide](REVIEW_GUIDE.md) · [Data](data/README.md) · [AI disclosure](AI_DISCLOSURE.md)

## Plain-Language Executive Summary

A flood study often needs many runs of the same river model. A different storm can send water across a road that stayed dry in the first run. Even on an unchanged map, the paths available to the water can change. The computer can share the map between runs, but each storm still needs its own calculation of how much water crosses each face of each cell.

We timed a set of one hundred storms on the same Texas model. Running ten storms together on a graphics processor brought the compute cost for the set below ten dollars. That total uses measured run times and the hourly rental rate. Our estimate for the standard river model comes from four storms. A second graphics processor looked faster in a single batch. Neither estimate represents a second complete set of runs. The batches wrote water levels but omitted a separate time-series file, which matters if a later part of the study needs that file.

A warning about the largest model came from changing the outlets. Before the change, the two programs reported identical water levels. Opening all the intended outlets changed the amount of water leaving the model, and the graphics runs then missed the water-level tolerance. A perfect match on the original input could not tell us whether the outlets were set up correctly.

Before choosing a faster method, check each outlet, compare water levels over time near the first wet cells and inspect the flow and volume records. Repeat the check where a breach opens or a calculation stops before it settles. A close match in peak stage can hide a difference in when the flood arrives.

We tested computer outputs against other computer outputs. The mathematical checks describe how a proposed shortcut behaves under stated conditions. They establish neither accuracy against observed floods nor suitability for a particular design.

## Abstract

We measured process time, output agreement and batch cost for two-dimensional flood simulations on isolated cloud instances. The default CPU solver beat native in 23/24 settings at eight cores and 14/14 at one core (13/13 excluding Chippewa). A10 cost USD 9.62 per 100 storms at 13.41 storms/h. Native projects to USD 33.29 from 4 storms. The 10-storm A100 check projects to USD 6.25 at 31.83 storms/h. The native comparison uses a sample, and the ensemble output excludes DSS. The explicit solver also reproduced saved values across devices, a separate test from comparison with native results. An exact-arithmetic analysis bounds the distortion of a shared preconditioner under a finite coefficient contrast. A prototype missed its acceptance criteria. The released batch implementation does not rely on that proposed preconditioner.

## 1. What can storms share?

A flood ensemble can share mesh connectivity while allowing the active flow paths to change. This distinction matters twice. It determines which operations can safely share numerical work, and it determines whether a timing comparison represents the same hydraulic experiment. We first derive conditions for sharing a preconditioner. We then measure a released engine that instead batches storm-specific parameters and states.

![Figure 1. Separate paths for parameter batching and a proposed shared preconditioner](figures/fig1_ensemble_batched_architecture.svg)

**Figure 1.** The left column describes the measured campaign. The right column describes an independent mathematical design. The prototype failed its CPU throughput, GPU throughput, memory and stage tests in the configurations exercised. The registered full CPU configuration remains untested. The [campaign ledger](../../registry/campaign_ledger.json) retains those verdicts.

## 2. Problem Formulation: Why Naive Multi-RHS Fails on Heterogeneous Flood Ensembles

At a synchronized timestep across $B$ ensemble storms on a common finite mesh $\iota$ ($|\iota| = N$), each storm $s \in \{1, \dots, B\}$ produces a nonlinear storage residual $\mathbf{V}(\mathbf{z}^{(s)}) + \mathbf{T}^{(s)} \mathbf{z}^{(s)} = \mathbf{b}^{(s)}$ whose linearization takes the form
$$
A^{(s)} \Delta \mathbf{z}^{(s)} = \mathbf{r}^{(s)}, \qquad A^{(s)} = D^{(s)} + T^{(s)},
$$
where $D^{(s)} = \operatorname{diag}(d_1^{(s)}, \dots, d_N^{(s)})$ holds strictly positive cell storage slopes $d_i^{(s)} > 0$ (wetted surface areas) and $T^{(s)} = \operatorname{lapMat}(w^{(s)})$ is the symmetric weighted graph Laplacian with nonnegative face conductances $w_{ij}^{(s)} = w_{ji}^{(s)} \ge 0$:
$$
(T^{(s)})_{ii} = \sum_{k \ne i} w_{ik}^{(s)}, \qquad (T^{(s)})_{ij} = -w_{ij}^{(s)} \quad (i \ne j).
$$
Its exact quadratic form decomposes into cell storage energy plus edge Dirichlet energy:
$$
\mathbf{x}^T A^{(s)} \mathbf{x} \;=\; \sum_{i \in \iota} d_i^{(s)} x_i^2 \;+\; \frac{1}{2} \sum_{i \in \iota} \sum_{j \in \iota} w_{ij}^{(s)} (x_i - x_j)^2.
$$

The same mesh can contain different wet faces in different storms. Freezing a single matrix for all right-hand sides then changes the equations. Both proposed paths retain the individual operators in residual evaluations. One shares a factorization (`E-MM-PCG`), the other an aggregation topology (`Ensemble-AGMG-B8`). Neither path removes the need to check the final residual and the nonlinear water balance.

## 3. Mathematical Theory and Lean `v4.36.0` Formalization (`EN.1`–`EN.6`)

All twelve frozen theorems below live in [`domains/ensemble_batched_precond/Challenge/EnsembleBatchedPrecond.lean`](../../domains/ensemble_batched_precond/Challenge/EnsembleBatchedPrecond.lean) with zero-`sorry` proofs in `Proof/Common.lean` and `Proof/EnsembleBatchedPrecond.lean` and non-vacuity witnesses in `Witness/EnsembleBatchedPrecond.lean`.

### 3.1 Geometric-Mean Uniform Spectral Equivalence (`EN.1`)

Suppose all $B$ storm operators on mesh $\iota$ lie inside an entrywise positive-storage, nonnegative-conductance box $[\underline{d}, \overline{d}] \times [\underline{w}, \overline{w}]$ of contrast ratio at most $R \ge 1$:
$$
0 < \underline{d}_i \le d_i^{(s)} \le \overline{d}_i \le R\,\underline{d}_i, \qquad
0 \le \underline{w}_{ij} \le w_{ij}^{(s)} \le \overline{w}_{ij} \le R\,\underline{w}_{ij}
$$
with symmetric $w^{(s)}, \underline{w}, \overline{w}$ (`EnsembleBoxValid`). Define the entrywise **geometric-mean reference operator** $\bar{A} = \operatorname{geomMeanMat}(\underline{d}, \overline{d}, \underline{w}, \overline{w})$ by:
$$
\bar{d}_i = \sqrt{\underline{d}_i \overline{d}_i}, \qquad \bar{w}_{ij} = \sqrt{\underline{w}_{ij} \overline{w}_{ij}}, \qquad \bar{A} = \bar{D} + \bar{T}.
$$

**Theorem `EN.1` (`ensemble_geometric_mean_spectral_equiv`).** Under `EnsembleBoxValid`:
1. $\bar{A}$ is a symmetric, strictly diagonally dominant M-matrix with margin $\bar{d}_i > 0$ (`SddMMatrix Abar dBar`) and is strictly positive definite (`IsStrictPosDef Abar`);
2. For every storm $s \in \text{Fin } B$ and every vector $\mathbf{x} \in \mathbb{R}^{|\iota|}$,
   $$
   \frac{1}{\sqrt{R}}\,\mathbf{x}^T \bar{A} \mathbf{x} \;\le\; \mathbf{x}^T A^{(s)} \mathbf{x} \;\le\; \sqrt{R}\,\mathbf{x}^T \bar{A} \mathbf{x};
   $$
3. Consequently, for every storm $s \in \text{Fin } B$ and all nonzero $\mathbf{x}, \mathbf{y}$, the generalized Rayleigh condition ratio satisfies
   $$
   \frac{\rho(A^{(s)}, \bar{A}; \mathbf{x})}{\rho(A^{(s)}, \bar{A}; \mathbf{y})} \;\le\; R, \qquad \rho(A, M; \mathbf{x}) \equiv \frac{\mathbf{x}^T A \mathbf{x}}{\mathbf{x}^T M \mathbf{x}}.
   $$

Notice that the scalar helper `geom_mean_bounds_of_box` handles permanently dry edges ($\underline{w}_{ij} = \overline{w}_{ij} = 0$) identically without division by zero, whereas edges that are dry in one storm ($\underline{w}_{ij} = 0$) and wet in another ($\overline{w}_{ij} > 0$) violate $\overline{w}_{ij} \le R\,\underline{w}_{ij}$ and are ruled out explicitly (see `EN.5` below).

### 3.2 Monotone Return-Period Quadratic Minimax Optimality (`EN.2`) and Arithmetic-Mean Counterexample (`EN.3`)

The scalar minimax property motivates the geometric mean. Matrix uniqueness does not follow from it.

**Theorem `EN.2a` (`geometric_mean_unique_minimax`).** For any positive interval $0 < \underline{a} \le \overline{a}$ (`PositiveRangeValid`), $m^* = \sqrt{\underline{a}\,\overline{a}}$ achieves exact worst-case two-sided distortion
$$
\max\!\left(\frac{m^*}{\underline{a}},\; \frac{\overline{a}}{m^*}\right) = \sqrt{\frac{\overline{a}}{\underline{a}}},
$$
and **uniquely** minimizes $\max(m / \underline{a}, \overline{a} / m)$ over all $m > 0$: every $m \ne m^*$ satisfies $\sqrt{\overline{a}/\underline{a}} < \max(m/\underline{a}, \overline{a}/m)$.

**Theorem `EN.2b` (`monotone_return_period_sqrt_kappa`).** For Loewner-ordered endpoint operators $(\underline{d}, \underline{w}) \le (\overline{d}, \overline{w})$ spanning contrast ratio $R \ge 1$ (`MonotoneEndpointsValid`), $\bar{A}$ sandwiches both extremes:
$$
\frac{1}{\sqrt{R}}\,\bar{A} \;\preceq\; A_{\text{lo}} \;\preceq\; \bar{A} \;\preceq\; A_{\text{hi}} \;\preceq\; \sqrt{R}\,\bar{A},
$$
giving an upper bound for the generalized condition number of both extreme storms (and of every intermediate one-sided storm satisfying $A_{\text{lo}} \preceq A^{(s)} \preceq \bar{A}$ or $\bar{A} \preceq A^{(s)} \preceq A_{\text{hi}}$) of $\sqrt{R}$.

*Scope caveat (explicit in Section 8):* In a $B \ge 3$ ensemble where two spatial subregions saturate out of order (for example, region 1 reaches $\overline{d}_1$ while region 2 remains at $\underline{d}_2$ in an intermediate storm), that intermediate storm stays bounded by $\kappa \le R$ via `EN.1`, not necessarily $\sqrt{R}$, unless storms are clustered along the dominant scaling direction.

**Theorems `EN.3a` and `EN.3b` (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`).** Hypothesis-free parametric $2 \times 2$ SPD SDD M-matrix counterexamples prove that for **every** $R > 1$, taking $A_1 = \operatorname{diag}(1, 1)$ and $A_2 = \operatorname{diag}(1, R)$, the arithmetic-mean preconditioner $A_{\text{arith}} = \frac{1}{2}(A_1 + A_2)$ suffers exact Rayleigh condition ratio $(1 + R)/2$ on $A_1$ (linear in $R$), whereas $A_{\text{geom}}$ achieves $\sqrt{R} < (1 + R)/2$ on both $A_1$ and $A_2$. At $R = 100$, $\kappa(A_{\text{arith}}^{-1} A_1) = 50.5$ versus $\kappa(A_{\text{geom}}^{-1} A_1) = 10.0$—a **$5.05\times$ condition-number penalty**. The standard conjugate-gradient convergence bound scales with the square root of that ratio, $\sqrt{5.05} \approx 2.25$. The bound alone cannot predict iteration counts. On this $2 \times 2$ example conjugate gradients finishes in at most two iterations with either preconditioner.

![Figure 2. Exact L1 condition-number scaling of arithmetic mean (1+R)/2 vs geometric mean sqrt(R) and G-cluster logarithmic partitioning R^(1/(2G))](figures/fig2_spectral_minimax_and_clustering.svg)

**Figure 2.** Exact analytical scaling curves verified by Lean theorems `EN.1`, `EN.2`, `EN.3`, and `EN.6` over dynamic range $R \in [1, 100]$. At $R = 100$, arithmetic-mean preconditioning hits $50.5$, single-cluster geometric-mean preconditioning drops to $10.0$, $G = 2$ logarithmic clusters reduce the bound to $100^{1/4} \approx 3.16$, and $G = 3$ clusters reach $100^{1/6} \approx 2.15$. The cluster curves are proved for a scalar range; they apply to storms only if the storms differ by a common scale factor (Section 3.4).

### 3.3 Shared Max-Envelope Boolean Prolongation and Exact Volume Conservation (`EN.4`) with Dry-Edge Blowup Counterexamples (`EN.5`)

In GPU algebraic multigrid (`Ensemble-AGMG-B8`), constructing and storing $B$ independent aggregation hierarchies destroys index sharing and forces separate kernel launches per storm. Instead, construct **one** surjective piecewise-constant Boolean aggregation map $\operatorname{agg} : \iota \to \kappa$ (prolongator $P_{i, I} = \mathbf{1}_{\operatorname{agg}(i) = I}$) from the max-wetness envelope matrix $A^{\max}$, and apply the exact same $\mathbf{P}$ to every storm $s \in \text{Fin } B$. The envelope is built from conductances and storages, not from matrix entries: $w^{\max}_{ij} = \max_s w^{(s)}_{ij}$, $d^{\max}_i = \max_s d^{(s)}_i$, and $A^{\max} = \operatorname{diag}(d^{\max}) + \operatorname{lapMat}(w^{\max})$. (An entrywise maximum of the matrices would be wrong: off-diagonal entries are negative, so the maximum would drop edges that are wet in only some storms.)

**Theorem `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`).** Under `SharedHierarchyValid` (surjective $\operatorname{agg}$, positive storages $d_i^{(s)} > 0$, symmetric nonnegative conductances $w_{ij}^{(s)} \ge 0$), for **every** storm $s \in \text{Fin } B$ simultaneously, the Galerkin coarse matrix $A_c^{(s)} = \mathbf{P}^T A^{(s)} \mathbf{P}$ and coarse Laplacian $T_c^{(s)} = \mathbf{P}^T T^{(s)} \mathbf{P}$ satisfy:
1. $A_c^{(s)}$ is a symmetric SDD M-matrix with exact aggregated storage margin $d_c^{(s)}(I) = \sum_{\operatorname{agg}(i)=I} d_i^{(s)} > 0$;
2. $A_c^{(s)}$ is strictly positive definite (`IsStrictPosDef`);
3. **Exact coarse discrete volume conservation:** $\forall J \in \kappa,\; \sum_{I \in \kappa} (T_c^{(s)})_{I, J} = 0$ (i.e., $\mathbf{1}^T (\mathbf{P}^T T^{(s)} \mathbf{P}) = \mathbf{0}^T$—the coarse operator itself creates or loses no water, in exact arithmetic; Section 8 explains the limitation);
4. **Exact total storage conservation:** $\sum_{I \in \kappa} d_c^{(s)}(I) = \sum_{i \in \iota} d_i^{(s)}$;
5. **Exact energy of constant vectors:** $\forall c \in \mathbb{R},\; (c\mathbf{1})^T A_c^{(s)} (c\mathbf{1}) = c^2 \sum_{i \in \iota} d_i^{(s)}$, the same as on the fine grid. Only the coarse Laplacian sends constants to zero; the theorem does not bound this storage energy near zero.

**What can go wrong without the envelope (`EN.5a`, `EN.5b`).** Two hypothesis-free parametric counterexamples show failures that *can* occur when an edge is dry in a smaller template storm ($w^{(1)} = 0$) but strongly coupled ($w^{(2)} = W > 0$) in a larger flood:
- **Theorem `EN.5a` (`dry_edge_zero_envelope_precond_blowup`):** On a 2-cell system ($d = (1, 1)$), omitting storm-2 conductance $W > 0$ from the reference preconditioner $\bar{A}$ makes the preconditioned Rayleigh quotient on $(1, -1)$ equal $1 + 2W$ (arbitrary blowup; exact value $2{,}000{,}001$ at $W = 10^6$).
- **Theorem `EN.5b` (`dry_edge_non_envelope_coarse_blowup`):** On a 3-cell system ($d^{(2)} = (1, 1, W)$, $w^{(2)}_{01} = W$, $w^{(2)}_{12} = 0$), a single-storm aggregation $\operatorname{agg}_{\text{bad}}$ built when edge $(0, 1)$ is dry merges $\{1, 2\}$ and splits the storm-2 strong edge $(0, 1)$. For the smooth storm-2 vector $\mathbf{v} = (1, 1, 0)$ ($\mathbf{v}^T A^{(2)} \mathbf{v} = 2$), **every** coarse vector $\mathbf{y} \in \mathbb{R}^2$ suffers an AMG two-grid diagonal-norm approximation ratio
  $$
  \frac{\|\mathbf{v} - \mathbf{P}_{\text{bad}}\mathbf{y}\|_{D_{A^{(2)}}}^2}{\mathbf{v}^T A^{(2)} \mathbf{v}} \;\ge\; \frac{W}{4} \;\longrightarrow\; \infty,
  $$
  whereas the aggregation $\operatorname{agg}_{\text{env}}$ with groups $\{0, 1\}$ and $\{2\}$, which keeps the wet edge inside one group, represents $\mathbf{v}$ with error $0$.

**Scope of the counterexamples.** `EN.5b` proves that *one* aggregation, which splits the wet edge, fails on one test vector. It does not prove that every template chosen without the envelope fails, since such a template could happen to group cells 0 and 1, nor that the envelope is the only safe choice. The max-envelope rule is a design choice that lets the aggregation see every edge that is wet in any storm.

### 3.4 $G$-Cluster Logarithmic Partitioning and Computable Exact-Rational Verification (`EN.6`)

When an ensemble spans $R = 100$, partitioning the storms into $G \in \{2, 3\}$ contiguous log-ratio clusters can further compress the preconditioned spectrum at modest factorization cost. The theorem below covers a *scalar* range $[1, R]$. It carries over to storm matrices only when every entry scales by one common factor per storm. Storms whose entries vary independently may need more clusters or a wider factor: for three diagonal storms $(1,1)$, $(100,1)$, and $(100,100)$, any two-cluster split puts two storms with a contrast of 100 in one entry together, so the factor stays at 10. That general case is open (`PENDING-L2`).

**Theorem `EN.6a` (`log_cluster_partition_bound`).** Under `LogClusterValid` ($G \ge 1, R \ge 1$), setting per-cluster ratio $\gamma = R^{1/G}$ and bin boundaries $b_k = R^{k/G}$ ($k = 0, \dots, G$) satisfies $\gamma \ge 1$, $\gamma^G = R$, $\sqrt{\gamma} = R^{1/(2G)}$, covers every $a \in [1, R]$ within two-sided geometric factor $R^{1/(2G)}$ of its bin geometric midpoint $m_k = \sqrt{b_k b_{k+1}}$, and strictly improves upon $\sqrt{R}$ whenever $R > 1$ and $G \ge 2$. At $R = 100$ and $G = 2$, the two-sided bound drops from $10$ to $100^{1/4} \approx 3.162$.

**Theorems `EN.6b`–`EN.6d` (Computable `Rat` Verifier and Derived 4-Cell, 4-Storm Coupled Watershed).** Following a *Modularize / Memoize / Program / Derive* proof architecture, `Spec/EnsembleBatchedPrecond.lean` defines a computable exact-rational checker `verifyEnsembleCert` (using structurally recursive `finAll` over `Fin n` and `Fin B`) and proves its soundness once (`EN.6b`, `verifyEnsembleCert_sound`). We then derive a coupled 4-cell channel-to-floodplain transect (`mkReturnPeriodEnsemble`: incised mainstem cell 0 at constant storage $100$, inner bench $4\text{–}36$, mid floodplain $1\text{–}64$, outer basin $1\text{–}100$, and three coupled faces with $R = 100$ across 4 return-period storms). `EN.6c` (`returnPeriod4_checker_verified`) discharges `verifyEnsembleCert mkReturnPeriodEnsemble 10 100 = true` directly inside Lean's kernel via `norm_num`, and `EN.6d` (`returnPeriod4_geom_beats_arith_bound`) composes `EN.6b` + `EN.6c` to establish uniform $[1/10, 10]$ equivalence across all 4 storms and endpoint $\kappa \le 10$ for the geometric mean, contrasted against exact Rayleigh condition ratio $50.5$ for the arithmetic mean on the 10-year storm.

## 4. Benchmark protocol

### 4.1 Release and hardware

We compared the [published release](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/releases/tag/v0.7.0) at `e6fd5c8` on 2026-12-30 UTC with Linux HEC-RAS 7.0.2. The [input and build notes](data/README.md) identify the runs. C1 used the published CPU archive. C2 built the GPU-enabled CLI from that clean tag because the distributed CPU executable lacks `gpu-amg`. C3 loaded the explicit plugin with the published executable.

Each VM ran one process or one batch at a time. Native and C1 used OCI VM.Standard.E5.Flex with physical core pinning. The eight-core C1 jobs occupied a single shared cache on a larger allocation. Native controls helped check placement sensitivity. Lambda supplied A10 and A100 SXM4 devices. Host processors, storage and instance rates differ. These are comparisons of complete systems. They cannot isolate the contribution of a GPU alone.

For Mode 1, speedup divides native process time by engine process time for the same case. We use the arithmetic mean of available repeats. A missing run remains blank. Most GPU rows represent one run, so small differences should carry little weight. The release selects `faer` for diffusion wave (DW) and Jacobi-preconditioned conjugate gradients for the shallow-water cases (SWE-ELM). Forced solvers, automatic routing, mixed precision and selective refresh remain separate in the data.

### 4.2 Arithmetic and output

The [release notes](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/CHANGELOG.md) report zero fused multiply-add (FMA) instructions for the CPU builds. [CI](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/.github/workflows/ci.yml) enforces zero in the MKL-only and release configurations. The latter includes `faer`, MKL and `dss`. The [CUDA build](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/blob/e6fd5c8/crates/fast-unsteady-gpu-dw-cuda/cuda/build_plugin.sh) disables contraction with `-fmad=false` and `-ffp-contract=off`. The release reports 0 user-kernel PTX FMAs and 0 host FMAs across four plugins. Stage C directly audited the two exercised plugins on both cards. The multigrid builds separately contain 39 NVIDIA libdevice PTX helper FMAs each. Division and square-root lowering also emits fused instructions in SASS. The audit makes no claim of zero hardware FMAs throughout execution.

All 144/144 OCI CPU runs wrote HDF and DSS and exited 0. The Galveston trace spans 0.525 s of DSS activity in 159 s (0.33%). The pure-Rust writer produces HEC-DSS 7 files. The count covers the measured runs after installing the missing `libgomp1` runtime for threaded MKL. Five earlier loader failures are outside it. Native still wrote DSS with `Write DSS File = F` and errored when the file was blocked. The traced interval runs from the first to last file activity. It measures elapsed time during that phase, including gaps between calls. There is no clean DSS-off control and we subtract nothing.

### 4.3 Comparison rules

A stage pass requires the saved water levels to agree within 0.01 ft under the stage comparator. C1 checks the compact OCI native series. C2 also records peak differences. The full C1 comparison includes flows, volume and wetting or drying. It covers the `faer` subset with full native HDF files from an earlier quiet Lambda session because the compact OCI files lack flows. No time from those reference files enters the comparison. We use L2 for a compiled-output differential test. A benchmark pass does not change an engine qualification flag.

By default, the engine retries a failed step in shorter pieces. `--follow-ras-exactly` keeps the native iteration policy, including steps that stop at the cap. Across 13 CPU pairs the default retry policy cost 5–21% more time. 100% of those default runs ended with zero unsettled steps. The comparison uses paired first runs, including forced solvers. On MIDG02 and Tuolumne SWE, follow mode reproduced CPU stage bit for bit. The flag cannot guarantee equality on every plan.

## 5. Single-storm results

### 5.1 Throughput and grade

The default CPU solver beat native in 23/24 settings at eight cores and 14/14 at one core (13/13 excluding Chippewa). BaldEagle p19 (3,439 cells) was the only loss, 0.85× at eight requested cores versus 2.72× at one. The eight-core request used 4 threads. The result is consistent with parallel overhead on a small mesh. The eight-core label describes the allocation. We use the full one-core set, including Chippewa, for the overall count.

A10 ran faster in 19/23 settings and passed stage in 20/23. A100 ran faster in 13/13 settings and passed stage in 10/13. These counts include the edited outlet case as a separate setting. The performance plot excludes it because startup dominates the comparison.

![Figure 3. Ratios by case, with slower settings extending left of unity](figures/fig3_speedup_by_model.svg)

**Figure 3.** Native to engine process-time ratios for unedited settings. Each label is the case key in [single_storm.csv](data/single_storm.csv). The two GPU columns use the eight-core native baseline. Short cases sometimes finish sooner on CPU.

CPU stage passed in 69/75 graded runs (26 bitwise). Full L2 passed in 20/23 reports. The denominator counts comparisons across solvers and policies, including a one-core repeat. Of the full reports, two missed parity and one returned `not graded`. In that last case, converged MIDG02 SWE passed the cell-stage and flow checks, but boundary-face stages differed by up to 16.6 ft on 914 faces with zero native flow. Follow mode passed the full check.

- **BaldEagle p01.** The unqualified 72 h breach missed stage by up to 5.56 ft. 9,560 cells exceeded tolerance after retries and 2,340 in follow mode. The first hour alone passed. The much longer run includes the breach.
- **MIDG02.** MIDG02 diffusion wave missed in 4 cells (faer, 3.01 ft) and 3 cells (mkl, 1.24 ft). The discrepancies cluster in a small group of pit cells. The cause remains unresolved.
- **UPGU3.** UPGU3 diffusion wave missed by up to 0.0121 ft on CPU. The Linux loss setting gave bitwise CPU stage equality but left an A10 maximum of 0.021362 ft. The switch was `--cn-loss-mode linux`. Device results need their own check.

### 5.2 What opening the outlets changed

The Guadalupe test combines ten public flood models without connecting faces between them. The original plan numbered the boundary lines sequentially. Setting `Node Index = 1` on all 152 lines lets water leave through the intended outlets. Each program was compared with the matching version of the input.

Unedited Guadalupe (5,365,818 cells) took 500.93 s on native, 147.72 s on CPU (3.39×) and 59.79 s on A10 (8.38×). The matched 16-core ratio was 4.09×. On the original input, A10 and CPU reproduced the native stages bit for bit (0.0 ft maximum difference). The CPU also passed full L2. Agreement on this input does not establish that the outlets represent the intended boundary.

The edited A10 run took 63.60 s and used 19.4 GiB of host memory versus 55.6 GiB for native. Its maximum stage difference was 0.191833 ft. Both GPU runs missed stage on the corrected input. The CPU retained bitwise stage equality. There was no full grade for this edit. Startup alone took 458 s of the edited native run's 884.92 s. A later C1 control took 882.51 s. The baseline contains one such eight-core observation. We omit edited-input ratios from the headline comparisons.

![Figure 4. Wall time and peak resident host memory for the two inputs](figures/fig4_guadalupe.svg)

**Figure 4.** Process times and maximum host resident set size (RSS). Device memory is a separate allocation. The repeated control is kept outside the baseline mean.

## 6. Storm campaigns

### 6.1 MIDG02 Monte Carlo

The Phase A+B structure-of-arrays batch stores storm-specific roughness and curve number (CN) values. The original preparation changed `Cells Center Manning's n`. That dataset falls outside `storm_layer` in this release, so the original batch was refused with exit 2. The campaign applied each storm's multiplier to face roughness in `Faces Area Elevation Values[:, 3]`, together with its CN shift and precipitation. It therefore exercises a different preparation from one that changes the cell-center field. We have no full native differential grade for these members.

A10 completed 100/100 storms in 26,848.262 s of summed batch time. Peak device memory was 6,737 MiB (6.58 GiB). All saved water surfaces were finite. The batch processes exited 0. Each member returned warning 4 because the members share a directory and request the same DSS filename. The ensemble wrote HDF results and omitted DSS. Finiteness alone cannot demonstrate parity. The Galveston trace does not estimate this campaign's missing output cost.

**Table 1. Measured samples and projected totals.** Ratios divide native by device values. The native sample runs serially at USD 0.368/h. The A10 and A100 rates are USD 1.29/h and USD 1.99/h. Cost covers process time at list price and excludes launch, preparation and storage.

| Platform | Measured | Basis for 100 | Storms/h | USD/100 | Time ratio | Cost ratio |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: |
| OCI native | 4 | projected | 1.11 | 33.29 | 1.00× | 1.00× |
| Lambda A10 | 100 | measured | 13.41 | 9.62 | 12.13× | 3.46× |
| Lambda A100 SXM4 | 10 | projected | 31.83 | 6.25 | 28.80× | 5.33× |

A10 cost USD 9.62 per 100 storms at 13.41 storms/h. Native projects to USD 33.29 from 4 storms. The 10-storm A100 check projects to USD 6.25 at 31.83 storms/h. Native-to-GPU time and cost ratios were 12.13× and 3.46× for A10, 28.80× and 5.33× for A100. The campaign summary uses the native estimate rounded to 90.5 hours for time ratios and prices rounded to cents for cost ratios. A100 repeats only the first A10 batch. The A10 total adds occupied time across machines, so it measures resource use rather than elapsed time on a campaign calendar.

![Figure 5. Duration of each A10 batch and the A100 repeat of the first batch](figures/fig5_batch_times.svg)

**Figure 5.** Each bar is one measured process. The totals below the bars identify which estimates depend on extrapolation.

### 6.2 Kalamazoo

The 4 native Kalamazoo forks project to 4.9 h and USD 1.80 for 32 storms. No matching release run of this full set appears in Stage C. We cannot infer a warm-up saving or a release speedup from those forks. The single-window Kalamazoo entries in Figure 3 measure a different workload.

## 7. Explicit scaling and reproducibility

Mode 2b uses `--physics ras2025-explicit` with its research opt-in. Solve time includes engine construction, warm-up, stepping and collection of saved states. End-to-end time includes loading and writing. Throughput counts accepted cell advances including warm-up. Retries consume time without increasing the numerator.

Mode 2b matched bit for bit in 16/16 CPU–GPU pairs and 11/11 A10–A100 pairs. The comparison covers dataset paths, types, shapes and bytes, numeric attributes, step counts and volume ledgers. CPU pairs use the Lambda A10 host. The pair counts include small controls, and the CPU comparisons include a shortened Cummins test. Whole files can differ in metadata. These comparisons test consistency within the release.

At 507,853 cells, MIDG02 reached 466.7 million cell-steps/s with flow forcing and 53.7 million with rain on A100. The forcing changes the amount of work per step. Cell count alone therefore predicts throughput poorly.

The 10-area Guadalupe flow case reached 378.5 million cell-steps/s on A100. Solve time was 16.83 s within 56.77 s end to end. Peak device memory was 2,892.4375 MiB (2.82 GiB). The original single-area geometry has ten disjoint perimeter rings. Both devices refused it with exit 3 before creating the engine. The successful input changes both geometry and forcing. It advances independent areas in sequence. We sum each area's cells times its accepted steps before dividing by total solve time.

![Figure 6. Mode 2b cell-step throughput for complete plans](figures/fig6_explicit_scaling.svg)

**Figure 6.** Complete windows from 25,462 to 5,365,818 cells. The [data](data/mode2.csv) retain the controls, shortened window and refusals separately. A head-to-head timing against official HEC-RAS 2025 remains deferred pending access credentials for a cloud Windows GPU instance.

Mode 2b executes multi-level **local time stepping (LTS) on the GPU**, advancing active cell levels independently while retaining culverts, rainfall, turbulent diffusion, stage boundaries, and independent multi-area stepping in release v0.7.0. Across complete quiet-cloud A100 windows, simulated-to-wall-time throughput reached 1,077× real time on 24 h 25,462-cell Tuolumne (80.19 s wall), 249× real time on 30 min 48,124-cell Kalamazoo (7.22 s wall), 162× real time on 36 min 507,853-cell MIDG02 flow (13.35 s wall; 25.2× real time with rain at 85.83 s), and 23.4× real time on 10 min 1,511,766-cell Cummins (25.64 s wall). Against the 8-core OCI Native HEC-RAS 7.0.2 SWE-ELM times for the same simulation windows, those A100 end-to-end wall times correspond to 47.9× on Kalamazoo (346.17 s native), 29.8× on MIDG02 flow (398.12 s native; 4.64× with rain), and 23.1× on Cummins (591.32 s native); these are cross-physics architectural comparisons across different discretizations and forcings rather than parity-equivalent speedups.

## 8. What Lean Does NOT Prove

The [frozen statement surface](../../domains/ensemble_batched_precond/spec/SHA256SUMS.txt) fixes the definitions and theorem statements. The ensemble pack has local replay evidence and remains `HYPOTHESIS` in the registry. Its L1 results are exact-arithmetic implications. The L2 comparisons in this paper test the released engine independently.

| Question | Scope of evidence |
| :--- | :--- |
| Floating-point rounding | L1 does not bound rounding. Instruction scans cover specific builds. |
| Guard clamps and unmodeled branches | Wetting, drying, retries and output policies need separate tests. |
| Solver convergence | A condition bound does not ensure nonlinear convergence or a correct stopping test. |
| Volume balance | A coarse Laplacian identity cannot certify the computed water budget after a cell dries. Earlier [balance counterexamples](../../domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md) require their own release retest. |
| Physical validation | Neither agreement nor bitwise repeatability establishes field accuracy, regulatory approval or an engineering seal. |

## 9. Conclusion

The strongest campaign result is a complete set of batched storm runs with a known output omission. A matched study would run every native storm with identical face parameters and required outputs. For single plans, the outlet experiment shows why the first review should examine boundary flow as well as stage. The explicit throughput experiment answers a separate question about how much work a device can perform on a specified forcing.

## Acknowledgments

We thank two independent domain reviewers (names and affiliations withheld pending written permission; invited to be credited as contributors or in acknowledgments upon review) whose candid critiques shaped both the solver and this report: Reviewer 1 for mathematical and computational-hydraulics scrutiny of Krylov mass conservation, drying-cell volume balance, explicit-versus-semi-implicit GPU continuity, and subgrid-table perturbation analysis; and Reviewer 2 for open-source engineering guidance on benchmark I/O and DSS attribution, conservative finite-volume (`f-wave`) verification oracles, and Rust/Python concurrency design. Acknowledgment of critical review does not imply endorsement.

## Declarations

The human author retains responsibility for the scientific claims. The [AI disclosure](AI_DISCLOSURE.md) describes drafting and verification assistance. The [review guide](REVIEW_GUIDE.md) lists pending approvals and the limits of the public evidence. The derived data are available here. The original execution archives remain unpublished.

## References

The [bibliography](references.bib) gives the publication details. The matrix analysis uses [Iterative Methods for Sparse Linear Systems](https://doi.org/10.1137/1.9780898718003), [An aggregation-based algebraic multigrid method](https://etna.math.kent.edu/vol.37.2010/pp123-146.dir/pp123-146.pdf) and [Algebraic multigrid methods](https://doi.org/10.1017/S0962492917000083). The scope follows ASME VVUQ 1-2022 and NASA-STD-7009B.
