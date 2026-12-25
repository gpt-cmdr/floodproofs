> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.

# Multi-Storm Ensemble Batched Preconditioning and Shared-Hierarchy Coarsening for Semi-Implicit 2D Subgrid Diffusion-Wave Hydrodynamics: Machine-Checked Lean 4 Theory, Analytical Roofline Blueprint, and Measured Linear-Solve and Full-Run Ensemble Benchmarks

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)  
**Document Type:** Living technical report and formal-methods architecture draft (`Track 3` pre-submission draft; default venue: self-published versioned technical report, held from external journal or preprint submission pending human review, `L2` compiled-engine benchmarks, and cross-family referee sign-off).  
**Verification Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` `GATE_PARANOID=1` replay (`L1` exact arithmetic: 12 frozen theorems, 6 non-vacuity witnesses, `0 sorry`, 3-axiom standard allowlist, 6 independent checkers passing; Tier A SLSA attestation runs in GitHub Actions CI upon PR/merge). **The paper distinguishes measurements from projections.** Sections 5.1–5.2 report `MEASURED` compiled-kernel linear-solve benchmarks (CPU `E-MM-PCG` on synthetic 100k/292k/980k-cell grid systems; GPU `Ensemble-AGMG-B` on one anonymized captured 292k-cell and one anonymized captured 980k-cell Newton system). These are single-linear-system benchmarks, not end-to-end runs, stage parity, or `L2` engine parity. Section 5.3 adds an end-to-end GPU prototype test on an unreleased revision. Sections 6, 7.3, and 9 report `MEASURED` full runs of engine version `0.4.0-exp`, which does not implement the Section 4 design. A few later results in Sections 6.5, 6.6, 6.7, 7.3, and 9 come from unreleased development revisions after `0.4.0-exp` and say so where they appear. The full shallow-water results in Section 6.8 also come from unreleased revisions. The `0.4.0-exp` source is public, but the raw logs are not. Every throughput, VRAM, and study wall-time figure in Section 5.5 remains an unmeasured analytical roofline projection (`PENDING-L2`).
**Review Package:** [`CLAIM_MAP.md`](./CLAIM_MAP.md) (line- and heading-anchored evidence ledger), [`REVIEW_GUIDE.md`](./REVIEW_GUIDE.md) (human and coding-agent reproduction guide), [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) (2026–2027 editorial disclosure), [`references.bib`](./references.bib) (bibliography), and [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) (frozen Lean `v4.36.0` proof pack).

---

## Plain-Language Executive Summary

**The problem:** Flood studies rarely run one storm. Engineers run 8 to 50 storms over the same terrain mesh, and running them singly reloads the same terrain tables each time.

**The math:** Storms on one mesh can share work, but not by simple averaging. When storms differ by a factor of 100, an average of the smallest and largest is up to 50.5 times out of balance. The geometric midpoint cuts that to 10. If the storms differ mainly in overall size, two size bands cut it to about 3.2. A shared coarse grid should come from the wettest conditions: one built from a drier storm *can* miss a channel that floods later. A computer proof checker verified the balance figures and the failure example in exact arithmetic.

**What we measured:** In single-equation tests, solving eight storms together on a graphics card was 2.6 to 3.3 times faster per storm on a large mesh, but only 1.4 to 1.6 times faster on an easy one. On a processor, the geometric method never beat a fast direct solver. In complete storm runs, sharing the coarse grid changed some water levels and missed the speed target.

We also timed complete runs of an open-source engine that shares terrain tables between storms. On a 1.5-million-cell mesh during peak rain, 100 storm windows cost \$2.04 with HEC-RAS 7.0.2 on a rented server, \$0.41 with the engine on the same server, and \$0.22 on a graphics card. Part of the card's advantage is its lower hourly price. With the full shallow-water equations, a graphics card was cheapest on all four models tested, 3.4 to 11.7 times below HEC-RAS.

**What to watch for:** Faster explicit flood solvers exist. With the full equations, we estimate one could be 2 to 21 times faster than this engine. Its main value is running existing HEC-RAS models without rebuilding them. Water balance is as good as the solver's accepted error, not exact, and a good balance does not prove that water levels are right. Saved water levels match HEC-RAS exactly on some models and differ by several feet in some cells of others. Our cloud HEC-RAS runs used Wine, a Windows compatibility layer whose slowdown we have not measured.

**What this is not:** Nothing here is field validation, agency acceptance, or a Professional Engineer's sign-off.

---

## Abstract

Operational flood-hazard engineering—such as FEMA Base Level Engineering and NOAA Atlas 14 design-storm studies—executes $B = 8\text{–}50$ return-period or temporal-pattern storms on an identical 2D subgrid watershed mesh. Single-storm semi-implicit 2D diffusion-wave solves are memory-bandwidth starved on sparse triangular backsolves (`TRSV`, $\approx 0.25\text{ FLOP/B}$) and launch-latency limited on datacenter GPUs. Naive single-matrix multi-right-hand-side solves ($A X = R$) are mathematically invalid for heterogeneous flood ensembles because each storm $s \in \{1,\dots,B\}$ produces distinct wetted storage areas $D^{(s)}$ and face conductances $T^{(s)}$ ($A^{(1)} \ne \dots \ne A^{(B)}$). This paper develops and formally verifies the exact-arithmetic mathematical foundation for a **Multi-Storm Ensemble Batched Engine** combining (i) shared-geometry `AoSoA-32×B` state co-scheduling, (ii) **Geometric-Mean Ensemble Preconditioning (`E-MM-PCG`)** enabling BLAS-3 multi-RHS triangular solves (`TRSM`/`GEMM`), and (iii) **Shared Max-Envelope Boolean Prolongation (`Ensemble-AGMG-B8`)**. In Lean `v4.36.0` (`domains/ensemble_batched_precond`, 12 frozen theorems, 6 non-vacuity witnesses, `0 sorry`, 3-axiom standard allowlist, 6-checker `GATE_PARANOID=1` replay), we prove six theorem families (`EN.1`–`EN.6`): entrywise geometric-mean preconditioning $\bar{A} = \bar{D} + \bar{T}$ is SPD SDD M-matrix and satisfies $\frac{1}{\sqrt{R}}\bar{A} \preceq A^{(s)} \preceq \sqrt{R}\bar{A}$ across all $B$ storms (`EN.1`); the geometric mean uniquely minimizes two-sided distortion at $\sqrt{R}$ and yields endpoint condition number $\le \sqrt{R}$ on monotone return-period chains (`EN.2`), whereas arithmetic-mean preconditioning degrades linearly as $(1+R)/2$ (`50.5` vs `10` at $R=100$, `EN.3`); a single surjective Boolean aggregation $\mathbf{P}$ preserves symmetry, SDD M-matrix structure, SPD, exact coarse Laplacian volume conservation $\mathbf{1}^T(\mathbf{P}^T T^{(s)}\mathbf{P}) = \mathbf{0}^T$, total storage conservation, and constant near-nullspace simultaneously for all $B$ storms (`EN.4`), whereas counterexamples show that a template built without an edge that later becomes wet can suffer unbounded preconditioner (`1 + 2W`) and two-grid approximation (`>= W/4`) blowup (`EN.5`); and $G$-cluster logarithmic partitioning of a scalar range reduces per-cluster geometric distortion to $R^{1/(2G)}$, paired with a sound, kernel-evaluated exact-rational verifier applied to a 4-cell, 4-storm coupled return-period watershed (`EN.6`). First measured compiled-kernel linear-solve benchmarks (Section 5) bear on the pre-registered kill-test without completing it. On the GPU, eight storms solved together on one shared max-envelope hierarchy with interleaved `[nnz][B]` values ran `2.58–3.32×` faster per storm than eight sequential own-hierarchy solves on an anonymized captured 980k-cell system: 1,409 MiB solver VRAM, every storm at true relative residual `< 1e-12`, and results bitwise identical to `B = 1` solves on the same hierarchy. An 80%-dry storm converged on the wet envelope hierarchy, consistent with `EN.4`. On a nearly uncoupled captured 292k-cell system, the gain was only `1.35–1.64×`. On a 4-thread CPU with synthetic grids, geometric-mean `E-MM-PCG` cut maximum PCG iterations `2.1–2.2×` against the arithmetic mean on monotone `R = 100` ensembles, as `EN.2`/`EN.3` predict. It gave no gain on non-monotone ensembles and never beat per-storm supernodal factorization (best `0.915×`). The CPU criterion therefore fails in the tested configuration (4 threads, $G = 1$, single linear solves); the pre-registered 8-core, $G = 2$, full-run configuration remains unverified. A subsequent GPU prototype failed all three GPU criteria. It delivered 0.59–1.12× the throughput of independent concurrent storms, ran out of memory at eight storms on DMF_1, and changed saved stages by up to 3.75 ft. The complete Section 4 design and its study-time projections remain untested (`PENDING-L2`). Separately, we report full-output runs of the open-source engine `ras-commander-fast-unsteady` `0.4.0-exp`, which shares geometry but not factorizations or hierarchies, against Native HEC-RAS 7.0.2 on nine hardware tiers (Section 6). On an 86%-wet, 1.51M-cell peak-burst case, 100 storm windows cost \$2.04 with Native and \$0.41 with the engine on the same 32-core server, and \$0.22 on an RTX 6000. The GPU's 9.5× advantage is a cost ratio: 5.4× in throughput times 1.76× in hourly price. The CPU's 5.0× is 3.76× per core-second times 1.33× from cores that Native's memory use left idle. On four converged full shallow-water (SWE-ELM) windows, a GPU was cheapest every time, 3.4–11.7× below Native and 2.5–3.9× below the engine's CPU path. We calculate that an explicit solver at published A10 rates would outrun our A10 batches there by about 2.3–21×. Cloud Native runs used Wine, whose overhead we have not measured. Two-core packing is the cheapest CPU layout, and eight storms on four cores each is a sound default. We bound volume error by the accepted nonlinear residual rather than calling it exact (Section 7), concede where explicit GPU solvers are likely faster (Section 8), and find that merging similar subgrid tables at 1% either saves little or moves water (Section 9).

**Keywords:** semi-implicit 2D diffusion wave; multi-storm flood ensembles; geometric-mean preconditioning; aggregation-based algebraic multigrid; M-matrix conservation; residual-bounded volume balance; HEC-RAS; BLAS-3 multi-RHS; Lean 4 formal verification; roofline analysis.

---

## 1. Introduction: The Single-Storm Bandwidth Wall and Multi-Return-Period Hydraulic Ensembles

Semi-implicit subgrid finite-volume formulations of the 2D shallow-water and diffusion-wave equations (Casulli, 2009; Casulli & Zanolli, 2012; Casulli & Stelling, 2013) convert each timestep into a mildly nonlinear system whose inner linear Jacobian is a symmetric, strictly diagonally dominant (SDD) M-matrix $A = D + T$ (Berman & Plemmons, 1994). Even after aggressive single-storm optimization—multilevel nested dissection sparse Cholesky on multi-core CPUs or aggregation-based algebraic multigrid (AGMG; Notay, 2010; Notay, 2012; Xu & Zikatanov, 2017) on GPUs—single-storm execution runs directly into two architectural walls described by the Roofline model (Williams et al., 2009):

1. **Level-2 BLAS memory-bandwidth starvation:** Sparse triangular solves (`TRSV`) and sparse matrix-vector products (`SpMV`) move matrix values and index arrays from main memory for a single right-hand side, achieving an arithmetic intensity of roughly $0.25\text{ FLOP/B}$—more than an order of magnitude below the ridge point of modern SIMD CPUs and GPUs (Dongarra et al., 1990; Williams et al., 2009).
2. **Repeated static-geometry traffic and kernel-launch latency:** In real engineering flood-hazard studies—including NOAA Atlas 14 precipitation-frequency suites (NOAA, 2024) spanning 10%, 4%, 2%, 1%, and 0.2% annual exceedance probability (AEP) events plus temporal-pattern and calibration ensembles—practitioners run $B = 8\text{–}50$ storms on the **same static 2D mesh, CSR sparsity graph, and subgrid hydraulic property tables (HTABs)**. Sequential single-storm execution reloads static geometry and table metadata $B$ times and pays per-iteration GPU kernel-launch latency $B$ times.

Solving $B$ storms simultaneously invites an appealing shortcut: stack the right-hand sides into a tall skinny matrix $R \in \mathbb{R}^{N \times B}$ and execute a single Level-3 BLAS multi-RHS solve $A X = R$. Section 2 explains why that naive formulation is mathematically invalid for real flood ensembles, and Section 3 establishes the exact algebraic formulation—verified in Lean `v4.36.0` (de Moura & Ullrich, 2021; Mathlib Community, 2020)—that preserves exact per-storm physics while unlocking shared-factorization and shared-hierarchy batching.

![Figure 1. Multi-Storm Ensemble Batched Engine architecture showing L1-proved algebraic blocks (EN.1–EN.6), counterexample guards, and proposed roofline pipeline stages](figures/fig1_ensemble_batched_architecture.svg)

**Figure 1.** Architecture of the Multi-Storm Ensemble Batched Engine. Solid teal blocks indicate exact-arithmetic theorems proved in `domains/ensemble_batched_precond` (`EN.1`–`EN.6`); warm amber blocks indicate machine-checked counterexample guards (`EN.3`, `EN.5`); dashed blocks indicate proposed systems architecture and unmeasured analytical roofline projections (`PENDING-L2`). Status is encoded by fill and border pattern, not by color alone.

---

## 2. Problem Formulation: Why Naive Multi-RHS Fails on Heterogeneous Flood Ensembles

At a synchronized timestep across $B$ ensemble storms on a common finite mesh $\iota$ ($|\iota| = N$), each storm $s \in \{1, \dots, B\}$ produces a nonlinear Casulli residual $\mathbf{V}(\mathbf{z}^{(s)}) + \mathbf{T}^{(s)} \mathbf{z}^{(s)} = \mathbf{b}^{(s)}$ whose Newton linearization is:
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

**Why naive multi-RHS fails:** Because a 10% AEP storm remains largely confined to the incised mainstem channel while a 0.2% AEP flood inundates broad floodplain terraces and activates overbank weir/roadway faces, $d_i^{(s)}$ and $w_{ij}^{(s)}$ vary by one to two orders of magnitude across storms ($A^{(1)} \ne \dots \ne A^{(B)}$). Substituting a single frozen matrix $A^{(1)} X = R$ changes the discrete hydraulic equations and breaks mass conservation and water-surface parity.

**The route-around formulation:** Retain the **exact** per-storm operator $A^{(s)}$ inside every residual and matrix-vector product, so converged solutions $\Delta \mathbf{z}^{(s)}$ satisfy each storm's true linear system $A^{(s)} \Delta \mathbf{z}^{(s)} = \mathbf{r}^{(s)}$ to full Krylov tolerance (Saad, 2003), while sharing ONLY the **preconditioner factorization** $\bar{A} = \bar{L}\bar{L}^T$ (Path A: `E-MM-PCG`) or the **prolongation topology** $\mathbf{P}$ (Path B: `Ensemble-AGMG-B8`). Both paths require machine-checked spectral and conservation guarantees across all $B$ heterogeneous operators simultaneously.

---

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

Why use the entrywise geometric mean rather than the arithmetic average $\bar{A}_{\text{arith}} = \frac{1}{2}(A_{\text{lo}} + A_{\text{hi}})$? Three theorems settle this completely:

**Theorem `EN.2a` (`geometric_mean_unique_minimax`).** For any positive interval $0 < \underline{a} \le \overline{a}$ (`PositiveRangeValid`), $m^* = \sqrt{\underline{a}\,\overline{a}}$ achieves exact worst-case two-sided distortion
$$
\max\!\left(\frac{m^*}{\underline{a}},\; \frac{\overline{a}}{m^*}\right) = \sqrt{\frac{\overline{a}}{\underline{a}}},
$$
and **uniquely** minimizes $\max(m / \underline{a}, \overline{a} / m)$ over all $m > 0$: every $m \ne m^*$ satisfies $\sqrt{\overline{a}/\underline{a}} < \max(m/\underline{a}, \overline{a}/m)$.

**Theorem `EN.2b` (`monotone_return_period_sqrt_kappa`).** For Loewner-ordered endpoint operators $(\underline{d}, \underline{w}) \le (\overline{d}, \overline{w})$ spanning contrast ratio $R \ge 1$ (`MonotoneEndpointsValid`), $\bar{A}$ sandwiches both extremes:
$$
\frac{1}{\sqrt{R}}\,\bar{A} \;\preceq\; A_{\text{lo}} \;\preceq\; \bar{A} \;\preceq\; A_{\text{hi}} \;\preceq\; \sqrt{R}\,\bar{A},
$$
reducing the generalized Rayleigh condition number of BOTH extreme storms (and of every intermediate one-sided storm satisfying $A_{\text{lo}} \preceq A^{(s)} \preceq \bar{A}$ or $\bar{A} \preceq A^{(s)} \preceq A_{\text{hi}}$) from $R$ down to $\sqrt{R}$.

*Scope caveat (explicit in Section 11):* In a $B \ge 3$ ensemble where two spatial subregions saturate out of order (for example, region 1 reaches $\overline{d}_1$ while region 2 remains at $\underline{d}_2$ in an intermediate storm), that intermediate storm stays bounded by $\kappa \le R$ via `EN.1`, not necessarily $\sqrt{R}$, unless storms are clustered along the dominant scaling direction.

**Theorems `EN.3a` and `EN.3b` (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`).** Hypothesis-free parametric $2 \times 2$ SPD SDD M-matrix counterexamples prove that for **every** $R > 1$, taking $A_1 = \operatorname{diag}(1, 1)$ and $A_2 = \operatorname{diag}(1, R)$, the arithmetic-mean preconditioner $A_{\text{arith}} = \frac{1}{2}(A_1 + A_2)$ suffers exact Rayleigh condition ratio $(1 + R)/2$ on $A_1$ (linear in $R$), whereas $A_{\text{geom}}$ achieves $\sqrt{R} < (1 + R)/2$ on both $A_1$ and $A_2$. At $R = 100$, $\kappa(A_{\text{arith}}^{-1} A_1) = 50.5$ versus $\kappa(A_{\text{geom}}^{-1} A_1) = 10.0$—a **$5.05\times$ condition-number penalty**. The standard conjugate-gradient convergence bound scales with the square root of that ratio, $\sqrt{5.05} \approx 2.25$ (Saad, 2003). This compares bounds, not iteration counts: on this $2 \times 2$ example conjugate gradients finishes in at most two iterations with either preconditioner.

![Figure 2. Exact L1 condition-number scaling of arithmetic mean (1+R)/2 vs geometric mean sqrt(R) and G-cluster logarithmic partitioning R^(1/(2G))](figures/fig2_spectral_minimax_and_clustering.svg)

**Figure 2.** Exact analytical scaling curves verified by Lean theorems `EN.1`, `EN.2`, `EN.3`, and `EN.6` over dynamic range $R \in [1, 100]$. At $R = 100$, arithmetic-mean preconditioning hits $50.5$, single-cluster geometric-mean preconditioning drops to $10.0$, $G = 2$ logarithmic clusters reduce the bound to $100^{1/4} \approx 3.16$, and $G = 3$ clusters reach $100^{1/6} \approx 2.15$. The cluster curves are proved for a scalar range; they apply to storms only if the storms differ by a common scale factor (Section 3.4).

### 3.3 Shared Max-Envelope Boolean Prolongation and Exact Volume Conservation (`EN.4`) with Dry-Edge Blowup Counterexamples (`EN.5`)

In GPU algebraic multigrid (`Ensemble-AGMG-B8`; Notay, 2010), constructing and storing $B$ independent aggregation hierarchies destroys index sharing and forces separate kernel launches per storm. Instead, construct **one** surjective piecewise-constant Boolean aggregation map $\operatorname{agg} : \iota \to \kappa$ (prolongator $P_{i, I} = \mathbf{1}_{\operatorname{agg}(i) = I}$) from the max-wetness envelope matrix $A^{\max}$, and apply the exact same $\mathbf{P}$ to every storm $s \in \text{Fin } B$. The envelope is built from conductances and storages, not from matrix entries: $w^{\max}_{ij} = \max_s w^{(s)}_{ij}$, $d^{\max}_i = \max_s d^{(s)}_i$, and $A^{\max} = \operatorname{diag}(d^{\max}) + \operatorname{lapMat}(w^{\max})$. (An entrywise maximum of the matrices would be wrong: off-diagonal entries are negative, so the maximum would drop edges that are wet in only some storms.)

**Theorem `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`).** Under `SharedHierarchyValid` (surjective $\operatorname{agg}$, positive storages $d_i^{(s)} > 0$, symmetric nonnegative conductances $w_{ij}^{(s)} \ge 0$), for **every** storm $s \in \text{Fin } B$ simultaneously, the Galerkin coarse matrix $A_c^{(s)} = \mathbf{P}^T A^{(s)} \mathbf{P}$ and coarse Laplacian $T_c^{(s)} = \mathbf{P}^T T^{(s)} \mathbf{P}$ satisfy:
1. $A_c^{(s)}$ is a symmetric SDD M-matrix with exact aggregated storage margin $d_c^{(s)}(I) = \sum_{\operatorname{agg}(i)=I} d_i^{(s)} > 0$;
2. $A_c^{(s)}$ is strictly positive definite (`IsStrictPosDef`);
3. **Exact coarse discrete volume conservation:** $\forall J \in \kappa,\; \sum_{I \in \kappa} (T_c^{(s)})_{I, J} = 0$ (i.e., $\mathbf{1}^T (\mathbf{P}^T T^{(s)} \mathbf{P}) = \mathbf{0}^T$—the coarse operator itself creates or loses no water, in exact arithmetic; Section 7 covers the volume balance of computed solutions);
4. **Exact total storage conservation:** $\sum_{I \in \kappa} d_c^{(s)}(I) = \sum_{i \in \iota} d_i^{(s)}$;
5. **Exact energy of constant vectors:** $\forall c \in \mathbb{R},\; (c\mathbf{1})^T A_c^{(s)} (c\mathbf{1}) = c^2 \sum_{i \in \iota} d_i^{(s)}$, the same as on the fine grid. Only the coarse Laplacian sends constants to zero; the theorem does not bound this storage energy near zero.

**What can go wrong without the envelope (`EN.5a`, `EN.5b`).** Two hypothesis-free parametric counterexamples show failures that *can* occur when an edge is dry in a smaller template storm ($w^{(1)} = 0$) but strongly coupled ($w^{(2)} = W > 0$) in a larger flood:
- **Theorem `EN.5a` (`dry_edge_zero_envelope_precond_blowup`):** On a 2-cell system ($d = (1, 1)$), omitting storm-2 conductance $W > 0$ from the reference preconditioner $\bar{A}$ makes the preconditioned Rayleigh quotient on $(1, -1)$ equal $1 + 2W$ (arbitrary blowup; exact value $2{,}000{,}001$ at $W = 10^6$).
- **Theorem `EN.5b` (`dry_edge_non_envelope_coarse_blowup`):** On a 3-cell system ($d^{(2)} = (1, 1, W)$, $w^{(2)}_{01} = W$, $w^{(2)}_{12} = 0$), a single-storm aggregation $\operatorname{agg}_{\text{bad}}$ built when edge $(0, 1)$ is dry merges $\{1, 2\}$ and splits the storm-2 strong edge $(0, 1)$. For the smooth storm-2 vector $\mathbf{v} = (1, 1, 0)$ ($\mathbf{v}^T A^{(2)} \mathbf{v} = 2$), **every** coarse vector $\mathbf{y} \in \mathbb{R}^2$ suffers an AMG two-grid diagonal-norm approximation ratio (Xu & Zikatanov, 2017)
  $$
  \frac{\|\mathbf{v} - \mathbf{P}_{\text{bad}}\mathbf{y}\|_{D_{A^{(2)}}}^2}{\mathbf{v}^T A^{(2)} \mathbf{v}} \;\ge\; \frac{W}{4} \;\longrightarrow\; \infty,
  $$
  whereas the aggregation $\operatorname{agg}_{\text{env}}$ with groups $\{0, 1\}$ and $\{2\}$, which keeps the wet edge inside one group, represents $\mathbf{v}$ with error $0$.

**Scope of the counterexamples.** `EN.5b` proves that *one* aggregation, which splits the wet edge, fails on one test vector. It does not prove that every template chosen without the envelope fails, since such a template could happen to group cells 0 and 1, nor that the envelope is the only safe choice. The max-envelope rule is a design choice that lets the aggregation see every edge that is wet in any storm.

### 3.4 $G$-Cluster Logarithmic Partitioning and Computable Exact-Rational Verification (`EN.6`)

When an ensemble spans $R = 100$ (e.g., 10% through 0.2% AEP), partitioning the storms into $G \in \{2, 3\}$ contiguous log-ratio clusters can further compress the preconditioned spectrum at modest factorization cost. The theorem below covers a *scalar* range $[1, R]$. It carries over to storm matrices only when every entry scales by one common factor per storm. Storms whose entries vary independently may need more clusters or a wider factor: for three diagonal storms $(1,1)$, $(100,1)$, and $(100,100)$, any two-cluster split puts two storms with a contrast of 100 in one entry together, so the factor stays at 10. That general case is open (`PENDING-L2`).

**Theorem `EN.6a` (`log_cluster_partition_bound`).** Under `LogClusterValid` ($G \ge 1, R \ge 1$), setting per-cluster ratio $\gamma = R^{1/G}$ and bin boundaries $b_k = R^{k/G}$ ($k = 0, \dots, G$) satisfies $\gamma \ge 1$, $\gamma^G = R$, $\sqrt{\gamma} = R^{1/(2G)}$, covers every $a \in [1, R]$ within two-sided geometric factor $R^{1/(2G)}$ of its bin geometric midpoint $m_k = \sqrt{b_k b_{k+1}}$, and strictly improves upon $\sqrt{R}$ whenever $R > 1$ and $G \ge 2$. At $R = 100$ and $G = 2$, the two-sided bound drops from $10$ to $100^{1/4} \approx 3.162$.

**Theorems `EN.6b`–`EN.6d` (Computable `Rat` Verifier and Derived 4-Cell, 4-Storm Coupled Watershed).** Following a *Modularize / Memoize / Program / Derive* proof architecture, `Spec/EnsembleBatchedPrecond.lean` defines a computable exact-rational checker `verifyEnsembleCert` (using structurally recursive `finAll` over `Fin n` and `Fin B`) and proves its soundness once (`EN.6b`, `verifyEnsembleCert_sound`). We then derive a coupled 4-cell channel-to-floodplain transect (`mkReturnPeriodEnsemble`: incised mainstem cell 0 at constant storage $100$, inner bench $4\text{–}36$, mid floodplain $1\text{–}64$, outer basin $1\text{–}100$, and three coupled faces with $R = 100$ across 4 return-period storms). `EN.6c` (`returnPeriod4_checker_verified`) discharges `verifyEnsembleCert mkReturnPeriodEnsemble 10 100 = true` directly inside Lean's kernel via `norm_num`, and `EN.6d` (`returnPeriod4_geom_beats_arith_bound`) composes `EN.6b` + `EN.6c` to establish uniform $[1/10, 10]$ equivalence across all 4 storms and endpoint $\kappa \le 10$ for the geometric mean, contrasted against exact Rayleigh condition ratio $50.5$ for the arithmetic mean on the 10-year storm.

---

## 4. Proposed Ensemble Solver Architecture (Analytical Design, `PENDING-L2`)

This section translates the `L1` invariants (`EN.1`–`EN.6`) into a concrete CPU/GPU systems blueprint. **Two kernels have since been prototyped and benchmarked at the single-linear-system level:** the CPU geometric-mean `E-MM-PCG` path of Section 4.2 (single cluster, $G = 1$) and the GPU shared frozen-$\mathbf{P}$ path of Section 4.3. Section 5 reports those results. The `AoSoA-32×B` assembly layout (Section 4.1), $G \ge 2$ clustering, tensor-core backsolves, and the 1D–2D overlap (Section 4.4) remain unbuilt (`PENDING-L2`).

### 4.1 Shared-Geometry `AoSoA-32×B` Memory Layout and Bandwidth Sharing

Co-scheduling $B = 8$ storms in lockstep with batch-inner state layout `z[cell][0..7]` allows static mesh geometry, CSR index arrays (`row_ptr`, `col_idx`), and 30-knot `AoSoA-32` subgrid HTAB arrays to be read once and broadcast across all $B$ storm lanes:
- **CPU SIMD-per-storm (`B = 4` AVX2 / `B = 8` AVX-512):** Each FP64 SIMD lane processes one storm on the same cell/face index, eliminating cross-cell gather shuffles during forcing and assembly.
- **GPU VRAM sharing:** Rather than duplicating static mesh/HTAB arrays across $B$ independent processes, a single shared geometry image serves all $B = 8$ state vectors, analytically projected to fit 8 simultaneous 980k-cell storms in $\approx 3.4\text{ GB}$ VRAM (versus $\approx 14.4\text{ GB}$ for 8 independent copies, which exceeds 6 GB consumer GPUs).

### 4.2 Geometric-Mean `E-MM-PCG` with BLAS-3 `TRSM`/`GEMM` and Tensor-Core Backsolves

For small-to-medium meshes or high-contrast torture matrices where direct Cholesky dominates:
1. Partition the $B$ storms into $G \in \{1, 2, 3\}$ dynamic log-ratio clusters (`EN.6a`).
2. On each cluster's wet-union active graph (guarding against `EN.5a` dry-edge omission by placing a positive floor on intermittently active edges), assemble ONE geometric-mean SPD M-matrix $\bar{A}_g$ (`EN.1`, `EN.2`) and compute ONE sparse Cholesky factorization $\bar{A}_g = \bar{L}_g \bar{L}_g^T$ (amortizing factorization cost by $B/G$).
3. Solve all $B_g$ exact storm linear systems $A^{(s)} \Delta \mathbf{z}^{(s)} = \mathbf{r}^{(s)}$ simultaneously via batched preconditioned conjugate gradient, applying ONE packed Level-3 BLAS multi-RHS triangular solve $\bar{L}_g Y = R \in \mathbb{R}^{N \times B_g},\; \bar{L}_g^T Z = Y$ (`TRSM`/`GEMM`, lifting backsolve arithmetic intensity from $\approx 0.25\text{ FLOP/B}$ toward $\approx 2.0\text{ FLOP/B}$ at $B_g = 8$ and unlocking CPU AVX-512 `DGEMM` and datacenter GPU FP64 Tensor-Core backsolves; Dongarra et al., 1990).

### 4.3 Shared Frozen-$\mathbf{P}$ `Ensemble-AGMG-B8` and Launch-Floor Amortization

For larger meshes ($N \ge 1\text{M}$) or widely divergent storms where iterative multigrid dominates:
1. Build ONE unscaled Boolean prolongation hierarchy $\{\mathbf{P}_\ell\}$ on the max-envelope operator $A^{\max}$ of Section 3.3, assembled from the largest storage and conductance over the storms. By `EN.4`, in exact arithmetic $\mathbf{P}_\ell^T A_\ell^{(s)} \mathbf{P}_\ell$ is a symmetric, SPD, SDD M-matrix whose Laplacian part has zero column sums, on every coarse level for every storm $s$, even when smaller storms are largely dry inside a coarse aggregate; `EN.5b` shows the coarse-grid approximation failure that the envelope is meant to avoid.
2. Share CSR pointers and coarse-prolongation indices across all $B = 8$ storms while interleaving numerical matrix values as `[nnz][8]`, executing fused batched Chebyshev smoothers, batched `SpMV`, and a batched persistent coarse-grid megakernel to cut kernel-launch overhead by $B\times$. (Measured in Section 5.2: the prototype issues `6.7–7.5×` fewer graph launches for $B = 8$ than for eight sequential solves. The interleaved layout's advantage over a blocked `[B][nnz]` layout comes from memory coalescing, not from launch count, which is identical for the two layouts.)

### 4.4 Double-Buffered 1D–2D Cross-Storm Overlap and Minimal-Cut Interface

On coupled 1D–2D watersheds with hydraulic structures (bridges, culverts, inline weirs, lateral links), interface cells typically represent $< 0.5\%$ of the 2D mesh (`200–5,000` cells, `1.6–40 KB`). Gathering/scattering strictly on the minimal-cut interface via pinned host-device buffers and splitting $B = 8$ storms into two sub-batches of 4 (`B_A`, `B_B`) lets the GPU advance 2D steps for `B_A` while the host CPU concurrently executes 1D cross-sections, structure hydraulics, and asynchronous output compression for `B_B`.

---

## 5. Measured Linear-Solve Benchmarks, Kill-Test Scorecard, and Analytical Roofline Projections

> **EPISTEMIC NOTICE — TWO KINDS OF NUMBERS:**
> Sections 5.1–5.2 report **measured** compiled-kernel benchmarks of one Newton linear system per storm: wall-clock medians, iteration counts, residuals, VRAM, and launch counts from internal job logs. They are **not** end-to-end flood runs, **not** stage or water-surface parity, **not** `L2` engine parity, and **not** proved by Lean 4. The isolated GPU ensemble solver and its benchmark program are now in the public engine repository (Declarations), but the CPU benchmark, the captured systems, and the job logs are not, so a reader cannot yet reproduce the numbers. Section 5.3 tests a later shared-hierarchy prototype end to end. Section 6 benchmarks the ordinary independent solvers. Section 5.5 keeps the original **unmeasured** analytical roofline projections (`PENDING-L2`), annotated where a measurement now contradicts or bounds them.

### 5.1 Measured CPU `E-MM-PCG` (Synthetic Grid Systems, 4 Threads)

**Setup.** A Rust benchmark of the Section 4.2 path (engine development revision `e699697`; internal job `117257`) ran on one 8-core Intel Core i7-11700K node limited to 4 threads. Both the per-storm baseline and the shared preconditioner use the same parallel supernodal sparse Cholesky (`faer`). The baseline is $B$ independent numeric factorizations plus $B$ single solves. `geo` is one factorization of the entrywise geometric mean $\sqrt{\text{lo}\cdot\text{hi}}$ of the ensemble envelope, followed by batched PCG on all $B$ exact storm operators; each preconditioner application is one multi-column (BLAS-3) solve over the storms still iterating. `arith` is the same with $(\text{lo}+\text{hi})/2$. Every storm is solved to relative residual `1e-10` with a single cluster ($G = 1$).

Systems are three synthetic subgrid diffusion-wave grid systems (100,000, 292,068, and 980,316 cells: an incised sinuous channel, ponds, dry upland with a 2% storage floor, 1% breakline slivers, diagonal faces on a quarter of the cells, and an imposed-stage outlet; Fourier numbers about `1e-3` to `1e3`). Two ensemble types are tested:
- **`mono`:** a Loewner-monotone return-period chain; storm $s$ scales every entry by $R^{t_s u}$ with $t_s = s/(B-1)$ and $u \in [0.25, 1]$ per entry.
- **`mixed`:** each storm scales each entry independently by $R^{v}$, $v \sim U[0,1]$.

**Table 2.** Measured CPU results, 980k-cell synthetic system, $B = 8$ (iterations are max / mean over storms).

| Ensemble | $R$ | `geo` PCG iters | `arith` PCG iters | `geo` ms / storm | Per-storm direct ms / storm | `geo` vs direct throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `mono` | 4 | 12 / 8.9 | 14 / 9.1 | 363.2 | 332.1 | `0.915×` |
| `mono` | 16 | 17 / 12.1 | 26 / 14.5 | 509.8 | 320.8 | `0.63×` |
| `mono` | 100 | 26 / 16.5 | 55 / 25.8 | 810.8 | 322.7 | `0.40×` |
| `mixed` | 4 | 21 / 20.1 | 21 / 20.1 | 669.8 | 327.9 | `0.49×` |
| `mixed` | 16 | 44 / 41.8 | 43 / 41.2 | 1,353.7 | 320.3 | `0.24×` |
| `mixed` | 100 | 105 / 99.6 | 102 / 96.6 | 3,192.6 | 327.1 | `0.10×` |

**Findings.**
1. **`EN.2`/`EN.3` direction confirmed on monotone chains.** At $R = 100$ the geometric mean needed 26 maximum PCG iterations against 55–57 for the arithmetic mean on all three system sizes (`2.12–2.19×`; `2.15×` at 292k). Mean iterations fell `1.56–1.60×`. This is close to the $\sqrt{5.05} \approx 2.25$ scaling of the standard convergence bound at the `EN.3b` condition numbers; the theorem itself says nothing about iteration counts.
2. **No gain on non-monotone ensembles.** On `mixed` ensembles the geometric and arithmetic means were within ±4% of each other, and iterations grew to about 100 at $R = 100$. This is the Section 11 scope caveat in practice: intermediate storms that saturate out of order are bounded only by $\kappa \le R$, so clustering along the dominant scaling direction is required before `E-MM-PCG` can help.
3. **Honest CPU regime boundary.** `E-MM-PCG` never beat per-storm direct factorization in any tested configuration, including $B \in \{4, 8\}$, all three sizes, and $R \in \{4, 16, 100\}$; the best case was `0.915×` (980k, `mono`, $R = 4$, $B = 8$). The cause is the speed of the direct baseline:
   - one 4-thread supernodal factorization at 980k cells cost 264–308 ms (one outlier at 886 ms);
   - a single-column backsolve cost 120–124 ms;
   - one grouped 8-column backsolve cost 174–221 ms, or 22–28 ms per storm per application.

   One PCG iteration costs about 27.5 ms per storm and the batch runs until its slowest storm converges. Shared factorization therefore breaks even only below about 11 PCG iterations, which only tightly clustered monotone ensembles reach (below $R = 4$; untested). On CPU, `E-MM-PCG` belongs to narrow storm clusters. Wide-contrast ensembles belong on the GPU shared-hierarchy path (Section 5.2).

### 5.2 Measured GPU `Ensemble-AGMG-B` (Captured 292k- and 980k-Cell Systems)

**Setup.** A CUDA benchmark of the Section 4.3 path (engine development revision `b532cb8`; internal jobs `117443`–`117448`) builds one shared max-envelope pairwise-aggregation hierarchy for all $B$ storms. It applies batched Galerkin coarse operators on the shared pattern and runs batched PCG with a Chebyshev (degree 2) smoothed V-cycle and a per-storm active mask. Fixed-order reductions make each batched storm bitwise identical to a $B = 1$ solve on the same hierarchy.

Two Newton systems captured from real production 2D models were tested, identified here only by size:
- **980k:** 980,635 cells, 3.07M upper nonzeros, 1.82M wet couplings;
- **292k:** 292,677 cells, 0.93M upper nonzeros, only 2,076 wet couplings at the captured step, so nearly uncoupled.

Each system has eight storms:
- storm 7 is the captured system itself (the wettest, 500-year-like envelope);
- storms 1–6 form a Loewner-monotone chain below it, scaled by $R^{-(1 - t_s)u}$;
- storm 0 is an **80.3%-dry storm**: dry cell blocks keep 2% storage and lose every dry-dry coupling.

The baseline is eight sequential $B = 1$ solves, each on its own hierarchy. Timings are solve-phase medians of 3 solves after a warm-up, with the hierarchy frozen across repeats as it would be across time steps; hierarchy setup is reported separately. Every storm reached true relative residual `< 1e-12`, recomputed on the host. Two GPUs were used: NVIDIA GeForce GTX 1660 Ti (6 GB, 288 GB/s) and NVIDIA Quadro P2200 (5 GB, 200 GB/s).

**Table 3.** Measured GPU solve-phase results, $B = 8$ interleaved `[nnz][B]` against 8 sequential own-hierarchy $B = 1$ solves (ms per storm; `bl` is the blocked `[B][nnz]` speedup; $\Delta x$ is the maximum absolute difference from the own-hierarchy $B = 1$ solution).

| System | $R$ | 1660 Ti $B{=}1$ → $B{=}8$ | 1660 Ti speedup (`bl`) | P2200 $B{=}1$ → $B{=}8$ | P2200 speedup (`bl`) | Mean iters $B{=}1$ / $B{=}8$ | Max $\Delta x$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 980k | 2 | 341.9 → 117.1 | **`2.92×`** (`1.19×`) | 801.8 → 241.4 | **`3.32×`** (`1.34×`) | 34.6 / 34.1 | `1.1e-14` |
| 980k | 10 | 360.4 → 129.2 | **`2.79×`** (`1.21×`) | 848.1 → 266.5 | **`3.18×`** (`1.36×`) | 36.2 / 35.6 | `2.3e-14` |
| 980k | 100 | 402.1 → 155.6 | **`2.58×`** (`1.22×`) | 947.7 → 320.8 | **`2.95×`** (`1.38×`) | 39.5 / 39.2 | `1.2e-13` |
| 292k | 2 | 14.0 → 8.9 | `1.57×` (`1.39×`) | 22.9 → 14.0 | `1.64×` (`1.34×`) | 15.1 / 15.1 | `3.6e-14` |
| 292k | 10 | 13.9 → 9.4 | `1.48×` (`1.35×`) | 20.6 → 14.7 | `1.40×` (`1.19×`) | 15.0 / 15.4 | `2.6e-13` |
| 292k | 100 | 13.8 → 9.4 | `1.47×` (`1.35×`) | 20.4 → 15.1 | `1.35×` (`1.18×`) | 14.9 / 15.1 | `2.7e-13` |

**Findings.**
1. **980k-cell system: `2.58–3.32×` per storm** for $B = 8$ interleaved, with mean iterations 0.6–1.7% *below* the own-hierarchy baseline (`39.2` vs `39.5` at $R = 100$). $B = 4$ (two batches of four) reached `2.15–2.34×`.
2. **Shared-hierarchy memory and setup.** At 980k cells, the 8-storm solver held 1,409 MiB of VRAM (device peak 1,502–1,512 MiB). Eight co-resident own hierarchies would need 2,184–2,222 MiB. Building one shared hierarchy took 0.60–0.70 s against 4.5–5.1 s for eight own hierarchies (about 7×). $B = 8$ issued 116–142 CUDA-graph launches against 866–948 for eight sequential solves (`6.7–7.5×` fewer).
3. **Interleaved vs blocked.** Launch counts and setup are identical for the two layouts. The interleaved layout's `2.58–3.32×` against the blocked layout's `1.19–1.38×` at 980k cells comes from coalesced access to each nonzero's $B$ storm values.
4. **Live consistency with `EN.4`/`EN.5b`.** The 80.3%-dry storm converged on the wet max-envelope hierarchy in 18–20 iterations at 980k cells, fewer than on its own hierarchy (21–22), with no coarse-grid collapse. This is evidence consistent with the theorems, not a proof that the compiled kernels satisfy their hypotheses.
5. **Exactness.** Every batched storm was bitwise identical to a $B = 1$ solve on the same shared hierarchy (identical iteration counts). Differences from the own-hierarchy $B = 1$ solutions stayed at or below `2.7e-13`.
6. **GPU regime boundary.** On the nearly uncoupled 292k-cell system (about 15 iterations, 14–23 ms per storm, a 4-level hierarchy with operator complexity 1.001), batching gained only `1.35–1.64×`. Small or weakly coupled systems are launch- and latency-floor bound even after batching.

**Provenance note.** In the two 292k-cell GPU jobs, the bench item passed its own checks, but the job also ran the engine's unit tests. One single-storm solver test, which checks the error path for a missed tolerance, failed on both the ensemble revision and its base revision, so the job reported a non-zero overall status. The ensemble unit tests, including the bitwise batched-against-single comparison, passed.

### 5.3 Pre-Registered Kill-Test Scorecard

**Table 4.** Section 5.4 criteria applied to the configurations tested. The CPU row uses Section 5.1. The other measurements come from full-output diffusion-wave runs of an unreleased `Ensemble-AGMG-B` prototype on a 6 GB GTX 1660 Ti.

| Pre-registered criterion | Measured | Verdict |
| :--- | :--- | :--- |
| $\ge 3.0\times$ CPU storms/hr over matched single-storm execution | Linear solves only: `0.10–0.915×` against per-storm supernodal direct solves (best: 980k, `mono`, $R = 4$, $B = 8$) | **FAIL in the tested configuration** (4 threads, $G = 1$, single linear solves, synthetic systems). The pre-registered 8-core, $G = 2$, full-run configuration is **NOT TESTED** and remains unverified. |
| $\ge 2.5\times$ GPU storms/hr | `0.59–1.12×` against independent concurrent solves in six completed pairs (0.588–1.125× in the timing log). At $B=8$, GalIs rose from 241 to 272 storms/h and UPGU1 fell from 41 to 26. | **FAIL** |
| 8-storm VRAM $\le 3.6\text{ GB}$ at 980k cells | DMF_1 (980,635 cells), $B=8$. Shared execution reached 5,718 MiB and ran out of local-grid workspace at 240 simulated seconds. Neither mode completed the batch. | **FAIL** |
| Stage parity `< 1e-11` length units | Maximum absolute saved water-level difference from independent execution, in feet, was 0.000061 on Cummins2D, 0.306 on GalIs and 3.751 on DMF_1 ($B=4$). | **FAIL** |
| Public 8-storm suite, matched `1e-12` tolerance, $G=2$ | CPU used synthetic systems, `1e-10`, $G=1$ and four threads. The GPU prototype used plan windows, storm-specific stopping and $B=2,4,8$. | **PROTOCOL DEVIATION** |

**Why the kernel result did not transfer.** Section 5.2 compares isolated solves against sequential execution. Here each baseline storm already has a concurrent session. Timing includes startup through HDF5 completion. Summed hierarchy setup time fell about 12–85× across completed pairs, but independent builds overlap. Those sums cannot be subtracted from elapsed time. In the two completed eight-storm pairs, sampled peak memory fell about 20–27% (UPGU1, 4,138 to 3,334 MiB and GalIs, 4,586 to 3,336 MiB). On Cummins2D the prototype completed four storms in 5,454 MiB where independent execution lost a lane. This establishes a capacity gain only. The missing comparison used an identical-forcing baseline lane.

On the UPGU1 rain ladder, the shared solver delivered 0.59× at four storms and 0.62× at eight. Lanes wait for slower peers and masked lanes still incur work. GalIs at eight storms was the sole speedup, with a concurrent CPU build during baseline timing. These are exploratory single timings. Across physical cells, 23 of 533,639 on GalIs and 21 of 980,635 on DMF_1 exceeded 0.01 ft at worst. No shared result digest matched independent execution. These differences compare two engine paths, without establishing agreement with Native.

We recorded four tested-configuration failures in [the campaign ledger](../../registry/campaign_ledger.json) under `ensemble-batched-precond-kill-test`. The exact public protocol remains outstanding. Keep sharing off for heterogeneous Atlas 14 or stochastic storm transposition (SST) ladders and for bitwise work. Homogeneous calibration sweeps or narrow intensity bands on memory-limited cards warrant a paired pilot only. Their benefit remains a hypothesis.

### 5.4 Pre-Registered Kill-Test Definition

**Pre-registered 1-day empirical kill-test:** Prototype `B = 8` shared-geometry `AoSoA-32×8` assembly plus geometric-mean $\bar{L}$ BLAS-3 `TRSM` PCG ($G = 2$) on a public 8-storm return-period 2D test suite at matched residual tolerance (`1e-12`). **Pass criterion:** $\ge 3.0\times$ CPU storms/hr over matched single-storm execution, $\ge 2.5\times$ GPU storms/hr, 8-storm VRAM $\le 3.6\text{ GB}$ at 980k cells, and exact stage parity within stated `L2` tolerance (`< 1e-11` length units). Failure on any criterion falsifies the corresponding roofline projection and must be logged in `registry/campaign_ledger.json`.

### 5.5 Analytical Roofline Projections (Unmeasured; `PENDING-L2`)

> **EPISTEMIC NOTICE — ANALYTICAL ROOFLINE PROJECTIONS ONLY (UNMEASURED; `PENDING-L2`):**
> Every throughput (`storms/hr`), VRAM footprint, effective per-storm wall time, and 50-storm Atlas 14 study duration in Table 1 is an **analytical Roofline model projection** (Williams et al., 2009) derived from published hardware peak bandwidth/compute specifications and representative 980k-cell, 5,400-step single-storm scaling anchors—**NOT** a measured benchmark of a compiled ensemble engine, and **NOT** proved by Lean 4.

| Platform & Projected Engine Mode | Projected Batch $B$ | Projected Eff. Time / Storm (980k, 5,400 steps) | Projected Throughput (Storms / Hr) | Projected 50-Storm Atlas 14 Study | Evidence Status |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Reference single-storm CPU baseline (4–8 cores) | 1 | `~3,900 s` | `~0.92` | `~54.2 hr` | Analytical baseline anchor (`PENDING-L2`) |
| Single-storm sparse direct CPU (`faer`, 8 cores, prior wave) | 1 | `~240–650 s` | `~5.5–15.0` | `~3.3–9.0 hr` | Analytical baseline anchor (`PENDING-L2`) |
| Projected 8-core CPU (`E-MM-PCG`, $B=8$, $G=2$) | 8 | `~32–44 s` | `~82–112` | `~27–37 min` | **Analytical Roofline Projection (`PENDING-L2`)** |
| Projected 6 GB consumer GPU (`Ensemble-AGMG-B8` / `E-MM-PCG`, `~3.4 GB` VRAM) | 8 | `~50–67 s` | `~54–72` | `~42–56 min` | **Analytical Roofline Projection (`PENDING-L2`)** |
| Projected A100 SXM (`FP64-TC E-MM-PCG` / `Ensemble-AGMG`) | 8–16 | `~6.5–9.0 s` | `~400–554` | `~5.4–7.5 min` | **Analytical Roofline Projection (`PENDING-L2`)** |
| Projected H100 SXM (`FP64-TC E-MM-PCG` / `Ensemble-AGMG`) | 8–16 | `~3.0–4.3 s` | `~840–1,200` | `~2.5–3.6 min` | **Analytical Roofline Projection (`PENDING-L2`)** |

**Measurement annotations to Table 1:**
- **Projected 8-core CPU `E-MM-PCG` row:** unverified, with an adverse signal. Section 5.1 measured at most `0.915×` the per-storm direct baseline, but in a different configuration from this row (4 threads, $G = 1$, single linear solves, synthetic systems). That measurement neither confirms nor contradicts the row's 8-core, $G = 2$, full-run `~82–112` storms/hr. Do not quote the row until a matching run exists.
- **Projected 6 GB consumer GPU row:** VRAM is bounded from below by measurement (1.41 GB for the 8-storm linear solver alone). Per-storm wall time and storms/hr for a full 5,400-step run remain unmeasured; the measured `2.58–3.32×` solve-phase gain at 980k cells covers only the linear solver. The prototype in Table 4 exceeded the memory budget before completing eight DMF_1 storms.
- **A100/H100 rows:** unmeasured.
- **Full runs of the existing engine are far slower than these projections (adverse signal).** The rows assume 1.2–1.7 ms per step per storm on an A100 and 5.9–8.1 ms on eight CPU cores (projected time divided by 5,400 steps). On the similar-sized DMF_1 mesh (0.98M cells, 627 steps; Section 6), engine `0.4.0-exp` took 47 ms per step per storm on an A100 (batch of eight) and 546 ms on eight Genoa cores. Those are about 28–39 and 67–92 times the projected values, and the CPU figure is also 5–12 times the table's own single-storm `faer` anchor. That engine is not the proposed design, and step difficulty differs between models, so this does not refute the rows. It does mean the design would have to improve on a working engine by more than an order of magnitude. Do not use Table 1 for planning.

---

## 6. Measured Full-Run Ensemble Benchmarks (Engine `0.4.0-exp`)

> **SCOPE NOTICE — MEASURED FULL RUNS OF A RELATED ENGINE, NOT OF THE SECTION 4 DESIGN:**
> Section 6 times complete storm windows, including HDF5 output, with version `0.4.0-exp` of the open-source engine `ras-commander-fast-unsteady` against Native HEC-RAS 7.0.2. That engine shares mesh geometry and hydraulic tables between storms. It does **not** use the geometric-mean preconditioner of Section 4.2 or the single shared hierarchy of Section 4.3: each storm has its own matrix values and its own factorization or multigrid hierarchy. These results therefore neither confirm nor complete the Section 5.4 kill-test. Lean proves none of them.

### 6.1 Models, Hardware, and Output Scope

**Table 5.** Benchmark plans. A "storm" means one run of the window shown, so storms per hour and dollars per storm cannot be compared between rows.

| Case | Cells | Window | Wet share of cells | What it tests |
| :--- | ---: | :--- | :--- | :--- |
| GalIsWGalBay (`GalIs`) | 533,639 | 0.5 h, 60 steps | 98.6% (mean over steps) | Flat, wet coastal mesh |
| Cummins2D, onset | 1,511,766 | hours 0–3, 199 steps | **0.8%** mean, 7.4% maximum | **Sparse onset: a memory-wall and output test, not a flood-solve test** |
| Cummins2D, peak burst | 1,511,766 | 20 min, 70 steps | **86.0%** mean over steps, 80.5% over time | Large wet mesh with heavy rain |
| UPGU1, burst plan | 413,150 | 3 h, 620 steps | 95.0% (mean over steps) | 16 storms with different rain scales |
| DMF_1 | 980,635 | 3 h, 627 steps | 95.4% (mean over steps) | Large wet mesh |

The five original windows span four diffusion-wave meshes. Cummins2D is a public FEMA estimated Base Flood Elevation (eBFE) model, as identified by the author; we did not check the exact plan file used here against a published copy. The peak-burst case is that plan with its gridded rain moved 13.0 h earlier and cut to 20 minutes. The first 13 h of rain (6.1 of 12.8 in) is dropped, so the run starts dry, and the 7.5 s steps of the full storm are not reached.

**Hardware tiers.** Nine tiers were used:
- **On-premises:** an 8-core Intel Xeon W-1370P, an NVIDIA GeForce GTX 1660 Ti (6 GB), and an NVIDIA Quadro P2200 (5 GB).
- **Cloud CPU, 32 cores and 128 GB each:** AMD EPYC 9J14 "Genoa" (\$1.216/h) and Intel Xeon Platinum 8358 "Ice Lake" (\$1.472/h).
- **Cloud GPU:** Quadro RTX 6000 24 GB (\$0.69/h), A10 24 GB (\$1.29/h), A100 SXM4 40 GB (\$1.99/h), and H100 PCIe 80 GB (\$3.79/h).

Prices are December 2026 list prices for the whole machine while the solver runs. Startup, upload, and the on-premises machines' ownership cost are excluded.

**What "full output" means.** Unless marked otherwise, every engine run used `--output-profile full`: all 2D cell and face result datasets, written to HDF5 at the plan's output interval.
- The HDF5 writer changed in this release. In 55 paired runs its files matched the previous writer's with zero differing dataset values. The `hdf5-reader` crate and HDF5 C library 1.8.17 read the values back unchanged (0 ULP). This checks file encoding, not hydraulics.
- No project `.dss` file is written, although the plans request one.
- The UPGU1 files omit 17 reference-line time series.
- Native HEC-RAS may also write DSS output, so its times can include work the engine skips. In the cloud it ran under Wine. Section 6.10 lists what each side's timing includes.
- The H100 is the exception. Its batch runs used an earlier build and wrote compact envelope files only (marked † below). It was not part of the full-output `0.4.0-exp` reruns.

**Repeats.** Most cloud points are single runs, including every peak-burst batch with Native or a GPU. Five Genoa points have three repeats, with a coefficient of variation of 0.17–0.93% on one machine; two machines of the same type differed by up to 4.9%. Storms in a batch are identical copies, except for the four GalIs plans in GPU batches and the UPGU1 rain ladder.

### 6.2 Cost and Throughput

**Table 6.** Dollars per 100 storms, with storms per hour in parentheses. `16×2c` means sixteen storms at once on two cores each; `B16` means sixteen storms at once on one GPU. "Engine CPU" uses the sparse direct solver `faer`; GPU rows use multigrid-preconditioned conjugate gradients.

| Hardware and mode | GalIs | Cummins2D onset (0.8% wet) | Cummins2D peak burst (86% wet) | UPGU1 burst | DMF_1 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Genoa, Native, best layout | 0.470 (259) `16×2c` | 1.025 (119) `6×4c` | 2.037 (60) `6×4c` | not run | not run |
| Genoa, Native `4×8c` | 0.910 (134) | 1.094 (111) | 3.408 (36) ‡ | not run | not run |
| Genoa, engine CPU `4×8c` | 0.231 (527) | 0.413 (295) | 0.681 (179) | 1.712 (71) | 2.890 (42) |
| Genoa, engine CPU `8×4c` | 0.173 (704) | 0.288 (422) | 0.502 (242) | 1.175 (104) | not run |
| Genoa, engine CPU `16×2c` | 0.153 (797) | 0.232 (525) | 0.406 (299) | 0.976 (125) | not run |
| Ice Lake, Native, best layout | 0.719 (205) `16×2c` | not run | 3.242 (45) `6×4c` | not run | not run |
| Ice Lake, engine CPU `16×2c` | 0.231 (636) | not run | 0.637 (231) | not run | not run |
| RTX 6000 | **0.142** (485) `B16` | 0.140 (494) `B12` | **0.215** (321) `B12` | **0.757** (91) `B8` § | not run |
| A10 | 0.257 (502) `B16` | **0.138** (934) `B12` | 0.350 (369) `B12` | 1.048 (123) `B16` | not run |
| A100 SXM4 | 0.181 (1,098) `B32` | 0.192 (1,036) `B24` | 0.259 (769) `B24` | 0.844 (236) `B16` | **1.643** (121) `B8` |
| H100 PCIe † | 0.269 (1,411) `B32` | 0.271 (1,400) `B32` | not run | 1.473 (257) `B32` | not run |

† Envelope-only output on an earlier build; not comparable with the full-output rows. The one full-output H100 Cummins run was a single onset storm: 37.3 s, or \$3.92 per 100.
‡ One run, unusually slow per storm (399 s, against 305 s alone); cause not established. Do not read it as Native's best packing.
§ A batch of the eight largest rain scales, not the same sixteen storms as the `B16` rows.

![Figure 3. Measured cost per 100 storms against batch wall time for three benchmark cases, comparing Native HEC-RAS 7.0.2, the engine on CPU, and the engine on GPU](figures/fig3_cost_time_pareto.svg)

**Figure 3.** Measured cost against batch wall time on log axes, from Table 6. Lower and further left is better. CPU points are Genoa. Envelope-only H100 runs are left out.

**Findings.**
1. **CPU against CPU, best layout against best layout,** the engine costs 3.1 times less than Native on GalIs, 4.4 times less on Cummins onset, and 5.0 times less on the peak burst. The 5.0 is 3.76 per core-second times 1.33 for core packing, because memory held Native to 24 of the 32 cores. One peak-burst storm on eight Genoa cores took 74.3 s against 304.5 s for Native.
2. **The cheapest card depends on the case, and the newest card was never the cheapest.** The RTX 6000 has the lowest measured cost on GalIs, the peak burst, and UPGU1. The A100 has the highest full-output throughput in every case it shares with the other cards.
3. **On the peak burst the RTX 6000 costs 9.5 times less than Native on Genoa** and 1.9 times less than the engine's best CPU layout. This is a cost ratio, not a speedup: throughput is 5.4 times Native's, and the hourly price is 1.76 times lower. Against the engine's own CPU path, the card is only 1.07 times faster. Section 6.9 splits every headline ratio this way. Compare batches, not single storms: one storm took 33.8 s on the A100 and 29.5 s on the A10, because hierarchy rebuilds run on the host CPU (11.5 of the 33.8 s on the A100).
4. **The onset case flatters every engine that avoids dry work.** The full storm reaches 43% wet after 4 h and 100% after 13 h, and its step falls to 7.5 s. The onset figures must not be quoted as the cost of a Cummins2D flood.
5. **No same-storm Native cost exists for UPGU1 or DMF_1 in the cloud.** The on-premises UPGU1 comparison in Section 6.4 uses the same storm.

**Table 6a. Five additional eBFE diffusion-wave meshes.** Full output, one run per configuration with repeated copies of one storm. We show the measured multistorm batch on each engine platform. No A100 run was made for WA2 or WA3. Section 6.5 defines $\mathcal R$.

| Mesh (cells, window) | $\mathcal R$ | Platform and batch | Storms/h | \$/100 storms | \$/(M cell·sim-h) | M cell·sim-s/s |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: |
| WA3 (300,219, 6 h) | 47 | Genoa 16×2c | 639.1 | 0.1903 | 0.001056 | 1151.3 |
| WA3 (300,219, 6 h) | 47 | RTX 6000 B8 | 62.4 | 1.1049 | 0.006134 | 112.5 |
| WA2 (138,005, 4 h) | 106 | Genoa 16×2c | 546.3 | 0.2226 | 0.004032 | 301.6 |
| WA2 (138,005, 4 h) | 106 | RTX 6000 B12 | 281.5 | 0.2451 | 0.004440 | 155.4 |
| MIDG02 (507,853, 1 h) | 201 | Genoa 16×2c | 384.5 | 0.3163 | 0.006228 | 195.2 |
| MIDG02 (507,853, 1 h) | 201 | RTX 6000 B12 | 110.6 | 0.6239 | 0.012284 | 56.2 |
| MIDG02 (507,853, 1 h) | 201 | A100 B16 | 227.5 | 0.8748 | 0.017225 | 115.5 |
| EastGalvBay (1,133,288, 1 h) | 220 | Genoa 16×2c | 88.5 | 1.3733 | 0.012117 | 100.4 |
| EastGalvBay (1,133,288, 1 h) | 220 | RTX 6000 B12 | 56.6 | 1.2197 | 0.010763 | 64.1 |
| EastGalvBay (1,133,288, 1 h) | 220 | A100 B8 | 139.0 | 1.4319 | 0.012635 | 157.5 |
| UPGU2 (622,548, 2 h) | 405 | Genoa 16×2c | 124.9 | 0.9733 | 0.007817 | 155.6 |
| UPGU2 (622,548, 2 h) | 405 | RTX 6000 B12 | 105.1 | 0.6567 | 0.005275 | 130.8 |
| UPGU2 (622,548, 2 h) | 405 | A100 B16 | 247.3 | 0.8045 | 0.006462 | 308.0 |

For $N$ million cells, $h$ simulated hours per storm and $q$ storms per wall hour, normalized speed is $Nhq$ and normalized cost is hourly price divided by $Nhq$. Values use unrounded times. Compare within a mesh and window because wet area and step size differ. Genoa used `faer`. Native ran only at `4×8c` on WA2, MIDG02 and EastGalvBay, so we cannot rank its best packing. The GPU cap was 5,000 iterations. WA3 is a timing stress case with 81 of 120 Native steps over tolerance. Seven of sixteen GPU runs exceeded the target for background network traffic.

**Reproducibility.** All 184 engine outputs (184/184) matched the corresponding same-solver reference byte for byte. The 104 GPU files compared RTX 6000 or A100 runs with GTX 1660 Ti results. The 80 Genoa files compared `faer` with the on-premises CPU. This checks repeatability across machines within each path. It makes no claim of CPU–GPU or Native equality.

### 6.3 Packing Cores: the Two-Core Knee, the Memory Wall, and a Default Layout

An earlier public study of HEC-RAS hardware (Katzenmeyer, 2024) found that running several two-core simulations side by side beat giving one simulation many cores. We repeated that experiment with both solvers.

**The two-core knee holds for both.** On the on-premises Xeon, going from two to eight cores made one Native GalIs storm 1.50 times faster but used 167% more core-seconds. The engine behaved the same way (1.54 times faster, 160% more). On GalIs, Native was no faster on 16 or 32 Genoa cores (168.5 s and 191.4 s) than on 8 (109.7 s).

**Memory stops Native from using that layout on a large mesh.** Each Native process peaked at 14.6–14.9 GiB on the 1.51M-cell mesh, so six storms filled the 128 GB machine; sixteen would need about 233 GiB (extrapolated). The engine keeps one shared copy of the geometry, and sixteen storms peaked at 51.7 GiB (peak burst) and 57.8 GiB (onset) of process memory.

**Table 7.** Trade-off between engine CPU layouts on Genoa, relative to `4×8c`.

| Case | `8×4c`: cost saved / batch time | `16×2c`: cost saved / batch time | Share of the `16×2c` saving kept by `8×4c` | Native best cost ÷ engine `8×4c` cost |
| :--- | :---: | :---: | :---: | :---: |
| GalIs | 25% / 1.50× | 34% / 2.64× | 74% | 2.7 |
| Cummins2D onset | 30% / 1.39× | 44% / 2.25× | 69% | 3.6 |
| Cummins2D peak burst | 26% / 1.47× | 40% / 2.38× | 65% | 4.1 |
| UPGU1 burst | 31% / 1.37× | 43% / 2.28× | 73% | no Native run |

We recommend `8×4c` as the default on a 32-core machine. It keeps 65–74% of the available saving, and its batches finish in 57–62% of the `16×2c` time. Use `16×2c` when only cost matters and `4×8c` when the first results are urgent.

**Simultaneous multithreading does not pay on full machines.** Running 16 threads instead of 8 on the same eight Genoa cores (GalIs, three repeats) made Native 31% slower and the engine 14% slower. The Native figure is noisy (standard error 12 points), but its sign was the same in all three rounds. With only four cores, eight threads beat four by 6% (Native) and 10% (engine). Size jobs by physical cores.

**Processor choice.** With the machine fully packed, Ice Lake took 1.16–1.31 times as long as Genoa and cost 1.40–1.59 times as much per storm. The engine's result files were byte-identical on both vendors at equal thread counts (46 files).

**oneMKL as configured here was slower.** On GalIs on Ice Lake, the engine's oneMKL PARDISO path took 5.3–5.5 times as long as `faer` and 1.4–1.5 times as long as Native. That path is configured to reproduce HEC-RAS results, not tuned for speed, so this is not a verdict on oneMKL.

### 6.4 On-Premises Hardware

**Table 8.** On-premises results with full output (means of three runs unless noted).

| Case | Native: one storm, 8 cores | Native: best throughput | Engine CPU: one storm, 8 cores | Engine CPU `4×2c` | GTX 1660 Ti: one storm / batch | Quadro P2200: one storm / batch |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| GalIs | 93.3 s | 62.9/h `4×2c` | 31.3 s | 193/h | 19.5 s / 227/h `B4` | 28.4 s / 146/h `B4` |
| Cummins2D onset | 115.2 s | 40.5/h `2×4c` ¶ | 46.1 s | 123/h | 21.9 s / 305/h `B8` | 25.7 s / not run |
| UPGU1 burst | 833.2 s | 7.39/h `4×2c` (one run) | 226.7 s | 30.3/h | 103.8 s / 56.1/h `B4` | 140.0 s / 36.4/h `B4` |

¶ Four Native storms at once did not fit in the machine's 47 GiB.

Against Native running one storm on eight cores, a batch on the 6 GB GTX 1660 Ti delivered 5.9, 9.8, and 13.0 times as many storms per hour. Against Native's *best* layout the ratios are 3.6, 7.5, and 7.6. The UPGU1 batch uses four rain scales and the Native run one of them, so that ratio is approximate. A peak-burst Cummins2D storm took 39.4–40.9 s on the same card.

### 6.5 When a Direct Solver Beats Multigrid: an Empirical Crossover

The engine's CPU path factorizes each matrix; its GPU path iterates. Mesh size alone does not predict which is cheaper. A more useful indicator is how much direct work one iteration replaces:

$$
\mathcal{R} \;=\; \frac{\text{Cholesky factorization operations per cell}}{\text{Krylov iterations per linear solve}}.
$$

A direct solve is attractive when $\mathcal{R}$ is small: factorization is cheap, and iterations are many.

**Table 9.** Crossover indicator and measured cost ratio of engine CPU `16×2c` to the A10. A ratio above 1 favors the GPU.

| Case | Factor operations per cell | Iterations per solve | $\mathcal{R}$ | CPU cost ÷ A10 cost |
| :--- | ---: | ---: | ---: | ---: |
| GalIs | 3,300 | 19.5 | 169 | 0.60 |
| UPGU1 burst | 6,582 | 15.8 | 417 | 0.93 |
| Cummins2D peak burst | 11,688 | 10.8 | 1,082 | 1.16 |
| Cummins2D onset | 11,688 (nominal; 98% of rows skipped) | 8.8 | 1,328 (nominal) | 1.7 |

The cost ratio rises with $\mathcal{R}$ in these four cases, and the A10 breaks even somewhere between 417 and 1,082. This is a pattern in four points, not a law, and the threshold moves with price: the RTX 6000 beats the CPU even on GalIs. The onset value is nominal, because almost no rows take part in its solves.

**Nine meshes, ten windows.** At the Table 6 prices, the five new meshes bracket the Genoa versus RTX 6000 cost crossover at $\mathcal R\approx200$–$220$. Genoa `faer` `16×2c` was cheapest and fastest for WA3 (47), WA2 (106) and MIDG02 (201). At EastGalvBay (220) and UPGU2 (405), RTX 6000 minimized cost and A100 maximized speed. In that order, the measured GPU iterations per solve were 84.3, 26.3, 37.3, 25.8 and 15.8. EastGalvBay illustrates the distinction between objectives. Genoa finished more storms per hour than RTX 6000 but charged more per storm.

Use the bracket to choose a pilot, with exceptions already visible in the original four meshes. GalIs (169) was cheaper on RTX 6000. UPGU1 and the Cummins2D peak favor RTX 6000 for cost and A100 for speed among full-output runs. DMF_1 ($5{,}966/23.8\approx251$) lacks both a Genoa `16×2c` and an RTX 6000 timing. Sparse onset needs its own probe. We did not run all nine meshes on all nine hardware tiers.

**A cache explanation was tested and rejected.** We first supposed that `faer` did well on GalIs because its factor fits in the 32 MiB last-level cache. It does not fit. The factor is 5.8 times that size on GalIs, 5.0 times on UPGU1, 11.6 times on DMF_1, and 20.1 times on Cummins2D. UPGU1 has the smallest factor of the four but not the CPU's best result.

**Predicting run time with the first version.** A command named `advise` combines mesh analysis, a short probe run, and a roofline-style cost model to rank hardware. Fitted to 70 cloud runs with known operation counts, the model reaches $R^2 = 0.932$ with 10.3% mean error; predicting each mesh from the others gives $0.895$ and 15.8%. The command as shipped, with a 40-step probe, gives $R^2 = 0.841$ and 22.3%. Without a probe the mean error is 317%, so static analysis alone is not usable for times. It named the cheapest configuration on 5 of 6 plans, but that is a weak test: even the static version did so. The tool covers diffusion-wave plans only, and it came after `0.4.0-exp`, so it is not in that version.

**A blind test of `advise` went badly.** We froze its predictions, then timed five more public FEMA eBFE diffusion-wave models on an 8-core CPU and a 6 GB GPU. One of them converges poorly in HEC-RAS itself. Over 35 timings the mean error was **47%, with $R^2 = -0.16$**: worse than predicting the average, and almost always too fast. The error was 39% on the CPU and 53% on the GPU. With a sixth, SWE-ELM model that lies outside the tool's scope, it named the faster of one GPU storm and one CPU storm in 3 of 6 cases. Two assumptions explain much of this:
- *Iterations per solve are assumed, not measured.* The tool uses 10–22. The poorly converged model averaged 84, and another reached 138 while wetting.
- *The probe sees only steps 0–40, which are often dry.* On one model it saw 6% of cells coupled, while the storm averaged 91%.

Excluding the poorly converged model still leaves 43% error. One mesh had appeared in the fit with a dry window. In a separate frozen test on the 21 new cloud configurations, mean absolute percentage error (MAPE) was 42% ($R^2=0.35$).

**`advise` v2 (unreleased, after `0.4.0-exp`).** The revision probes wet forcing as well as dry onset and counts actual solves and iterations. With live 80-step probes on a Quadro P2200 and strict leave-one-mesh-out fitting of the constants (all storms on that mesh excluded), MAPE was **17% ($R^2=0.90$) over 146 diffusion-wave (DW) runs**. For the five later meshes, on-premises error fell from 47% (35 runs) to 16% (45 runs, $R^2=0.87$). On the same 21 cloud points it fell from 42% to **19% ($R^2=0.91$)**. Scaling incremental storm traffic by memory bandwidth while accounting separately for shared launches and host rebuilds gave an A100-specific efficiency factor of 1.00.

The faster choice between eight CPU cores and a GTX 1660 Ti was correct for **6/6** later plans, up from 3/6. Five DW meshes were held out. The sixth, Kalamazoo (SWE-ELM), was in its own fit. Across ten cloud storms, cheapest and fastest picks were each correct for 8/10. Meshes informed the method during development. The blind cloud score before the shared-overhead revision was 21.5% with replayed probes. The final cross-validation therefore still needs an independent prospective test. Without a device probe GPU error was about 34%.

### 6.6 Reproducibility, Linked Watersheds, and Negative Results

**GPU results repeated bit for bit.** For each storm, every dataset in the results file was identical on every card that ran it:
- 287 files covering 22 storms on the GTX 1660 Ti, RTX 6000, A10, and A100, although not every storm ran on every card;
- 51 peak-burst files on the RTX 6000, A10, and A100, equal to the GTX 1660 Ti reference;
- on an earlier build, repeated storms that included the H100.

This holds for one GPU per storm. It is an observation about these files, not a guarantee for other hardware. **CPU results depend on thread count for some models, in both solvers.** On GalIs, Native HEC-RAS and the engine each change by up to about 0.0002 ft when the thread count changes, so any claim of identity with HEC-RAS must state the thread count.

**Agreement with Native is uneven, and one difference has since been closed.** Section 7.3 gives the numbers. On the peak burst, saved cell water surfaces are identical between Native, CPU, and GPU at all output times (4,557,993 values, a third of which are the dry starting frame), and face velocities differ by at most 1.2e-7 ft/s. However, one boundary-face stage series differs from Native by 4.63885 ft, so in `0.4.0-exp` the case fails the project's own strict `L2` comparison (0.01 ft). The cause was a reporting rule, not the hydraulics: on a boundary line with zero flow, HEC-RAS writes the higher of the face invert and the cell stage at the start of the step. An unreleased development branch after `0.4.0-exp` (commit `2031d805`) follows that rule. There the difference is **0 ft, and the case passes `L2` in full on both the CPU direct solver and the GPU**. The timings in this section are from `0.4.0-exp` and were not repeated on that branch.

**Linked watersheds without DSS files.** `solve-dag` passes flows between basins in memory. Three linked basins (1.33M cells, 2 h) finished in 203.1 s streamed against 288.5 s one after another on Genoa, with identical results. The streamed run used three 8-core blocks and the serial run one, so this is a gain in elapsed time, not in efficiency. A two-basin chain on an A10 took 134.5 s against 180.1 s.

**Four GPU ideas have failed so far.** Two were tested on a full A100 (one run each). Delaying hierarchy rebuilds gained 0–0.8%, which is within noise. Switching to a stronger multigrid cycle when iterations rise was 10% slower on UPGU1 and 17% slower on DMF_1. Two more were tested on an A10 with a development revision; Section 9 gives the numbers. All four stay off by default.

### 6.7 Hardware-Algorithm Mapping Synthesis

**Direct factorization.** With balanced planar separators, a separator of order $\sqrt N$ creates a dense front. Eliminating it costs order $N^{3/2}$ operations. Summing over nested levels gives $O(N^{3/2})$ factor work and $O(N\log N)$ factor storage on regular two-dimensional meshes. Actual fill depends on topology and ordering. On Genoa, a streaming Triad reached about 48 GB/s with two cores on one chiplet (CCD), scarcely more with eight, and 190 GB/s across four CCDs. That bandwidth pattern helps explain the two-core efficiency knee in Section 6.3. Independent storms can occupy different CCDs while wide triangular solves face data dependencies. Ice Lake cost more at the measured layouts, and the eight-core Xeon also showed diminishing returns.

Capacity limits the number of independent processes. Native filled the 128 GB server at six Cummins2D storms. For EastGalvBay (1.13M cells), 9.46 GiB per storm at four-way concurrency projects to 151 GiB at sixteen. The sixteen-way test stopped after 110 s at 94.5 GiB, before the later peak. Only the Cummins2D limit was observed. Shared geometry let `faer` finish sixteen EastGalvBay storms in 30.4 GiB.

**Multigrid.** With bounded stencil size and bounded multilevel operator complexity, each iteration streams $O(N)$ data. The iteration count multiplies that cost. On GTX 1660 Ti the fine-grid sweeps moved an estimated 181–201 GB/s, 71–79% of measured FP64 Triad bandwidth. These are source byte counts divided by trace time. They suggest little bandwidth headroom in those sweeps, without establishing a hardware-counter roofline for the entire engine or other cards. The P2200 supports the probe comparisons, RTX 6000 and A10 illustrate the price dependence, and A100 exposes the serial host cost. Rebuilding the hierarchy took 11.5 of 33.8 s (34%) on one A100 peak-burst storm. H100 envelope-only batches cannot settle the full-output ranking.

**Four tests of the bottleneck hypothesis.** On A10, FP32 AMG reduced throughput by 17%, and stage extrapolation cut iterations by just 1.5% with no measurable speed gain (Section 9). On GTX 1660 Ti, an unreleased CUDA/PTX fusion experiment cut kernel counts roughly 24–27% (23.47–26.56%). UPGU1 SWE went from 1,756,410 to 1,289,968 launches in 60 steps, a reduction of 466,442. The target kernels had zero spills. Numeric results matched bitwise (0 ft maximum stage difference). Seven single full-output timings totaled 310.13 versus 307.59 s, only **1.008×**, too small to separate from noise. Finally, lockstep `Ensemble-AGMG-B` reduced setup but delivered **0.59–1.12×** end to end (Table 4). The algebra in `EN.4` preserves coarse structure. It gives no bound on time spent waiting for peers or on nonlinear trajectory changes.

Together these results make fewer linear iterations and less serialized host rebuild work the next targets to test. Section 6.8 reports a first test of the second. The relative benefit depends on wetting, batch width and hardware.

### 6.8 Full Shallow-Water (SWE-ELM) Cost Frontier

> **SCOPE NOTICE — UNRELEASED REVISIONS, DIFFERENT EQUATIONS:**
> Sections 6.2–6.5 time the diffusion wave (DW), apart from one SWE-ELM case used to test `advise`. This section times HEC-RAS's full shallow-water method, SWE-ELM, which needs steps of 1–2 s here. The GPU rows use engine revision `40105d21`, and the engine CPU rows use `c7142edf`. Both postdate `0.4.0-exp`. Do not mix these ratios with Table 6.

**Table 9a.** Full shallow-water fixtures. "Converged" is the share of steps in which the engine's CPU solver met the plan's tolerances.

| Fixture | Cells | Step | Window | Steps | Converged | Mean wet share |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Kalamazoo | 48,124 | 2 s | 30 min | 900 | 100% | 67.4% |
| MIDG02 | 507,853 | 2 s | 36 min | 1,080 | 96.7% | 40.8% |
| GalIs | 533,639 | 1 s | 6 min | 360 | 100% | 80.3% |
| Cummins2D | 1,511,766 | 2 s | 10 min | 300 | 96.0% | 58.6% |

We changed only the equation set, time step, window, and output settings of each source plan. Mesh, tables, roughness, rain, boundaries, and tolerances stayed as they were. A fixture had to converge in at least 95% of steps and average at least 40% wet. A fifth mesh, UPGU2, was rejected at 83.6% converged. Kalamazoo also runs a 6 h initial-conditions warm-up on every engine: 10,800 of its 11,699 steps. That time is in its cost, but its simulated-speed column counts only the 30-minute window.

**Table 9b.** Lowest-cost layout measured for each engine and machine, with full output. All storms in a batch are identical copies, and every row is one run. `B32` means 32 storms on one GPU. Prices are those of Section 6.1.

| Fixture | Engine and machine | Layout | \$/100 storms | Storms/h | M cell·sim-s/s | Cost below Native | Cost below engine CPU |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| Kalamazoo | Native, Genoa | `16×2c` | 2.642 | 46.0 | 1.11 | 1.00× | – |
| Kalamazoo | Engine CPU, Genoa | `16×2c` | 1.982 | 61.4 | 1.48 | 1.33× | 1.00× |
| Kalamazoo | RTX 6000 | `B32` | **0.787** | 87.7 | 2.11 | 3.36× | 2.52× |
| Kalamazoo | A10 | `B32` | 1.333 | 96.8 | 2.33 | 1.98× | 1.49× |
| Kalamazoo | A100 SXM4 | `B32` | 1.522 | 130.8 | 3.15 | 1.74× | 1.30× |
| MIDG02 | Native, Genoa | `8×4c` | 3.425 | 35.5 | 10.82 | 1.00× | – |
| MIDG02 | Engine CPU, Genoa | `16×2c` | 1.595 | 76.2 | 23.22 | 2.15× | 1.00× |
| MIDG02 | RTX 6000 | `B19` | **0.564** | 122.5 | 37.31 | 6.08× | 2.83× |
| MIDG02 | A10 | `B19` | 0.885 | 145.8 | 44.41 | 3.87× | 1.80× |
| MIDG02 | A100 SXM4 | `B35` | 0.598 | 332.9 | 101.44 | 5.73× | 2.67× |
| GalIs | Native, Genoa | `16×2c` | 1.137 | 107.0 | 5.71 | 1.00× | – |
| GalIs | Engine CPU, Genoa | `16×2c` | 0.607 | 200.3 | 10.69 | 1.87× | 1.00× |
| GalIs | RTX 6000 | `B16` | **0.168** | 411.1 | 21.94 | 6.77× | 3.62× |
| GalIs | A10 | `B16` | 0.284 | 453.4 | 24.20 | 4.00× | 2.13× |
| GalIs | A100 SXM4 | `B36` | 0.191 | 1,042.0 | 55.61 | 5.95× | 3.18× |
| Cummins2D | Native, Genoa | `4×8c` | 7.932 | 15.3 | 3.86 | 1.00× | – |
| Cummins2D | Engine CPU, Genoa | `8×4c` | 2.662 | 45.7 | 11.51 | 2.98× | 1.00× |
| Cummins2D | RTX 6000 ◊ | `B6` | 0.690 | 100.1 | 25.22 | 11.50× | 3.86× |
| Cummins2D | A10 ◊ | `B6` | 1.210 | 106.6 | 26.86 | 6.56× | 2.20× |
| Cummins2D | A100 SXM4 ◊ | `B12` | **0.679** | 293.1 | 73.86 | 11.68× | 3.92× |

◊ Multigrid setup forced onto the GPU (`FAST_UNSTEADY_GPU_AMG_SETUP=device`), an option we tried only on Cummins2D. With the default setting the costs are \$0.844 (RTX 6000), \$1.251 (A10), and \$0.988 (A100).

![Figure 4. Measured cost per 100 storms against batch wall time for four full shallow-water fixtures, comparing Native HEC-RAS 7.0.2, the engine on CPU, and the engine on GPU](figures/fig4_swe_cost_time_pareto.svg)

**Figure 4.** Full shallow-water cost against batch wall time on log axes. Lower and further left is better. Batch sizes differ, so compare throughput in Table 9b. CPU points are Genoa and include multi-storm layouts that Table 9b omits. GPU points are the Table 9b batches.

**Findings.**
1. **A GPU was cheapest on all four fixtures:** 3.4–11.7 times below Native and 2.5–3.9 times below the engine's CPU path. The RTX 6000 was cheapest on Kalamazoo, MIDG02, and GalIs. On Cummins2D the A100 and RTX 6000 are 1.6% apart, which single runs cannot separate.
2. **The A100 had the highest throughput everywhere,** 1.4–2.7 times the A10's. The A10 was never cheapest.
3. **The savings depend on batching.** With one storm per card, Kalamazoo cost \$3.30 per 100 on the A10 and \$3.87 on the A100, both more than Native.
4. **CPU gains are smaller than for the diffusion wave:** 1.3–3.0 times, against 3.1–5.0 times in Table 6.
5. **Memory limits every engine.** Native ran Cummins2D only at `4×8c`, and MIDG02 with no more than eight storms. The engine's `16×2c` Cummins2D run was skipped for the same reason. On the 24 GB cards, a batch of eight Cummins2D storms failed when two ran out of memory.

**Building the multigrid hierarchy on the GPU.** Revision `40105d21` can run aggregation and the $R A P$ product on the device instead of the host. Result files are byte-identical either way.
- *One diffusion-wave storm:* the Cummins2D peak burst on an RTX 6000 fell from 45.4 to 33.6 s (26% less, means of two runs). Across five DW and SWE cases the saving was 7–26%.
- *Twelve such storms:* the default setting gave no gain, because storms sharing a card still rebuild on the host.
- *Batched full shallow-water Cummins2D:* forcing device setup cut cost by 31% on the A100 (`B12`), 18% on the RTX 6000 (`B6`), and 3% on the A10 (`B6`).

**Results were bitwise identical across cards.** All 376 timed result files gave one SHA-256 per fixture across the Turing RTX 6000 and the Ampere A10 and A100, at every batch size and in two builds.

**Table 9c.** Agreement of the GPU results with Native 7.0.2, from one storm per fixture. All three cards gave the same values.

| Fixture | Strict `L2` (0.01 ft) | Largest cell stage difference | Volume gap | Wet/dry changes beyond tolerance |
| :--- | :--- | ---: | ---: | ---: |
| Kalamazoo | pass | 0.00061 ft | 2.8e-7% | 0 |
| GalIs | pass | 0.00056 ft | 1.1e-7% | 0 |
| Cummins2D | pass | 0.00507 ft | 4.5e-4% | 0 |
| MIDG02 | **fail** | 0.00568 ft | 1.2e-6% | 0 |

**MIDG02 fails for two reasons, although its cell stages agree.** First, the engine's SWE-ELM path does not write 44 reference-line datasets. The CPU path has the same gap. Second, the GPU path alone has **an open defect**: `Stage per Face` on dry outfall lines with zero flow differs from Native by up to 16.6 ft in one output row. It touches 914 faces on 36 lines. Do not use that dataset from the GPU path until it is fixed.

**Limits.** Windows are short (6–36 minutes), so start-up weighs more than in a full event. Six batch runs exceeded our target for background network traffic.

### 6.9 What the Headline Ratios Contain

A cost ratio multiplies two different things: how many more storms finish per hour, and how much less the machine costs per hour. Only the first is speed.

**Table 9d.** Headline cost ratios split into throughput and price. Price factors are \$1.216/\$0.69 = 1.76 for the RTX 6000 and \$1.216/\$1.99 = 0.61 for the A100. Factors are rounded, so products may differ in the last digit.

| Comparison | Cost ratio | Throughput | Price |
| :--- | ---: | ---: | ---: |
| **Diffusion wave (Table 6)** | | | |
| GalIs, engine CPU against Native | 3.1× | 3.1× | 1.00× |
| Cummins2D onset, engine CPU against Native | 4.4× | 4.4× (3.3 per core-second × 1.33 packing) | 1.00× |
| Cummins2D peak burst, engine CPU against Native | 5.0× | 5.0× (3.76 per core-second × 1.33 packing) | 1.00× |
| Cummins2D peak burst, RTX 6000 against Native | 9.5× | 5.4× | 1.76× |
| Cummins2D peak burst, RTX 6000 against engine CPU | 1.9× | 1.07× | 1.76× |
| **Full shallow water (Table 9b)** | | | |
| Four fixtures, engine CPU against Native | 1.3–3.0× | 1.3–3.0× | 1.00× |
| Kalamazoo, RTX 6000 against Native | 3.4× | 1.9× | 1.76× |
| Kalamazoo, RTX 6000 against engine CPU | 2.5× | 1.4× | 1.76× |
| MIDG02, RTX 6000 against Native | 6.1× | 3.4× | 1.76× |
| MIDG02, RTX 6000 against engine CPU | 2.8× | 1.6× | 1.76× |
| GalIs, RTX 6000 against Native | 6.8× | 3.8× | 1.76× |
| GalIs, RTX 6000 against engine CPU | 3.6× | 2.1× | 1.76× |
| Cummins2D, A100 against Native | 11.7× | 19.1× | 0.61× |
| Cummins2D, A100 against engine CPU | 3.9× | 6.4× | 0.61× |

- **Packing is a memory effect.** On the 1.51M-cell diffusion-wave runs, Native could use only 24 of 32 cores before memory ran out (Section 6.3), while the engine used all 32. That accounts for 1.33 of the 5.0.
- **The 3.76 is not a pure solver ratio.** It mixes the solver, threading efficiency (two threads per storm against Native's four), the rewrite, Wine, and output.
- **On the full shallow-water rows both CPU engines filled all 32 cores,** so no packing factor applies.

### 6.10 Logging, I/O, and Wine: What the Timings Include

**What was timed.** Cloud Native runs started the solver program `RasUnsteady.exe` directly under Wine, on a RAM disk. This cuts both ways:
- *Favors Native:* `Ras.exe` never ran. Its start-up, preprocessing, post-processing, and `.computeMsgs.txt` files are in neither engine's time.
- *Favors the engine:* Native carried Wine, a DSS step, progress text, and, on MIDG02, reference lines. The engine writes no DSS file and no Native-style progress log.

**Skipped output explains little on the large runs.** In eight full shallow-water cloud comparisons, we charged Native for its reported DSS time, for re-encoding its whole results file, and for progress text at the slowest console rate we measured. The total was 0.9–3.2% of Native's wall time. Removing it changes no speedup by more than 0.05. The cost of computing reference lines is not in that bound, and we did not repeat the exercise for the diffusion-wave runs.

**Start-up matters more.** Native spent 38–52 s before its GalIs window opened, against a 323 s run at `4×8c`. Without start-up, that layout's 2.96-fold speedup falls to about 2.5.

**Table 9e.** The same solver class on both sides, without Wine. Windows, one core, medians of five runs, HEC-RAS's own unsteady time. No mesh exceeds 5,391 cells.

| Case | Native | Engine, oneMKL PARDISO | Engine, `faer` | Port alone | Solver change |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Chippewa, DW | 12.74 s | 10.30 s | 3.00 s | 1.24× | 3.44× |
| BaldEagle p19, DW | 73.94 s | 62.15 s | 20.55 s | 1.19× | 3.02× |
| BaldEagle p18, DW | 95.11 s | 81.55 s | 27.02 s | 1.17× | 3.02× |
| Muncie p03, 1D and 2D | 31.50 s | 27.19 s | 12.69 s | 1.16× | 2.14× |
| Chippewa, SWE-ELM | 21.09 s | 16.66 s | 7.93 s | 1.27× | 2.10× |
| BaldEagle p19, SWE-ELM | 142.41 s | 110.96 s | 53.80 s | 1.28× | 2.06× |

**The rewrite alone is worth 1.16–1.28 times.** That figure caps the combined effect of logging, I/O, and code generation on these cases. Changing the sparse solver adds 2.1–3.4 times. This is evidence that the solver, together with memory packing on large meshes, drives most of the CPU gain, and that stripped logging does not. Three limits apply:
- The meshes are small. The split has not been measured on a large one.
- At HEC-RAS's best core count, the same-solver port ran at 0.62 to 1.24 times Native's speed on the 2D cases, so it can be slower.
- `faer` agrees with Native to a tolerance, not bit for bit, and is not qualified on the Chippewa SWE-ELM case.

**Wine is an open control gap.** We have never timed HEC-RAS under Wine against Windows on identical hardware, so every cloud ratio against Native carries an unknown. If Wine slowed Native by 10%, the 5.0 would become 4.5 and Kalamazoo's 1.33 would become 1.21. The next control is one Windows host and one large mesh: Native, engine with oneMKL, and engine with `faer`, with at least three repeats, then Native again under Wine on the same machine.

---

## 7. Volume Conservation, Iterative Solvers, and Tolerances

### 7.1 What Is Conserved, and to What Precision

Let the residual of cell $i$ at an accepted step be
$$
r_i \;=\; b_i - V_i(z_i) - \sum_j w_{ij}\,(z_i - z_j), \qquad w_{ij} = w_{ji},
$$
where $b_i$ collects the old volume, sources, boundary flows, and any explicit flux terms. Each interior face appears once with each sign, so its flow cancels in the sum over cells:
$$
\sum_i V_i(z_i) - \sum_i b_i \;=\; -\sum_i r_i .
$$

This identity is a hand derivation in exact arithmetic and is not one of the Lean theorems in this package. It says three things:
1. **The volume error of a step equals the summed residual that was accepted.** The scheme is conservative *to the accepted nonlinear residual*. It is not exact, and in floating point there is also rounding.
2. **The linear solver enters only through that residual.** Direct and iterative solvers face the same balance. An unconverged iterative solve leaves a larger residual, not a different conservation law.
3. **Errors add from step to step; the balance itself does not amplify them.** This says nothing about how stage errors behave.

Theorem `EN.4` is a separate statement. It shows that coarse *operators* keep zero column sums in exact arithmetic. It does not bound the volume error of a computed flood.

### 7.2 Where the Implementation Departs from the Convergence Theory

Brugnano and Casulli (2008, 2009) and Casulli (2009) prove convergence of Newton-type iterations for piecewise-linear systems of this kind. Their results assume exact linear solves and the correct slope for each cell's volume curve. The engine follows HEC-RAS and departs from those assumptions:
- Dry cells use the slope of the first table segment rather than zero, and the acceptance test covers wet cells only. A cell that dries during a step can therefore keep a residual that the test does not see. Direct and iterative solvers share this behavior.
- The last correction in a step is usually accepted without testing the residual again.
- On the GPU path linear solves are inexact, so the iteration is an inexact Newton method (Dembo et al., 1982).

The cited theorems therefore motivate the method. They are not a convergence proof for this code, and stages in dry cells need not be unique.

### 7.3 Measured Volume Error and Stage Agreement

**Table 10.** Volume error as reported by each solver's own ledger, as a percentage of initial plus inflow volume, and the largest stage difference from Native at saved times.

| Case | Native | Engine CPU (direct) | Engine GPU (iterative) | Largest stage difference from Native; share of cells above 0.01 ft |
| :--- | ---: | ---: | ---: | :--- |
| Cummins2D peak burst, DW | 1.4e-10 | 1.3e-10 | 2.4e-10 | 0 ft at saved times (CPU and GPU) |
| GalIs, DW | 2.9e-5 | 2.4e-5 | not in this audit | CPU 1.45 ft; 0.025% |
| UPGU1, DW | 4.6e-4 | 4.6e-4 | not in this audit | CPU 0 ft at saved times |
| DMF_1, DW | 2.0e-5 | 2.0e-5 | not in this audit | CPU 1.74 ft; 0.0023% |
| GalIs, SWE-ELM | 1.54e-3 | 1.55e-3 | 1.56e-3 | CPU 2.71 ft; 1.2%. GPU 3.39 ft; 2.2% |
| UPGU1, SWE-ELM | −0.0106 | −0.0108 | −0.0127 | CPU 7.13 ft; 5.7%. GPU 7.86 ft; 6.3% |
| DMF_1, SWE-ELM | 0.874 | 0.859 | 0.860 | CPU 7.44 ft; 7.5%. GPU 5.98 ft; 7.6% |
| BaldEagle levee breach | 0.0446 | 0.0446 | not supported | CPU 0.24 ft; 2.0% |

- **The iterative solver did not degrade the volume balance where the nonlinear iteration converged.** On seven such runs its volume error was within 0.0001 acre-feet of a direct solver's. On the two that did not converge (UPGU1 and DMF_1 with SWE-ELM) the gap was at most 0.012% of total volume.
- **A good volume balance does not show that stages are right.** The SWE-ELM rows close their balance to within 1% and still differ from Native by several feet in some cells. The UPGU1 and DMF_1 SWE-ELM rows are stress tests: diffusion-wave plans switched to SWE-ELM at a fixed 60 s step. On UPGU1 every solver tried, *including Native*, ended 175 of 180 steps with a volume residual above the 0.01 ft tolerance.
- **An active dam breach now runs on both iterative GPU paths, on unreleased branches only.** The test is a small one (18,066 cells): a 72 h plan derived from HEC's BaldEagle dam-break example, changed so that the dam breaches down to the bed. Results are from commit `2031d805` unless noted:
  - *`gpu-amg` (matrix assembled on the CPU, solved on the GPU) passes `L2`.* The largest stage difference from Native is 0.00995 ft, just inside the 0.01 ft limit. Peak breach flow is 530,805.81 cfs against 530,806.13 cfs. This needed a raised iteration limit: one solve took 107 iterations, and the default limit is 100.
  - *The volume error matches Native's:* 112.0856 against 112.0861 acre-ft. Most of it (about 66 acre-ft) arises in one step, when HEC-RAS lowers the bed of a cell beside the breach and so gains water. The engine copies that behavior.
  - *`gpu-amg-vram`, the fully GPU-resident path, refused this plan at `2031d805` and now runs it* (commit `50a8e035`). On an RTX 6000 it is 2.7 times faster than `gpu-amg`: 88.9 s against 244.5 s, means of two runs. Native's peak pool stage is 666.6735 ft, and saved pool stages agree within 0.006 ft. The run narrowly misses `L2`: one cell, in one output row before the breach, differs by 0.0129 ft. A finer-interval tailwater series at the dam differs by up to 0.072 ft. This path still refuses a breach plan that also has a two-mesh link or a storage-area connection.
  - *The CPU multigrid solver `amg` fails on it.* It stops with a convergence error between hours 44 and 61 at every setting tried, after the breach has peaked, for reasons not yet known. It does finish a smaller breach (92,869 cfs) within `L2`.
  - *The CPU direct solver finishes but narrowly misses `L2`:* one cell differs by 0.0194 ft.
- **Most tested features now agree between GPU and CPU.** On unreleased commit `fb4e3862`, 39 of 45 test fixtures matched the engine's CPU results at `L2` on every GPU path tried. That is not agreement with Native: 19 of the 45 matched Native on every GPU path, and the CPU path itself matched Native on 22. The six exceptions include a larger BaldEagle breach plan (up to 0.23 ft from the CPU) and Kalamazoo plans `p44` and `p52`. On `p44`, a diffusion-wave plan, the resident path matches both Native and the CPU to 0.00012 ft, but the `gpu-amg` path refuses it.
- **An iterative solve has failed on a real model.** On one Kalamazoo plan, a local system of 11,548 rows did not reach tolerance within 1,000 iterations at any setting tried. The run stopped with an error rather than accepting the answer, and that system is now solved directly. HEC also names lack of robustness as the main disadvantage of iterative solvers (Hydrologic Engineering Center, n.d.).
- **SWE-ELM advection is not in conservative form.** Like HEC-RAS, the engine advects momentum along characteristics, and schemes of that kind can converge to wrong shock speeds (Hou & LeFloch, 1994). We make no claim about dam-break bores or other shocks. Conservative Godunov-type solvers are the appropriate tools for those.

### 7.4 One Tolerance per Number

A timing means little beside an accuracy figure obtained with a different tolerance. The table states which tolerance applies to each result in this paper.

| Result | Linear solve | Nonlinear iteration | Accuracy figure measured at |
| :--- | :--- | :--- | :--- |
| Section 5.1, CPU kernels | relative residual `1e-10` | none (one linear system) | the same solves |
| Section 5.2, GPU kernels | relative residual `1e-12` | none (one linear system) | the same solves |
| Sections 6 and 7.3, full runs | direct, or the GPU solver's settings for that run | the plan's own HEC-RAS tolerances | output files of runs with the same plan and engine version |
| Section 5.3, GPU prototype | storm-specific stop | storm-local | saved stages against independent sessions |
| Section 5.4, exact protocol | matched `1e-12` | not specified | public suite outstanding |

The kernel-level agreement in Section 5.2 (at most `2.7e-13`) must not be quoted beside a Section 6 run time.

---

## 8. Explicit GPU Solvers, Semi-Implicit Solvers, and Model Continuity

A fair reading of Section 6 needs a comparison we did not run: a modern explicit finite-volume solver on the same GPUs. This section sets out what can be said from step-size arithmetic and published rates.

### 8.1 Step Counts

An explicit scheme must keep its time step below the time a wave takes to cross a cell. From saved depths and velocities, we computed how many steps a globally stepped explicit scheme would need at a Courant number (CFL) of 0.5 for each semi-implicit step taken.

**Table 11.** Explicit steps needed per semi-implicit step at CFL 0.5, and the iterations the semi-implicit step costs. Divide the step counts by 1.9 for CFL 0.95.

| Case | Explicit steps, mesh as built | Explicit steps, smallest 0.1% of cells merged | Conjugate-gradient iterations per semi-implicit step |
| :--- | ---: | ---: | ---: |
| Cummins2D onset | 1.7 | 1.4 | not computed |
| Cummins2D peak burst | 3.9 | 1.8 | 52 |
| DMF_1 | 11.2 | 4.9 | 114 |
| GalIs | 18.9 | 14.9 | 139 |
| UPGU1 burst | 167 | 7.1 | 78 |

**The largest multiplier comes from a few sliver cells.** The UPGU1 mesh has a 2.6 ft cell among cells with a 200 ft median size. Merging the smallest 0.1% cuts 167 to 7.1, so the larger figure must not be quoted alone. Local time stepping would help an explicit code further, although published GPU gains are only 1.2–2.8 times (Dazzi et al., 2018).

**Cell updates per second is not a fair unit on its own.** It counts every update equally, however little time that update advances, so it favors solvers that take many small steps. A fairer unit is the simulated time delivered:

$$
\text{simulated speed} \;=\; \frac{\text{cells} \times \text{simulated seconds} \times \text{storms}}{\text{wall seconds}} \;=\; \text{updates per second} \times \text{mean time step}.
$$

The table compares our measured A10 batches with a hypothetical explicit solver that sustains 100 million updates per second, within the published A10 range in Section 8.2, at the CFL 0.5 steps of Table 11. Units are millions of cell·simulated-seconds per wall-second.

| Case | Engine, A10 batch (measured) | Explicit at 100 million updates/s (calculated) | Faster |
| :--- | ---: | ---: | :--- |
| Cummins2D peak burst | 186 | 437 | explicit, 2.4× |
| GalIs (50 ft median cells) | 134 | 159 | explicit, 1.2× |
| UPGU1 burst, mesh as built | 152 | 10 | engine, 15× |
| UPGU1 burst, smallest 0.1% of cells merged | 152 | 245 | explicit, 1.6× |

The same update rate wins on the coarse mesh, nearly ties on the finer one, and loses badly on the mesh with slivers. Merging a few slivers reverses that last result, so the outcome depends on the mesh as much as on the solver. At CFL 0.95 the explicit figures rise 1.9 times.

### 8.2 What We Concede

A raw cell-update rate counts work, while $N_{\mathrm{cells}}\sum_i\Delta t_i/t_{\mathrm{wall}}$ measures **cell · simulated-seconds / wall-second** over a storm. For a fixed mesh and global steps, this equals updates/s times the mean simulated step. A breakline sliver can constrain the explicit step across an entire unstructured mesh. Conversely, a semi-implicit step pays for nonlinear and linear iterations and subgrid lookups, including 30-knot hydraulic tables in the layout of Section 4.1. A uniform-grid update need not include that work. Section 8.1 shows how the UPGU1 ranking reverses at the same assumed update rate after sliver removal. We did not run an explicit solver on these same models. A direct comparison would require matched terrain, forcing, output, accuracy targets and governing equations.

- **Explicit GPU solvers can match or beat our storm rates on several of these meshes.** To equal our A100 peak-burst batch, an explicit code would need about 88 million cell updates per second. LISFLOOD-FP 8.3 reports results equivalent to about 1,500 million on an A100, though on a uniform grid in single precision (Rehman et al., 2026). For our A10 batch the figure is 42 million, against roughly 87–122 million that we derive from published TUFLOW HPC run times on an A10 (TUFLOW, n.d.), assuming its time step halves with cell size. These rates are step-count equivalents; Section 8.1 converts them to simulated speed.
- **In the closest published comparison, explicit won.** Buwalda et al. (2023) compared both approaches on GPUs using structured grids. The explicit scheme was 2.5–4.8 times faster end to end on a River Meuse model.
- **A semi-implicit step often does more sweeps than the explicit steps it replaces.** The iteration counts in Table 11 exceed the step counts in every row with both, except UPGU1 as built.
- **Explicit conservative schemes are the better choice** for dam breaks, bores, and transcritical flow, and for uniform meshes without existing HEC-RAS models.

These are cost comparisons between different equations: our runs use the diffusion wave, and the explicit codes solve full or local-inertia shallow-water equations. For the diffusion wave itself, an explicit step shrinks with the *square* of cell size (Hunter et al., 2005), which makes explicit time stepping unattractive on fine meshes. We found no published GPU benchmark for InfoWorks ICM that gives cells, steps, and run time together, so we make no speed claim about it in either direction.

**On the full shallow-water equations the explicit advantage grows.** The table in Section 8.1 uses diffusion-wave runs whose steps average about 17–30 s. There the A10 engine came within 1.2–2.4 times of the assumed explicit rate on two meshes and beat it on a third, as built. At the 1–2 s steps of Section 6.8 the long-step advantage is gone. Table 11a asks how fast an explicit solver must run to equal our A10 batches, then compares that with the 87–122 million updates per second derived above.

**Table 11a.** Explicit rate needed to match our full shallow-water A10 batches at CFL 0.5. Calculated; no explicit solver was run.

| Fixture | Explicit steps per engine step | Rate that equals our A10 batch (million updates/s) | Explicit at 87–122 million is faster by |
| :--- | ---: | ---: | ---: |
| MIDG02 | 1.73 | 38.4 | 2.3–3.2× |
| GalIs | 0.62 | 15.0 | 5.8–8.1× |
| Kalamazoo | 7.49 | 8.7 (113 with warm-up) | 10–14× (0.8–1.1× with warm-up) |
| Cummins2D | 0.43 | 5.8 | 15–21× |

On GalIs and Cummins2D the explicit step is *longer* than ours, so the implicit method pays for iterations and gains no step size. The Kalamazoo range depends on whether the 6 h warm-up counts as useful work. The comparison assumes the published rate holds on the same cells, and it says nothing about accuracy.

**This sharpens the choice of tool:**
- *Work that must stay on HEC-RAS 7.0.2's own SWE-ELM equations.* The engine costs 3.4–11.7 times less per storm than Native on a rented GPU (Table 9b). An explicit code solves different discrete equations and cannot replace it.
- *Shocks, bores, and other short-step problems with no such constraint.* A conservative explicit GPU solver is the better tool. An f-wave scheme (Bale et al., 2003), which builds the source terms into the wave decomposition, is a natural candidate for future work. We have not timed one for this paper.

### 8.3 What Krylov Methods Do Here

"Krylov" names a family of iterative techniques with many uses. Torrilhon (2012) uses one to approximate the dissipation term inside a Riemann flux for large hyperbolic systems. That is unrelated to this work. Here, implicit time stepping produces a symmetric positive-definite system for the water surface (Casulli, 1990; Casulli & Stelling, 2011; Casulli, 2019), and preconditioned conjugate gradients solves it. Operational codes that solve their free-surface equation this way include D-Flow FM (Kernkamp et al., 2011), SCHISM (Zhang et al., 2016), and SUNTANS (Fringer et al., 2006). HEC-RAS defaults to a direct solver and offers iterative ones. Aggregation multigrid with recursive Krylov cycles follows Notay and Vassilevski (2008) and Notay (2010).

### 8.4 Why Continuity Matters

The case for this engine is not that semi-implicit methods are faster in general. It is that an existing HEC-RAS 7.0.2 plan can be run as it stands: same mesh, subgrid tables, structures, and calibration.

- **Map revisions.** Where base flood elevations are already established, 44 CFR 65.6(a)(8) calls for "the same hydraulic computer model used to develop the base flood elevations", with stated exceptions (Code of Federal Regulations).
- **State programs.** Table 8 of the Louisiana Watershed Initiative's modeling guidance (Louisiana Watershed Initiative, 2021) lists HEC-RAS 1-D and 2-D as required.

**Reproducing HEC-RAS does not make this engine an accepted program.** 44 CFR 65.6(a)(6) requires review and acceptance by a government agency, and this engine has had none. Other programs, including explicit ones, are on FEMA's list. A defensible use today is calibration, sensitivity, and ensemble work with this engine, and the run of record in HEC-RAS.

---

## 9. Subgrid Tables: Merging Similar Curves Against Lossless Repacking

Each cell and face carries a small table of volume or conveyance against water level. Many look alike, so a natural idea is to merge tables that agree within 1% and store fewer. We tested it by building merged tables and rerunning the storms. "Moved" means a wet cell whose peak water surface changed by more than 0.02 ft.

**Table 12.** Effect of merging tables at 1%.

| Rule | GalIs: table memory saved / wet cells moved | UPGU1 | Cummins2D |
| :--- | :--- | :--- | :--- |
| Within 1% at every depth | 15.5% / 21 cells | 0.2% / 131 cells | 0.3% / 0 cells |
| Within 1% of each table's full range (cells only) | 31.6% / 20,937 cells (3.9%) | 40.6% / 258,170 cells (62.5%) | 36.5% / 850,386 cells (60.5%) |

- **A strict rule is nearly harmless but finds little to merge.** On terrain with relief, each table is close to a fingerprint of its own cell. The flat coastal GalIs mesh is the partial exception.
- **A loose rule saves memory by moving water.** One percent of a deep table's range is a large error when the cell is shallow. Stored water changed by 1.0% on Cummins2D and 2.2% on UPGU1.
- **The solver's volume balance does not reveal this.** The merged runs still balanced, because each run is checked against the tables it was given.

**Tables are also a small share of host memory** once storms share them: 1.4% of the 16-storm Cummins2D process and 1.1% on GalIs.

**On the GPU, a lossless change does more, and it is now built and measured.** In `0.4.0-exp` the diffusion-wave GPU path pads each group of 32 tables to the longest in the group. An unreleased development revision (commit `f93ce415`) stores them back to back with an offset index (a CSR layout). We compared it with its parent revision on an A10, using the Cummins2D peak burst with full output:
- **Memory fell** by 578 MiB for one storm (3,396 to 2,818 MiB) and 568 MiB for twelve (18,020 to 17,452 MiB). That agrees with the 580–608 MB we had calculated (578 MiB is 606 MB). Strict 1% merging would save about 2 MB there.
- **Results did not change.** All 13 result files matched the reference digest exactly.
- **Table lookups are bitwise identical.** A separate host-side test ran the old and new lookup code on the tables of four models, and all 298,580,302 lookups agreed.
- **Speed did not improve.** Twelve storms took 118.6 s against 116.7 s. Each configuration was timed once, so a 1.6% difference is inconclusive. The gain is memory, not time.

**Two other ideas from the same A10 session did not pay, and both stay off.**
- *Single-precision (FP32) multigrid inside the double-precision solver* saved another 1,974 MiB at twelve storms but cut throughput by 17% (143.0 s against 118.6 s).
- *Starting each step from a clamped extrapolation of the stage* cut iterations by only 1.5% (3,557 against 3,611 per storm). The batch took 117.5 s against 118.6 s, which is within noise.

Both kept saved water levels identical to Native but changed other result datasets. We therefore keep exact tables, share one copy between storms, and store them back to back.

---

## 10. Lean `v4.36.0` Verification Architecture and Artifact Provenance

The formal package [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) follows FloodProofs's isolated-domain verification protocol (Katzenmeyer, 2026):

1. **Frozen statement surface (`spec/SHA256SUMS.txt`):** `Challenge.lean`, `Challenge/EnsembleBatchedPrecond.lean`, `Spec/Common.lean`, `Spec/EnsembleBatchedPrecond.lean`, `comparator.json`, `spec/headline.txt`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), and pinned `lake-manifest.json` (Mathlib rev `fc4f59e5`) are SHA-256 frozen. The two `Spec/` files are **trusted statement surface**: the freeze fixes their identity, and the proofs rely on their definitions, but nothing here proves that those definitions model a hydraulic solver correctly.
2. **Whole-library axiom allowlist and non-vacuity audit (`gate/AxiomAudit.lean`):** Every declaration in `FloodLeanEnsembleBatchedPrecond` (238 audited declarations, 6 headline hypothesis-bundled theorems, `0` failures) uses only the standard 3-axiom allowlist (`propext`, `Quot.sound`, `Classical.choice`) with `0 sorry`, `0` custom axioms, and `0` unsafe/extern escapes. Every hypothesis bundle (`EnsembleBoxValid`, `PositiveRangeValid`, `MonotoneEndpointsValid`, `SharedHierarchyValid`, `LogClusterValid`, `RatEnsembleCertValid`) has a machine-checked existential non-vacuity witness (`Witness/EnsembleBatchedPrecond.lean`).
3. **Six-checker paranoid replay (`GATE_PARANOID=1`):** Local Slurm verification (`GATE_SH_VERSION=3`, `GATE_PARANOID=1`, `0` warnings under `--wfail`) replayed all 5 library modules through `leanchecker` and exported all 12 frozen theorems through `lake comparator --paranoid`, receiving acceptance from all 6 checkers (`Lean paranoid kernel`, `lean4lean` [Carneiro, 2024], `nanoda`, `con-leche`, `con-ron`, and `Lean default kernel`).
   - `FORMAL_TREE_SHA256`: `639f824646e3f6feb6c38b3a681bf306251c383c3c1df9a48493ee663e5115d4`
   - `COMPARATOR_THEOREMS_SHA256`: `9fe3c4ddd73ccb5016308018193634b4cd6fd3a411ce36124a245bf563968ba4`
   - **Current public tier:** `HYPOTHESIS` / local Slurm `GATE_PARANOID=1` replay (non-attesting until GitHub Actions `verify-domain.yml` completes Tier A `bubblewrap --paranoid` + SLSA Build Provenance attestation on `main`).

| Theorem ID | Lean Declaration (`FloodLeanEnsembleBatchedPrecond.*`) | Hypothesis Bundle / Witness | Claim Level |
| :--- | :--- | :--- | :---: |
| `EN.1a` | `ensemble_geometric_mean_spectral_equiv` | `EnsembleBoxValid` / `ensembleBoxValid_witness` | `L1` |
| `EN.2a` | `geometric_mean_unique_minimax` | `PositiveRangeValid` / `positiveRangeValid_witness` | `L1` |
| `EN.2b` | `monotone_return_period_sqrt_kappa` | `MonotoneEndpointsValid` / `monotoneEndpointsValid_witness` | `L1` |
| `EN.3a` | `arithmetic_mean_linear_degradation` | Hypothesis-free ($\forall R > 1$) | `L1` |
| `EN.3b` | `arithmetic_mean_suboptimal_witness_R100` | Hypothesis-free ($R = 100$) | `L1` |
| `EN.4` | `shared_boolean_P_m_matrix_and_mass_conservation` | `SharedHierarchyValid` / `sharedHierarchyValid_witness` | `L1` |
| `EN.5a` | `dry_edge_zero_envelope_precond_blowup` | Hypothesis-free ($\forall W > 0$) | `L1` |
| `EN.5b` | `dry_edge_non_envelope_coarse_blowup` | Hypothesis-free ($\forall W > 0$) | `L1` |
| `EN.6a` | `log_cluster_partition_bound` | `LogClusterValid` / `logClusterValid_witness` | `L1` |
| `EN.6b` | `verifyEnsembleCert_sound` | `RatEnsembleCertValid` / `ratEnsembleCertValid_witness` | `L1` |
| `EN.6c` | `returnPeriod4_checker_verified` | Hypothesis-free (`norm_num`) | `L1` |
| `EN.6d` | `returnPeriod4_geom_beats_arith_bound` | Hypothesis-free (`mkReturnPeriodEnsemble`) | `L1` |

---

## 11. What Lean Does NOT Prove

Following ASME VVUQ 1-2022 (ASME, 2022), Oberkampf & Roy (2010), and NASA-STD-7009B (NASA, 2024), `L1` Lean proofs constitute exact-arithmetic mathematical model verification supporting code verification—**never** compiled-code parity (`L2`), floating-point safety (`L4`), physical validation, a Professional Engineer seal, or regulatory approval.

| Aspect | Covered by `L1` Lean Proof? | Explicit Scope Boundary & Required Companion Evidence |
| :--- | :---: | :--- |
| **IEEE-754 `f32`/`f64` rounding, `DGEMM`/`TRSM` blocking order, and GPU reduction non-determinism** | No | `EN.1`–`EN.6` operate over exact reals (`ℝ`) and exact rationals (`Rat`). Production batched solvers require FP64 outer residual checks and future `L4` float-model bounds (`PENDING-L2`). |
| **Intermediate non-uniform storms inside a $B \ge 3$ ensemble box** | Partial ($\kappa \le R$ via `EN.1`; $\kappa \le \sqrt{R}$ for endpoints/one-sided storms via `EN.2b`) | If distinct sub-basins saturate out of order across return periods, an intermediate storm can exceed $\sqrt{R}$ (up to $R$) unless dynamic clustering groups storms along the dominant scaling direction (`PENDING-L2`). |
| **Dynamic wet/dry edge activation (`wLo = 0 < wHi`) inside a cluster** | No (`EN.1` requires `wHi <= R * wLo`; `EN.5a` demonstrates the failure mode) | Production `E-MM-PCG` must assemble $\bar{A}_g$ on the cluster wet-union edge support with a positive conductance floor or re-cluster when major overbank edges activate (`PENDING-L2`). |
| **Multi-step PCG iteration counts, finite-precision orthogonality loss, or multi-level AMG W-cycle rates** | No | `EN.1`, `EN.2b`, `EN.4`, and `EN.5b` bound static spectral equivalence, Galerkin M-matrix/mass conservation, and two-grid diagonal-norm approximation only. Measured iteration counts (Sections 5.1–5.2) are empirical observations on specific systems, not consequences of these theorems. |
| **Measured CPU/GPU linear-solve speedups, iteration ratios, VRAM, and launch counts (Sections 5.1–5.2)** | No | Measured on specific hardware, synthetic CPU systems, and two non-public captured GPU systems, with development revisions of the engine. Lean proves none of these numbers, and they are not stage parity, end-to-end runs, or `L2` engine parity. |
| **Hardware throughput (`storms/hr`), `3.4 GB` VRAM, `8×` AI lift, Tensor-Core speedup, and 1D–2D overlap** | No | Table 1 figures remain **unmeasured analytical roofline projections** (`PENDING-L2`). The CPU `E-MM-PCG` row is unverified: Section 5.1 tested a different configuration and found an adverse signal. Table 4 reports a failed end-to-end GPU prototype test. It does not time the full projected architecture. |
| **Full-run cost, throughput, agreement with HEC-RAS, and reproducibility (Section 6)** | No | Measured on engine `0.4.0-exp`, and on unreleased revisions in Section 6.8, mostly as single runs. Agreement with Native is uneven (Tables 9c and 10). Cloud Native runs used Wine, whose overhead is unmeasured. The peak-burst boundary-face difference is open in `0.4.0-exp` and closed only on an unreleased branch. |
| **Volume balance of a computed flood (Section 7)** | No | `EN.4` covers zero column sums of coarse operators. The residual identity in Section 7.1 is a hand derivation, and the reported volume errors are measurements. |
| **Explicit against semi-implicit cost (Section 8) and table merging (Section 9)** | No | Step-count arithmetic, published third-party rates, and measured sensitivity and A10 runs. No explicit solver was run. |
| **Compiled-engine `L2` parity, Tier A SLSA attestation on `main`, and cross-family referee sign-off** | Pending | Local Slurm `GATE_PARANOID=1` replay passed; Tier A `bubblewrap` + SLSA attestation runs in CI upon PR/merge. Fresh-context cross-family review, a public reproducible benchmark suite, and end-to-end stage parity remain open. |
| **Physical field validation, P.E. responsible charge, or regulatory approval** | No | Strictly outside mathematical and code verification (ASME VVUQ 1-2022; Oberkampf & Roy, 2010; NASA-STD-7009B). |

---

## 12. Conclusion and Falsifiable Next Steps

Heterogeneous multi-storm hydraulic ensembles cannot use naive single-matrix multi-RHS solves, yet they admit an exact-arithmetic shared-preconditioner and shared-prolongation structure with tight, machine-checked guarantees. Twelve frozen Lean `v4.36.0` theorems (`EN.1`–`EN.6`) establish that entrywise geometric-mean preconditioning uniquely minimizes two-sided spectral distortion at $\sqrt{R}$ (avoiding the linear $(1+R)/2$ degradation of arithmetic averaging), that a single max-envelope Boolean prolongator simultaneously preserves SDD M-matrix structure, SPD, and zero coarse-Laplacian column sums across all $B$ storms (while counterexamples show that a template built without the envelope can fail badly on newly wetted edges), and that $G$-cluster logarithmic partitioning of a scalar range shrinks the distortion exponent to $R^{1/(2G)}$, verified end-to-end by a sound exact-rational checker on a coupled 4-cell, 4-storm watershed.

Three concrete gates govern promotion beyond this pre-submission draft: (1) Tier A clean-room `bubblewrap --paranoid` + SLSA attestation on `main` via `.github/workflows/verify-domain.yml`; (2) independent fresh-context cross-family adversarial review (`R-A`–`R-F` + `R-0`); and (3) completion of the Section 5 kill-test on a public, reproducible suite. The tested configurations failed (Table 4).
- **GPU:** the shared max-envelope hierarchy's solve-phase gain exceeds `2.5×` on a 980k-cell captured system (`2.58–3.32×`, 1.41 GB solver VRAM) but not on a nearly uncoupled 292k-cell system (`1.35–1.64×`). In complete windows the prototype missed the speed, memory and stage criteria.
- **CPU:** `E-MM-PCG` stays below `1×` against a fast supernodal direct baseline in every tested 4-thread, $G = 1$ configuration, which points to narrow monotone storm clusters as its useful regime.

The integrated design with $G \ge 2$ clustering still requires a public, matched-tolerance test. The GPU prototype remains unsuitable for unclustered heterogeneous production batches.

The full runs of the existing engine (Section 6) support five practical conclusions. Pack many small CPU runs rather than a few large ones, with `8×4c` as the default on 32 cores. Choose a GPU by cost per storm on the model at hand; the least expensive card often won, including on three of four full shallow-water fixtures. Quote cost and throughput ratios separately, because a cheaper machine is not a faster one. Report volume error as a residual-bounded quantity, next to stage agreement. And claim continuity with HEC-RAS 7.0.2, not general superiority over explicit solvers, which we calculate to be about 2–21 times faster than our A10 batches at full shallow-water time steps. Open work includes a Wine-against-Windows control on identical hardware, the GPU `Stage per Face` defect on dry outfalls, the missing SWE-ELM reference-line output, releasing the boundary-stage fix and the lossless table layout, a full-output H100 batch, repeats of the single-run points, a same-model test against an explicit GPU code, the one-cell `L2` miss and the refused breach plans on the fully GPU-resident path, the CPU multigrid stall on the large breach, and a run-time predictor that passes a blind test.

---

## Declarations

- **Pre-Submission & Co-Author Consent:** This manuscript is a pre-submission draft. No external journal, preprint server, or DOI minting is authorized without explicit written sign-off from all named human co-authors.
- **Funding and Competing Interests:** To be finalized prior to any external submission. William M. Katzenmeyer is affiliated with CLB Engineering Corporation.
- **Data and Code Availability:** All Lean `v4.36.0` specifications, proofs, witnesses, frozen SHA-256 manifests, and paper source files live in `gpt-cmdr/floodproofs` (`domains/ensemble_batched_precond/` and `papers/multi_storm_ensemble_batched_engine/`, MIT license for code/proofs, CC-BY-4.0 for documentation). An archival Zenodo DOI will be minted prior to any formal journal submission. The engine source is public under the MIT license at https://github.com/gpt-cmdr/ras-commander-fast-unsteady; its `main` branch carries version `0.4.0-exp`, for which no tagged release existed on December 23, 2026. That tree includes the GPU ensemble solver and its benchmark program. The later development revisions `2031d805` (Sections 6.6 and 7.3), `f93ce415` (Section 9), `c7142edf` and `40105d21` (Section 6.8), and `50a8e035` and `fb4e3862` (Section 7.3) are not public yet. The prototype, predictor revision and fusion tests in Sections 5.3, 6.5 and 6.7 also use unreleased code and internal receipts. The Section 5.1–5.2 benchmarks ran development revisions (`e699697` CPU, `b532cb8` GPU) on synthetic and non-public captured systems, and their raw logs are held internally (jobs `117257` and `117443`–`117448`). The raw logs, receipts, and input bundles behind Sections 6–9 are also held internally. None of these measurements can yet be reproduced from public files alone.
- **AI Assistance Disclosure:** Prepared with generative AI assistance (Google Gemini for Lean formalization, diagram drafting, and prose drafting; Anthropic Claude for transcribing the Section 5.1–5.3 measurements from job logs, compiling Sections 6–9 and Figures 3 and 4 from internal benchmark and audit records, and drafting their prose; OpenAI Codex for the end-to-end scorecard, cloud expansion, hardware synthesis and claim-map revision, and deterministic Lean `v4.36.0` multi-checker verification across 6 checkers). No AI system is listed as a co-author; human authors retain full accountability. See [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) for complete role-separation details.

---

## Acknowledgments

We thank an external hydraulic modeling domain expert (name withheld pending permission) for critical review and challenging questions about Krylov methods, volume conservation under iterative stopping rules, explicit GPU solver baselines, and subgrid table representation. Those questions prompted Sections 7–9. Acknowledgment of this review does not imply endorsement of the software or conclusions herein.

---

## References

- American Society of Mechanical Engineers (2022). *Verification, Validation, and Uncertainty Quantification Terminology in Computational Modeling and Simulation (ASME VVUQ 1-2022)*. ASME.
- Bale, D. S., LeVeque, R. J., Mitran, S., & Rossmanith, J. A. (2003). A wave propagation method for conservation laws and balance laws with spatially varying flux functions. *SIAM Journal on Scientific Computing*, 24(3), 955–978. https://doi.org/10.1137/S106482750139738X
- Berman, A., & Plemmons, R. J. (1994). *Nonnegative Matrices in the Mathematical Sciences*. SIAM. https://doi.org/10.1137/1.9781611971262
- Brugnano, L., & Casulli, V. (2008). Iterative solution of piecewise linear systems. *SIAM Journal on Scientific Computing*, 30(1), 463–472. https://doi.org/10.1137/070681867
- Brugnano, L., & Casulli, V. (2009). Iterative solution of piecewise linear systems and applications to flows in porous media. *SIAM Journal on Scientific Computing*, 31(3), 1858–1873. https://doi.org/10.1137/08072749X
- Buwalda, F. J. L., De Goede, E., Knepflé, M., & Vuik, C. (2023). Comparison of an explicit and implicit time integration method on GPUs for shallow water flows on structured grids. *Water*, 15(6), 1165. https://doi.org/10.3390/w15061165
- Carneiro, M. (2024). Lean4Lean: Verifying a Typechecker for Lean, in Lean. *arXiv:2403.14064*. https://arxiv.org/abs/2403.14064
- Casulli, V., & Stelling, G. S. (2011). Semi-implicit subgrid modelling of three-dimensional free-surface flows. *International Journal for Numerical Methods in Fluids*, 67(4), 441–449. https://doi.org/10.1002/fld.2361
- Casulli, V., & Stelling, G. S. (2013). A semi-implicit numerical model for urban drainage systems. *International Journal for Numerical Methods in Fluids*, 73(6), 600–614. https://doi.org/10.1002/fld.3817
- Casulli, V., & Zanolli, P. (2012). Iterative solutions of mildly nonlinear systems. *Journal of Computational and Applied Mathematics*, 236(16), 3937–3947. https://doi.org/10.1016/j.cam.2012.02.042
- Casulli, V. (1990). Semi-implicit finite difference methods for the two-dimensional shallow water equations. *Journal of Computational Physics*, 86(1), 56–74. https://doi.org/10.1016/0021-9991(90)90091-E
- Casulli, V. (2009). A high-resolution wetting and drying algorithm for free-surface hydrodynamics. *International Journal for Numerical Methods in Fluids*, 60(4), 391–408. https://doi.org/10.1002/fld.1896
- Casulli, V. (2019). Computational grid, subgrid, and pixels. *International Journal for Numerical Methods in Fluids*, 90(3), 140–155. https://doi.org/10.1002/fld.4715
- Code of Federal Regulations. *44 CFR 65.6: Revision of base flood elevation determinations*. https://www.ecfr.gov/current/title-44/chapter-I/subchapter-B/part-65/section-65.6
- Dazzi, S., Vacondio, R., Dal Palù, A., & Mignosa, P. (2018). A local time stepping algorithm for GPU-accelerated 2D shallow water models. *Advances in Water Resources*, 111, 274–288. https://doi.org/10.1016/j.advwatres.2017.11.023
- de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In *Automated Deduction – CADE 28* (LNCS 12699, pp. 625–635). Springer. https://doi.org/10.1007/978-3-030-79876-5_37
- Dembo, R. S., Eisenstat, S. C., & Steihaug, T. (1982). Inexact Newton methods. *SIAM Journal on Numerical Analysis*, 19(2), 400–408. https://doi.org/10.1137/0719025
- Dongarra, J. J., Du Croz, J., Hammarling, S., & Duff, I. S. (1990). A set of level 3 basic linear algebra subprograms. *ACM Transactions on Mathematical Software*, 16(1), 1–17. https://doi.org/10.1145/77626.79170
- Fringer, O. B., Gerritsen, M., & Street, R. L. (2006). An unstructured-grid, finite-volume, nonhydrostatic, parallel coastal ocean simulator. *Ocean Modelling*, 14(3–4), 139–173. https://doi.org/10.1016/j.ocemod.2006.03.006
- Hou, T. Y., & LeFloch, P. G. (1994). Why nonconservative schemes converge to wrong solutions: error analysis. *Mathematics of Computation*, 62(206), 497–530. https://doi.org/10.1090/S0025-5718-1994-1201068-0
- Hunter, N. M., Horritt, M. S., Bates, P. D., Wilson, M. D., & Werner, M. G. F. (2005). An adaptive time step solution for raster-based storage cell modelling of floodplain inundation. *Advances in Water Resources*, 28(9), 975–991. https://doi.org/10.1016/j.advwatres.2005.03.007
- Hydrologic Engineering Center (n.d.). Matrix solvers. In *HEC-RAS Hydraulic Reference Manual*. U.S. Army Corps of Engineers. https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/6.1/theoretical-basis-for-one-dimensional-and-two-dimensional-hydrodynamic-calculations/2d-unsteady-flow-hydrodynamics/numerical-methods/matrix-solvers
- Katzenmeyer, W. M. (2024). *Benchmarking Is All You Need: A Data-Driven Approach to Optimizing HEC-RAS Hardware Selection*. https://github.com/gpt-cmdr/HEC-Commander/blob/main/Blog/7._Benchmarking_Is_All_You_Need.md
- Katzenmeyer, W. M. (2026). *FloodProofs: Engine-Agnostic Lean 4 Formal Verification Framework for Computational Hydraulics and Hydrology*. GitHub repository `gpt-cmdr/floodproofs`. https://github.com/gpt-cmdr/floodproofs
- Kernkamp, H. W. J., Van Dam, A., Stelling, G. S., & de Goede, E. D. (2011). Efficient scheme for the shallow water equations on unstructured grids with application to the Continental Shelf. *Ocean Dynamics*, 61(8), 1175–1188. https://doi.org/10.1007/s10236-011-0423-6
- Louisiana Watershed Initiative (2021). *Guidance on Modeling Methodology* (June 29, 2021). State of Louisiana.
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)* (pp. 367–381). ACM. https://doi.org/10.1145/3372885.3373824
- National Aeronautics and Space Administration (2024). *Standard for Models and Simulations (NASA-STD-7009B)*. NASA.
- National Oceanic and Atmospheric Administration, National Weather Service (2024). *NOAA Atlas 14: Precipitation-Frequency Atlas of the United States*. https://hdsc.nws.noaa.gov/pfds/
- Notay, Y., & Vassilevski, P. S. (2008). Recursive Krylov-based multigrid cycles. *Numerical Linear Algebra with Applications*, 15(5), 473–487. https://doi.org/10.1002/nla.542
- Notay, Y. (2010). An aggregation-based algebraic multigrid method. *Electronic Transactions on Numerical Analysis*, 37, 123–146. https://etna.math.kent.edu/vol.37.2010/pp123-146.dir/pp123-146.pdf
- Notay, Y. (2012). Aggregation-based algebraic multigrid for convection-diffusion equations. *SIAM Journal on Scientific Computing*, 34(4), A2288–A2316. https://doi.org/10.1137/110835347
- Oberkampf, W. L., & Roy, C. J. (2010). *Verification and Validation in Scientific Computing*. Cambridge University Press. https://doi.org/10.1017/CBO9780511760396
- Rehman, H. ur, Teferle, F. N. R., & Kesserwani, G. (2026). LISFLOOD-FP 8.3: faster flood simulation on NVIDIA GPUs and an Apple Metal back end for the first-order finite-volume solver. *EGUsphere* [preprint]. https://doi.org/10.5194/egusphere-2026-6299
- Saad, Y. (2003). *Iterative Methods for Sparse Linear Systems* (2nd ed.). SIAM. https://doi.org/10.1137/1.9780898718003
- Torrilhon, M. (2012). Krylov–Riemann solver for large hyperbolic systems of conservation laws. *SIAM Journal on Scientific Computing*, 34(4), A2072–A2091. https://doi.org/10.1137/110840832
- TUFLOW (n.d.). *Hardware Benchmarking*. TUFLOW Wiki, read December 23, 2026. https://wiki.tuflow.com/Hardware_Benchmarking
- Williams, S., Waterman, A., & Patterson, D. (2009). Roofline: an insightful visual performance model for multicore architectures. *Communications of the ACM*, 52(4), 65–76. https://doi.org/10.1145/1498765.1498785
- Xu, J., & Zikatanov, L. (2017). Algebraic multigrid methods. *Acta Numerica*, 26, 591–721. https://doi.org/10.1017/S0962492917000083
- Zhang, Y. J., Ye, F., Stanev, E. V., & Grashorn, S. (2016). Seamless cross-scale modeling with SCHISM. *Ocean Modelling*, 102, 64–81. https://doi.org/10.1016/j.ocemod.2016.05.002
