> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.

# Multi-Storm Ensemble Batched Preconditioning and Shared-Hierarchy Coarsening for Semi-Implicit 2D Subgrid Diffusion-Wave Hydrodynamics: Machine-Checked Lean 4 Theory, Analytical Roofline Blueprint, and First Measured CPU and GPU Linear-Solve Benchmarks

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)  
**Document Type:** Living technical report and formal-methods architecture draft (`Track 3` pre-submission draft; default venue: self-published versioned technical report, held from external journal or preprint submission pending human review, `L2` compiled-engine benchmarks, and cross-family referee sign-off).  
**Verification Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` `GATE_PARANOID=1` replay (`L1` exact arithmetic: 12 frozen theorems, 6 non-vacuity witnesses, `0 sorry`, 3-axiom standard allowlist, 6 independent checkers passing; Tier A SLSA attestation runs in GitHub Actions CI upon PR/merge). **Section 5 now separates two kinds of numbers.** Sections 5.1–5.3 report `MEASURED` compiled-kernel linear-solve benchmarks (CPU `E-MM-PCG` on synthetic 100k/292k/980k-cell grid systems; GPU `Ensemble-AGMG-B` on one anonymized captured 292k-cell and one anonymized captured 980k-cell Newton system). These are single-linear-system benchmarks, not end-to-end runs, stage parity, or `L2` engine parity, and the engine source is not yet public. Every throughput, VRAM, and study wall-time figure in Section 5.5 remains an unmeasured analytical roofline projection (`PENDING-L2`).  
**Review Package:** [`CLAIM_MAP.md`](./CLAIM_MAP.md) (line- and heading-anchored evidence ledger), [`REVIEW_GUIDE.md`](./REVIEW_GUIDE.md) (human and coding-agent reproduction guide), [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) (2026–2027 editorial disclosure), [`references.bib`](./references.bib) (bibliography), and [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) (frozen Lean `v4.36.0` proof pack).

---

## Plain-Language Executive Summary

**What happens in flood-hazard studies:** In real floodplain mapping and design studies, hydraulic engineers rarely simulate a single isolated rainstorm. Instead, they run 8 to 50 return-period or temporal-pattern storms—from frequent 10-year events to rare 500-year floods—across the exact same river-and-floodplain terrain mesh. Running those storms one after another forces a computer to reload the same mesh connections and terrain lookup tables from memory over and over again, leaving modern multi-core processors and graphics cards waiting on memory rather than solving water levels.

**Why simple averaging fails and geometric balancing works:** Even though all storms share the same terrain, a 10-year storm stays mostly inside the main channel while a 500-year flood inundates wide overbanks, so cell storage areas and face flow capacities can differ by a factor of 100 between storms. Using a simple halfway average between the small and large floods produces a reference solver skewed heavily toward the 500-year flood, causing a 50.5-fold mismatch on the 10-year storm. Choosing the geometric midpoint instead (multiplying low and high values and taking the square root) balances both extremes evenly, cutting the worst mismatch from 50.5 down to 10—and grouping storms into two magnitude bands drops that spread further to about 3.2.

**What modelers and solver teams should check:** When solving multiple storms together on shared terrain, check three safeguards: use the geometric midpoint rather than the arithmetic average for any shared preconditioner, build shared coarse-grid groupings from the wettest flood envelope so no overbank channel is missed when smaller storms stay dry, and split wide return-period suites into two or three magnitude bands before factoring (Sections 3 and 4).

**What was checked—and what was not:** An automated exact-arithmetic check verifies the geometric-midpoint balance, shared coarse-grid water-volume conservation, the two-band grouping formula, and counterexamples showing how simple averaging or missing dry-storm channels fail. First solver measurements (Section 5) are mixed. On a graphics card, eight storms solved together ran 2.6 to 3.3 times faster per storm than separate solves on a 980k-cell mesh, but only 1.4 to 1.6 times faster on an easy 292k-cell mesh. On a processor, geometric balancing halved iterations versus simple averaging yet never beat a fast direct solver run storm by storm. These test single equations, not full flood runs. Nothing here provides computer-rounding guarantees, physical field validation, or a Professional Engineer sign-off.

---

## Abstract

Operational flood-hazard engineering—such as FEMA Base Level Engineering and NOAA Atlas 14 design-storm studies—executes $B = 8\text{–}50$ return-period or temporal-pattern storms on an identical 2D subgrid watershed mesh. Single-storm semi-implicit 2D diffusion-wave solves are memory-bandwidth starved on sparse triangular backsolves (`TRSV`, $\approx 0.25\text{ FLOP/B}$) and launch-latency limited on datacenter GPUs. Naive single-matrix multi-right-hand-side solves ($A X = R$) are mathematically invalid for heterogeneous flood ensembles because each storm $s \in \{1,\dots,B\}$ produces distinct wetted storage areas $D^{(s)}$ and face conductances $T^{(s)}$ ($A^{(1)} \ne \dots \ne A^{(B)}$). This paper develops and formally verifies the exact-arithmetic mathematical foundation for a **Multi-Storm Ensemble Batched Engine** combining (i) shared-geometry `AoSoA-32×B` state co-scheduling, (ii) **Geometric-Mean Ensemble Preconditioning (`E-MM-PCG`)** enabling BLAS-3 multi-RHS triangular solves (`TRSM`/`GEMM`), and (iii) **Shared Max-Envelope Boolean Prolongation (`Ensemble-AGMG-B8`)**. In Lean `v4.36.0` (`domains/ensemble_batched_precond`, 12 frozen theorems, 6 non-vacuity witnesses, `0 sorry`, 3-axiom standard allowlist, 6-checker `GATE_PARANOID=1` replay), we prove six theorem families (`EN.1`–`EN.6`): entrywise geometric-mean preconditioning $\bar{A} = \bar{D} + \bar{T}$ is SPD SDD M-matrix and satisfies $\frac{1}{\sqrt{R}}\bar{A} \preceq A^{(s)} \preceq \sqrt{R}\bar{A}$ across all $B$ storms (`EN.1`); the geometric mean uniquely minimizes two-sided distortion at $\sqrt{R}$ and yields endpoint condition number $\le \sqrt{R}$ on monotone return-period chains (`EN.2`), whereas arithmetic-mean preconditioning degrades linearly as $(1+R)/2$ (`50.5` vs `10` at $R=100$, `EN.3`); a single surjective Boolean aggregation $\mathbf{P}$ preserves symmetry, SDD M-matrix structure, SPD, exact coarse Laplacian volume conservation $\mathbf{1}^T(\mathbf{P}^T T^{(s)}\mathbf{P}) = \mathbf{0}^T$, total storage conservation, and constant near-nullspace simultaneously for all $B$ storms (`EN.4`), whereas single-storm non-envelope templates suffer unbounded preconditioner (`1 + 2W`) and two-grid approximation (`>= W/4`) blowup on dry-in-template edges (`EN.5`); and $G$-cluster logarithmic partitioning collapses per-cluster geometric distortion to $R^{1/(2G)}$, paired with a sound, kernel-evaluated exact-rational verifier applied to a 4-cell, 4-storm coupled return-period watershed (`EN.6`). First measured compiled-kernel linear-solve benchmarks (Section 5) bear on the pre-registered kill-test without completing it. On the GPU, eight storms solved together on one shared max-envelope hierarchy with interleaved `[nnz][B]` values ran `2.58–3.32×` faster per storm than eight sequential own-hierarchy solves on an anonymized captured 980k-cell system: 1,409 MiB solver VRAM, every storm at true relative residual `< 1e-12`, and results bitwise identical to `B = 1` solves on the same hierarchy. An 80%-dry storm converged on the wet envelope hierarchy, consistent with `EN.4`. On a nearly uncoupled captured 292k-cell system, the gain was only `1.35–1.64×`. On a 4-thread CPU with synthetic grids, geometric-mean `E-MM-PCG` cut maximum PCG iterations `2.1–2.2×` against the arithmetic mean on monotone `R = 100` ensembles, as `EN.2`/`EN.3` predict. It gave no gain on non-monotone ensembles and never beat per-storm supernodal factorization (best `0.915×`). The CPU criterion therefore fails in the tested configuration (4 threads, $G = 1$, single linear solves); the pre-registered 8-core, $G = 2$, full-run configuration remains unverified. Full-run throughput, full-run VRAM, and study wall-time figures stay unmeasured roofline projections (`PENDING-L2`).

**Keywords:** semi-implicit 2D diffusion wave; multi-storm flood ensembles; geometric-mean preconditioning; aggregation-based algebraic multigrid; M-matrix conservation; BLAS-3 multi-RHS; Lean 4 formal verification; roofline analysis.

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

*Scope caveat (explicit in Section 7):* In a $B \ge 3$ ensemble where two spatial subregions saturate out of order (for example, region 1 reaches $\overline{d}_1$ while region 2 remains at $\underline{d}_2$ in an intermediate storm), that intermediate storm stays bounded by $\kappa \le R$ via `EN.1`, not necessarily $\sqrt{R}$, unless storms are clustered along the dominant scaling direction.

**Theorems `EN.3a` and `EN.3b` (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`).** Hypothesis-free parametric $2 \times 2$ SPD SDD M-matrix counterexamples prove that for **every** $R > 1$, taking $A_1 = \operatorname{diag}(1, 1)$ and $A_2 = \operatorname{diag}(1, R)$, the arithmetic-mean preconditioner $A_{\text{arith}} = \frac{1}{2}(A_1 + A_2)$ suffers exact Rayleigh condition ratio $(1 + R)/2$ on $A_1$ (linear in $R$), whereas $A_{\text{geom}}$ achieves $\sqrt{R} < (1 + R)/2$ on both $A_1$ and $A_2$. At $R = 100$, $\kappa(A_{\text{arith}}^{-1} A_1) = 50.5$ versus $\kappa(A_{\text{geom}}^{-1} A_1) = 10.0$—a **$5.05\times$ condition-number penalty** (and a $\sqrt{5.05} \approx 2.25\times$ conjugate-gradient iteration penalty; Saad, 2003).

![Figure 2. Exact L1 condition-number scaling of arithmetic mean (1+R)/2 vs geometric mean sqrt(R) and G-cluster logarithmic partitioning R^(1/(2G))](figures/fig2_spectral_minimax_and_clustering.svg)

**Figure 2.** Exact analytical scaling curves verified by Lean theorems `EN.1`, `EN.2`, `EN.3`, and `EN.6` over dynamic range $R \in [1, 100]$. At $R = 100$, arithmetic-mean preconditioning hits $50.5$, single-cluster geometric-mean preconditioning drops to $10.0$, $G = 2$ logarithmic clusters reduce the bound to $100^{1/4} \approx 3.16$, and $G = 3$ clusters reach $100^{1/6} \approx 2.15$.

### 3.3 Shared Max-Envelope Boolean Prolongation and Exact Volume Conservation (`EN.4`) with Dry-Edge Blowup Counterexamples (`EN.5`)

In GPU algebraic multigrid (`Ensemble-AGMG-B8`; Notay, 2010), constructing and storing $B$ independent aggregation hierarchies destroys index sharing and forces separate kernel launches per storm. Instead, construct **one** surjective piecewise-constant Boolean aggregation map $\operatorname{agg} : \iota \to \kappa$ (prolongator $P_{i, I} = \mathbf{1}_{\operatorname{agg}(i) = I}$) from the max-wetness envelope matrix $A^{\max}$, and apply the exact same $\mathbf{P}$ to every storm $s \in \text{Fin } B$.

**Theorem `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`).** Under `SharedHierarchyValid` (surjective $\operatorname{agg}$, positive storages $d_i^{(s)} > 0$, symmetric nonnegative conductances $w_{ij}^{(s)} \ge 0$), for **every** storm $s \in \text{Fin } B$ simultaneously, the Galerkin coarse matrix $A_c^{(s)} = \mathbf{P}^T A^{(s)} \mathbf{P}$ and coarse Laplacian $T_c^{(s)} = \mathbf{P}^T T^{(s)} \mathbf{P}$ satisfy:
1. $A_c^{(s)}$ is a symmetric SDD M-matrix with exact aggregated storage margin $d_c^{(s)}(I) = \sum_{\operatorname{agg}(i)=I} d_i^{(s)} > 0$;
2. $A_c^{(s)}$ is strictly positive definite (`IsStrictPosDef`);
3. **Exact coarse discrete volume conservation:** $\forall J \in \kappa,\; \sum_{I \in \kappa} (T_c^{(s)})_{I, J} = 0$ (i.e., $\mathbf{1}^T (\mathbf{P}^T T^{(s)} \mathbf{P}) = \mathbf{0}^T$—zero artificial water creation or loss on coarse grids across every storm);
4. **Exact total storage conservation:** $\sum_{I \in \kappa} d_c^{(s)}(I) = \sum_{i \in \iota} d_i^{(s)}$;
5. **Exact constant near-nullspace preservation:** $\forall c \in \mathbb{R},\; (c\mathbf{1})^T A_c^{(s)} (c\mathbf{1}) = c^2 \sum_{i \in \iota} d_i^{(s)}$.

**Why the max-wetness envelope is mandatory (`EN.5a`, `EN.5b`).** Two hypothesis-free parametric counterexamples refute single-storm (non-envelope) templates whenever an edge is dry in a smaller template storm ($w^{(1)} = 0$) but strongly coupled ($w^{(2)} = W > 0$) in a larger flood:
- **Theorem `EN.5a` (`dry_edge_zero_envelope_precond_blowup`):** On a 2-cell system ($d = (1, 1)$), omitting storm-2 conductance $W > 0$ from the reference preconditioner $\bar{A}$ makes the preconditioned Rayleigh quotient on $(1, -1)$ equal $1 + 2W$ (arbitrary blowup; exact value $2{,}000{,}001$ at $W = 10^6$).
- **Theorem `EN.5b` (`dry_edge_non_envelope_coarse_blowup`):** On a 3-cell system ($d^{(2)} = (1, 1, W)$, $w^{(2)}_{01} = W$, $w^{(2)}_{12} = 0$), a single-storm aggregation $\operatorname{agg}_{\text{bad}}$ built when edge $(0, 1)$ is dry merges $\{1, 2\}$ and splits the storm-2 strong edge $(0, 1)$. For the smooth storm-2 vector $\mathbf{v} = (1, 1, 0)$ ($\mathbf{v}^T A^{(2)} \mathbf{v} = 2$), **every** coarse vector $\mathbf{y} \in \mathbb{R}^2$ suffers an AMG two-grid diagonal-norm approximation ratio (Xu & Zikatanov, 2017)
  $$
  \frac{\|\mathbf{v} - \mathbf{P}_{\text{bad}}\mathbf{y}\|_{D_{A^{(2)}}}^2}{\mathbf{v}^T A^{(2)} \mathbf{v}} \;\ge\; \frac{W}{4} \;\longrightarrow\; \infty,
  $$
  whereas max-envelope aggregation $\operatorname{agg}_{\text{env}}$ merging $\{0, 1\}$ and $\{2\}$ achieves exact approximation error $0$.

### 3.4 $G$-Cluster Logarithmic Partitioning and Computable Exact-Rational Verification (`EN.6`)

When an ensemble spans $R = 100$ (e.g., 10% through 0.2% AEP), partitioning the storms into $G \in \{2, 3\}$ contiguous log-ratio clusters further compresses the preconditioned spectrum at modest factorization cost:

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
1. Build ONE unscaled Boolean prolongation hierarchy $\{\mathbf{P}_\ell\}$ on the max-envelope operator $A^{\max} = \max_s A^{(s)}$. By `EN.4`, $\mathbf{P}_\ell^T A_\ell^{(s)} \mathbf{P}_\ell$ is guaranteed symmetric, SPD, SDD M-matrix, and exactly mass-conserving on every coarse level for every storm $s$, even when smaller storms are largely dry inside a coarse aggregate; `EN.5b` explains why the max-envelope is essential to prevent coarse-grid approximation collapse.
2. Share CSR pointers and coarse-prolongation indices across all $B = 8$ storms while interleaving numerical matrix values as `[nnz][8]`, executing fused batched Chebyshev smoothers, batched `SpMV`, and a batched persistent coarse-grid megakernel to cut kernel-launch overhead by $B\times$. (Measured in Section 5.2: the prototype issues `6.7–7.5×` fewer graph launches for $B = 8$ than for eight sequential solves. The interleaved layout's advantage over a blocked `[B][nnz]` layout comes from memory coalescing, not from launch count, which is identical for the two layouts.)

### 4.4 Double-Buffered 1D–2D Cross-Storm Overlap and Minimal-Cut Interface

On coupled 1D–2D watersheds with hydraulic structures (bridges, culverts, inline weirs, lateral links), interface cells typically represent $< 0.5\%$ of the 2D mesh (`200–5,000` cells, `1.6–40 KB`). Gathering/scattering strictly on the minimal-cut interface via pinned host-device buffers and splitting $B = 8$ storms into two sub-batches of 4 (`B_A`, `B_B`) lets the GPU advance 2D steps for `B_A` while the host CPU concurrently executes 1D cross-sections, structure hydraulics, and asynchronous output compression for `B_B`.

---

## 5. Measured Linear-Solve Benchmarks, Kill-Test Scorecard, and Analytical Roofline Projections

> **EPISTEMIC NOTICE — TWO KINDS OF NUMBERS:**
> Sections 5.1–5.3 report **measured** compiled-kernel benchmarks of one Newton linear system per storm: wall-clock medians, iteration counts, residuals, VRAM, and launch counts from internal job logs. They are **not** end-to-end flood runs, **not** stage or water-surface parity, **not** `L2` engine parity, and **not** proved by Lean 4. The engine source they ran is not yet public, so a reader cannot yet reproduce them. Section 5.5 keeps the original **unmeasured** analytical roofline projections (`PENDING-L2`), annotated where a measurement now contradicts or bounds them.

### 5.1 Measured CPU `E-MM-PCG` (Synthetic Grid Systems, 4 Threads)

**Setup.** A Rust benchmark of the Section 4.2 path (engine development revision `e699697`, unreleased; internal job `117257`) ran on one 8-core Intel Core i7-11700K node limited to 4 threads. Both the per-storm baseline and the shared preconditioner use the same parallel supernodal sparse Cholesky (`faer`). The baseline is $B$ independent numeric factorizations plus $B$ single solves. `geo` is one factorization of the entrywise geometric mean $\sqrt{\text{lo}\cdot\text{hi}}$ of the ensemble envelope, followed by batched PCG on all $B$ exact storm operators; each preconditioner application is one multi-column (BLAS-3) solve over the storms still iterating. `arith` is the same with $(\text{lo}+\text{hi})/2$. Every storm is solved to relative residual `1e-10` with a single cluster ($G = 1$).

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
1. **`EN.2`/`EN.3` direction confirmed on monotone chains.** At $R = 100$ the geometric mean needed 26 maximum PCG iterations against 55–57 for the arithmetic mean on all three system sizes (`2.12–2.19×`; `2.15×` at 292k). Mean iterations fell `1.56–1.60×`. This is close to the $\sqrt{5.05} \approx 2.25\times$ iteration penalty implied by `EN.3b`.
2. **No gain on non-monotone ensembles.** On `mixed` ensembles the geometric and arithmetic means were within ±4% of each other, and iterations grew to about 100 at $R = 100$. This is the Section 7 scope caveat in practice: intermediate storms that saturate out of order are bounded only by $\kappa \le R$, so clustering along the dominant scaling direction is required before `E-MM-PCG` can help.
3. **Honest CPU regime boundary.** `E-MM-PCG` never beat per-storm direct factorization in any tested configuration, including $B \in \{4, 8\}$, all three sizes, and $R \in \{4, 16, 100\}$; the best case was `0.915×` (980k, `mono`, $R = 4$, $B = 8$). The cause is the speed of the direct baseline:
   - one 4-thread supernodal factorization at 980k cells cost 264–308 ms (one outlier at 886 ms);
   - a single-column backsolve cost 120–124 ms;
   - one grouped 8-column backsolve cost 174–221 ms, or 22–28 ms per storm per application.

   One PCG iteration costs about 27.5 ms per storm and the batch runs until its slowest storm converges. Shared factorization therefore breaks even only below about 11 PCG iterations, which only tightly clustered monotone ensembles reach (below $R = 4$; untested). On CPU, `E-MM-PCG` belongs to narrow storm clusters. Wide-contrast ensembles belong on the GPU shared-hierarchy path (Section 5.2).

### 5.2 Measured GPU `Ensemble-AGMG-B` (Captured 292k- and 980k-Cell Systems)

**Setup.** A CUDA benchmark of the Section 4.3 path (engine revision `b532cb8`, not yet public; internal jobs `117443`–`117448`) builds one shared max-envelope pairwise-aggregation hierarchy for all $B$ storms. It applies batched Galerkin coarse operators on the shared pattern and runs batched PCG with a Chebyshev (degree 2) smoothed V-cycle and a per-storm active mask. Fixed-order reductions make each batched storm bitwise identical to a $B = 1$ solve on the same hierarchy.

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

**Table 4.** Pre-registered criteria (Section 5.4) against the measurements in Sections 5.1–5.2.

| Pre-registered criterion | Measured | Verdict |
| :--- | :--- | :--- |
| $\ge 3.0\times$ CPU storms/hr over matched single-storm execution | Linear solves only: `0.10–0.915×` against per-storm supernodal direct solves (best: 980k, `mono`, $R = 4$, $B = 8$) | **FAIL in the tested configuration** (4 threads, $G = 1$, single linear solves, synthetic systems). The pre-registered 8-core, $G = 2$, full-run configuration is **NOT TESTED** and remains unverified. |
| $\ge 2.5\times$ GPU storms/hr | Solve phase only: 980k `2.58–3.32×`; 292k `1.35–1.64×` | **NOT TESTED** as a full-run storms/hr criterion. Separate solve-phase observation: above `2.5×` at 980k cells, below it at 292k cells. |
| 8-storm VRAM $\le 3.6\text{ GB}$ at 980k cells | Linear solver only: 1,409 MiB; device peak at most 1,512 MiB (no geometry, state, or HTAB arrays) | **NOT TESTED** for the full run. Separate observation: the solver alone uses roughly 40% of the budget. |
| Stage parity `< 1e-11` length units | Not measured; linear-solve parity only (bitwise against same-hierarchy $B = 1$; at most `2.7e-13` against own-hierarchy $B = 1$) | **NOT TESTED** |
| Public 8-storm suite, matched `1e-12` tolerance, $G = 2$ | CPU: synthetic generator, `1e-10`, $G = 1$, 4 threads (an 8-thread rerun was cancelled); GPU: two non-public captured systems at `1e-12` | **PROTOCOL DEVIATION** |

The pre-registration requires each failure to be logged in `registry/campaign_ledger.json`. That ledger's scope excludes private-workspace campaigns, so the entry is deferred until the engine source is public. The tested-configuration CPU failure is recorded here and in [`CLAIM_MAP.md`](./CLAIM_MAP.md) in the meantime.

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
- **Projected 6 GB consumer GPU row:** VRAM is bounded from below by measurement (1.41 GB for the 8-storm linear solver alone). Per-storm wall time and storms/hr for a full 5,400-step run remain unmeasured; the measured `2.58–3.32×` solve-phase gain at 980k cells covers only the linear solver.
- **A100/H100 rows:** unmeasured.

---

## 6. Lean `v4.36.0` Verification Architecture and Artifact Provenance

The formal package [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) follows FloodProofs's isolated-domain verification protocol (Katzenmeyer, 2026):

1. **Frozen statement surface (`spec/SHA256SUMS.txt`):** `Challenge.lean`, `Challenge/EnsembleBatchedPrecond.lean`, `Spec/Common.lean`, `Spec/EnsembleBatchedPrecond.lean`, `comparator.json`, `spec/headline.txt`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), and pinned `lake-manifest.json` (Mathlib rev `fc4f59e5`) are SHA-256 frozen.
2. **Whole-library axiom allowlist and non-vacuity audit (`gate/AxiomAudit.lean`):** Every declaration in `FloodLeanEnsembleBatchedPrecond` (238 audited declarations, 6 headline hypothesis-bundled theorems, `0` failures) uses only the standard 3-axiom allowlist (`propext`, `Quot.sound`, `Classical.choice`) with `0 sorry`, `0` custom axioms, and `0` unsafe/extern escapes. Every hypothesis bundle (`EnsembleBoxValid`, `PositiveRangeValid`, `MonotoneEndpointsValid`, `SharedHierarchyValid`, `LogClusterValid`, `RatEnsembleCertValid`) has a machine-checked existential non-vacuity witness (`Witness/EnsembleBatchedPrecond.lean`).
3. **Six-checker paranoid replay (`GATE_PARANOID=1`):** Local Slurm verification (`GATE_SH_VERSION=3`, `GATE_PARANOID=1`, `0` warnings under `--wfail`) replayed all 5 library modules through `leanchecker` and exported all 12 frozen theorems through `lake comparator --paranoid`, receiving acceptance from all 6 checkers (`Lean paranoid kernel`, `lean4lean` [Carneiro, 2024], `nanoda`, `con-leche`, `con-ron`, and `Lean default kernel`).
   - `FORMAL_TREE_SHA256`: `71ffb77d25521bbb8816876d3857ec6b9561c92bec45ed6674bfad3423f599ae`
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

## 7. What Lean Does NOT Prove

Following ASME VVUQ 1-2022 (ASME, 2022), Oberkampf & Roy (2010), and NASA-STD-7009B (NASA, 2024), `L1` Lean proofs constitute exact-arithmetic mathematical model verification supporting code verification—**never** compiled-code parity (`L2`), floating-point safety (`L4`), physical validation, a Professional Engineer seal, or regulatory approval.

| Aspect | Covered by `L1` Lean Proof? | Explicit Scope Boundary & Required Companion Evidence |
| :--- | :---: | :--- |
| **IEEE-754 `f32`/`f64` rounding, `DGEMM`/`TRSM` blocking order, and GPU reduction non-determinism** | No | `EN.1`–`EN.6` operate over exact reals (`ℝ`) and exact rationals (`Rat`). Production batched solvers require FP64 outer residual checks and future `L4` float-model bounds (`PENDING-L2`). |
| **Intermediate non-uniform storms inside a $B \ge 3$ ensemble box** | Partial (`\kappa \le R` via `EN.1`; `\kappa \le \sqrt{R}` for endpoints/one-sided storms via `EN.2b`) | If distinct sub-basins saturate out of order across return periods, an intermediate storm can exceed $\sqrt{R}$ (up to $R$) unless dynamic clustering groups storms along the dominant scaling direction (`PENDING-L2`). |
| **Dynamic wet/dry edge activation (`wLo = 0 < wHi`) inside a cluster** | No (`EN.1` requires `wHi <= R * wLo`; `EN.5a` demonstrates the failure mode) | Production `E-MM-PCG` must assemble $\bar{A}_g$ on the cluster wet-union edge support with a positive conductance floor or re-cluster when major overbank edges activate (`PENDING-L2`). |
| **Multi-step PCG iteration counts, finite-precision orthogonality loss, or multi-level AMG W-cycle rates** | No | `EN.1`, `EN.2b`, `EN.4`, and `EN.5b` bound static spectral equivalence, Galerkin M-matrix/mass conservation, and two-grid diagonal-norm approximation only. Measured iteration counts (Sections 5.1–5.2) are empirical observations on specific systems, not consequences of these theorems. |
| **Measured CPU/GPU linear-solve speedups, iteration ratios, VRAM, and launch counts (Sections 5.1–5.3)** | No | Measured on specific hardware, synthetic CPU systems, and two non-public captured GPU systems, with unreleased engine revisions. Lean proves none of these numbers, and they are not stage parity, end-to-end runs, or `L2` engine parity. |
| **Hardware throughput (`storms/hr`), `3.4 GB` VRAM, `8×` AI lift, Tensor-Core speedup, and 1D–2D overlap** | No | Table 1 figures remain **unmeasured analytical roofline projections** (`PENDING-L2`). The CPU `E-MM-PCG` row is unverified: Section 5.1 tested a different configuration and found an adverse signal. The GPU solve-phase gain and solver VRAM are measured only at the linear-solver level (Section 5.3). |
| **Compiled-engine `L2` parity, Tier A SLSA attestation on `main`, and cross-family referee sign-off** | Pending | Local Slurm `GATE_PARANOID=1` replay passed; Tier A `bubblewrap` + SLSA attestation runs in CI upon PR/merge. Fresh-context cross-family review, a public reproducible benchmark suite, and end-to-end stage parity remain open. |
| **Physical field validation, P.E. responsible charge, or regulatory approval** | No | Strictly outside mathematical and code verification (ASME VVUQ 1-2022; Oberkampf & Roy, 2010; NASA-STD-7009B). |

---

## 8. Conclusion and Falsifiable Next Steps

Heterogeneous multi-storm hydraulic ensembles cannot use naive single-matrix multi-RHS solves, yet they admit an exact-arithmetic shared-preconditioner and shared-prolongation structure with tight, machine-checked guarantees. Twelve frozen Lean `v4.36.0` theorems (`EN.1`–`EN.6`) establish that entrywise geometric-mean preconditioning uniquely minimizes two-sided spectral distortion at $\sqrt{R}$ (avoiding the linear $(1+R)/2$ degradation of arithmetic averaging), that a single max-envelope Boolean prolongator simultaneously preserves SDD M-matrix structure, SPD, and exact discrete volume conservation across all $B$ storms (while non-envelope single-storm templates suffer unbounded blowup on newly wetted edges), and that $G$-cluster logarithmic partitioning shrinks the distortion exponent to $R^{1/(2G)}$, verified end-to-end by a sound exact-rational checker on a coupled 4-cell, 4-storm watershed.

Three concrete gates govern promotion beyond this pre-submission draft: (1) Tier A clean-room `bubblewrap --paranoid` + SLSA attestation on `main` via `.github/workflows/verify-domain.yml`; (2) independent fresh-context cross-family adversarial review (`R-A`–`R-F` + `R-0`); and (3) completion of the Section 5 kill-test on a public, reproducible suite. The first compiled-kernel linear-solve measurements (Section 5.3) inform it but do not complete it:
- **GPU:** the shared max-envelope hierarchy's solve-phase gain exceeds `2.5×` on a 980k-cell captured system (`2.58–3.32×`, 1.41 GB solver VRAM) but not on a nearly uncoupled 292k-cell system (`1.35–1.64×`).
- **CPU:** `E-MM-PCG` stays below `1×` against a fast supernodal direct baseline in every tested 4-thread, $G = 1$ configuration, which points to narrow monotone storm clusters as its useful regime.

Full-run storms/hr, full-run VRAM, stage parity, $G \ge 2$ clustering, and end-to-end study throughput remain to be measured.

---

## Declarations

- **Pre-Submission & Co-Author Consent:** This manuscript is a pre-submission draft. No external journal, preprint server, or DOI minting is authorized without explicit written sign-off from all named human co-authors.
- **Funding and Competing Interests:** To be finalized prior to any external submission. William M. Katzenmeyer is affiliated with CLB Engineering Corporation.
- **Data and Code Availability:** All Lean `v4.36.0` specifications, proofs, witnesses, frozen SHA-256 manifests, and paper source files live in `gpt-cmdr/floodproofs` (`domains/ensemble_batched_precond/` and `papers/multi_storm_ensemble_batched_engine/`, MIT license for code/proofs, CC-BY-4.0 for documentation). An archival Zenodo DOI will be minted prior to any formal journal submission. The Section 5.1–5.3 benchmarks ran unreleased engine revisions (`e699697` CPU, `b532cb8` GPU) on synthetic and non-public captured systems. Their raw logs are held internally (jobs `117257` and `117443`–`117448`) and are not yet publicly reproducible; the benchmark sources and synthetic generators will be cited here once the engine is public.
- **AI Assistance Disclosure:** Prepared with generative AI assistance (Google Gemini for Lean formalization, diagram drafting, and prose drafting; Anthropic Claude for transcribing the Section 5.1–5.3 measurements from job logs and drafting their prose; deterministic Lean `v4.36.0` multi-checker verification across 6 checkers). No AI system is listed as a co-author; human authors retain full accountability. See [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) for complete role-separation details.

---

## References

- American Society of Mechanical Engineers (2022). *Verification, Validation, and Uncertainty Quantification Terminology in Computational Modeling and Simulation (ASME VVUQ 1-2022)*. ASME.
- Berman, A., & Plemmons, R. J. (1994). *Nonnegative Matrices in the Mathematical Sciences*. SIAM. https://doi.org/10.1137/1.9781611971262
- Carneiro, M. (2024). Lean4Lean: Verifying a Typechecker for Lean, in Lean. *arXiv:2403.14064*. https://arxiv.org/abs/2403.14064
- Casulli, V. (2009). A high-resolution wetting and drying algorithm for free-surface hydrodynamics. *International Journal for Numerical Methods in Fluids*, 60(4), 391–408. https://doi.org/10.1002/fld.1896
- Casulli, V., & Stelling, G. S. (2013). A semi-implicit numerical model for urban drainage systems. *International Journal for Numerical Methods in Fluids*, 73(6), 600–614. https://doi.org/10.1002/fld.3817
- Casulli, V., & Zanolli, P. (2012). Iterative solutions of mildly nonlinear systems. *Journal of Computational and Applied Mathematics*, 236(16), 3937–3947. https://doi.org/10.1016/j.cam.2012.02.042
- de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In *Automated Deduction – CADE 28* (LNCS 12699, pp. 625–635). Springer. https://doi.org/10.1007/978-3-030-79876-5_37
- Dongarra, J. J., Du Croz, J., Hammarling, S., & Duff, I. S. (1990). A set of level 3 basic linear algebra subprograms. *ACM Transactions on Mathematical Software*, 16(1), 1–17. https://doi.org/10.1145/77626.79170
- Katzenmeyer, W. M. (2026). *FloodProofs: Engine-Agnostic Lean 4 Formal Verification Framework for Computational Hydraulics and Hydrology*. GitHub repository `gpt-cmdr/floodproofs`. https://github.com/gpt-cmdr/floodproofs
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)* (pp. 367–381). ACM. https://doi.org/10.1145/3372885.3373824
- National Aeronautics and Space Administration (2024). *Standard for Models and Simulations (NASA-STD-7009B)*. NASA.
- National Oceanic and Atmospheric Administration, National Weather Service (2024). *NOAA Atlas 14: Precipitation-Frequency Atlas of the United States*. https://hdsc.nws.noaa.gov/pfds/
- Notay, Y. (2010). An aggregation-based algebraic multigrid method. *Electronic Transactions on Numerical Analysis*, 37, 123–146. https://etna.math.kent.edu/vol.37.2010/pp123-146.dir/pp123-146.pdf
- Notay, Y. (2012). Aggregation-based algebraic multigrid for convection-diffusion equations. *SIAM Journal on Scientific Computing*, 34(4), A2288–A2316. https://doi.org/10.1137/110835347
- Oberkampf, W. L., & Roy, C. J. (2010). *Verification and Validation in Scientific Computing*. Cambridge University Press. https://doi.org/10.1017/CBO9780511760396
- Saad, Y. (2003). *Iterative Methods for Sparse Linear Systems* (2nd ed.). SIAM. https://doi.org/10.1137/1.9780898718003
- Williams, S., Waterman, A., & Patterson, D. (2009). Roofline: an insightful visual performance model for multicore architectures. *Communications of the ACM*, 52(4), 65–76. https://doi.org/10.1145/1498765.1498785
- Xu, J., & Zikatanov, L. (2017). Algebraic multigrid methods. *Acta Numerica*, 26, 591–721. https://doi.org/10.1017/S0962492917000083
