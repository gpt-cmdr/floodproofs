> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.

# Multi-Storm Flood Ensembles on One GPU: Machine-Checked Preconditioning Theory, Quiet-Host Benchmarks of `fast-unsteady` v0.6.0 Against HEC-RAS 7.0.2, and What Did Not Work

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)  
**Document Type:** Living technical report (`Track 3` pre-submission draft; default venue: self-published versioned technical report, held from external journal or preprint submission pending human review and cross-family referee sign-off).  
**Verification Status:** `HYPOTHESIS` for the twelve theorems of Section 3 (`L1` exact arithmetic; local Lean `v4.36.0` `GATE_PARANOID=1` replay, 12 frozen theorems, 6 non-vacuity witnesses, `0 sorry`, 3-axiom standard allowlist, 6 independent checkers). They are not among the 226 theorems in 13 FloodProofs packs that hold a Tier A SLSA attestation. Benchmark results are `MEASURED` unless a sentence or table says **projected**. Every timing, speedup, memory and cost figure comes from two dedicated cloud sessions on one VM type (Section 6.1) and one published engine version, `v0.6.0`.  
**Review Package:** [`CLAIM_MAP.md`](./CLAIM_MAP.md) (line- and heading-anchored evidence ledger), [`REVIEW_GUIDE.md`](./REVIEW_GUIDE.md) (human and coding-agent reproduction guide), [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md) (2026–2027 editorial disclosure), [`references.bib`](./references.bib) (bibliography), [`data/`](./data/) (the numbers behind Tables 2–7 and Figures 3–6), and [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) (frozen Lean `v4.36.0` proof pack).

---

## Plain-Language Executive Summary

**The problem:** Flood studies rarely run one storm. Engineers run dozens or hundreds of storms over the same terrain, and each run can take hours.

**What we tested:** We ran a free, open-source program, `fast-unsteady` version 0.6.0, against HEC-RAS 7.0.2 on eleven public river and coastal models. Both used the same type of rented computer, with no other jobs running on it. The largest benchmark has 5.4 million cells.

**What we found:** On a graphics card, the program was faster than HEC-RAS on eight processor cores in 14 of 16 tests, by 1.4 to 19 times. It was slower in two tests on small models. HEC-RAS also wrote an extra results file that the program cannot write, and we did not measure how much time that took. The 5.4-million-cell benchmark took 87 seconds instead of 496. A set of 32 storms on the Kalamazoo River cost about 61 cents per 100 storms, because the storms shared one warm-up period.

**How close are the answers?** Ten of the 16 graphics-card runs matched HEC-RAS water levels and flows within a strict limit of 0.01 foot. Six did not. Most of those differ in only a few cells or in one small flow, but one model started about a third of a foot off. A second, much faster method in the same package solves the equations differently. It does not try to match HEC-RAS, and in one model some cells were 2 feet off.

**What went wrong:** Small tests showed that the program can create water when cells dry out. In one test it made 10,540 cubic feet while 2.6 million flowed through. An idea for solving many storms together, backed by computer-checked mathematics, failed its own speed and accuracy targets. We report both.

**What to watch for:** Test storms were short, from six minutes to five days, and some models were almost dry. Costs for the largest storm set are projected from about a third of its storms. The program does not support every bridge, culvert, or river feature.

**What this is not:** Nothing here is field validation, agency acceptance, or a Professional Engineer's sign-off.

---

## Abstract

Flood-hazard studies run many storms on one 2D subgrid mesh. We report what a published open-source engine, `ras-commander-fast-unsteady` v0.6.0 (commit `137af53e`), does with that structure on one NVIDIA A10 cloud VM, and we state where it fails. Native HEC-RAS 7.0.2 and v0.6.0 ran in separate sessions on the same VM type, one job at a time, with CPU steal at or below 0.018%. Across eleven public models, the GPU engine was faster than Native on 8 cores in 14 of 16 cases (1.4–19.2×) and the CPU engine in 15 of 18 (1.3–6.7×). Under a strict grade (0.01 ft at every saved stage, plus flow and wet/dry tests) 10 of 16 GPU cases and 11 of 18 CPU cases pass. A 5,365,818-cell Guadalupe benchmark ran in 87.3 s with 9.4 GiB of GPU memory and 20.7 GiB of host memory, against 495.9 s and 55.5 GiB for Native; 99.82% of wet cell-rows agree within 0.01 ft and the largest difference is 2.36 ft. For 291 storms on MIDG02 the parity engine projects to \$12.17 per 100 storms from 102 storms run. Thirty-two Kalamazoo storms, all run, cost \$0.61 per 100 with a shared warm-up, 2.44× faster than without it and bit-identical. A separate explicit engine with five-level local time stepping reached 1.05 billion effective cell updates per second and closed mass to 2e-14, but it is not a parity engine: median stage differences were 0.0002–0.14 ft and the 99th percentile reached 2.0 ft. Three proposed accelerations were re-tested; two are not worth building and the third is worth at most 1.4×. On the formal side, twelve Lean `v4.36.0` theorems (`EN.1`–`EN.6`) show that an entrywise geometric mean bounds every storm matrix within $\sqrt{R}$ and that one shared aggregation preserves M-matrix structure and coarse conservation for all storms. A prototype built on them failed all four pre-registered criteria. Boundary probes guided by a second Lean pack found that v0.6.0 creates water when cells dry with $\theta = 0.6$ (10,540 ft³ over 2.62 million ft³ moved) and returns a dry mesh with a withdrawal unsolved. We give the exact inputs, digests, and limits needed to check these claims.

**Keywords:** flood ensembles; HEC-RAS; GPU computing; semi-implicit 2D diffusion wave; shallow-water equations; local time stepping; geometric-mean preconditioning; mass conservation; reproducible benchmarking; Lean 4 formal verification.

---

## 1. Introduction

Engineering flood-hazard studies run many storms on the **same static 2D mesh, sparsity graph, and subgrid hydraulic property tables**. NOAA Atlas 14 suites (NOAA, 2024) span return periods, durations, and temporal patterns. Stochastic storm transposition moves one observed storm to many positions. Monte Carlo studies also vary roughness and infiltration. Run one at a time, every storm loads the same geometry, builds the same tables, and often repeats the same warm-up.

Semi-implicit subgrid finite-volume schemes (Casulli, 2009; Casulli & Zanolli, 2012; Casulli & Stelling, 2013) turn each time step into a mildly nonlinear system. Its linearization is a symmetric, strictly diagonally dominant (SDD) M-matrix $A = D + T$ (Berman & Plemmons, 1994). Sparse solves of that system move matrix values and indices from memory for every right-hand side, so their speed is usually set by memory bandwidth rather than arithmetic (Williams et al., 2009). Aggregation-based algebraic multigrid (AGMG; Notay, 2010; Notay, 2012; Xu & Zikatanov, 2017) and sparse direct factorization are the two common answers.

This paper asks two questions. The first is mathematical: what can storms with *different* matrices safely share? Sections 2–4 answer it with machine-checked theorems, then report that the solver built on them failed its test. The second is practical: how fast, how cheap, and how accurate is a published engine that shares geometry and warm-ups instead? Sections 5–9 answer it on public models. Three rules govern the evidence:

1. **One quiet machine type.** All timings come from two dedicated sessions on one cloud VM type. Timings from shared computers, including those in earlier drafts of this paper, are withdrawn.
2. **One published version.** All benchmark runs use the public `v0.6.0` tag, with file digests in Appendix A.
3. **Failures count.** Cases that miss the grade, plans the engine refuses, ideas that did not pay, and conservation defects appear beside the speedups.

![Figure 1. Shared-preconditioner design showing L1-proved algebraic blocks (EN.1–EN.6), counterexample guards, and design stages that are not part of v0.6.0](figures/fig1_ensemble_batched_architecture.svg)

**Figure 1.** The shared-preconditioner design studied in Sections 2–4. Solid teal blocks are exact-arithmetic theorems proved in `domains/ensemble_batched_precond` (`EN.1`–`EN.6`). Amber blocks are machine-checked counterexample guards (`EN.3`, `EN.5`). Dashed blocks are design stages or failed prototypes, none of which is part of engine `v0.6.0`. Status is encoded by fill and border pattern, not by color alone.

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

*Scope caveat (explicit in Section 12):* In a $B \ge 3$ ensemble where two spatial subregions saturate out of order (for example, region 1 reaches $\overline{d}_1$ while region 2 remains at $\underline{d}_2$ in an intermediate storm), that intermediate storm stays bounded by $\kappa \le R$ via `EN.1`, not necessarily $\sqrt{R}$, unless storms are clustered along the dominant scaling direction.

**Theorems `EN.3a` and `EN.3b` (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`).** Hypothesis-free parametric $2 \times 2$ SPD SDD M-matrix counterexamples prove that for **every** $R > 1$, taking $A_1 = \operatorname{diag}(1, 1)$ and $A_2 = \operatorname{diag}(1, R)$, the arithmetic-mean preconditioner $A_{\text{arith}} = \frac{1}{2}(A_1 + A_2)$ suffers exact Rayleigh condition ratio $(1 + R)/2$ on $A_1$ (linear in $R$), whereas $A_{\text{geom}}$ achieves $\sqrt{R} < (1 + R)/2$ on both $A_1$ and $A_2$. At $R = 100$, $\kappa(A_{\text{arith}}^{-1} A_1) = 50.5$ versus $\kappa(A_{\text{geom}}^{-1} A_1) = 10.0$—a **$5.05\times$ condition-number penalty**. The standard conjugate-gradient convergence bound scales with the square root of that ratio, $\sqrt{5.05} \approx 2.25$ (Saad, 2003). This compares bounds, not iteration counts: on this $2 \times 2$ example conjugate gradients finishes in at most two iterations with either preconditioner.

![Figure 2. Exact L1 condition-number scaling of arithmetic mean (1+R)/2 vs geometric mean sqrt(R) and G-cluster logarithmic partitioning R^(1/(2G))](figures/fig2_spectral_minimax_and_clustering.svg)

**Figure 2.** Exact analytical scaling curves verified by Lean theorems `EN.1`, `EN.2`, `EN.3`, and `EN.6` over dynamic range $R \in [1, 100]$. At $R = 100$, arithmetic-mean preconditioning hits $50.5$, single-cluster geometric-mean preconditioning drops to $10.0$, $G = 2$ logarithmic clusters reduce the bound to $100^{1/4} \approx 3.16$, and $G = 3$ clusters reach $100^{1/6} \approx 2.15$. The cluster curves are proved for a scalar range; they apply to storms only if the storms differ by a common scale factor (Section 3.4).

### 3.3 Shared Max-Envelope Boolean Prolongation and Exact Volume Conservation (`EN.4`) with Dry-Edge Blowup Counterexamples (`EN.5`)

In GPU algebraic multigrid (`Ensemble-AGMG-B8`; Notay, 2010), constructing and storing $B$ independent aggregation hierarchies destroys index sharing and forces separate kernel launches per storm. Instead, construct **one** surjective piecewise-constant Boolean aggregation map $\operatorname{agg} : \iota \to \kappa$ (prolongator $P_{i, I} = \mathbf{1}_{\operatorname{agg}(i) = I}$) from the max-wetness envelope matrix $A^{\max}$, and apply the exact same $\mathbf{P}$ to every storm $s \in \text{Fin } B$. The envelope is built from conductances and storages, not from matrix entries: $w^{\max}_{ij} = \max_s w^{(s)}_{ij}$, $d^{\max}_i = \max_s d^{(s)}_i$, and $A^{\max} = \operatorname{diag}(d^{\max}) + \operatorname{lapMat}(w^{\max})$. (An entrywise maximum of the matrices would be wrong: off-diagonal entries are negative, so the maximum would drop edges that are wet in only some storms.)

**Theorem `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`).** Under `SharedHierarchyValid` (surjective $\operatorname{agg}$, positive storages $d_i^{(s)} > 0$, symmetric nonnegative conductances $w_{ij}^{(s)} \ge 0$), for **every** storm $s \in \text{Fin } B$ simultaneously, the Galerkin coarse matrix $A_c^{(s)} = \mathbf{P}^T A^{(s)} \mathbf{P}$ and coarse Laplacian $T_c^{(s)} = \mathbf{P}^T T^{(s)} \mathbf{P}$ satisfy:
1. $A_c^{(s)}$ is a symmetric SDD M-matrix with exact aggregated storage margin $d_c^{(s)}(I) = \sum_{\operatorname{agg}(i)=I} d_i^{(s)} > 0$;
2. $A_c^{(s)}$ is strictly positive definite (`IsStrictPosDef`);
3. **Exact coarse discrete volume conservation:** $\forall J \in \kappa,\; \sum_{I \in \kappa} (T_c^{(s)})_{I, J} = 0$ (i.e., $\mathbf{1}^T (\mathbf{P}^T T^{(s)} \mathbf{P}) = \mathbf{0}^T$—the coarse operator itself creates or loses no water, in exact arithmetic; Section 9 covers the volume balance of computed solutions);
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

## 4. The Shared-Preconditioner Design and Its Failed Kill-Test

The theorems of Section 3 suggest two solver paths:

- **Path A, `E-MM-PCG`:** group the storms into $G$ log-ratio clusters (`EN.6a`), factor one geometric-mean matrix $\bar{A}_g = \bar{L}_g\bar{L}_g^T$ per cluster (`EN.1`, `EN.2`), and use it to precondition conjugate gradients on every exact storm operator. Triangular solves then run on many columns at once, a Level-3 BLAS operation (Dongarra et al., 1990). Edges that are dry in some storms need a positive floor or a new cluster (`EN.5a`).
- **Path B, `Ensemble-AGMG-B8`:** build one Boolean aggregation hierarchy $\{\mathbf{P}_\ell\}$ on the max-envelope operator and reuse it for all storms with interleaved matrix values (`EN.4`, `EN.5b`).

Both keep each storm's exact operator in every residual, so sharing can cost iterations but should not change a fully converged answer.

**Pre-registered test.** Before building them, we fixed a public pass rule: eight storms on a return-period suite at matched residual tolerance `1e-12` with $G = 2$, at least 3.0 times the CPU storms per hour and 2.5 times the GPU storms per hour of matched single-storm execution, at most 3.6 GB of GPU memory at 980k cells, and stages within `1e-11` length units. Failure on any criterion had to be logged.

**Table 1.** Kill-test outcome for the configurations tested. The prototypes ran on shared computers, so their speed and memory figures are withheld under the rule in Section 1. The verdicts stand.

| Pre-registered criterion | What was tested | Verdict |
| :--- | :--- | :--- |
| CPU throughput at least 3.0× | Path A on single linear systems from synthetic grids, 4 threads, $G = 1$, tolerance `1e-10` | **FAIL.** Did not reach the target |
| GPU throughput at least 2.5× | Path B prototype in full-output diffusion-wave windows, 2 to 8 storms | **FAIL.** Complete runs did not reach the target |
| GPU memory at most 3.6 GB at 980k cells | Path B, 8 storms on DMF_1 (980,635 cells) | **FAIL.** The run ran out of GPU memory |
| Stages within `1e-11` | Path B against independent runs of the same storms | **FAIL.** Largest differences: 0.000061 ft (Cummins), 0.306 ft (Galveston), 3.751 ft (DMF_1) |
| Exact protocol: public suite, `1e-12`, $G = 2$ | Not run | **PROTOCOL DEVIATION** |

Three observations explain the failures without relying on timings:

1. **The iteration counts followed the theory where its hypotheses held.** On storms that rise together with contrast $R = 100$, the geometric mean needed at most 26 conjugate-gradient iterations against 55–57 for the arithmetic mean, close to the $\sqrt{5.05} \approx 2.25$ ratio of the standard convergence bounds. On storms whose entries varied independently, the two means were within 4% of each other and iterations grew to about 100. Those storms are bounded only by $\kappa \le R$, as the caveat in Section 3.2 says.
2. **A linear-solver gain is not a run-time gain.** Independent runs already overlap on a GPU. In a lockstep batch every storm waits for the slowest one.
3. **Sharing changed the stopping point.** The prototype stopped each storm on its own test, so batched and independent runs accepted different iterates. In partly dry cells that moved saved stages.

We therefore do not recommend this design for mixed storm suites, and `v0.6.0` does not enable it. The four failures are recorded in [the campaign ledger](../../registry/campaign_ledger.json) under `ensemble-batched-precond-kill-test`. The rest of the paper evaluates what `v0.6.0` does instead.

---

## 5. What Engine `v0.6.0` Does

`ras-commander-fast-unsteady` is an MIT-licensed Rust and CUDA engine that reads a compiled HEC-RAS plan file and writes a results file of the same layout (Katzenmeyer, 2026b). It contains two different solvers.

### 5.1 Two Engines with Different Goals

| | Parity engine ("Mode 1") | Explicit engine ("Mode 2", `swe-sx`) |
| :--- | :--- | :--- |
| Goal | Reproduce HEC-RAS 7.0.2 stages | Solve the shallow-water equations quickly in conservative form |
| Equations | Diffusion wave (DW) or full shallow water with semi-implicit Eulerian–Lagrangian steps (SWE) | Full shallow water, explicit finite volume |
| Time stepping | The plan's own time step | Courant-limited, with up to five levels of local time stepping (LTS) |
| Output | Full time series, reduced series, or peaks | Final state only |
| Status | Graded against Native | Experimental. Its records are labeled non-parity |

The parity engine runs on CPU threads or keeps its state in GPU memory. In local time stepping, small cells take short steps and large cells take long ones, and flux corrections keep the exchange between levels conservative (Dazzi et al., 2018).

### 5.2 Sharing Between Storms

- **One mesh, many storms.** Storms with identical geometry share one copy of the mesh and hydraulic tables in memory and run concurrently on the card. Each storm keeps its own solver. This is ordinary concurrency, not the shared preconditioner of Section 4.
- **Shared warm-up ("fork").** Storms that start from the same warm-up state can copy it instead of recomputing it. The engine compares the complete warm-up records byte for byte first, and storms that differ run their own. Section 7.6 measures the effect.
- **Mesh cache.** Preprocessed tables can be stored and reused across runs, keyed by a SHA-256 of the full input.

### 5.3 Output Designed for Ensembles

Writing hundreds of full result files can cost more than computing them. The engine offers three output levels:

| Profile | Contents | Kalamazoo, 32 storms |
| :--- | :--- | ---: |
| `full` | Complete results tree | 1,912 MB |
| `fim-slim` | Mapping series, summaries, and minimal geometry | 701 MB |
| `envelope-only` | Peak water surface and time of peak | 18 MB |

- On the GPU, running peaks are kept in device memory and copied once at the end of the run.
- `--shared-geometry` stores a link to one geometry file (an HDF5 external link) in place of a copy per storm.
- `--campaign-pack` collects the peaks of all successful storms into one file and names the storms that failed.
- In all 17 pairs compared, `fim-slim` gave exactly the same stages as `full`.

**Mapping.** A separate public package, `ras-commander-fast-map` (Katzenmeyer, 2026c), turns saved results into inundation maps. An in-memory hand-off from solver to mapper, without an intermediate file, is a design goal. It is not part of `v0.6.0`, and we measured nothing for it.

### 5.4 Repeatability Rules

A fused multiply-add rounds once where separate operations round twice, so the same source can give different bits on different processors. The project's release gate rejects any fused multiply-add instruction in the default CPU binaries, and the Mode 2 GPU kernels are compiled with contraction turned off. This is a build discipline. It removes one source of difference and is not a proof that all platforms agree. The bit-identity results reported here were measured on one VM.

---

## 6. Benchmark Protocol

### 6.1 Machine, Sessions, and Price

| Item | Value |
| :--- | :--- |
| VM | Lambda `gpu_1x_a10`: Intel Xeon Platinum 8358, 30 vCPU, 222 GiB RAM, NVIDIA A10 24 GB (driver 580.105.08), Ubuntu 24.04.5 |
| Price | \$1.29 per hour, list price, December 2026 |
| Native session | December 27, 2026 (UTC), 3.88 h, CPU steal at most 0.0016% |
| `v0.6.0` session | December 28, 2026 (UTC), 13.38 h, CPU steal at most 0.018% |
| Native solver | HEC-RAS 7.0.2, Linux build, run through `ras-commander` 0.128.0 |
| Engine | `v0.6.0`, public commit `137af53e720ffa07bf11a5ff37ed805b07d23d46` |

Nothing else ran during a timed job. The two sessions used different instances of the same VM type, and we cannot see other tenants of the physical host. CPU steal is the share of time the hypervisor withheld. The Native runs used the Linux build directly, with no Windows compatibility layer.

The timer covers the whole command, from start-up through file output. Native used 8 pinned cores unless stated. Most `v0.6.0` rows are single runs. Native repeats of 8-core runs, where made, agreed within 2%. Cost is \$1.29 per hour times wall time. It leaves out boot, transfer, and idle time.

**The two programs did not write the same files.** Every Native run also wrote its hydrographs to a DSS file, a HEC time-series format. `v0.6.0` cannot write DSS. It reports the omission and still writes the HDF results. We did not measure Native's DSS time, so part of each speedup may be work that `v0.6.0` skipped. The effect should matter most in the shortest runs. The logging and HDF writing of the two programs were not timed separately either.

### 6.2 Models

All eleven models are public or built only from public models: Guadalupe (derived), MIDG02, UPGU3, Cummins, Galveston, EastGalvBay, WA2, Kalamazoo, Tuolumne, Bald Eagle, and Muncie. Appendix A gives origins, input digests, and the construction of the derived cases. Chippewa, used in earlier drafts, has no run on this machine type and therefore no result here.

**Windows are short, and some are nearly dry.** They run from 6 simulated minutes to 5 days. Table 2 lists the mean wet share of saved cell states where we could compute it. Cummins DW and both UPGU3 cases are about 1% wet, so they mostly measure start-up, table handling, and output. Neither long, fully wet storms nor recession were benchmarked on the largest meshes.

### 6.3 Grade

We call a case an **L2 pass** when every saved stage is within 0.01 ft of Native, wet and dry cells agree to that tolerance, and flow series agree to one part in a thousand of their peak. One failing cell in one saved row fails the case. L2 here means agreement between two programs. It says nothing about agreement with a real flood.

### 6.4 Measured and Projected

| Result | Status |
| :--- | :--- |
| All single-storm runs, batches, Mode 2 runs, and Guadalupe | Measured |
| Kalamazoo 32-storm set | Measured, 32 of 32 storms |
| MIDG02 291-storm set, parity engine | 102 storms measured; totals **projected** |
| MIDG02 291-storm set, Mode 2 | 91 storms measured; totals **projected** |
| Native time for either storm set | Not measured on this machine type, so not reported |

---

## 7. Results

### 7.1 One Storm at a Time

**Table 2.** Wall time in seconds and speedup over Native on 8 cores. DW is diffusion wave; SWE is full shallow water. "Wet" is the mean wet share of saved cell states. A dash means refused or not run (Section 8.3).

| Model | Eq. | Window | Cells | Wet | Native, s | CPU, 8 cores: s (speedup), L2 | GPU: s (speedup), L2 | Mode 2: s (ratio) |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Guadalupe | DW | 20 min | 5,365,818 | 12.9% | 495.9 | 192.7 (2.57×) **miss** | 87.3 (5.68×) **miss** | — |
| Cummins | SWE | 10 min | 1,511,766 | 59.0% | 555.6 | 130.0 (4.27×) pass | 31.9 (17.40×) pass | 5.4 (102×) |
| Cummins | DW | 3 h | 1,511,766 | 1.1% | 99.4 | 42.9 (2.32×) pass | 18.7 (5.31×) pass | — |
| EastGalvBay | SWE | 10 min | 1,133,288 | n/a | 466.6 | 107.6 (4.33×) **miss** | — | 4.5 (104×) |
| EastGalvBay | DW | 10 min | 1,133,288 | 92.4% | 150.6 | 22.4 (6.71×) **miss** | 12.7 (11.86×) **miss** | — |
| Galveston | SWE | 6 min | 533,639 | 80.4% | 158.0 | 38.0 (4.16×) pass | 8.2 (19.19×) pass | — |
| MIDG02 | SWE | 36 min | 507,853 | 41.9% | 363.1 | 124.9 (2.91×) pass | 46.6 (7.80×) pass | 2.9 (127×) |
| MIDG02 | DW | 4 h | 507,853 | 73.4% | 1,028.8 | 332.4 (3.10×) **miss** | 107.0 (9.61×) **miss** | — |
| UPGU3 | SWE | 3 h | 292,677 | 1.3% | 427.6 | 168.2 (2.54×) pass | 67.7 (6.32×) pass | — |
| UPGU3 | DW | 3 h | 292,677 | 1.3% | 29.5 | 13.6 (2.17×) **miss** | 5.5 (5.39×) **miss** | — |
| WA2 | SWE | 10 min | 138,005 | n/a | 41.4 | — | — | 0.7 (62×) |
| WA2 | DW | 60 min | 138,005 | 92.3% | 116.9 | 77.0 (1.52×) **miss** | 15.1 (7.75×) **miss** | — |
| Kalamazoo | SWE | 30 min | 48,124 | 67.4% | 369.1 | 290.7 (1.27×) pass | 43.2 (8.54×) pass | 2.1 (174×) |
| Kalamazoo | DW | 6 h | 48,124 | 62.3% | 104.6 | 200.5 (0.52×) pass | 72.5 (1.44×) pass | — |
| Tuolumne | SWE | 60 min | 25,462 | n/a | 92.2 | — | — | 1.1 (83×) |
| Tuolumne | DW | 60 min | 25,462 | 2.6% | 18.8 | 9.6 (1.96×) pass | 9.6 (1.96×) pass | — |
| Bald Eagle p06 | DW | 5 d | 18,066 | n/a | 174.0 | 237.4 (0.73×) pass | — | — |
| Bald Eagle p19 | DW | 3 d | 3,439 | 34.1% | 18.7 | 20.2 (0.92×) pass | 30.6 (0.61×) pass | — |
| Muncie | SWE | 60 min | 7,257 | 5.6% | 9.6 | 3.8 (2.50×) pass | 4.3 (2.24×) pass | 0.6 (17×) |
| Muncie | DW | 60 min | 7,257 | 5.7% | 9.3 | 4.7 (1.98×) **miss** | 11.7 (0.79×) **miss** | — |

![Figure 3. Speedup over native HEC-RAS 7.0.2 for each benchmark case, for the CPU engine, the GPU engine, and the explicit Mode 2 engine](figures/fig3_speedup_by_model.svg)

**Figure 3.** Speedup over Native for each case. Hollow markers miss the grade of Section 6.3. The Mode 2 markers show a different scheme that used a finished Native result as input in most cases (Section 7.4).

- **GPU parity engine:** faster in 14 of 16 cases, by 1.4–19.2×. The ten L2 passes span 0.6–19.2×. It was *slower* than Native on Bald Eagle p19 (0.6×) and Muncie DW (0.8×), two meshes under 8,000 cells.
- **CPU engine, 8 cores:** faster in 15 of 18 cases, by 1.3–6.7×. It was slower on Kalamazoo DW (0.52×), Bald Eagle p06 (0.73×), and Bald Eagle p19 (0.92×). The DW rows use the `faer` direct solver, chosen by option. The default DW solver was slower on every DW case.
- **Settings matter.** SWE GPU rows use a tuned preconditioner setting, except MIDG02. There the tuned run took 35.1 s but missed L2 by up to 6.81 ft in a few cells, so Table 2 reports the default setting at 46.6 s. Kalamazoo SWE needs one GPU kernel turned off.

### 7.2 Cost per 100 Storms

At a fixed hourly price, cost per storm is the inverse of storms per hour. The choice left to a user is therefore between cost and accuracy. Table 3 and Figure 4 show it.

**Table 3.** Dollars per 100 storm windows. "Batch" is the best batch size tested, with `fim-slim` output.

| Model | Eq. | Window | Native | CPU, 8 cores | GPU, one at a time | GPU batch (size) | Batch storms/h | Mode 2 | GPU memory, MiB |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Guadalupe | DW | 20 min | \$17.77 | \$6.91 | \$3.13 | — | — | — | 9,605 |
| Cummins | SWE | 10 min | \$19.91 | \$4.66 | \$1.14 | \$0.70 (8) | 183.1 | \$0.19 | 2,849 |
| Cummins | DW | 3 h | \$3.56 | \$1.54 | \$0.67 | \$0.15 (8) | 848.4 | — | 2,597 |
| EastGalvBay | SWE | 10 min | \$16.72 | \$3.86 | — | — | — | \$0.16 | — |
| EastGalvBay | DW | 10 min | \$5.39 | \$0.80 | \$0.45 | \$0.25 (8) | 513.4 | — | 1,947 |
| Galveston | SWE | 6 min | \$5.66 | \$1.36 | \$0.29 | \$0.18 (8) | 714.5 | — | 1,093 |
| MIDG02 | SWE | 36 min | \$13.01 | \$4.47 | \$1.67 | \$0.66 (8) | 195.2 | \$0.10 | 1,391 |
| MIDG02 | DW | 4 h | \$36.87 | \$11.91 | \$3.84 | \$1.96 (8) | 65.8 | — | 1,281 |
| UPGU3 | SWE | 3 h | \$15.32 | \$6.03 | \$2.42 | \$0.91 (8) | 141.9 | — | 873 |
| UPGU3 | DW | 3 h | \$1.06 | \$0.49 | \$0.20 | \$0.05 (8) | 2,431.6 | — | 881 |
| WA2 | SWE | 10 min | \$1.48 | — | — | — | — | \$0.02 | — |
| WA2 | DW | 60 min | \$4.19 | \$2.76 | \$0.54 | \$0.24 (8) | 539.4 | — | 545 |
| Kalamazoo | SWE | 30 min | \$13.23 | \$10.42 | \$1.55 | \$0.14 (16) | 948.7 | \$0.08 | 345 |
| Kalamazoo | DW | 6 h | \$3.75 | \$7.18 | \$2.60 | \$0.70 (16) | 184.6 | — | 335 |
| Tuolumne | SWE | 60 min | \$3.30 | — | — | — | — | \$0.04 | — |
| Tuolumne | DW | 60 min | \$0.67 | \$0.34 | \$0.34 | \$0.10 (8) | 1,294.4 | — | 273 |
| Bald Eagle p06 | DW | 5 d | \$6.23 | \$8.51 | — | — | — | — | — |
| Bald Eagle p19 | DW | 3 d | \$0.67 | \$0.72 | \$1.10 | \$0.22 (8) | 576.4 | — | 245 |
| Muncie | SWE | 60 min | \$0.34 | \$0.14 | \$0.15 | \$0.03 (8) | 4,281.9 | \$0.02 | 251 |
| Muncie | DW | 60 min | \$0.33 | \$0.17 | \$0.42 | \$0.08 (8) | 1,641.2 | — | 249 |

![Figure 4. Cost per 100 storm windows for each benchmark case on one A10 VM](figures/fig4_cost_per_100_storms.svg)

**Figure 4.** Cost per 100 storm windows on a log scale. Compare markers within a row, because windows differ between rows.

Four cautions apply:

- **The Native and CPU columns are upper bounds.** They charge the whole VM for a job that uses 8 of its 30 vCPUs. Several jobs could share the machine, and a CPU-only VM would cost less. We did not measure either.
- **Batches repeat one storm 4, 8, or 16 times.** Identical storms never wait for a slower neighbor, so these rows are a best case. Section 7.5 uses different storms.
- **The MIDG02 SWE batch used the tuned setting that misses L2.** Its \$0.66 should not be read as a parity cost.
- **Large meshes stopped at 8 storms.** Eight won each time against four, so larger batches may be cheaper.

Batching helped every case that ran. The largest gain was on Kalamazoo SWE, from \$1.55 to \$0.14, because the 16 copies shared one warm-up.

### 7.3 Guadalupe: 5.37 Million Cells

This benchmark places ten public models, UPGU1–UPGU4 and MIDG01–MIDG06, in one 2D area of 5,365,818 cells and 11,780,110 faces. Together they cover the two adjoining HUC8 watersheds `12100201` and `12100202` (3,823.6 square miles).

**It is a memory and scaling benchmark, not a connected basin model.** The merge shifts each model's indices into one mesh and adds no faces between models. No water crosses from one to the next, and each keeps its own outflow boundaries. Structures are left out, including the dam in UPGU4. The window is 20 simulated minutes, about 13% wet.

**Table 4.** Guadalupe. Each speedup compares equal core counts; GPU rows compare with 8-core Native. Memory is peak resident host memory and peak device memory.

| Run | Wall, s | Speedup | Host memory, GiB | GPU memory, GiB |
| :--- | ---: | ---: | ---: | ---: |
| Native, 8 cores | 495.9 | 1.00× | 55.5 | — |
| Native, 16 cores | 447.2 | 1.00× | 55.6 | — |
| CPU, 8 cores, cold | 192.7 | 2.57× | 22.5 | — |
| CPU, 8 cores, mesh cache | 184.3 | 2.69× | 19.8 | — |
| CPU, 16 cores, mesh cache | 138.8 | 3.22× | 20.0 | — |
| GPU, full output | 87.3 | 5.68× | 20.7 | 9.4 |
| GPU, fim-slim | 85.5 | 5.80× | 20.1 | 9.4 |
| GPU, envelope-only | 75.8 | 6.54× | 20.1 | 9.4 |
| GPU, fim-slim, mesh cache | 73.6 | 6.73× | 17.8 | 9.4 |

![Figure 5. Wall time and peak memory for the Guadalupe benchmark](figures/fig5_guadalupe.svg)

**Figure 5.** Wall time and peak memory on Guadalupe, full output.

- **Memory.** The GPU run held 9.4 GiB (9,605 MiB) on the card, 5.9 times less than Native's 55.5 GiB of host memory. It also held 20.7 GiB on the host, so the host-to-host saving is 2.7 times. The CPU engine's saving is 2.5 times.
- **Same steps.** The input stored two different mapping intervals. We set both to four minutes, after which both programs took the same 53 steps on the same clock.
- **Agreement.** Over six saved rows, 99.82% of 4,138,535 wet cell-rows are within 0.01 ft and the median difference is zero. About 8,000 cells differ, almost all lower than Native, by up to 2.36 ft. Their number grows with time. **We have not found the cause**, and the case fails L2.
- **Where the time goes.** The multigrid matrix refresh took 14.6 s and the linear solve 14.8 s. The other 58 s of 87.3 s is start-up, table work, assembly, and output.

### 7.4 The Explicit Engine

**Table 5.** Mode 2 with five local-time-step levels ("L5"). "Effective" counts the cell updates that one global time step would have needed; "computed" counts the updates actually made. Stage differences are against Native at the last saved time, over cells wet there.

| Case | Boundary source | Command, s | Engine, s | LTS gain | Effective, M updates/s | Computed, M updates/s | Cells compared | Median, ft | 99th pct., ft | Max, ft |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| MIDG02 36 min | Native | 2.87 | 1.08 | 6.12× | 1,049.5 | 86.1 | 456,651 | 0.0028 | 0.031 | 1.10 |
| Cummins 10 min | Native | 5.42 | 0.80 | 2.25× | 608.1 | 122.6 | 1,376,717 | 0.0063 | 0.086 | 0.88 |
| EastGalvBay 10 min | Native | 4.47 | 1.33 | 3.00× | 543.5 | 119.9 | 1,127,731 | 0.0002 | 0.003 | 0.36 |
| WA2 10 min | Native | 0.67 | 0.11 | 2.24× | 403.0 | 107.7 | 135,151 | 0.0004 | 0.013 | 0.12 |
| Tuolumne 60 min | Plan | 1.12 | 0.75 | 1.92× | 344.0 | 5.1 | 1,141 | 0.1354 | 1.999 | 2.84 |
| Kalamazoo 30 min | Native | 2.12 | 1.74 | 1.83× | 223.4 | 84.5 | 32,449 | 0.0122 | 0.191 | 0.32 |
| Muncie 60 min | Plan | 0.56 | 0.32 | 1.17× | 89.7 | 4.2 | 626 | 0.0081 | 0.081 | 0.15 |

**What the times leave out.** These runs are not stand-alone replacements for a Native run:

- In five of the seven cases (boundary source "Native") the cells along boundary lines follow the stages saved in the finished Native result. Only Tuolumne and Muncie are driven by the plan's own boundaries.
- Rain excess comes from a saved result. For EastGalvBay and WA2, where Native had stored none, rain without infiltration was used.
- Only the final state is written.

**What the runs show:**

- **Speed.** Commands took 0.6–5.4 s, 17–174 times less than Native. Local time stepping made the engine 1.2–6.1 times faster than a single global step. On MIDG02 it did the work of 1,050 million updates per second while computing 86 million, because most cells take long steps.
- **Local against global stepping.** Against the same Native result, the two versions' median differences agree within 0.0006 ft and their 99th percentiles within 0.006 ft. Largest single-cell differences moved more, by up to 0.27 ft on MIDG02. This compares two error summaries. We did not keep the fields needed for a cell-by-cell comparison.
- **Mass.** Relative mass closure was `2e-14` or better in all 190 Mode 2 records.
- **Accuracy.** The median difference from Native is 0.0002–0.14 ft. The 99th percentile is below 0.2 ft in six cases and **2.0 ft on Tuolumne**. A different scheme should differ. Without field data, these numbers do not say which is closer to the truth.

### 7.5 A 291-Storm Campaign on MIDG02

The storm set has 91 Atlas 14 design storms (7 return periods by 13 durations), 100 transposed positions of one gridded storm, and 100 Monte Carlo variants that also change roughness and curve number. It covers 8,135 simulated hours on 507,853 cells. All storms use the diffusion wave in the parity engine.

**Table 6.** MIDG02 campaign on one A10. Rates are measured. The full-set columns are **projected** from seconds per simulated hour.

| Engine | Suite | Storms run | Simulated hours run | Seconds per simulated hour | Projected GPU hours, full suite | Projected storms/h | Projected cost per 100 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Parity | Atlas 14 | 78 of 91 | 1,098.4 | 8.20 | 4.64 | 19.6 | \$6.58 |
| Parity | Storm transposition | 16 of 100 | 480.0 | 7.74 | 6.45 | 15.5 | \$8.32 |
| Parity | Monte Carlo | 8 of 100 | 240.0 | 19.64 | 16.37 | 6.1 | \$21.11 |
| **Parity** | **All** | **102 of 291** | **1,818.4** | — | **27.5** | **10.6** | **\$12.17** |
| Mode 2 | Atlas 14 | 73 of 91 | 731.0 | 4.47 | 2.65 | 34.3 | \$3.76 |
| Mode 2 | Storm transposition | 9 of 100 | 270.0 | 3.63 | 3.03 | 33.1 | \$3.90 |
| Mode 2 | Monte Carlo | 9 of 100 | 270.0 | 5.29 | 4.41 | 22.7 | \$5.69 |
| **Mode 2** | **All** | **91 of 291** | **1,271.0** | — | **10.1** | **28.8** | **\$4.47** |

![Figure 6. Cost per 100 storms for the MIDG02 and Kalamazoo storm campaigns](figures/fig6_campaign_cost.svg)

**Figure 6.** Campaign cost per 100 storms. Panel a is projected to the full MIDG02 set. Panel b is fully measured.

- **Projection basis.** The runs behind the parity totals make up 18% of the projected wall time, and those behind the Mode 2 totals 16%. Only 8 or 9 of the 100 Monte Carlo storms ran.
- **Roughness and curve number stop batching.** `v0.6.0` batches storms only when their geometry is identical. Monte Carlo storms change it, so each ran alone, and they cost \$21.11 per 100 against \$8.32 for transposition and \$6.58 for Atlas 14.
- **Output is a small tax here.** Writing plus blocking copies took 0.6–3.1% of storm time in the MIDG02 batches. In the 32-storm Kalamazoo batches of Section 7.6 blocking copies took 15–26%, which is mostly storms waiting for the shared card.
- **Refusals.** Fourteen short Atlas 14 storms were refused because the hydrograph interval did not divide the window. They ran after dry time was added at the end.
- **Accuracy, parity engine.** On ten storms with a 2 h Native reference, peak stage was within 0.01 ft except in 0 to 3 cells per storm (largest 0.075 ft). Only the stages of those references are used here; they were not timed on this machine type.
- **Accuracy, Mode 2.** On the same ten storms, medians were 0–0.039 ft and 99th percentiles 0.011–0.61 ft. A 30 h storm took 26–165 s. Its rain excess was computed beforehand and is not in the time.

We make no speedup claim against Native for this campaign.

### 7.6 Sharing a Warm-Up: 32 Kalamazoo Storms

The 32 storms share a six-hour warm-up at 2,000 ft³/s and then follow different hydrographs with peaks of 2,000–4,843 ft³/s. All 32 were run in every configuration.

**Table 7.** Kalamazoo, 32 storms of 6 h after warm-up, full shallow water.

| Run | Wall, s | Storms/h | Cost per 100 | Output, MB |
| :--- | ---: | ---: | ---: | ---: |
| Batch, own warm-ups, fim-slim | 1,327.4 | 86.8 | \$1.49 | 701.2 |
| Batch, shared warm-up, fim-slim | 543.8 | 211.8 | \$0.61 | 701.2 |
| Batch, shared warm-up, full | 544.7 | 211.5 | \$0.61 | 1,911.8 |
| Batch, shared warm-up, envelope-only | 542.6 | 212.3 | \$0.61 | 18.2 |
| Mode 2, one at a time | 971.6 | 118.6 | \$1.09 | final state only |

- **The shared warm-up is worth 2.44×** (1,327.4 s to 543.8 s). All 32 result files have bit-identical data with and without it.
- **Output level changed size, not time.**
- **The parity engine was cheaper than Mode 2 here:** \$0.61 against \$1.09. The parity storms shared a warm-up and a batch, while Mode 2 ran one storm at a time. Mode 2 also started from the parity engine's saved state and paid for no warm-up, so the comparison favors Mode 2.
- **Accuracy limit.** No Native result exists for these 32 storms. What we can state is that the fork changes nothing, and that the base Kalamazoo SWE case passes L2 with the same solver setting.
- **Not the original campaign plan.** The first version of these storms used an implicitness factor of 0.6 with no ramp, which the GPU engine refuses. They were moved onto the benchmark plan.

### 7.7 Three Ideas Re-Tested

**Table 8.** Proposed accelerations measured on the same VM.

| Idea | Measurement | Verdict |
| :--- | :--- | :--- |
| **CUDA Graphs for Mode 2** (record kernel launches once and replay them) | Kernels already fill 96–100% of engine time in seven profiled runs. Time outside them is at most 3.6% | **NO-GO.** Almost nothing left to save on this card |
| **NEPIN-Face on the CPU** (eliminate stubborn cells separately within the nonlinear solve) | MIDG02: solves 3,059 to 2,209, steps at the iteration limit 38 to 0, run time −1%, but L2 is lost (6.81 ft). Cummins: solves 1,156 to 951, capped steps 12 to 0, run time +7%, L2 kept | **NO-GO for speed.** It cures capped steps, yet solve time did not fall (20.9 to 20.8 s; 25.4 to 25.6 s) |
| **Kron-PCR linear solver on the GPU** | 6.73× on five replayed linear systems. Guadalupe spends 29.4 s of 87.3 s in matrix refresh plus solve | **Small prize.** At most 1.4× overall (about 62 s), or 1.2× if only the solve improves |

The Kron-PCR row is an upper estimate from replayed systems, not a hydraulic run. It repeats the lesson of Section 4: 58 of 87 seconds on Guadalupe lie outside the part the idea would accelerate.

---

## 8. Accuracy Map

### 8.1 What Passes

L2 passes: **11 of 18 CPU cases and 10 of 16 GPU cases.** The CPU passes are MIDG02 SWE, Cummins SWE and DW, Galveston SWE, Kalamazoo SWE and DW, UPGU3 SWE, Tuolumne DW, Bald Eagle p06 and p19, and Muncie SWE. The GPU passes are the same without Bald Eagle p06, which was not run on the GPU.

### 8.2 What Misses, and by How Much

**Table 9.** Cases that miss L2.

| Case | Difference from Native | Cause |
| :--- | :--- | :--- |
| WA2 DW | **Median 0.33 ft in the first saved row, 0.013 ft by the end** | Consistent with `v0.6.0` not running the plan's 100 warm-up steps; not proven. A real gap |
| Guadalupe DW | About 8,000 cells, up to 2.36 ft; median 0 | Not found |
| MIDG02 DW | 5 of 507,853 cells, and the minimum recorded on one reference line | Not found |
| EastGalvBay DW | 4 of 1,133,288 cells, up to 0.48 ft | Not found |
| UPGU3 DW | 2 cells on the CPU (0.012 ft), 3 on the GPU (0.021 ft) | Not found |
| EastGalvBay SWE (CPU) | Stages within 0.0001 ft; one flow series off by 0.7% | Not found |
| Muncie DW | Stages within 0.004 ft; one outflow of about 0.001 ft³/s fails the relative test | Tiny denominator |

By this evidence, the full shallow-water path is the more reliable parity path: six of the seven SWE cases that ran on the CPU pass, against five of eleven DW cases. Reported volume error stayed within 0.03 percentage points of Native except on WA2 DW (0.23% against 0.12%) and UPGU3 DW on the GPU (0.01% against 0.07%).

### 8.3 What `v0.6.0` Refuses or Cannot Do

The engine is meant to stop before writing output when a plan uses a feature it does not support. WA2 DW appears to be an exception, because it ran without its warm-up steps. In this study it refused or could not do the following:

- **Tuolumne SWE:** a 0.2 s time interval is not parsed.
- **WA2 SWE:** warm-up steps at one implicitness factor and the run at another.
- **EastGalvBay SWE on the GPU:** implicitness factors below 1 run on the CPU only.
- **Bald Eagle p06 on the GPU:** connections inside one mesh; not attempted.
- **Batches with different roughness or curve number:** run one at a time.

Several GPU and SWE features are marked "unqualified" in `v0.6.0` and need an explicit opt-in flag. Our runs used those flags.

---

## 9. Volume Balance: Theory, Probes, and Defects

### 9.1 What Is Conserved

Let the residual of cell $i$ at an accepted step be
$$
r_i \;=\; b_i - V_i(z_i) - \sum_j w_{ij}\,(z_i - z_j), \qquad w_{ij} = w_{ji},
$$
where $b_i$ collects the old volume, sources, boundary flows, and any explicit flux terms. Each interior face appears once with each sign, so its flow cancels in the sum over cells:
$$
\sum_i V_i(z_i) - \sum_i b_i \;=\; -\sum_i r_i .
$$

The volume error of a step equals the summed residual that was accepted. The scheme is conservative *to the accepted residual*, not exactly. A direct and an iterative linear solver face the same balance, and an unconverged solve simply leaves a larger residual.

FloodProofs now holds a machine-checked version of these statements. The pack [`mass_conservation_krylov`](../../domains/mass_conservation_krylov/) has 15 theorems and a Tier A attestation. Among them:

- interior fluxes cancel (`MC.1`);
- the linear system is positive definite and has a unique solution inside a Krylov space (`MC.2`);
- a residual of Euclidean size $\varepsilon$ bounds the volume defect by $\sqrt{N}\,\varepsilon$, and by $K\sqrt{N}\,\varepsilon$ over $K$ steps (`MC.3`).

**These bounds assume that every cell was tested.** `MC.3b` makes the exception explicit: cells left out of the test add their whole residual to the defect. That clause told us where to look.

### 9.2 What the Probes Found in `v0.6.0`

Boundary probes ran the published engine and its source crates on small channels of 20 to 720 cells and recomputed each balance in exact rational arithmetic. They ran on Windows, on the CPU diffusion-wave path. The full record is in the pack's [evidence folder](../../domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md).

**Table 10.** Selected probe results.

| Run | Water moved (ft³) | Water created (ft³) | Most in one step (ft³) |
| :--- | ---: | ---: | ---: |
| Released program, cells stay wet | 2,548,152 | 9e-10 | 6e-9 |
| Released program, wetting and drying, $\theta = 1$ | 2,607,399 | 66 | 30 |
| Released program, wetting and drying, $\theta = 0.6$ | 2,617,728 | **10,540** | 1,074 |
| Library, withdrawal from a mesh that starts dry | 3,600 | **3,600** | 1,200 |

1. **Drying cells create water.** A cell that drains below its bed drops out of the convergence test and keeps its residual. With $\theta = 0.6$ the released program created 10,540 ft³, about 0.4% of what it moved.
2. **A dry mesh with a withdrawal is not solved.** The step is returned unchanged with zero iterations and zero residual, so a report shows perfect convergence while the withdrawn water was never there. The library call made all 3,600 ft³ of that run. The released program limits hydrograph withdrawals, so the two are not directly comparable.
3. **Where every cell stays wet, the balance closes to rounding.**
4. **A stricter test exists but is experimental.** The released program refused five of seven probe plans with it, because the balance did not converge.

These defects are open in `v0.6.0`. The probes do not cover the GPU solvers, the SWE path, structures, or real terrain, so the size of the effect in a production model is unknown.

### 9.3 Merging Similar Subgrid Tables

A natural way to save memory is to merge hydraulic tables that agree within 1%. `v0.6.0` does not do this, for two reasons. Theorem `MC.4b` shows that a 1% volume error at 10 ft of depth shifts the stage by $10/101 \approx 0.099$ ft, ten times our grade. An earlier sensitivity study with development version `0.4.0-exp` agreed in practice:

| Merge rule | Galveston: tables saved / wet cells moved over 0.02 ft | UPGU1 | Cummins |
| :--- | :--- | :--- | :--- |
| Within 1% at every depth | 15.5% / 21 cells | 0.2% / 131 cells | 0.3% / 0 cells |
| Within 1% of each table's full range (cells only) | 31.6% / 20,937 cells (3.9%) | 40.6% / 258,170 cells (62.5%) | 36.5% / 850,386 cells (60.5%) |

A strict rule finds little to merge, and a loose rule moves water. The solver's own balance does not reveal it, because each run is checked against the tables it was given.

---

## 10. Explicit and Semi-Implicit Solvers

### 10.1 What We Concede

**Explicit GPU solvers can be much faster at short time steps, and our own data show it.** On the four SWE cases that both of our GPU engines ran, Mode 2 took 5.9–20.4 times less wall time than the parity engine (Table 2), with the caveats of Section 7.4. In a published comparison on GPUs and structured grids, the explicit scheme also won end to end on a river model (Buwalda et al., 2023).

- **Prefer a conservative explicit scheme** for dam breaks, bores, and transcritical flow. The parity engine's SWE path advects momentum along characteristics, which is not in conservative form, and schemes of that kind can converge to wrong shock speeds (Hou & LeFloch, 1994). An f-wave method (Bale et al., 2003), which builds source terms into the wave decomposition, is a natural candidate for future comparison.
- **Prefer the semi-implicit parity engine** when results must stay comparable with an existing HEC-RAS 7.0.2 model.
- For the diffusion wave, an explicit step shrinks with the *square* of the cell size (Hunter et al., 2005), which makes explicit stepping unattractive on fine meshes.
- **Small cells matter as much as the scheme.** A few slivers along a breakline can limit the explicit step of a whole mesh. Local time stepping reduces that cost: 6.1× on MIDG02, 1.2× on Muncie.

We ran no third-party explicit solver and make no claim about any.

### 10.2 What Krylov Methods Do Here

"Krylov" names a family of iterative techniques with many uses. Torrilhon (2012) uses one to approximate the dissipation term inside a Riemann flux for large hyperbolic systems. That is unrelated to this work. Here, implicit time stepping produces a symmetric positive-definite system for the water surface (Casulli, 1990; Casulli & Stelling, 2011; Casulli, 2019), and preconditioned conjugate gradients solves it (Saad, 2003). Operational codes that solve their free-surface equation this way include D-Flow FM (Kernkamp et al., 2011), SCHISM (Zhang et al., 2016), and SUNTANS (Fringer et al., 2006). Aggregation multigrid with recursive Krylov cycles follows Notay and Vassilevski (2008) and Notay (2010).

Brugnano and Casulli (2008, 2009) and Casulli (2009) prove convergence of Newton-type iterations for piecewise-linear systems of this kind. They assume exact linear solves and the correct slope of each cell's volume curve. The engine departs from those assumptions in dry cells, and on the GPU its linear solves are inexact (Dembo et al., 1982). The cited theorems motivate the method. They are not a convergence proof for this code.

### 10.3 Why Continuity Matters

The case for the parity engine is not that semi-implicit methods are faster in general. It is that an existing HEC-RAS 7.0.2 plan can be run on its own mesh, tables, and calibration.

- **Map revisions.** Where base flood elevations are already established, 44 CFR 65.6(a)(8) calls for "the same hydraulic computer model used to develop the base flood elevations", with stated exceptions (Code of Federal Regulations).
- **State programs.** Table 8 of the Louisiana Watershed Initiative's modeling guidance (Louisiana Watershed Initiative, 2021) lists HEC-RAS 1-D and 2-D as required.

**Agreement with HEC-RAS does not make this engine an accepted program.** 44 CFR 65.6(a)(6) requires review and acceptance by a government agency, and this engine has had none. A defensible use today is calibration, sensitivity, and ensemble work with this engine, and the run of record in HEC-RAS.

---

## 11. Lean `v4.36.0` Verification Architecture and Artifact Provenance

At the time of writing, the FloodProofs repository holds **531 Lean `v4.36.0` theorems in 28 domains**. Of these, **226 theorems in 13 packs** carry a Tier A clean-room replay with an SLSA build attestation. The twelve theorems of this paper are among the 531 but not the 226. `mass_conservation_krylov` (Section 9) is among the 226. None of these counts says anything about compiled code. The proofs are written in Lean 4 (de Moura & Ullrich, 2021) and use its mathematical library, Mathlib (The mathlib Community, 2020).

The formal package [`domains/ensemble_batched_precond/`](../../domains/ensemble_batched_precond/) follows FloodProofs's isolated-domain verification protocol (Katzenmeyer, 2026a):

1. **Frozen statement surface (`spec/SHA256SUMS.txt`):** `Challenge.lean`, `Challenge/EnsembleBatchedPrecond.lean`, `Spec/Common.lean`, `Spec/EnsembleBatchedPrecond.lean`, `comparator.json`, `spec/headline.txt`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), and pinned `lake-manifest.json` (Mathlib rev `fc4f59e5`) are SHA-256 frozen. The two `Spec/` files are **trusted statement surface**: the freeze fixes their identity, and the proofs rely on their definitions, but nothing here proves that those definitions model a hydraulic solver correctly.
2. **Whole-library axiom allowlist and non-vacuity audit (`gate/AxiomAudit.lean`):** Every declaration in `FloodLeanEnsembleBatchedPrecond` (238 audited declarations, 6 headline hypothesis-bundled theorems, `0` failures) uses only the standard 3-axiom allowlist (`propext`, `Quot.sound`, `Classical.choice`) with `0 sorry`, `0` custom axioms, and `0` unsafe/extern escapes. Every hypothesis bundle (`EnsembleBoxValid`, `PositiveRangeValid`, `MonotoneEndpointsValid`, `SharedHierarchyValid`, `LogClusterValid`, `RatEnsembleCertValid`) has a machine-checked existential non-vacuity witness (`Witness/EnsembleBatchedPrecond.lean`).
3. **Six-checker paranoid replay (`GATE_PARANOID=1`):** Local verification (`GATE_SH_VERSION=3`, `GATE_PARANOID=1`, `0` warnings under `--wfail`) replayed all 5 library modules through `leanchecker` and exported all 12 frozen theorems through `lake comparator --paranoid`, receiving acceptance from all 6 checkers (`Lean paranoid kernel`, `lean4lean` [Carneiro, 2024], `nanoda`, `con-leche`, `con-ron`, and `Lean default kernel`).
   - `FORMAL_TREE_SHA256`: `639f824646e3f6feb6c38b3a681bf306251c383c3c1df9a48493ee663e5115d4`
   - `COMPARATOR_THEOREMS_SHA256`: `9fe3c4ddd73ccb5016308018193634b4cd6fd3a411ce36124a245bf563968ba4`
   - **Current public tier:** `HYPOTHESIS` / local `GATE_PARANOID=1` replay (non-attesting until GitHub Actions `verify-domain.yml` completes Tier A `bubblewrap --paranoid` + SLSA Build Provenance attestation on `main`).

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

## 12. What Lean Does NOT Prove

Following ASME VVUQ 1-2022 (ASME, 2022), Oberkampf & Roy (2010), and NASA-STD-7009B (NASA, 2024), `L1` Lean proofs constitute exact-arithmetic mathematical model verification supporting code verification—**never** compiled-code parity (`L2`), floating-point safety (`L4`), physical validation, a Professional Engineer seal, or regulatory approval.

| Aspect | Covered by `L1` Lean Proof? | Explicit Scope Boundary & Required Companion Evidence |
| :--- | :---: | :--- |
| **IEEE-754 rounding, blocking order, and GPU reduction order** | No | `EN.1`–`EN.6` operate over exact reals (`ℝ`) and exact rationals (`Rat`). |
| **Any speed, cost, memory, or accuracy number in Sections 7 and 8** | No | Measurements of engine `v0.6.0` on one VM type, or projections labeled as such. |
| **That `v0.6.0` uses the design of Section 4** | No | It does not. The prototype of that design failed (Table 1). |
| **Intermediate non-uniform storms inside a $B \ge 3$ ensemble box** | Partial ($\kappa \le R$ via `EN.1`; $\kappa \le \sqrt{R}$ for endpoints and one-sided storms via `EN.2b`) | If distinct sub-basins saturate out of order, an intermediate storm can exceed $\sqrt{R}$, up to $R$. |
| **Dynamic wet/dry edge activation (`wLo = 0 < wHi`) inside a cluster** | No (`EN.1` requires `wHi <= R * wLo`; `EN.5a` demonstrates the failure mode) | An implementation needs a positive conductance floor or a new cluster. |
| **PCG iteration counts, finite-precision orthogonality loss, or multi-level AMG rates** | No | `EN.1`, `EN.2b`, `EN.4`, and `EN.5b` bound static spectral equivalence, Galerkin structure, and two-grid approximation only. |
| **That an engine step satisfies the hypotheses of the mass bounds** | No (hypothesis) | The probes of Section 9.2 show steps that do not: dried cells are untested and a dry step is not solved. |
| **Mode 2 accuracy or convergence to the shallow-water equations** | No | Mass closure and stage differences are measurements. Conservation does not imply accuracy. |
| **Tier A SLSA attestation of `ensemble_batched_precond`** | Pending | Local `GATE_PARANOID=1` replay passed. The attestation runs in GitHub Actions on `main`. |
| **Physical field validation, P.E. responsible charge, or regulatory approval** | No | Strictly outside mathematical and code verification (ASME VVUQ 1-2022; Oberkampf & Roy, 2010; NASA-STD-7009B). |

---

## 13. Limits and Future Work

**Limits of the benchmarks:**

- **Hydraulic scope.** The cases are 2D areas. Fully coupled 1D and 2D river systems with bridges, culverts, gates, pumps, and storage areas are not benchmarked here, and `v0.6.0` supports only part of that range.
- **Physics.** Sediment, water quality, wind, and debris are out of scope.
- **Windows and repeats.** Windows are short, some are almost dry, and most `v0.6.0` timings are single runs.
- **Unequal output.** Native wrote DSS files and `v0.6.0` did not. The cost was not measured (Section 6.1).
- **One machine type.** Ratios will differ on other processors and cards. We measured no packed CPU layout, so CPU and Native costs are upper bounds.
- **Reference.** Three Native SWE references (MIDG02, Cummins, and Tuolumne) reached the iteration limit in 5% of steps or fewer.
- **Truth.** Every accuracy figure compares two programs. None compares with gauges or high-water marks.
- **Standing.** No agency has reviewed or accepted this engine.

**Open engineering items, in order of evidence:** run a plan's warm-up steps or refuse the plan (WA2); explain the low cells on Guadalupe; close the two conservation defects of Section 9.2; reduce Guadalupe's time outside the linear solver; batch storms whose roughness and curve number differ; and accept fractional intervals and implicitness below 1 on the GPU.

**Deferred comparisons:**

- **HEC-RAS 2025.** Its GPU solver is available to us only on Windows, and this study's VMs run Linux. We therefore report no HEC-RAS 2025 timing at all. A partial or CPU-only comparison would mislead. A dedicated quiet Windows GPU host is planned for a follow-up.
- **An independent explicit code** on the same terrain, forcing, and output, including a dam-break case with a known solution.
- **A Native campaign** on this VM type, so that campaign speedups can be stated.
- **An in-memory link** from solver to flood mapping.

---

## 14. Conclusion

A published engine on one rented GPU ran most of our public test cases 1.4 to 19 times faster than HEC-RAS 7.0.2 on eight cores, and ten of sixteen matched it within a strict 0.01 ft grade. It held a 5.37-million-cell benchmark in 9.4 GiB of GPU memory. Sharing a warm-up made 32 storms 2.44 times faster without changing a bit of the results. Those are the gains.

The limits are as clear. Six GPU cases miss the grade, and WA2 misses it badly at the start of the run. Monte Carlo storms cost about three times as much as design storms because they cannot share geometry. The fast explicit engine is a different scheme that can differ by feet. Drying cells create water. The mathematically supported shared preconditioner did not pay, and three further ideas offered little or nothing.

Two lessons carry over to other engines. First, sharing the *work around* the solver (geometry, warm-ups, and output) paid more reliably than sharing the solver itself. Second, a theorem is most useful to a benchmark when its hypotheses are tested. The clause in `MC.3b` about untested cells pointed at a defect that ordinary volume reports did not show.

---

## Appendix A. Provenance and Reproducibility

### A.1 Software

| File | SHA-256 |
| :--- | :--- |
| `v0.6.0` Linux release archive | `6819daea0be0c82fa300eb1baaeb125fb3fe7ce4c2a35e5bc875669108a6c519` |
| CPU `fast-unsteady` (from the release) | `bc83bcb34cf7c0d34874819c97ca5e88f809b78a8a3962b0d953f0f980fe829d` |
| GPU `fast-unsteady` | `4e616a4209808db4096286cc54e9b5a50e92f7107c214cb9f1ec8772313ea582` |
| `libfast_unsteady_gpu_agmg.so` | `67c3c037451051ae9654a128d1e05d293c087597a321fab62c05762324246dd5` |
| `m2_lts` (Mode 2 command) | `68dcc98cd8da7869ff29dfff3ac884dd4c45ee8662f6abc0d5bb475db3d17dd9` |
| `libfast_unsteady_gpu_mode2.so` | `633a5fba5c888ac85a2be1c97dade1f0fb4a3d6f03277d04fd65637315d64f15` |
| `libfast_unsteady_gpu_mode2_lts.so` | `100c97161b6c92735826a96b9a7244752d4cef869eedaba5d6d47fb30a9f9e3f` |
| Container used for native Linux HEC-RAS 7.0.2 | `fcf9e6586cf2ff933946d07393cdc563bbea819e809d047aa491e5ab59690a18` |

CPU timings used the published release binary. GPU binaries were built on the VM from the public tag, because the release archive carries no GPU build. Their digests depend on the compiler and driver headers.

Every `v0.6.0` run set `FAST_UNSTEADY_CN_ROUNDING_NATIVE=1`, and all but Bald Eagle p06 set `FAST_UNSTEADY_2D_COURANT_LADDER_EDGES=1`. GPU runs raised the linear-solver iteration limit with `FAST_UNSTEADY_GPU_AMG_MAX_ITERS=1000`. The tuned SWE setting is `FAST_UNSTEADY_GPU_PRECOND=jacobi`, `FAST_UNSTEADY_GPU_SWE_CERT_MODE=schur-collatz`, and `FAST_UNSTEADY_GPU_JACOBI_TIGHTEN=1`, with `FAST_UNSTEADY_GPU_SWE_FUSED=1`, or `0` for Kalamazoo.

A GPU row can be rerun with a command of this form:

```bash
fast-unsteady solve huc8_guad_10model.p01.tmp.hdf --out guad.hdf \
  --solver gpu-amg-vram --threads 4 --output-profile full \
  --allow-unqualified-feature solver.gpu_dw_vram
```

### A.2 Models and Inputs

| Case | Origin | Plan file SHA-256 |
| :--- | :--- | :--- |
| Guadalupe DW | Derived from ten FEMA eBFE models (Section A.4) | `e7c2d1b962474532fa48188f1f7531c24b62cc6d50b6d557922f9e72b61254af` |
| MIDG02 SWE | FEMA eBFE, Texas, HUC8 12100202 | `9d6ce5c38d0664680bed2dcd72afdb46e375f93652587b119a10ad02e2ab8bd0` |
| MIDG02 DW | FEMA eBFE, Texas, HUC8 12100202 | `44956ebfccde6db8e384dde2dc5c451d7414cf112904d643930cc07ed32969f3` |
| Cummins SWE | FEMA eBFE, Texas, HUC8 12090301 | `5c07a3e4adfd1706632511b201bd242cf1197239e1d001cb0646076f8412a3d9` |
| Cummins DW | FEMA eBFE, Texas, HUC8 12090301 | `5bcfae47438d0f68bcc15ef4a66e049907b3910c2f4f3825441bcb4bb7aa5d83` |
| Galveston SWE | FEMA eBFE, Texas (`GalIsWGalBay`) | `24a3a66a8c7156cb49b925e82341b882785c771177c5502aec21b0e43fffde39` |
| EastGalvBay | FEMA eBFE, Texas | `39f72c24277881c34d492c65b387cd4293d6ad61a78dab29e72a7848f6cbdb7a` |
| UPGU3 | FEMA eBFE, Texas, HUC8 12100201 | `af3166116dd4655e18068207cd91702a9ca92c4ed686cb1e2f982762078d7c74` |
| WA2 | Public model; source page to be added before submission | `51420382b75d35ca245970cd832cc596e8f32dc1954e7452fd8dcf431da3c684` |
| Kalamazoo SWE | USGS ScienceBase, https://doi.org/10.5066/P13CPA5B (CC0) | `88dd02031ae14318dee227047c5042824254ee79fb1735679a96aab87a1e8ee5` |
| Kalamazoo DW | Same USGS release | `fef4ba93117c64d701688cbfb3d17b412a055b43b0c478856770379a6b80c230` |
| Tuolumne | HEC-RAS example project, rebuilt (Section A.3) | `3f9d53c802b2c9c0a81aad97360dd375151728dda9550b570f0f18df110656a4` |
| Bald Eagle p06 | HEC-RAS example project | `2c961a9de66f646eca3e94f905b5976326e99ea46ad6a2efe0f95657667afe76` |
| Bald Eagle p19 | HEC-RAS example project | `e16dd93bd80502d823856a936f34a00272ae731e87abeb0943c73324943c2285` |
| Muncie | HEC-RAS example project, rebuilt (Section A.3) | `500336aad84b983bb9b741e544860d8370c62a87042642f0b12a247461c6bdf4` |

Where one row covers both equation sets, the digest is for the staged plan file; the equation set, time step, or implicitness factor was changed in a copy for the other run.

"FEMA eBFE" is FEMA's Estimated Base Flood Elevation program, which distributes regional HEC-RAS models. The digests identify the compiled plan files given to Native.

### A.3 Changes to Inputs

Each change was made so that both programs would solve the same problem, or because `v0.6.0` could not read a setting:

- **Guadalupe:** the mapping interval in the plan file was set to four minutes to match the companion run file.
- **MIDG02 DW:** an infiltration group with no active values was removed for `v0.6.0`.
- **WA2 DW, GPU only:** a turbulence label was set to `None`; its coefficients are zero.
- **MIDG02 storm set:** one precipitation attribute was aligned so that both programs apply the same rain, to about 1e-6 in.
- **Cummins DW:** a 7-day plan was cut to its first 3 hours.
- **Muncie and Tuolumne:** the 7.0.2 inputs were rebuilt from publicly distributed HEC-RAS 2025 example meshes, because no 7.0.2 mesh existed for them.

### A.4 Rebuilding the Derived Cases

**Guadalupe, 5,365,818 cells.** Deterministic merge in the order UPGU1, UPGU2, UPGU3, UPGU4, MIDG01–MIDG06:

1. Start from the 1% annual-chance plan of each public model, all in NAD83 Texas South Central feet.
2. Concatenate cells, faces, face points, hydraulic tables, roughness, and infiltration. Real cells come first, then ghost cells. Offset every index by the running count of the models before it. Add no faces between models.
3. Keep the 152 normal-depth boundary lines, renamed by model. Remove structures.
4. Place both 30-arc-second rain grids on their union, 335 columns by 167 rows, by whole-pixel offsets (Upper Guadalupe 0, 0; Middle Guadalupe row 39, column 161). Take the larger value where they overlap.
5. Set a 20-minute window with a one-minute base time step.

The digest of the result is in Section A.2. The method is deterministic, but HDF5 file bytes can depend on the library version.

**MIDG02, 291 storms.** Base plan SHA-256 `c74f3b23aa6c2cd1ab0aab0a537e4952b958a62df7b68ffce462083071c2698a`. Random seed `20261226`.

| Suite | Construction |
| :--- | :--- |
| Atlas 14 (91) | NOAA Atlas 14 Volume 11 Version 2 depths at 29.310° N, 97.663° W; return periods 1, 2, 5, 10, 25, 50, and 100 years; 13 durations from 5 minutes to 96 hours; alternating-block hyetograph in 6-minute blocks; uniform in space; 1 to 6 h of dry tail; 0.45–16.03 in |
| Transposition (100) | The model's own gridded storm moved by up to 40 columns and 30 rows, rotated by up to 35°, scaled 0.85–1.20 in space and 0.6–1.5 in intensity, shifted by up to 2 h; 30 h window |
| Monte Carlo (100) | Latin hypercube: depth 0.75–1.30, time-warp exponent 0.7–1.4, Manning's $n$ 0.80–1.25, curve number −8 to +8; 30 h window |

**Kalamazoo, 32 storms.** Plan p52 with a six-hour ramp at 2,000 ft³/s and implicitness 1.0, then a triangular hydrograph for six hours. A Latin hypercube with the same seed sets the peak multiplier (0.5–2.5), the hour of the peak (1–4 h after the warm-up), and the final multiplier (0.6–1.2). Flows do not drop below 2,000 ft³/s before the peak.

### A.5 What Is and Is Not Public

Public now: the engine source and release, the Lean packs and probe records, the CSV files in [`data/`](./data/), and the script that draws Figures 3–6. Not yet public: the merge and storm-generation scripts, the prepared input files, and the raw logs and per-run command records. Until those are released, a reader can rerun the engine on the public models but cannot reproduce every row exactly. Full result files from the `v0.6.0` session, about 290 GB, were deleted with the VM after grading.

---

## Declarations

- **Pre-Submission & Co-Author Consent:** This manuscript is a pre-submission draft. No external journal, preprint server, or DOI minting is authorized without explicit written sign-off from all named human co-authors.
- **Funding and Competing Interests:** To be finalized prior to any external submission. William M. Katzenmeyer is affiliated with CLB Engineering Corporation and is the maintainer of the benchmarked engine, so this is not an independent evaluation.
- **Data and Code Availability:** Lean specifications, proofs, frozen SHA-256 manifests, paper sources, and figure data are in `gpt-cmdr/floodproofs` (MIT license for code and proofs, CC-BY-4.0 for documentation). The engine is public under the MIT license at https://github.com/gpt-cmdr/ras-commander-fast-unsteady, release `v0.6.0`. Section A.5 lists what is not yet public. An archival Zenodo DOI will be minted prior to any formal journal submission.
- **AI Assistance Disclosure:** Prepared with generative AI assistance (Google Gemini for Lean formalization, diagram drafting, and prose drafting; Anthropic Claude for compiling the benchmark sections, tables, and Figures 3–6 from archived records and drafting their prose; OpenAI Codex for earlier benchmark synthesis). Benchmark sessions were run by AI coding agents under human direction. Lean results were checked by six deterministic proof checkers. No AI system is listed as a co-author; human authors retain full accountability. See [`AI_DISCLOSURE.md`](./AI_DISCLOSURE.md).

---

## Acknowledgments

We thank external hydraulic modeling domain reviewers (names withheld pending permission) for critical questions about Krylov methods, volume conservation under iterative stopping rules, explicit solver baselines, subgrid table representation, benchmark attribution, and software maintainability. Those questions prompted Sections 7.4, 7.7, 9, and 10. Acknowledgment of this review does not imply endorsement of the software or conclusions herein.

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
- Katzenmeyer, W. M. (2026a). *FloodProofs: Engine-Agnostic Lean 4 Formal Verification Framework for Computational Hydraulics and Hydrology*. GitHub repository `gpt-cmdr/floodproofs`. https://github.com/gpt-cmdr/floodproofs
- Katzenmeyer, W. M. (2026b). *ras-commander-fast-unsteady* (version 0.6.0) [Computer software]. GitHub repository `gpt-cmdr/ras-commander-fast-unsteady`. https://github.com/gpt-cmdr/ras-commander-fast-unsteady/releases/tag/v0.6.0
- Katzenmeyer, W. M. (2026c). *ras-commander-fast-map* [Computer software]. GitHub repository `gpt-cmdr/ras-commander-fast-map`. https://github.com/gpt-cmdr/ras-commander-fast-map
- Kernkamp, H. W. J., Van Dam, A., Stelling, G. S., & de Goede, E. D. (2011). Efficient scheme for the shallow water equations on unstructured grids with application to the Continental Shelf. *Ocean Dynamics*, 61(8), 1175–1188. https://doi.org/10.1007/s10236-011-0423-6
- Louisiana Watershed Initiative (2021). *Guidance on Modeling Methodology* (June 29, 2021). State of Louisiana.
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)* (pp. 367–381). ACM. https://doi.org/10.1145/3372885.3373824
- National Aeronautics and Space Administration (2024). *Standard for Models and Simulations (NASA-STD-7009B)*. NASA.
- National Oceanic and Atmospheric Administration, National Weather Service (2024). *NOAA Atlas 14: Precipitation-Frequency Atlas of the United States*. https://hdsc.nws.noaa.gov/pfds/
- Notay, Y., & Vassilevski, P. S. (2008). Recursive Krylov-based multigrid cycles. *Numerical Linear Algebra with Applications*, 15(5), 473–487. https://doi.org/10.1002/nla.542
- Notay, Y. (2010). An aggregation-based algebraic multigrid method. *Electronic Transactions on Numerical Analysis*, 37, 123–146. https://etna.math.kent.edu/vol.37.2010/pp123-146.dir/pp123-146.pdf
- Notay, Y. (2012). Aggregation-based algebraic multigrid for convection-diffusion equations. *SIAM Journal on Scientific Computing*, 34(4), A2288–A2316. https://doi.org/10.1137/110835347
- Oberkampf, W. L., & Roy, C. J. (2010). *Verification and Validation in Scientific Computing*. Cambridge University Press. https://doi.org/10.1017/CBO9780511760396
- Saad, Y. (2003). *Iterative Methods for Sparse Linear Systems* (2nd ed.). SIAM. https://doi.org/10.1137/1.9780898718003
- Torrilhon, M. (2012). Krylov–Riemann solver for large hyperbolic systems of conservation laws. *SIAM Journal on Scientific Computing*, 34(4), A2072–A2091. https://doi.org/10.1137/110840832
- Williams, S., Waterman, A., & Patterson, D. (2009). Roofline: an insightful visual performance model for multicore architectures. *Communications of the ACM*, 52(4), 65–76. https://doi.org/10.1145/1498765.1498785
- Xu, J., & Zikatanov, L. (2017). Algebraic multigrid methods. *Acta Numerica*, 26, 591–721. https://doi.org/10.1017/S0962492917000083
- Zhang, Y. J., Ye, F., Stanev, E. V., & Grashorn, S. (2016). Seamless cross-scale modeling with SCHISM. *Ocean Modelling*, 102, 64–81. https://doi.org/10.1016/j.ocemod.2016.05.002
