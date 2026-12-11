# Prior Art and Verified References

**Working title:** *Toward a Unified, Formally Verified Semi-Implicit Computational Backend for Combined River-Overland (HEC-RAS) and Urban Stormwater (SWMM) Modeling*
**Paper type:** Conceptual / position / architecture paper
**Prepared for:** William M. Katzenmeyer, P.E., C.F.M. (`@gpt-cmdr`)
**Verification date:** 2026-12-09 (every live check below was run on this date)

---

> **Provenance and reading note (revision 2).** This file is the drafting-time verification log that backs `CLAIM_MAP.md` and `manuscript.md`; it ships with the review package so reviewers can see what was and was not read. It was written by the AI drafting assistant named in the manuscript's AI-assistance disclosure, so "I" means that assistant and "the research brief" means the original drafting instructions; "sibling working bibliography" means an earlier private working bibliography whose entries were re-checked here rather than trusted. Two conventions differ from the manuscript: the engine README's parity tiers appear here as `L1`/`L2`/`L3`, which the manuscript calls `P1`/`P2`/`P3` and keeps distinct from the FloodLean claim ladder `L1`–`L4`; and this file records the state at the first drafting pass. Where the manuscript has since been revised after adversarial review (for example, the SWMM node-update description now rests on the `src/solver/dynwave.c` source at tag `v5.2.4`, not on any manual), the manuscript and `CLAIM_MAP.md` govern. The Rossman (2017) Volume II report was never opened, is listed in Section 5 as not to be cited, and has been removed from the bibliography and from the manuscript.

---

## 0. How to read this file

### 0.1 Verification protocol and tags

| Tag | Meaning |
|---|---|
| **[V-DOI]** | DOI queried live at `api.crossref.org/works/<DOI>`. Title, first author, journal, year, volume and pages matched the record. Year is the print year where Crossref has one, with the online-first year noted. |
| **[V-DOC]** | Official public documentation page fetched live and read on 2026-12-09. |
| **[V-GH]** | GitHub repo, issue or PR confirmed through the GitHub API and an HTTP 200 on the public URL. |
| **[A]** | Abstract read (Crossref or OpenAlex). Method characterisation rests on the abstract only. |
| **[T]** | Characterisation from title and metadata only. Full text not read. Do not describe the method beyond the title without reading the paper. |
| **[VENDOR]** | Vendor-authored statement. It is a claim by the vendor, not independent evidence. |
| **[UNVERIFIED, DO NOT CITE]** | Could not be confirmed live. Not in any BibTeX block. |

Full texts of the paywalled journal papers were **not** read. For those papers I record only what the Crossref or OpenAlex abstract says.

### 0.2 Headline findings

These change how the paper should be framed.

1. **HEC-RAS already ships Casulli-type semi-implicit pipe flow coupled to its 2D solver.**
   - The HEC-RAS Hydraulic Reference Manual (pipe networks, introduced as a beta feature in 6.6) says the pipe solver "utilizes the same semi-implicit computational methods that drive the 2D and 1D finite volume shallow water solvers."
   - It explicitly implements the positive/negative volume decomposition and nested Newton iteration of Casulli & Stelling (2013).
   - Pipe and surface exchange through inlet rating curves. **[V-DOC]**
   - A paper that presents "a unified semi-implicit pressurised-pipe plus subgrid-surface solver" as new will be rejected on this point alone.
2. **Casulli & Stelling (2013) is 1D only.** Its abstract describes "a semi-implicit numerical model for one-dimensional urban drainage networks" with arbitrary cross sections, dry areas, free-surface and pressurised flow, solved with a nested Newton-type algorithm. It contains no 2D overland flow and no 1D-2D coupling. **[V-DOI][A]**
   - The 2D and 3D subgrid formulation is a separate paper: Casulli & Stelling (2011), `casullistelling2011subgrid`.
3. **Open-source GPU 1D/2D prior art already exists.** The public OpenSWMM Engine (v6) README describes:
   - semi-implicit node continuity (the default);
   - a 2D explicit local-inertial finite-volume solver with "mass-conservative 1D-2D exchange";
   - Kokkos GPU plugin backends (OpenMP, CUDA, HIP, SYCL) for the 2D solver.
   It also preserves the legacy EPA SWMM solver in `src/legacy/`. **[V-GH]**
   - These are README claims. I did not build or benchmark OpenSWMM Engine.
4. **Commercial engines already do integrated 1D/2D and GPU 2D.** TUFLOW HPC and MIKE+ document GPU 2D solvers coupled to 1D networks. InfoWorks ICM documents integrated 1D/2D (its GPU claim is unverified). All of these are vendor statements. See §2.
5. **Lean 4 in SWMM and hydrology is no longer unique.** Dickinson (`swmm5-xsect-lean`, created 2026-11-25, 78 theorems) and Tong et al. (2026-12-02 preprint, Xinanjiang) are public. FloodLean is *concurrent* with these, not first. **[V-GH]**
6. **Public evidence for the proposed backend is thin today.** This is the most important calibration for a position paper.
   - `ras-commander-fast-unsteady` (public README, pinned at `30b0549bcb`) documents a **CPU** engine that reproduces HEC-RAS 7.0.2 results. The supported classes are:
     - 1D finite difference;
     - 1D finite volume;
     - 2D diffusion wave;
     - 2D SWE-ELM, structure-free and level-pool only;
     - 1D finite difference coupled to 2D diffusion wave through lateral weirs.
   - The README does not mention SWMM, pipe networks, GPU solvers, semi-implicit M-matrix assembly or Lean. Unsupported features are refused before output is written.
   - A public GPU *plugin ABI crate* exists. Its source says GPU solver plugins are "Stage 2+" and names explicit LIA/SWE and L2 diffusion-wave plugins, not a semi-implicit M-matrix plugin.
   - FloodLean `domains/swmm` has 29 frozen theorems (T12 side orifice: 13; T13 SLOT variable step: 16) plus graph-energy lemmas. `domains/hecras` is explicitly a **stub** ("planned") for the M-matrix and Casulli-style monotone Newton proofs. **[V-GH]**
   - The "dual-mode parity, shared Rust/GPU M-matrix backend, 2×2 coupled-structure Jacobians, Lean-verified coupling invariants" claims are therefore **architecture proposals**, not demonstrated capabilities. The paper must label each one with its status (§3).

### 0.3 Corrections to the research brief

| Brief said | Verified record |
|---|---|
| Casulli & Zanolli (2010, SIAM J. Sci. Comput.), nested Newton for mildly nonlinear systems | The 2010 SIAM paper (`10.1137/100786320`) is *A Nested Newton-Type Algorithm for Finite Volume Methods Solving Richards' Equation in Mixed Form*. The mildly nonlinear systems paper is Casulli & Zanolli (2012), J. Comput. Appl. Math. 236(16), `10.1016/j.cam.2012.02.042`. |
| Casulli (2009, IJNMF, subgrid wetting/drying) | `10.1002/fld.1896`, IJNMF 60(4):391-408, print 10 Jun 2009 (online 13 Aug 2008). It is a *wetting and drying* paper whose abstract says it is "devised to use high-resolution bathymetric data at subgrid level". HEC-RAS documentation cites it as "Casulli, 2008". |
| Casulli (2019) | The only Casulli-solo 2019 IJNMF paper found is *Computational grid, subgrid, and pixels*, 90(3):140-155, `10.1002/fld.4715` (DEM pixel clustering with cell/edge clones). I found nothing matching a 2019 coupled surface-subsurface paper and did not cite one. |
| Casulli & Stelling (2013): "1D/2D / closed conduits / urban drainage" | 1D networks only (see headline 2). |
| Morales-Hernández (2013) for coupling | WRR 49(1):471-487 (`10.1002/wrcr.20062`) concerns *internal boundary conditions* for gates in 2D flow. It is not a sewer-surface coupling paper. The relevant 1D-2D paper is Morales-Hernández et al. (2016), Appl. Math. Model. 40(3) (`10.1016/j.apm.2015.08.016`), which is for river flooding, not sewers. |
| Martins (2017, 2018), "inlet/manhole coupling and oscillations" | Verified: Martins et al. 2017 (J. Hydroinformatics 19(3), dual-drainage model comparison) and Martins et al. 2018 (WRR 54(9), velocity fields near manhole grates). The 2018 abstract mentions a "localized transition from weir to orifice condition near the void areas of the grates". I found no abstract-level statement of 1D-2D coupling *oscillations* in these two papers. |
| Fraga (2016) | Two verified papers: Fraga et al. (2016), J. Hydrol. Eng. 21(5), a sensitivity/GLUE study (`10.1061/(asce)he.1943-5584.0001335`), and Fraga et al. (2017 print; online 2015), Urban Water J. 14(1), the validation paper (`10.1080/1573062x.2015.1057180`). Cite the second for the coupling method. |
| Sañudo (2020) = Iber + SWMM | Verified: *Water* 12(9):2647. |
| Hodges et al. (2024) | *Introducing SWMM5+*, J. Environ. Eng. **150(10)**, 02524003. A sibling working bibliography lists issue 2, which Crossref contradicts; use issue 10. |
| Sanders & Schubert (2019): "ParBreZo / PRIMo" | Two different papers. PRIMo is Sanders & Schubert (2019), Adv. Water Resour. 126:79-95. ParBreZo is Sanders, Schubert & Detwiler (2010), Adv. Water Resour. 33(12):1456-1467. |
| `floodlean#3`, `#4`, `openswmm.engine#244`, `#245` | These are **pull requests**. `#248` and `#249` on `openswmm.engine` and `#247`/`#248` on `USEPA/Stormwater-Management-Model` are issues. |
| SWMM 5.2.4 release date (a sibling bibliography says August 2023) | GitHub tag `v5.2.4` commit and release are dated **2023-10-10**; EPA hosts the 5.2.4 installers under a 2023-08 upload path. Cite "SWMM 5.2.4 (2023)" and avoid an unverified day. |
| Benchmark1D2D | `github.com/Benchmark1D2D` returns **HTTP 404**, so it is not cited anywhere. FloodLean's README links to it, so that link needs repairing. **[UNVERIFIED, DO NOT CITE]** |

---

## 1. Casulli lineage: what each paper actually established

| Paper | What it established (from abstract or HEC docs) | What it did not | Key |
|---|---|---|---|
| Casulli (1990) **[V-DOI]** | Semi-implicit finite-difference scheme for the 2D shallow-water equations. J. Comput. Phys. 86(1):56-74. | Subgrid, pressurised flow, drainage networks. | `casulli1990` |
| Casulli (2009; online 2008) **[V-DOI][A]** | Wetting/drying algorithm. A well-structured mildly nonlinear system for the discrete free-surface elevation. Existence, uniqueness and an iteration-convergence analysis. Designed for subgrid bathymetry, with no depth threshold and no negative depths. | 1D networks, pressurised flow. | `casulli2009wetdry` |
| Casulli & Stelling (2011) **[V-DOI][A]** | Semi-implicit 2D and 3D free-surface model that "intrinsically account[s] for subgrid bathymetric details". | Pipes. | `casullistelling2011subgrid` |
| Casulli & Zanolli (2010) **[V-DOI][A]** | Nested Newton-type algorithm for the finite-volume Richards' equation in mixed form. Quadratic convergence for any time step and flow regime. | Free-surface hydraulics. | `casullizanolli2010richards` |
| Casulli & Zanolli (2012) **[V-DOI]** (no Crossref abstract; title only) | *Iterative solutions of mildly nonlinear systems*. | n/a | `casullizanolli2012` |
| **Casulli & Stelling (2013)** **[V-DOI][A]** | 1D urban drainage networks. Arbitrary cross sections, dry areas, free-surface and pressurised flow handled by one consistent, mass-conservative scheme. Nested Newton-type solve of the resulting mildly nonlinear system. | Any 2D overland flow. Any 1D-2D coupling. Any urban inlet or manhole exchange model. | `casullistelling2013urban` |
| Casulli (2019) **[V-DOI][A]** | Clustering DEM pixels into subgrids of a coarser grid, with cell and edge clones to block artificial cross-flow. | Pipes, coupling. | `casulli2019pixels` |
| Stelling & Duinmeijer (2003) **[V-DOI]** | Staggered conservative scheme for every Froude number. Cited by the HEC-RAS pipe documentation for advection treatment. | n/a | `stellingduinmeijer2003` |

**How HEC-RAS uses this lineage [V-DOC]:**
- The 2D reference cites Casulli (2008) for subgrid bathymetry.
- The pipe-network reference cites Casulli & Stelling (2013) for "decomposing the cell volume property tables into positive and negative components" and for "an additional iteration loop". It calls this a Jordan decomposition and states that pressure waves and water hammer are *not* explicitly modelled.
- The HEC-RAS User's Manual still documents Preissmann-slot pressurised flow in lidded cross sections. The pipe reference says that for versions 6.5 and earlier the slot approach "alters the geometry and physics of the problem, has problems with instabilities, and incorrectly predicts the propagation speed of surge flows" (citing Fuamba 2002, which I did not verify).

---

## 2. Prior-art comparison table

Column key: "n.s." = not stated in the sources I read. Coupling-type entries describe what the cited source says. They do not add "explicit" or "implicit" labels where the source is silent.

### 2A. Mathematical foundations (methods, not software)

| Engine / paper | 1D pipes | 2D overland | 1D-2D coupling type | Open source | Legacy parity | GPU | Formal proofs | Verified citation |
|---|---|---|---|---|---|---|---|---|
| Casulli (1990, 2009) | No | Yes, semi-implicit 2D, subgrid (2009) | n/a | n/a | n/a | No | Paper analysis only (existence, uniqueness, convergence) | `casulli1990`, `casulli2009wetdry` |
| Casulli & Stelling (2011) | No | Yes, 2D/3D subgrid | n/a | n/a | n/a | No | Paper analysis | `casullistelling2011subgrid` |
| Casulli & Zanolli (2010, 2012) | No | No (general solvers) | n/a | n/a | n/a | No | Paper analysis | `casullizanolli2010richards`, `casullizanolli2012` |
| **Casulli & Stelling (2013)** | **Yes: free-surface plus pressurised, one scheme** | **No** | n/a | n/a | n/a | No | Paper analysis | `casullistelling2013urban` |
| Casulli (2019) | No | Yes, DEM-pixel subgrid | n/a | n/a | n/a | No | Paper analysis | `casulli2019pixels` |

### 2B. Academic 1D-2D urban dual-drainage coupling

| Engine / paper | 1D pipes | 2D overland | 1D-2D coupling type | Open source | Legacy parity | GPU | Formal proofs | Verified citation |
|---|---|---|---|---|---|---|---|---|
| Leandro et al. (2009) **[A]** | 1D sewer model | 2D surface model vs 1D/1D surface network | Comparison study. Exchange scheme n.s. in abstract. | n.s. | n.s. | n.s. | No | `leandro2009` |
| Seyoum et al. (2012) **[A]** | SWMM5 | New 2D non-inertia model (ADI scheme, iterated per sweep) | Bidirectional. Exchange discharge computed from water-level difference between sewer and surface. Temporal treatment n.s. | n.s. | SWMM5 used | No | No | `seyoum2012` |
| Bazin et al. (2014) **[A]** | 1D SWE | 2D SWE (street) | Coupled 1D/2D SWE with an analytical head-balance exchange model for pressurised exchange (lab data). The abstract says a simple orifice law does not fit. | n.s. | n.s. | n.s. | No | `bazin2014` |
| Chang et al. (2015) **[T]** | n.s. | n.s. | "Dynamic flow interactions between storm sewer system and overland surface" for different land covers (title). | n.s. | n.s. | n.s. | No | `chang2015` |
| Noh et al. (2016) **[T]** | n.s. | n.s. | Ensemble comparison of manhole, sewer-pipe and surface interaction models against lab experiments (title). | n.s. | n.s. | n.s. | No | `noh2016` |
| Leandro & Martins (2016) **[A]** | SWMM 5.1 (via DLL) | Any 2D overland model | Bidirectional exchange during simulation, implemented in the SWMM DLL without editing SWMM source. | SWMM yes; coupler n.s. | Uses stock SWMM | n.s. | No | `leandromartins2016` |
| Martins et al. (2017) **[A]** | SIPSON, full dynamic | SWE vs local-inertial vs diffusive wave | Volume exchange plus head and discharge at linked manholes. | n.s. | n.s. | n.s. | No | `martins2017jh` |
| Martins et al. (2018, WRR) **[A]** | n/a | 2D numerical model vs PIV of 10 grate designs | Experimental/numerical study. Notes a localised weir-to-orifice transition near grate voids. | n.s. | n/a | n.s. | No | `martins2018wrr` |
| Fraga et al. (2017 print) **[A]** | 1D Saint-Venant, two-component pressure approach | 2D SWE | Linked through manholes, two-way. | n.s. | n.s. | n.s. | No | `fraga2017uwj` |
| Fraga et al. (2016) **[A]** | Same model | Same model | Sensitivity and GLUE analysis, not a coupling-method paper. | n.s. | n.s. | n.s. | No | `fraga2016jhe` |
| Sañudo et al. (2020) **[A]** | SWMM via DLL | Iber 2D | Iber calls the SWMM DLL step by step. "Free distribution" model. | Free distribution (licence n.s.) | Uses SWMM code | n.s. | No | `sanudo2020` |
| Fernández-Pato & García-Navarro (2021) **[T]** | n.s. | GPU overland model | "Coupled overland-sewer hydraulic model with pollutant transport", GPU implementation (title). | n.s. | n.s. | Yes (title) | No | `fernandezpato2021` |
| Buttinger-Kreuzhuber et al. (2022) **[T]** | n.s. | GPU-accelerated rural/urban flash-flood framework | n.s. | n.s. | n.s. | Yes (title) | No | `buttingerkreuzhuber2022` |
| Morales-Hernández et al. (2016) **[T]** | No | 2D with conservative 1D-2D river coupling | River flooding, not sewers (title). | n.s. | n.s. | n.s. | No | `moraleshernandez2016` |
| Morales-Hernández et al. (2013) **[A]** | No | 2D with internal-BC gates | Not a pipe coupling. | n.s. | n.s. | n.s. | No | `moraleshernandez2013` |
| TRITON, Morales-Hernández et al. (2021) **[T]** | No | Multi-GPU 2D, open source (title) | n/a | Yes (title) | n.s. | Yes | No | `moraleshernandez2021triton` |
| PRIMo, Sanders & Schubert (2019); ParBreZo, Sanders et al. (2010) **[T]** | No | Parallel raster / unstructured 2D | n/a | n.s. | n.s. | PRIMo: parallel (GPU use n.s. in title) | No | `sandersschubert2019`, `sanders2010parbrezo` |

### 2C. SWMM ecosystem

| Engine / paper | 1D pipes | 2D overland | 1D-2D coupling type | Open source | Legacy parity | GPU | Formal proofs | Verified citation |
|---|---|---|---|---|---|---|---|---|
| EPA SWMM 5.2.4 | Yes, dynamic wave. Picard iteration. Preissmann slot option per EPA addendum. | No full 2D in the documents I read | n/a | Yes. `USEPA/Stormwater-Management-Model` is now **archived**. | Reference | No | No | `epa_addendum2022`, `epa_usersmanual52`, `epa_swmm524_repo`, `rossman2004` |
| OWA/PySWMM fork | Yes | n/a | n/a | Yes (licence field reads NOASSERTION) | Tracks 5.2.x | No | No | `owa_swmm`; PySWMM wrapper: `tryby2024` |
| SWMM5+ (Hodges et al.) | Yes, finite-volume dynamic-wave solver | No | n/a | Repo public (licence field NOASSERTION) | Alternative solver | No | No | `hodges2024swmm5plus`, `hodges2020`, `sharior2023`, `swmm5plus_repo` |
| **OpenSWMM Engine (v6)**, developed by HydroCouple **[V-GH]** | Yes. Semi-implicit node continuity (default). Anderson-accelerated Picard. | Yes. **Explicit local-inertial FV** 2D solver. | README: "mass-conservative 1D-2D exchange". Scheme n.s. in README. | README badge says MIT; GitHub licence field says NOASSERTION; CLA required. | Legacy EPA solver preserved in `src/legacy/` | **Kokkos GPU/threaded plugin backends for the 2D solver** (README) | No | `openswmm_engine` |
| Dickinson (2026) | n/a (cross-section geometry only) | n/a | n/a | Yes | Checks SWMM 5.2.4 code | No | **Lean 4, 78 theorems, 3 defects reproduced in compiled 5.2.4** (README) | `dickinson2026swmmxsect` |

### 2D. HEC-RAS and commercial engines

| Engine / paper | 1D pipes | 2D overland | 1D-2D coupling type | Open source | Legacy parity | GPU | Formal proofs | Verified citation |
|---|---|---|---|---|---|---|---|---|
| **HEC-RAS 6.6 to 7.0.2 pipe networks plus 2D** **[V-DOC]** | **Yes.** 1D finite-volume, semi-implicit, Casulli-Stelling 2013 pressurised formulation, subgrid cell tables. | **Yes.** Implicit FV SWE/DWE with subgrid bathymetry. | Pipe mesh is separate from the surface mesh. Exchange at nodes through pre-tabulated inlet rating curves (weir and orifice, Villemonte submergence, linear transition between 1.0 and 1.25 opening heights, Torricelli cap when flowing full). **Whether the exchange is iterated inside the global matrix is not stated in the pages I read.** | Free USACE download. Source availability not verified. Docs say pipe networks were "released as a beta feature in HEC-RAS version 6.6"; the page read does not state whether the beta tag has been removed in 7.0.2. | n/a | Classic 6.x/7.0.x: no GPU solver found in the docs read. HEC-RAS **2025 beta**: new explicit C# solver. Roadmap lists "Initial GPU Solver" and "Implicit 2D solver". | No | `hecras_techref_pipes`, `hecras_um_pipes`, `hecras_2d_hydro`, `hecras_relnotes`, `hecras_2025_beta` |
| TUFLOW Classic / HPC / ESTRY / SWMM **[V-DOC][VENDOR]** | ESTRY 1D, plus embedded EPA SWMM as a 1D solver | Classic: 2D semi-implicit (ADI). HPC: explicit, GPU, 2nd order space / 4th order time. | 1D/2D "dynamically linked". Linking SWMM to TUFLOW 2D is a documented chapter. Scheme details not read. | No (commercial) | SWMM code embedded | **Yes (HPC).** Vendor states more than 100× faster than Classic. | No | `tuflow_products_2026`, `tuflow_swmm_2026` |
| InfoWorks ICM **[V-DOC][VENDOR]** | Yes | Yes | **2D conduits** inside the 2D engine: 1D SWE, first-order explicit Godunov/Roe. Documentation contrasts this with a 1D network using 2D manhole/inlet nodes, which "does not consider transfer of momentum". | No | n.s. | GPU: vendor marketing only, not fetched. **[UNVERIFIED, DO NOT CITE]** | No | `icm_2d_conduits_2026` |
| MIKE+ (DHI) **[V-DOC][VENDOR]** | Collection system | MIKE 21 FM 2D overland | Coupling exists. 2027 release notes: submesh modelling is "not supported with couplings to 1D models". | No | n.s. | **Yes**, GPU-accelerated 2D overland (CUDA, compute capability 7.5+) | No | `mikeplus_relnotes_2027` |
| PCSWMM **[V-DOC][VENDOR]** | SWMM engine | 2D mesh solved by the SWMM engine | "Solve both 1D and 2D domains with the SWMM engine", using SWMM5 dynamic-wave equations "where gravity, slope and friction are the dominant terms". | Commercial GUI. EPA SWMM and OpenSWMM engines are selectable. | Switches between official SWMM engines | n.s. | No | `pcswmm_features` |
| XPSWMM | n.s. | n.s. | Autodesk page returned HTTP 403. Claims seen only in search snippets. | n.s. | n.s. | n.s. | n.s. | **[UNVERIFIED, DO NOT CITE]** |

### 2E. Formal methods and this work

| Engine / paper | 1D pipes | 2D overland | 1D-2D coupling type | Open source | Legacy parity | GPU | Formal proofs | Verified citation |
|---|---|---|---|---|---|---|---|---|
| Boldo et al. (2013) | No | Wave-equation numerical scheme implemented as a C program (dimension n.s. in the title) | n/a | n.s. | n/a | No | **"Comprehensive mechanized proof of a C program"** (Crossref title) | `boldo2013` |
| Tong et al. (2026, preprint) | No | Rainfall-runoff model (Xinanjiang) | n/a | n.s. | "Equivalence" in the title | No | **Lean 4** | `tong2026xinanjiang` |
| `ras-commander-fast-unsteady` (this work) **[V-GH]** | Pipe networks: **refused** (`geometry.pipe_networks`, "out of scope" in `known-gaps.md`) | 2D DW and SWE-ELM in qualified classes. 2D combined with 1D finite-volume is refused (`plan.2d_with_fv1d`). | 1D FD ↔ 2D DW lateral weirs only | Yes (MIT) | **HEC-RAS 7.0.2**: L1 bitwise on published examples at one core, L2 within 0.01 ft, L3 statistical | **No solver.** Accelerator plugin ABI scaffold only. | No (README) | `fastunsteady_repo` |
| FloodLean (this work) **[V-GH]** | n/a | n/a | n/a | Yes (MIT + DCO; docs CC-BY-4.0) | n/a | n/a | **Lean 4.** `domains/swmm`: 29 theorems. `domains/hecras`: stub. `domains/benchmark1d2d`: pilot. | `floodlean_repo` |

---

## 3. What already exists vs. the defensible conceptual contribution

### 3.1 Already published or shipped. Do not claim as new.

- **Semi-implicit subgrid free-surface solvers** (Casulli 1990, 2009, 2011, 2019). HEC-RAS 2D is built on this lineage and says so.
- **Unified free-surface and pressurised 1D flow in one semi-implicit scheme with a nested Newton solve** (Casulli & Stelling 2013). HEC-RAS 6.6 and later implements it with the same solver family as its 2D areas. **[V-DOC]**
- **Integrated pipe network plus 2D surface modelling in one product.** HEC-RAS (beta in 6.6), TUFLOW, MIKE+, ICM and PCSWMM all offer it. **[V-DOC][VENDOR]**
- **GPU 2D solvers coupled to 1D drainage.** TUFLOW HPC and MIKE+ GPU 2D overland are vendor-documented. Fernández-Pato & García-Navarro (2021) and Buttinger-Kreuzhuber et al. (2022) are academic GPU frameworks, characterised by title only.
- **Open-source SWMM-to-2D coupling:**
  - Iber-SWMM (Sañudo 2020);
  - SWMM DLL linking (Leandro & Martins 2016);
  - OpenSWMM Engine (v6)'s built-in 1D/2D solver, which has GPU plugin backends according to its README.
- **Documented weir-to-orifice transition treatments.** HEC-RAS uses a linear blend between 1.0 and 1.25 opening heights for side inlets. Bentley SewerCAD documents a similar blend, and FHWA HEC-22 discusses transition regions. The last two are cited in a sibling working paper but were not independently re-fetched here, so I do not list them as verified.
- **Preissmann slot pathologies and variants:**
  - Malekpour & Karney (2016) on spurious oscillations;
  - Sharior et al. (2023) on a generalised slot;
  - Hodges (2020) on an artificial-compressibility alternative;
  - Pachaly et al. (2020, 2021) and Geller et al. (2025) on SWMM performance.
- **Lean 4 formalisations in SWMM and hydrology:** Dickinson (2026) and Tong et al. (2026). Boldo et al. (2013) is the older Coq/Why3-style mechanised numerical-PDE precedent.

### 3.2 Defensible contribution, with an honest status for each

A position paper may defensibly claim these as an **architecture and research agenda**, provided each carries the status shown.

| # | Proposed contribution | Why it is not just prior art | Status in public evidence (2026-12-09) | What would make it defensible |
|---|---|---|---|---|
| C1 | **One open sparse-matrix backend for both river/overland (HEC-RAS-style) and stormwater (SWMM-style) systems.** Both systems reduce to the same symmetric Stieltjes/M-matrix assembly over a graph. | HEC-RAS shares a solver *family* across its 1D, 2D and pipe solvers inside a single USACE product. OpenSWMM Engine (v6) keeps the legacy SWMM solver in `src/legacy/` separate from its new 2D solver. No open, auditable single backend serving both legacy engines surfaced in the sources I read. I did not search specifically for one, so treat this as a negative result, not proof of absence. | HEC-RAS mode: partial and CPU-only. SWMM mode: **not present** in the public repo. FloodLean has graph-energy lemmas in `domains/swmm`, with a stub `domains/hecras`. | Public SWMM-mode execution on the same backend, and a stated list of unsupported features. |
| C2 | **Strict dual-mode legacy parity** (HEC-RAS 7.0.2 and EPA SWMM 5.2.4), defined by explicit tiers (L1 bitwise, L2 within tolerance, L3 statistical). | The README's L1/L2/L3 gating is public for HEC-RAS 7.0.2. No comparable published parity regime surfaced for the commercial engines or for OpenSWMM Engine (which is a redesign that preserves the legacy solver, not a parity target). I did not search for this specifically. | HEC-RAS 7.0.2: public, for a limited set of qualified plans. SWMM 5.2.4 parity: **not demonstrated publicly**. | SWMM parity evidence on a public regression suite. Report "parity on published test models does not prove parity on your model". |
| C3 | **Implicit 2×2 coupled-structure Jacobians** for pipe-surface exchange (and structures generally), solved in the same Newton iteration as the stage unknowns. This is meant to remove stiffness from head-lagged exchange. | HEC-RAS documents rating-curve exchange but does not say whether it is iterated in the global matrix, so I **cannot claim HEC-RAS is explicit or lagged**. The verified coupling papers do not state temporal treatment in their abstracts. I found no peer-reviewed analysis of "μ-stiffness" for 1D-2D inlet exchange in this search. | **Proposed.** Not demonstrated in the public repos I read. | A numerical experiment: lagged versus implicit exchange on a published benchmark, showing oscillation or step-size behaviour, plus the Jacobian derivation. Without this, state it as a hypothesis. |
| C4 | **Machine-checked solver and coupling invariants in Lean 4:** M-matrix and symmetry of the assembled operator, monotone nested-Newton well-posedness, antisymmetric exchange (mass conservation), non-negative depths. | Boldo et al. (2013) is the precedent for mechanised PDE-scheme proofs. Dickinson and Tong et al. verify geometry and runoff code, not coupled hydraulic solvers. I found no arXiv work proving coupled semi-implicit hydraulic invariants (searches on Lean/Coq plus shallow water or hydrology returned nothing relevant; absence is not proven). | Public: 29 SWMM-specific theorems and graph-energy lemmas. **Not public: Casulli well-posedness, coupling invariants, 2×2 Jacobian properties.** `domains/hecras` is a stub. | Publish the Lean statements and proofs for the specific invariants named. State "What Lean does NOT prove": floating-point rounding, discretisation error, physical validity, regulatory acceptance. |
| C5 | **Rust/GPU execution of the shared backend.** | Vendor GPU solvers exist (explicit). OpenSWMM Engine has GPU plugins for an explicit local-inertial solver. A GPU *semi-implicit M-matrix* path with legacy parity is not documented by anyone I found. | **Scaffold only.** The ABI crate exists. Its named plugins are explicit LIA/SWE and diffusion wave. | Benchmarked GPU linear-solver performance on a semi-implicit system, or scope GPU out of the paper's claims. |
| C6 | **Open, transparent reference implementation** for scrutiny of hydraulic coupling decisions. | This is the real, defensible differentiator against commercial engines. It is a transparency argument, not a numerical-novelty argument. | Partly true today (MIT licence, public parity evidence). | Keep the claim to transparency and reproducibility. Do not imply the commercial engines are numerically inferior. |

### 3.3 Referee traps to avoid

1. "First semi-implicit 1D pressurised plus 2D subgrid solver." HEC-RAS 6.6 and later already does this (§1).
2. "Commercial engines are explicit or lagged at the 1D-2D interface." The documents I read do not support that. ICM's 2D conduits are explicit, but that is one feature, and it is a different one. MIKE+ and TUFLOW coupling schemes were not read in detail.
3. "No GPU 1D/2D solver exists." TUFLOW HPC, MIKE+ and OpenSWMM Engine (v6) describe GPU 2D with 1D coupling.
4. "First Lean 4 verification in SWMM or hydrology." Dickinson (2026) and Tong et al. (2026) exist.
5. Describing the SWMM or GPU modes as implemented. They are proposed.
6. Using vendor performance figures (for example "more than 100× faster") as evidence. They are vendor claims.
7. Treating Casulli (2019) as a coupling paper.
8. Citing paywalled coupling papers for specific numerical-scheme claims. I read only abstracts.

---

## 4. Venue recommendation

Post to **arXiv first**, with a primary of `cs.CE` (Computational Engineering, Finance, and Science) and cross-lists to `physics.flu-dyn` and `cs.MS`. All three category names were confirmed on the arXiv taxonomy page.

**Environmental Modelling & Software** is the best journal fit.
- EMS has published vision and roadmap papers: Laniak et al. (2013), "Integrated environmental modeling: A vision and roadmap for the future" (`laniak2013`). It also publishes the PySWMM paper (`tryby2024`) and TRITON (`moraleshernandez2021triton`), so the audience overlaps.
- One caveat: its guide for authors blocked automated access (HTTP 403 behind the publisher site). The "Position Paper" article type, scope and length limits are therefore **[UNVERIFIED]**. Read the current guide, and consider a pre-submission enquiry to the editors.

**Journal of Hydroinformatics** is a plausible second choice. Its author instructions page returned only a stub to my fetch, so I could not confirm that a vision or perspective article type exists. **[UNVERIFIED]**

**ASCE Journal of Hydrologic Engineering** is the weakest fit.
- It is a hydrologic journal, and the literature this paper builds on appears mostly in the *Journal of Hydraulic Engineering* instead (Leandro 2009, Seyoum 2012, Bazin 2014, Pachaly 2020, Sharior 2023, Geller 2025).
- Secondary sources list technical notes, case studies and forum items. I could not verify the "Forum" type from ASCE directly. **[UNVERIFIED]**
- Technical Notes normally expect new quantitative results, which this conceptual paper would not yet have.

**Precondition for any journal:**
- Every "formally verified" or "legacy parity" statement must point to a public, reproducible artifact, with its status stated (§3.2).
- Either publish the Lean statements for C4 and an implicit-versus-lagged experiment for C3, or label them clearly as proposals.

---

## 5. Items I could not verify (do not cite)

| Item | Reason |
|---|---|
| XPSWMM capabilities, including any TUFLOW-based 2D engine | Autodesk page returned HTTP 403. Claims seen only in search snippets. |
| InfoWorks ICM GPU speed-up figure | Autodesk feature page is JavaScript-rendered and returned no usable text. Search snippet only. |
| `github.com/Benchmark1D2D` | HTTP 404. |
| EMS "Position Paper" article type and limits | Publisher site blocks automated access. |
| JHyE "Forum" article type | ASCE site blocked or returned a stub. |
| J. Hydroinformatics "Perspective/Vision" article type | IWA instructions page returned a stub. |
| Fuamba (2002), cited in the HEC-RAS pipe documentation | Not looked up. |
| SewerCAD and FHWA HEC-22 transition-region statements | Taken from a sibling working bibliography. Not re-fetched in this pass. |
| Boldo et al. proof-technology details (proof assistant, scheme dimension, which properties were proved) | Only the Crossref title was read ("Wave Equation Numerical Resolution: A Comprehensive Mechanized Proof of a C Program"). |
| Rossman (2017) Volume II PDF | EPA landing page lists it, but the NEPIS link returned a 980-byte stub. Report number `EPA/600/R-17/111` was not read from the PDF itself. |

---

## 6. BibTeX

### 6.1 Peer-reviewed and DOI-bearing entries (44)

Every entry was generated from the live Crossref JSON on 2026-12-09. The generator took authors, title, journal, volume, issue, pages and DOI directly from the record, with print year preferred. Where an online-first year differs from the print year, the entry carries a `note`. UTF-8 characters appear in some author names, so compile with biber, XeLaTeX or LuaLaTeX, or transliterate them. Three entries are not plain journal articles:
- `demoura2021lean4` is a book chapter in LNCS (CADE 28).
- `mathlib2020` is a conference paper.
- `tong2026xinanjiang` is a **non-peer-reviewed preprint**.

```bibtex
@article{casulli1990,
  author = {Casulli, Vincenzo},
  title = {{Semi-implicit finite difference methods for the two-dimensional shallow water equations}},
  journal = {Journal of Computational Physics},
  volume = {86},
  number = {1},
  pages = {56--74},
  year = {1990},
  doi = {10.1016/0021-9991(90)90091-e}
}

@article{casulli2009wetdry,
  author = {Casulli, Vincenzo},
  title = {{A high-resolution wetting and drying algorithm for free-surface hydrodynamics}},
  journal = {International Journal for Numerical Methods in Fluids},
  volume = {60},
  number = {4},
  pages = {391--408},
  year = {2009},
  doi = {10.1002/fld.1896},
  note = {First published online 2008}
}

@article{casullizanolli2010richards,
  author = {Casulli, Vincenzo and Zanolli, Paola},
  title = {{A Nested Newton-Type Algorithm for Finite Volume Methods Solving Richards' Equation in Mixed Form}},
  journal = {SIAM Journal on Scientific Computing},
  volume = {32},
  number = {4},
  pages = {2255--2273},
  year = {2010},
  doi = {10.1137/100786320}
}

@article{casullizanolli2012,
  author = {Casulli, Vincenzo and Zanolli, Paola},
  title = {{Iterative solutions of mildly nonlinear systems}},
  journal = {Journal of Computational and Applied Mathematics},
  volume = {236},
  number = {16},
  pages = {3937--3947},
  year = {2012},
  doi = {10.1016/j.cam.2012.02.042}
}

@article{casullistelling2011subgrid,
  author = {Casulli, Vincenzo and Stelling, Guus S.},
  title = {{Semi-implicit subgrid modelling of three-dimensional free-surface flows}},
  journal = {International Journal for Numerical Methods in Fluids},
  volume = {67},
  number = {4},
  pages = {441--449},
  year = {2011},
  doi = {10.1002/fld.2361}
}

@article{casullistelling2013urban,
  author = {Casulli, Vincenzo and Stelling, Guus S.},
  title = {{A semi-implicit numerical model for urban drainage systems}},
  journal = {International Journal for Numerical Methods in Fluids},
  volume = {73},
  number = {6},
  pages = {600--614},
  year = {2013},
  doi = {10.1002/fld.3817}
}

@article{casulli2019pixels,
  author = {Casulli, Vincenzo},
  title = {{Computational grid, subgrid, and pixels}},
  journal = {International Journal for Numerical Methods in Fluids},
  volume = {90},
  number = {3},
  pages = {140--155},
  year = {2019},
  doi = {10.1002/fld.4715}
}

@article{stellingduinmeijer2003,
  author = {Stelling, G. S. and Duinmeijer, S. P. A.},
  title = {{A staggered conservative scheme for every Froude number in rapidly varied shallow water flows}},
  journal = {International Journal for Numerical Methods in Fluids},
  volume = {43},
  number = {12},
  pages = {1329--1354},
  year = {2003},
  doi = {10.1002/fld.537}
}

@article{leandro2009,
  author = {Leandro, Jorge and Chen, Albert S. and Djordjević, Slobodan and Savić, Dragan A.},
  title = {{Comparison of 1D/1D and 1D/2D Coupled (Sewer/Surface) Hydraulic Models for Urban Flood Simulation}},
  journal = {Journal of Hydraulic Engineering},
  volume = {135},
  number = {6},
  pages = {495--504},
  year = {2009},
  doi = {10.1061/(asce)hy.1943-7900.0000037}
}

@article{seyoum2012,
  author = {Seyoum, Solomon Dagnachew and Vojinovic, Zoran and Price, Roland K. and Weesakul, Sutat},
  title = {{Coupled 1D and Noninertia 2D Flood Inundation Model for Simulation of Urban Flooding}},
  journal = {Journal of Hydraulic Engineering},
  volume = {138},
  number = {1},
  pages = {23--34},
  year = {2012},
  doi = {10.1061/(asce)hy.1943-7900.0000485}
}

@article{bazin2014,
  author = {Bazin, Pierre-Henri and Nakagawa, Hajime and Kawaike, Kenji and Paquier, André and Mignot, Emmanuel},
  title = {{Modeling Flow Exchanges between a Street and an Underground Drainage Pipe during Urban Floods}},
  journal = {Journal of Hydraulic Engineering},
  volume = {140},
  number = {10},
  pages = {04014051},
  year = {2014},
  doi = {10.1061/(asce)hy.1943-7900.0000917}
}

@article{chang2015,
  author = {Chang, Tsang-Jung and Wang, Chia-Ho and Chen, Albert S.},
  title = {{A novel approach to model dynamic flow interactions between storm sewer system and overland surface for different land covers in urban areas}},
  journal = {Journal of Hydrology},
  volume = {524},
  pages = {662--679},
  year = {2015},
  doi = {10.1016/j.jhydrol.2015.03.014}
}

@article{noh2016,
  author = {Noh, Seong Jin and Lee, Seungsoo and An, Hyunuk and Kawaike, Kenji and Nakagawa, Hajime},
  title = {{Ensemble urban flood simulation in comparison with laboratory-scale experiments: Impact of interaction models for manhole, sewer pipe, and surface flow}},
  journal = {Advances in Water Resources},
  volume = {97},
  pages = {25--37},
  year = {2016},
  doi = {10.1016/j.advwatres.2016.08.015}
}

@article{fraga2017uwj,
  author = {Fraga, Ignacio and Cea, Luis and Puertas, Jerónimo},
  title = {{Validation of a 1D-2D dual drainage model under unsteady part-full and surcharged sewer conditions}},
  journal = {Urban Water Journal},
  volume = {14},
  number = {1},
  pages = {74--84},
  year = {2017},
  doi = {10.1080/1573062x.2015.1057180},
  note = {First published online 2015}
}

@article{fraga2016jhe,
  author = {Fraga, Ignacio and Cea, Luis and Puertas, Jerónimo and Suárez, Joaquín and Jiménez, Vicente and Jácome, Alfredo},
  title = {{Global Sensitivity and GLUE-Based Uncertainty Analysis of a 2D-1D Dual Urban Drainage Model}},
  journal = {Journal of Hydrologic Engineering},
  volume = {21},
  number = {5},
  pages = {04016004},
  year = {2016},
  doi = {10.1061/(asce)he.1943-5584.0001335}
}

@article{leandromartins2016,
  author = {Leandro, Jorge and Martins, Ricardo},
  title = {{A methodology for linking 2D overland flow models with the sewer network model SWMM 5.1 based on dynamic link libraries}},
  journal = {Water Science and Technology},
  volume = {73},
  number = {12},
  pages = {3017--3026},
  year = {2016},
  doi = {10.2166/wst.2016.171}
}

@article{martins2017jh,
  author = {Martins, Ricardo and Leandro, Jorge and Chen, Albert S. and Djordjević, Slobodan},
  title = {{A comparison of three dual drainage models: shallow water vs local inertial vs diffusive wave}},
  journal = {Journal of Hydroinformatics},
  volume = {19},
  number = {3},
  pages = {331--348},
  year = {2017},
  doi = {10.2166/hydro.2017.075}
}

@article{martins2018jfrm,
  author = {Martins, R. and Leandro, J. and Djordjević, S.},
  title = {{Influence of sewer network models on urban flood damage assessment based on coupled 1D / 2D models}},
  journal = {Journal of Flood Risk Management},
  volume = {11},
  number = {S2},
  year = {2018},
  doi = {10.1111/jfr3.12244},
  note = {First published online 2016}
}

@article{martins2018wrr,
  author = {Martins, R. and Rubinato, M. and Kesserwani, G. and Leandro, J. and Djordjević, S. and Shucksmith, J. D.},
  title = {{On the Characteristics of Velocities Fields in the Vicinity of Manhole Inlet Grates During Flood Events}},
  journal = {Water Resources Research},
  volume = {54},
  number = {9},
  pages = {6408--6422},
  year = {2018},
  doi = {10.1029/2018wr022782}
}

@article{rubinato2017,
  author = {Rubinato, Matteo and Martins, Ricardo and Kesserwani, Georges and Leandro, Jorge and Djordjević, Slobodan and Shucksmith, James},
  title = {{Experimental calibration and validation of sewer/surface flow exchange equations in steady and unsteady flow conditions}},
  journal = {Journal of Hydrology},
  volume = {552},
  pages = {421--432},
  year = {2017},
  doi = {10.1016/j.jhydrol.2017.06.024}
}

@article{sanudo2020,
  author = {Sañudo, Esteban and Cea, Luis and Puertas, Jerónimo},
  title = {{Modelling Pluvial Flooding in Urban Areas Coupling the Models Iber and SWMM}},
  journal = {Water},
  volume = {12},
  number = {9},
  pages = {2647},
  year = {2020},
  doi = {10.3390/w12092647}
}

@article{moraleshernandez2013,
  author = {Morales-Hernández, M. and Murillo, J. and García-Navarro, P.},
  title = {{The formulation of internal boundary conditions in unsteady 2-D shallow water flows: Application to flood regulation}},
  journal = {Water Resources Research},
  volume = {49},
  number = {1},
  pages = {471--487},
  year = {2013},
  doi = {10.1002/wrcr.20062}
}

@article{moraleshernandez2016,
  author = {Morales-Hernández, M. and Petaccia, G. and Brufau, P. and García-Navarro, P.},
  title = {{Conservative 1D--2D coupled numerical strategies applied to river flooding: The Tiber (Rome)}},
  journal = {Applied Mathematical Modelling},
  volume = {40},
  number = {3},
  pages = {2087--2105},
  year = {2016},
  doi = {10.1016/j.apm.2015.08.016}
}

@article{moraleshernandez2021triton,
  author = {Morales-Hernández, M. and Sharif, Md B. and Kalyanapu, A. and Ghafoor, S.K. and Dullo, T.T. and Gangrade, S. and Kao, S.-C. and Norman, M.R. and Evans, K.J.},
  title = {{TRITON: A Multi-GPU open source 2D hydrodynamic flood model}},
  journal = {Environmental Modelling \& Software},
  volume = {141},
  pages = {105034},
  year = {2021},
  doi = {10.1016/j.envsoft.2021.105034}
}

@article{sandersschubert2019,
  author = {Sanders, Brett F. and Schubert, Jochen E.},
  title = {{PRIMo: Parallel raster inundation model}},
  journal = {Advances in Water Resources},
  volume = {126},
  pages = {79--95},
  year = {2019},
  doi = {10.1016/j.advwatres.2019.02.007}
}

@article{sanders2010parbrezo,
  author = {Sanders, Brett F. and Schubert, Jochen E. and Detwiler, Russell L.},
  title = {{ParBreZo: A parallel, unstructured grid, Godunov-type, shallow-water code for high-resolution flood inundation modeling at the regional scale}},
  journal = {Advances in Water Resources},
  volume = {33},
  number = {12},
  pages = {1456--1467},
  year = {2010},
  doi = {10.1016/j.advwatres.2010.07.007}
}

@article{fernandezpato2021,
  author = {Fernández-Pato, Javier and García-Navarro, Pilar},
  title = {{An Efficient GPU Implementation of a Coupled Overland-Sewer Hydraulic Model with Pollutant Transport}},
  journal = {Hydrology},
  volume = {8},
  number = {4},
  pages = {146},
  year = {2021},
  doi = {10.3390/hydrology8040146}
}

@article{buttingerkreuzhuber2022,
  author = {Buttinger-Kreuzhuber, Andreas and Konev, Artem and Horváth, Zsolt and Cornel, Daniel and Schwerdorf, Ingo and Blöschl, Günter and Waser, Jürgen},
  title = {{An integrated GPU-accelerated modeling framework for high-resolution simulations of rural and urban flash floods}},
  journal = {Environmental Modelling \& Software},
  volume = {156},
  pages = {105480},
  year = {2022},
  doi = {10.1016/j.envsoft.2022.105480}
}

@article{rossman2004,
  author = {Rossman, Lewis A. and Dickinson, Robert E. and Schade, Trent and Chan, Carl C. and Burgess, Edward and Sullivan, Daniel and Lai, Fu-Hsiung},
  title = {{SWMM 5 - the Next Generation of EPA's Storm Water Management Model}},
  journal = {Journal of Water Management Modeling},
  year = {2004},
  doi = {10.14796/jwmm.r220-16},
  note = {First published online 2014; Crossref author field lists affiliations as extra authors; the seven personal authors shown are confirmed in the Crossref record}
}

@article{tryby2024,
  author = {Tryby, M.E. and Buahin, C.A. and McDonnell, B.E. and Knight, W.J. and Fortin-Flefil, J. and VanDoren, M. and Eckenwiler, S. and Boyer, H.},
  title = {{Intelligent control of combined sewer systems using PySWMM---A Python wrapper for EPA's Stormwater Management Model}},
  journal = {Environmental Modelling \& Software},
  volume = {179},
  pages = {106114},
  year = {2024},
  doi = {10.1016/j.envsoft.2024.106114}
}

@article{pachaly2020,
  author = {Pachaly, Robson Leo and Vasconcelos, Jose G. and Allasia, Daniel G. and Tassi, Rutineia and Bocchi, João Pedro P.},
  title = {{Comparing SWMM 5.1 Calculation Alternatives to Represent Unsteady Stormwater Sewer Flows}},
  journal = {Journal of Hydraulic Engineering},
  volume = {146},
  number = {7},
  pages = {04020046},
  year = {2020},
  doi = {10.1061/(asce)hy.1943-7900.0001762}
}

@article{pachaly2021,
  author = {Pachaly, Robson L. and Vasconcelos, José G. and Allasia, Daniel G. and Bocchi, João Pedro P.},
  title = {{Evaluating SWMM capabilities to simulate closed pipe transients}},
  journal = {Journal of Hydraulic Research},
  volume = {60},
  number = {1},
  pages = {74--81},
  year = {2022},
  doi = {10.1080/00221686.2020.1866695},
  note = {First published online 2021}
}

@article{geller2025,
  author = {Geller, Vitor G. and Tao, Yichen and Lokhandwala, Abdulmuttalib and Vasconcelos, Jose G. and Wright, Daniel B. and Hodges, Ben R.},
  title = {{Evaluating SWMM Modeling Performance for Rapid Flows on Tunnels with Geometric Discontinuities}},
  journal = {Journal of Hydraulic Engineering},
  volume = {151},
  number = {1},
  pages = {04024052},
  year = {2025},
  doi = {10.1061/jhend8.hyeng-14107}
}

@article{hodges2020,
  author = {Hodges, Ben R.},
  title = {{An Artificial Compressibility Method for 1D Simulation of Open-Channel and Pressurized-Pipe Flow}},
  journal = {Water},
  volume = {12},
  number = {6},
  pages = {1727},
  year = {2020},
  doi = {10.3390/w12061727}
}

@article{sharior2023,
  author = {Sharior, Sazzad and Hodges, Ben R. and Vasconcelos, Jose G.},
  title = {{Generalized, Dynamic, and Transient-Storage Form of the Preissmann Slot}},
  journal = {Journal of Hydraulic Engineering},
  volume = {149},
  number = {11},
  pages = {04023046},
  year = {2023},
  doi = {10.1061/jhend8.hyeng-13609}
}

@article{hodges2024swmm5plus,
  author = {Hodges, Ben R. and Sharior, Sazzad and Tiernan, Edward D. and Jenkins, Eric and Riaño-Briceño, Gerardo and Davila-Hernandez, Cesar and Madadi-Kandjani, Ehsan and Yu, Cheng-Wei},
  title = {{Introducing SWMM5+}},
  journal = {Journal of Environmental Engineering},
  volume = {150},
  number = {10},
  pages = {02524003},
  year = {2024},
  doi = {10.1061/joeedu.eeeng-7680}
}

@article{cungewegner1964,
  author = {Cunge, J. A. and Wegner, M.},
  title = {{Intégration numérique des équations d'écoulement de barré de Saint-Venant par un schéma implicite de différences finies}},
  journal = {La Houille Blanche},
  volume = {50},
  number = {1},
  pages = {33--39},
  year = {1964},
  doi = {10.1051/lhb/1964002},
  note = {First published online 2010}
}

@article{malekpourkarney2016,
  author = {Malekpour, A. and Karney, B. W.},
  title = {{Spurious Numerical Oscillations in the Preissmann Slot Method: Origin and Suppression}},
  journal = {Journal of Hydraulic Engineering},
  volume = {142},
  number = {3},
  pages = {04015060},
  year = {2016},
  doi = {10.1061/(asce)hy.1943-7900.0001106}
}

@article{bousso2013,
  author = {Bousso, Samba and Daynou, Mathurin and Fuamba, Musandji},
  title = {{Numerical Modeling of Mixed Flows in Storm Water Systems: Critical Review of Literature}},
  journal = {Journal of Hydraulic Engineering},
  volume = {139},
  number = {4},
  pages = {385--396},
  year = {2013},
  doi = {10.1061/(asce)hy.1943-7900.0000680}
}

@article{boldo2013,
  author = {Boldo, Sylvie and Clément, François and Filliâtre, Jean-Christophe and Mayero, Micaela and Melquiond, Guillaume and Weis, Pierre},
  title = {{Wave Equation Numerical Resolution: A Comprehensive Mechanized Proof of a C Program}},
  journal = {Journal of Automated Reasoning},
  volume = {50},
  number = {4},
  pages = {423--456},
  year = {2013},
  doi = {10.1007/s10817-012-9255-4},
  note = {First published online 2012}
}

@incollection{demoura2021lean4,
  author = {de Moura, Leonardo and Ullrich, Sebastian},
  title = {{The Lean 4 Theorem Prover and Programming Language}},
  booktitle = {Automated Deduction -- CADE 28},
  series = {Lecture Notes in Computer Science},
  publisher = {Springer International Publishing},
  pages = {625--635},
  year = {2021},
  doi = {10.1007/978-3-030-79876-5_37}
}

@inproceedings{mathlib2020,
  author = {The mathlib Community},
  title = {{The lean mathematical library}},
  booktitle = {Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs},
  publisher = {ACM},
  pages = {367--381},
  year = {2020},
  doi = {10.1145/3372885.3373824}
}

@article{laniak2013,
  author = {Laniak, Gerard F. and Olchin, Gabriel and Goodall, Jonathan and Voinov, Alexey and Hill, Mary and Glynn, Pierre and Whelan, Gene and Geller, Gary and Quinn, Nigel and Blind, Michiel and Peckham, Scott and Reaney, Sim and Gaber, Noha and Kennedy, Robert and Hughes, Andrew},
  title = {{Integrated environmental modeling: A vision and roadmap for the future}},
  journal = {Environmental Modelling \& Software},
  volume = {39},
  pages = {3--23},
  year = {2013},
  doi = {10.1016/j.envsoft.2012.09.006}
}

@misc{tong2026xinanjiang,
  author = {Tong, Haibin and Hao, Ruonan and Ju, Lei and Xin, Liangliang},
  title = {{Machine-Checked Equivalence and Network Compression for Structure-Preserving Compilation: A Lean 4 Formalization of the Xinanjiang Model}},
  howpublished = {Preprints.org (MDPI AG), posted 2026-12-02},
  year = {2026},
  doi = {10.20944/preprints202612.0183.v1},
  note = {Preprint; not peer reviewed}
}
```

### 6.2 Documentation, software and issue-tracker entries (live-fetched, no DOI)

Each URL below returned HTTP 200 and its content was read on 2026-12-09, except where the `note` says otherwise. None of them has a DOI.

```bibtex
% ---- USACE HEC documentation (fetched and read 2026-12-09; "latest" resolves to 7.0.2) ----
@misc{hecras_techref_pipes,
  author       = {{U.S. Army Corps of Engineers, Hydrologic Engineering Center}},
  title        = {{HEC-RAS} Hydraulic Reference Manual: Modeling Pipe Networks (with Numerical Methods, Computational Mesh and Subgrid Bathymetry, and Pipe Network -- Surface Flow Boundaries)},
  year         = {2026},
  howpublished = {USACE HEC online documentation},
  url          = {https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/latest/modeling-pipe-networks},
  note         = {Accessed 2026-12-09. Child pages read: numerical-methods-pipe-flow, computational-mesh-and-subgrid-bathymetry-pipe-flow, pipe-network-surface-flow-boundaries. No DOI.}
}

@misc{hecras_um_pipes,
  author       = {{U.S. Army Corps of Engineers, Hydrologic Engineering Center}},
  title        = {{HEC-RAS} User's Manual: Pipe Networks},
  year         = {2026},
  howpublished = {USACE HEC online documentation},
  url          = {https://www.hec.usace.army.mil/confluence/rasdocs/rasum/latest/pipe-networks},
  note         = {Accessed 2026-12-09. States pipe networks were released as a beta feature in HEC-RAS 6.6. No DOI.}
}

@misc{hecras_2d_hydro,
  author       = {{U.S. Army Corps of Engineers, Hydrologic Engineering Center}},
  title        = {{HEC-RAS} Hydraulic Reference Manual: 2D Unsteady Flow Hydrodynamics},
  year         = {2026},
  howpublished = {USACE HEC online documentation},
  url          = {https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/latest/theoretical-basis-for-one-dimensional-and-two-dimensional-hydrodynamic-calculations/2d-unsteady-flow-hydrodynamics},
  note         = {Accessed 2026-12-09. Cites Casulli (2008) for the sub-grid bathymetry approach. No DOI.}
}

@misc{hecras_relnotes,
  author       = {{U.S. Army Corps of Engineers, Hydrologic Engineering Center}},
  title        = {{HEC-RAS} Release Notes (Version 7.0.2)},
  year         = {2026},
  howpublished = {USACE HEC online documentation},
  url          = {https://www.hec.usace.army.mil/confluence/rasdocs/rasrn/latest},
  note         = {Accessed 2026-12-09. Page dated 20 Oct 2026; states 7.0.2 is primarily a bug-fix release for 7.0.1. Feature lists for 6.6 and 7.0 were not extractable from the fetched pages. No DOI.}
}

@misc{hecras_2025_beta,
  author       = {{U.S. Army Corps of Engineers, Hydrologic Engineering Center}},
  title        = {{HEC-RAS} 2025 Beta},
  year         = {2026},
  howpublished = {USACE HEC web page},
  url          = {https://www.hec.usace.army.mil/software/hec-ras/2025/},
  note         = {Accessed 2026-12-09. States the Beta phase began April 2026; describes a new explicit solver, and a roadmap listing an initial GPU solver, a 1D/2D hybrid solver and an implicit 2D solver. Roadmap items are plans, not shipped features. No DOI.}
}

% ---- Commercial engine documentation (vendor statements; fetched and read 2026-12-09) ----
@misc{tuflow_products_2026,
  author       = {{BMT} and {TUFLOW}},
  title        = {{TUFLOW} Classic/{HPC} User Manual 2026.0: Section 1.1 {TUFLOW} Products},
  year         = {2026},
  howpublished = {Vendor online manual},
  url          = {https://docs.tuflow.com/classic-hpc/manual/2026.0/TUFLOWProducts-2.html},
  note         = {Accessed 2026-12-09. Vendor-authored. Source of: Classic = 2D semi-implicit solver; HPC = explicit GPU-accelerated solver; vendor speed claims. No DOI.}
}

@misc{tuflow_swmm_2026,
  author       = {{BMT} and {TUFLOW}},
  title        = {{TUFLOW} Classic/{HPC} User Manual 2026.0: Section 6 1D Network Domains -- {EPA SWMM}},
  year         = {2026},
  howpublished = {Vendor online manual},
  url          = {https://docs.tuflow.com/classic-hpc/manual/2026.0/OneD-SWMM-1.html},
  note         = {Accessed 2026-12-09. Only the section headings were extractable (6.2.3 Linking SWMM to TUFLOW 2D and ESTRY; 6.5.2 Embedded SWMM Code in TUFLOW). Coupling scheme details were not read. No DOI.}
}

@misc{icm_2d_conduits_2026,
  author       = {{Autodesk}},
  title        = {{InfoWorks ICM} Help (2026): 2D Conduits},
  year         = {2026},
  howpublished = {Vendor online help},
  url          = {https://help.autodesk.com/cloudhelp/2026/ENU/ICM-Help/files/GUID-246D203E-F18D-4506-8993-9E6F03C4071A.htm},
  note         = {Accessed 2026-12-09. Vendor-authored. Source of: 2D conduits solved in the 2D engine with 1D SWE, first-order explicit Godunov/Roe scheme; contrast with 1D network plus 2D manhole nodes. No DOI.}
}

@misc{mikeplus_relnotes_2027,
  author       = {{DHI}},
  title        = {{MIKE+} Documentation (2027): Release Notes},
  year         = {2026},
  howpublished = {Vendor online documentation},
  url          = {https://docs.mike-plus.dhigroup.com/en/2027/ReleaseNotes/ReleaseNotes/},
  note         = {Accessed 2026-12-09. Vendor-authored. Source of: GPU-accelerated 2D overland requirements (CUDA, compute capability 7.5+); submesh modelling "not supported with couplings to 1D models" in the current version. No DOI.}
}

@misc{pcswmm_features,
  author       = {{Computational Hydraulics International}},
  title        = {{PCSWMM} Features},
  year         = {2026},
  howpublished = {Vendor web page},
  url          = {https://www.pcswmm.com/Features},
  note         = {Accessed 2026-12-09. Vendor-authored. Source of: integrated 1D-2D modelling solved with the SWMM engine; selectable SWMM engines incl. OpenSWMM. No DOI.}
}

% ---- U.S. EPA SWMM documents ----
% `epa_rossman2017` intentionally omitted: the Volume II PDF was never opened (see Section 5); it is not cited anywhere in the package.

@techreport{epa_addendum2022,
  author      = {Rossman, Lewis A. and Simon, Michelle},
  title       = {Addendum to the Storm Water Management Model Reference Manual, Volume {II} -- Hydraulics},
  institution = {U.S. Environmental Protection Agency, Office of Research and Development},
  year        = {2022},
  month       = feb,
  number      = {EPA/600/C-22/016},
  url         = {https://www.epa.gov/system/files/documents/2022-02/swmm5-reference-manual-ii-addendum-20220210mas2wr-1.pdf},
  note        = {PDF fetched 2026-12-09; title page read (authors, report number, February 2022). No DOI.}
}

@techreport{epa_usersmanual52,
  author      = {{U.S. Environmental Protection Agency}},
  title       = {Storm Water Management Model User's Manual, Version 5.2},
  institution = {U.S. Environmental Protection Agency, Office of Research and Development},
  year        = {2022},
  month       = feb,
  number      = {EPA/600/R-22/030},
  url         = {https://www.epa.gov/system/files/documents/2022-04/swmm-users-manual-version-5.2.pdf},
  note        = {PDF fetched 2026-12-09; title page read ("Revised February 2022"). No DOI.}
}

@misc{epa_swmm524_repo,
  author       = {{U.S. Environmental Protection Agency}},
  title        = {Storm Water Management Model ({SWMM}), Version 5.2.4},
  year         = {2023},
  howpublished = {GitHub repository \texttt{USEPA/Stormwater-Management-Model}, tag \texttt{v5.2.4}},
  url          = {https://github.com/USEPA/Stormwater-Management-Model/releases/tag/v5.2.4},
  note         = {GitHub tag commit \texttt{7952ca8} dated 2023-10-10; EPA hosts 5.2.4 installers under a 2023-08 upload path. Repository is archived (read-only). No DOI.}
}

@misc{owa_swmm,
  author       = {{Open Water Analytics and PySWMM Contributors}},
  title        = {{OWA} Storm Water Management Model (\texttt{pyswmm/Stormwater-Management-Model})},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/pyswmm/Stormwater-Management-Model},
  note         = {Not archived; last push 2026-07-15 at time of check. Release tags include \texttt{OWA\_v5.2.4}. Licence field reads NOASSERTION. No DOI.}
}

@misc{swmm5plus_repo,
  author       = {{CIMM-ORG Contributors}},
  title        = {{SWMM5plus}: Prototype Fortran 2008 engine for the {EPA} Storm Water Management Model},
  year         = {2024},
  howpublished = {GitHub repository \texttt{CIMM-ORG/SWMM5plus}},
  url          = {https://github.com/CIMM-ORG/SWMM5plus},
  note         = {Default branch \texttt{development}, last commit \texttt{afd44de9ea} (2024-11-25). Licence field reads NOASSERTION. No DOI.}
}

@misc{openswmm_engine,
  author       = {{HydroCouple Contributors}},
  title        = {{OpenSWMM} Engine (\texttt{HydroCouple/openswmm.engine})},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/HydroCouple/openswmm.engine},
  note         = {README read 2026-12-09. Source of: semi-implicit node continuity (default); explicit local-inertial 2D solver with mass-conservative 1D-2D exchange; Kokkos GPU plugin backends; legacy solver preserved in \texttt{src/legacy/}. README states an MIT badge while the GitHub licence field reads NOASSERTION. These are README claims, not independently benchmarked. No DOI.}
}

@misc{openswmm_commit_5b2b673,
  author       = {{HydroCouple Contributors}},
  title        = {Give regulators a fixed point under semi-implicit node continuity},
  year         = {2026},
  howpublished = {Commit \texttt{5b2b673e72} to \texttt{HydroCouple/openswmm.engine}},
  url          = {https://github.com/HydroCouple/openswmm.engine/commit/5b2b673e7232f47644a1d190c02e5ce09a2dcd25},
  note         = {Commit dated 2026-11-19 (GitHub API). No DOI.}
}

% ---- Lean 4 / FloodLean / this-work repositories and trackers ----
@misc{dickinson2026swmmxsect,
  author       = {Dickinson, Robert E.},
  title        = {{SwmmXsect}: {EPA SWMM} 5.2.4 cross-section geometry checked in {Lean} 4},
  year         = {2026},
  howpublished = {GitHub repository \texttt{dickinsonre/swmm5-xsect-lean}},
  url          = {https://github.com/dickinsonre/swmm5-xsect-lean},
  note         = {Created 2026-11-25; README states 78 kernel-checked theorems and 3 engine defects reproduced in the compiled 5.2.4 engine; read at commit \texttt{3d7bfa8483}. No DOI.}
}

@misc{floodlean_repo,
  author       = {Katzenmeyer, William M.},
  title        = {{FloodLean}: Engine-agnostic {Lean} 4 formal verification framework for computational hydraulics and hydrology},
  year         = {2026},
  howpublished = {GitHub repository \texttt{gpt-cmdr/floodlean}},
  url          = {https://github.com/gpt-cmdr/floodlean},
  note         = {Public; MIT + DCO (docs CC-BY-4.0). Read at \texttt{main} commit \texttt{ac484c85de} (2026-12-09). \texttt{domains/swmm}: 29 theorems (T12: 13, T13: 16). \texttt{domains/hecras}: stub. \texttt{domains/benchmark1d2d}: pilot. No DOI.}
}

@misc{fastunsteady_repo,
  author       = {Katzenmeyer, William M.},
  title        = {\texttt{ras-commander-fast-unsteady}: experimental Rust unsteady-flow engine for {HEC-RAS} 7.0.2 plans},
  year         = {2026},
  howpublished = {GitHub repository \texttt{gpt-cmdr/ras-commander-fast-unsteady}},
  url          = {https://github.com/gpt-cmdr/ras-commander-fast-unsteady},
  note         = {Public; MIT; status experimental (0.1.1-exp), not for regulatory use. README and \texttt{docs/known-gaps.md} read at \texttt{main} commit \texttt{30b0549bcb}. No DOI.}
}

@misc{floodlean_pr3,
  author       = {{gpt-cmdr}},
  title        = {docs(paper): Pre-submission review draft -- {SWMM} 5.2.4 side-orifice crown transition (T12) ({Pull Request} \#3)},
  year         = {2026},
  howpublished = {GitHub pull request, \texttt{gpt-cmdr/floodlean}},
  url          = {https://github.com/gpt-cmdr/floodlean/pull/3},
  note         = {Open, unmerged at time of check (2026-12-09). Pull request, not an issue. No DOI.}
}

@misc{floodlean_pr4,
  author       = {{gpt-cmdr}},
  title        = {docs(paper): Pre-submission review draft -- {SWMM} 5.2.4 {Preissmann}-slot variable-step bypass (T13) ({Pull Request} \#4)},
  year         = {2026},
  howpublished = {GitHub pull request, \texttt{gpt-cmdr/floodlean}},
  url          = {https://github.com/gpt-cmdr/floodlean/pull/4},
  note         = {Open, unmerged at time of check (2026-12-09). Pull request, not an issue. No DOI.}
}

@misc{openswmm_pr244,
  author       = {{gpt-cmdr}},
  title        = {Fix submerged side-orifice crown-transition discontinuity ({USEPA}\#248) via 0.25*D\_eff linear blend ({Pull Request} \#244)},
  year         = {2026},
  howpublished = {GitHub pull request, \texttt{HydroCouple/openswmm.engine}},
  url          = {https://github.com/HydroCouple/openswmm.engine/pull/244},
  note         = {Open, unmerged at time of check (2026-12-09). No DOI.}
}

@misc{openswmm_pr245,
  author       = {{gpt-cmdr}},
  title        = {fix(hydraulics): add {SLOT} + {VARIABLE\_STEP} surcharged pressure-step limiter (legacy {C} and v6 {C++}) ({Pull Request} \#245)},
  year         = {2026},
  howpublished = {GitHub pull request, \texttt{HydroCouple/openswmm.engine}},
  url          = {https://github.com/HydroCouple/openswmm.engine/pull/245},
  note         = {Open, unmerged at time of check (2026-12-09). No DOI.}
}

@misc{openswmm_issue248,
  author       = {{gpt-cmdr}},
  title        = {Follow-up to \#244: Surcharged-weir scope, pre-existing {SEMI\_IMPLICIT} small-opening notes, and companion Technical Note / {Lean} 4 proof for review (Issue \#248)},
  year         = {2026},
  howpublished = {GitHub issue, \texttt{HydroCouple/openswmm.engine}},
  url          = {https://github.com/HydroCouple/openswmm.engine/issues/248},
  note         = {Open at time of check (2026-12-09). No DOI.}
}

@misc{openswmm_issue249,
  author       = {{gpt-cmdr}},
  title        = {Follow-up to \#245: Pre-existing {SLOT} t=0 storage accounting (cf.\ \#225), {SLOT SEMI\_IMPLICIT} 60 s \& {EXPLICIT TPA} notes, surcharged weir/culvert switching, and companion Paper 3 / {Lean} 4 proof for review (Issue \#249)},
  year         = {2026},
  howpublished = {GitHub issue, \texttt{HydroCouple/openswmm.engine}},
  url          = {https://github.com/HydroCouple/openswmm.engine/issues/249},
  note         = {Open at time of check (2026-12-09). No DOI.}
}

@misc{usepa_issue247,
  author       = {{gpt-cmdr}},
  title        = {[BUG] {SLOT} with {VARIABLE\_STEP}: surcharged conduits and nodes do not limit the step, so the dynamic-wave iteration is run past its convergence limit (Issue \#247)},
  year         = {2026},
  howpublished = {GitHub issue, \texttt{USEPA/Stormwater-Management-Model}},
  url          = {https://github.com/USEPA/Stormwater-Management-Model/issues/247},
  note         = {Filed 2026-12-08; repository archived (read-only) at time of check. No DOI.}
}

@misc{usepa_issue248,
  author       = {{gpt-cmdr}},
  title        = {[BUG] Submerged side orifice: discharge decreases as upstream head rises past the crown (Issue \#248)},
  year         = {2026},
  howpublished = {GitHub issue, \texttt{USEPA/Stormwater-Management-Model}},
  url          = {https://github.com/USEPA/Stormwater-Management-Model/issues/248},
  note         = {Filed 2026-12-08; repository archived (read-only) at time of check. No DOI.}
}
```

---

## 7. Verification log

| Check | Result |
|---|---|
| Crossref DOI lookups | 44 of 44 resolved. Title, first author, journal, year, volume and pages matched. |
| Crossref metadata discrepancies against the sibling working bibliographies | Hodges et al. (2024): JEE issue 10, not 2. Rossman et al. (2004): Crossref lists affiliations as extra authors, but the seven personal authors are confirmed. |
| Preprint DOI `10.20944/preprints202612.0183.v1` | Resolves via doi.org (HTTP 200) to `preprints.org/manuscript/202612.0183`. |
| `10.1061/joeedu.eeeng-7680` via doi.org | HTTP 403 (publisher blocks bots). Crossref record confirmed. |
| GitHub objects | Every cited repo, PR, issue and release-tag URL returned HTTP 200. PR and issue types and states were confirmed through the API. The one exception, `github.com/Benchmark1D2D`, returned 404 and is not cited. |
| arXiv searches for Lean/Coq plus shallow water, hydrology or semi-implicit drainage | Nothing relevant found. This is a negative search result, not proof of absence. |

*End of file.*
