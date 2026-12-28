# L2 boundary probes against fast-unsteady v0.6.0

These records answer the ten rows of the [abstraction ledger](../../FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean). They say where the inputs of the L1 theorems match one pinned engine, where they do not, and what was not run. They are not an engine parity claim, and the theorems remain statements about exact numbers.

**The acceptance hypotheses do not come for free.** Where every cell stays wet, the returned steps balance to rounding with the default solver. Where cells dry, water is made: up to 1,200 ft³ in one step under a forced withdrawal, and 10,540 ft³ over one run of the released program with θ = 0.6, which moved 2.6 million ft³ through its boundary. [Four mechanisms](#where-the-water-comes-from) make it.

## What ran

| | |
| :--- | :--- |
| Engine | [fast-unsteady v0.6.0](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/releases/tag/v0.6.0), commit `137af53e720ffa07bf11a5ff37ed805b07d23d46` |
| Library runs | The engine's crates built from source at that commit, driven through the public `DiffusionWave::step` with a recording solver. 20 cases: 582 accepted steps, 576 of them solved, with 891 recorded linear systems. Two more steps, with 62 systems, were refused by the engine. |
| Released program | The published Windows archive, SHA-256 `8de720ea…34374a`; `fast-unsteady.exe`, SHA-256 `ff3847e6…e11cbe`. 28 runs of 7 plans with its own per-step water balance. |
| Models | Small channels made from the engine's public test fixture (20 to 720 cells), with volume tables set by the probe. No project model. |
| Judging | [`analyze.py`](../../probes/fast_unsteady_v060/analyze.py) reads every double exactly and recomputes each balance in rational arithmetic. |

Full hashes are in [`provenance.json`](provenance.json). The numbers below come from [`analysis.json`](analysis.json) (library) and [`release.json`](release.json) (released program). Two runs of the library probe gave the same bytes in every file; [`RAW_SHA256SUMS.txt`](RAW_SHA256SUMS.txt) lists them. The default solver's balance files of the released program are in [`release_runs`](release_runs).

## Source mapping and results

Source lines are at the pinned commit, below `crates/`. `2d` stands for `fast-unsteady-2d/src`.

| Ledger row | Engine source | Result |
| :--- | :--- | :--- |
| 1. `FvStep.flux`: one number per face | `2d/dw.rs:1009-1020` adds and subtracts one volume; `:2071` reports one discharge | **Holds in the balance.** All 891 right sides equal the balance with one flow per face to 1.4e-7 ft³. **The reported discharge can differ from the one the balance used** at interior faces: by up to 31 cfs beside a cell raised to its bed, and by up to 236 cfs at θ = 0.6, where the report uses the end stage only. Boundary discharges agree to 5e-13 cfs. |
| 2. `FvStep.vol`: table lookup and stage clamp | `2d/htab.rs:360,440` (no volume at and below the first knot, linear between knots, surface area above); `2d/dw.rs:1859-1866`, called at `:1875` and `:1899`, raises stages to the bed | **Holds when the first knot is at the bed:** no volume changes in 200 table samples or in the 109 cells raised during steps. **Fails when the first knot lies below the bed:** with a 0.25 ft gap the clamp added up to 375 ft³ to a cell. The clamp does change stages, by up to 0.85 ft. |
| 3. `t`, `q0`, `d`: symmetric matrix, signs | `2d/dw.rs:1009-1020` (one stored entry per face), `:1212-1219` (diagonal) | **Holds.** Only the upper triangle is stored. None of 24,948 off-diagonal entries is positive; each equals −θΔtK to 4.1e-10. Every diagonal exceeds its row's face weights by the storage slope plus the boundary weight, to 1.1e-9, **except where that sum is zero:** the engine then writes the cell's surface area (1,158 rows of the accepted steps, 610 of a refused one). |
| 3b. `d` equal to zero (MC.2c, MC.2d) | the same lines | **As the theorems say.** With no storage slope in up to half the cells, all of them joined by wet faces to a cell that has one, all 13 matrices were positive definite by exact elimination and every step balanced. With none anywhere and closed ends the solver stopped at a zero pivot. **Isolated dry cells rely on the substitute diagonal:** rain of 5 cfs on such a cell was solved, in up to 36 solves; 0.5 cfs was refused as not converged after 61, because each solve lifts the stage by the rain over the full surface while the table holds no volume. |
| 4. `AcceptedL2`, `AcceptedCellwise`, `InexactLinearSolve` | `2d/dw.rs:1253-1257` (which cells count), `:1427-1478` (exit), `:1722` (a first correction inside tolerance ends the inner loop untested), `:895` and `:2004` (a dry step is not solved) | **Holds for the cells the engine tests.** At the stage the last solve left, all 576 solved steps meet the 1e-3 ft tolerance on those cells: to 3.6e-7 ft by default, to 6.4e-4 ft with the strict test. **At the returned stage 25 steps do not** (up to 1.1 ft): raising a drained cell to its bed changes the flows of its neighbours. **A step that starts dry and unfed is not solved at all.** It reports zero iterations and zero residual, also when a boundary withdraws: of six such steps, three took 1,200 ft³ each from an empty mesh. |
| 5. `dt`, `bdry`, `src`, `g`, `p`, `S` | `2d/dw.rs:1021-1046,1149-1162` (stage faces: `p = θK`, `g = (1−θ)Kη_old − Kz`), `2d/forcing.rs:763,1334` | **Holds** in the solver for inflow, withdrawal, sources of both signs, and stage faces flowing both ways. **The program's booked volume is another number for θ < 1:** a normal-depth face books θQₙ + (1−θ)Qₙ₋₁ while the solve takes Qₙ. The gap reached 7,383 ft³ in one step and summed to −1.3e-10 ft³ over the run, which starts and ends with a dry outlet. |
| 6. `AcceptedRun`: linked states, restart, step changes | `2d/dw.rs:809,1073` | **Holds where cells stay wet or dry.** Every step started from the stored state. A new engine object given that state in memory returned the same bits in all 582 steps; restart files were not used. Steps from 0.5 to 128 s kept the defect below 5e-8 ft³. Over 300 steps and 8.76 million ft³ moved, the drift was −2.9e-5 ft³. |
| 7. `P`: one fixed invertible linear map | `fast-unsteady-linalg/src/jacobi.rs:563`, `amg.rs:2571` | **Holds for Jacobi:** its first iterate is a multiple of D⁻¹b to 4e-16, with every diagonal positive. **Does not hold for multigrid:** with five levels P(u+v) leaves the span of Pu and Pv by 4.0e-9 (2e-16 with two levels, where the K-cycle does not run). MC.2e does not cover the `amg` solver. Both repeat bit for bit. The probe sets its own options; the engine's diffusion-wave constructor (`amg.rs:3099`) runs the same cycle with one more stopping rule. |
| 8. `W`, `a`, `τ`: no dry-cell exemption | `2d/dw.rs:26,1213` (weight = larger of the storage slope and a tenth of the surface), `:2208` (tests stage > bed), `:2335` (strict test: every cell); `2d/geometry.rs:246-253` | **The exemption exists and matters.** In the 576 solved steps, 101 of 3,012 untested cell-steps held a residual above 1e-6 ft³ before the clamp, and 108 after it. MC.3b with that remainder held at all 576 solved stages, and at the 551 returned ones that pass the test. The six steps without a solve (row 4) test no cell. A cell 20 ft above its neighbours stayed dry through 24 steps with no volume and no residual. A zero reference area cannot occur: the reader refuses the cell. |
| 9. `StageShiftValid`: equal-volume inversion | `fast-unsteady-swe-mode2/src/kernels.rs:43` | **Holds with the largest table slope as `a`** in all samples. **Fails with the cell's surface area as `a`** in 24 samples of a table with a steeper segment. On a flat segment the inverse is not unique: it returned a stage 2 ft away. Diffusion wave does not invert the table; this kernel belongs to another scheme. |
| 10. `quantVol`: clustered tables | none: v0.6.0 has no table clustering | **A clustering made by the probe**, not an engine result. Errors ran from −10.5% to +13.3% with a mean of +0.4% (shallow, 268 samples) and +0.5% (deep, 479). MC.4d held while each cell's error stayed constant. In the deep run it varied by up to 12 points with stage, and **2 of 24 steps went past the one-factor bound**, as the ledger's exclusion says they may. |

## Krylov residual against mass

The same 12 wet steps with the engine's Jacobi conjugate gradients at three tolerances. Each step took two solves. The stored residual uses the change of stage as stored: adding a small correction to a stage near 100 ft rounds it.

| Relative tolerance | Largest solver residual, ℓ² (ft³) | Largest stored residual, ℓ² (ft³) | Largest defect of a returned step (ft³) | Net drift, 480,820 ft³ moved |
| ---: | ---: | ---: | ---: | ---: |
| 1e-2 | 10.4 | 10.4 | 5.8e-3 | −6.9e-3 |
| 1e-5 | 1.9e-4 | 1.9e-4 | 1.9e-7 | −8.9e-8 |
| 1e-12 | 1.9e-9 | 7.5e-8 | 1.5e-7 | −4.7e-8 |

A loose linear solve shows up as lost or made water; from 1e-5 on, rounding decides. MC.3d is an exact statement. Of 891 solves, 155 went past its bound by at most 1.1e-7 ft³, and none once the measured rounding of the right side and matrix was added.

## Where the water comes from

[`analysis.json`](analysis.json) splits the water made in each library run (`made_by_ft3`):

- **Cells the test skips.** A cell that drains below its bed drops out of the test and keeps its residual. In runs that solve their steps, have the first knot at the bed and use the default test, this is all of the water that drying makes.
- **The tolerance itself.** The strict test counts those cells, and 9.0 ft³ still appeared, all of it in tested cells. Below the bed the volume is constant while the matrix keeps the slope of the first segment, so the solves close in slowly and stop just inside 1e-3 ft.
- **The clamp.** With the first knot below the bed, raising stages made 5,923 of the 9,073 ft³. The skipped cells made the other 3,150.
- **Steps not solved.** A dry mesh with a withdrawal is returned unchanged (row 4). That made all 3,600 ft³ of the run that starts dry.

| Run | Moved (ft³) | Made (ft³) | Most in one step (ft³) |
| :--- | ---: | ---: | ---: |
| Library, wetting and drying, θ = 1 | 48,341 | 49 | 28 |
| Same with the opt-in strict test | 48,301 | 9.0 | 4.2 |
| Same with θ = 0.6 | 48,363 | 71 | 30 |
| Same with one cell on high ground | 48,229 | 52 | 29 |
| Library, withdrawal from a drained bed | 12,237 | 8,417 | 1,200 |
| Same with the first knot below the bed | 12,696 | 9,073 | 1,200 |
| Library, withdrawal from a mesh that starts dry | 3,600 | 3,600 | 1,200 |
| Library, rain on an isolated cell without storage slope | 900 | 9.6 | 3.8 |
| Library, tables scaled per cell | 48,330 | 64 | 32 |
| Library, tables clustered | 48,313 | 61 | 29 |
| Library, tables clustered, deep water | 1,012,755 | 1.3 | 1.3 |
| Program, `prism_wave` | 2,548,152 | 9e-10 | 6e-9 |
| Program, `subgrid_wave` | 2,607,399 | 66 | 30 |
| Program, `subgrid_courant` | 2,610,176 | 66 | 30 |
| Program, `subgrid_wide` | 11,541,440 | 594 | 186 |
| Program, `subgrid_withdrawal` | 2,054,159 | 42 | 28 |
| Program, `subgrid_theta_06` | 2,617,728 | 10,540 | 1,074 |
| Program, `knot_below_bed` | 2,604,051 | −4e-8 | 8e-9 |

"Moved" is boundary inflow plus outflow, sources included. For the program, inflow is its hydrograph and outflow is what the balance file books besides. The θ = 0.6 row leaves out the booking difference of row 5. The program does not report which cells it raised, so its rows are not split by mechanism.

The library withdrawal is a prescribed flux that the public step takes without limit. The program limits hydrograph withdrawals, so the two are not comparable. A normal-depth face takes its flow from the stage at the start of the step (`2d/forcing.rs:763`) with no such limit. The program rows are its default solver; the other two solvers gave the same figures to the digits shown, except where only rounding is left.

The strict test is experimental in this release. The program refused 5 of 7 plans with it, saying the volume balance did not converge, and wrote no output. Those plans allow 20 iterations and the library runs 60; the strict library run took up to 17 solves in a step.

## Not tested

- Interior structures, breach-lowered beds, infiltration, rain in the released program, face hydraulics that change within a step, threads above one, and the GPU solvers.
- Restart files, checkpoints, warm-up steps, and the step-size ladder on restart.
- Opt-in ways to end or skip a solve: the native iteration cap, the outer-iteration skip, the dual gate, the local bracket solves, the empty-grid exit, and the 32-bit multigrid cycle. Also Jacobi's fallback to the direct solver.
- The local solves on part of the mesh with prepared face weights (`2d/dw.rs:1508`). The public step never takes them; the released program may.
- The solver's wet-region systems. The recorder makes the engine solve the whole mesh; the same steps without it gave the same bits in all cases with the direct solver, but were not checked for whether a wet region was used.
- The rebuilding of volume tables with repeated elevations when a file is read (`2d/htab.rs:390`).
- The volume accounting in the program's result file. It leaves hydrograph withdrawals out unless asked (`2d/forcing.rs:1347`); the balance file used here counts them.
- SWE-ELM and the finite-volume schemes, except the one inverse kernel of row 9.
- Large or real terrain models, and platforms other than Windows on x86-64.
- Agreement with HEC-RAS, accuracy of any stage or flow, and rounding bounds. These are measurements on named runs, not bounds.

## Run it again

```bash
git clone --branch v0.6.0 https://github.com/gpt-cmdr/ras-commander-fast-unsteady engine
cd domains/mass_conservation_krylov/probes/fast_unsteady_v060
FU_SRC=/path/to/engine cargo build --release --locked   # an absolute path
./target/release/mass-conservation-l2-probe out
python analyze.py out analysis.json
python run_release.py /path/to/fast-unsteady out release.json
```

The build stops if `FU_SRC` is not a clean checkout of the pinned commit. Another compiler or platform may change the last digits, and with them the hashes. The probe program's own hash depends on the build folder; its output does not.
