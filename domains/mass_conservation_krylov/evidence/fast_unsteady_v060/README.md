# L2 boundary probes against fast-unsteady v0.6.0

These records answer the ten rows of the [abstraction ledger](../../FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean). They say where the inputs of the L1 theorems match one pinned engine, where they do not, and what was not run. They are not an engine parity claim, and the theorems remain statements about exact numbers.

**The acceptance hypotheses do not come for free.** Where every cell stays wet, the returned steps balance to rounding with the default solver. Where cells dry, the engine's volume test skips them and water is made: up to 1,200 ft³ in one step under a forced withdrawal, and 10,540 ft³ over one run of the released program with θ = 0.6.

## What ran

| | |
| :--- | :--- |
| Engine | [fast-unsteady v0.6.0](https://github.com/gpt-cmdr/ras-commander-fast-unsteady/releases/tag/v0.6.0), commit `137af53e720ffa07bf11a5ff37ed805b07d23d46` |
| Library runs | The engine's crates built from source at that commit, driven through the public `DiffusionWave::step` with a recording solver. 14 cases, 540 steps, 660 recorded linear systems. |
| Released program | The published Windows archive, SHA-256 `8de720ea…34374a`; `fast-unsteady.exe`, SHA-256 `ff3847e6…e11cbe`. 28 runs of 7 plans with its own per-step water balance. |
| Models | Small channels made from the engine's public test fixture (20 to 720 cells), with volume tables set by the probe. No project model. |
| Judging | [`analyze.py`](../../probes/fast_unsteady_v060/analyze.py) reads every double exactly and recomputes each balance in rational arithmetic. |

Full hashes are in [`provenance.json`](provenance.json). The numbers below come from [`analysis.json`](analysis.json) (library) and [`release.json`](release.json) (released program). Two runs of the library probe gave the same bytes in every file; [`RAW_SHA256SUMS.txt`](RAW_SHA256SUMS.txt) lists them.

## Source mapping and results

Source lines are at the pinned commit, below `crates/`. `2d` stands for `fast-unsteady-2d/src`.

| Ledger row | Engine source | Result |
| :--- | :--- | :--- |
| 1. `FvStep.flux`: one number per face | `2d/dw.rs:1009-1023` adds and subtracts one volume; `:2071` reports one discharge | **Holds in the balance.** All 660 right sides equal the balance with one flow per face to 1.4e-7 ft³. **The reported discharge can differ from the one the balance used** at interior faces: by up to 31 cfs beside a cell raised to its bed, and by up to 236 cfs at θ = 0.6, where the report uses the end stage only. Boundary discharges agree to 5e-13 cfs. |
| 2. `FvStep.vol`: table lookup and stage clamp | `2d/htab.rs:360,440` (zero at and below the first knot, linear between knots, surface area above); `2d/dw.rs:1846-1867` raises stages to the bed | **Holds when the first knot is at the bed:** no volume changes in 200 table samples or in the 89 cells raised during steps. **Fails when the first knot lies below the bed:** with a 0.25 ft gap the clamp added up to 375 ft³ to a cell. The clamp does change stages, by up to 0.85 ft. |
| 3. `t`, `q0`, `d`: symmetric matrix, signs | `2d/dw.rs:1009-1023` (one stored entry per face), `:1213` (diagonal) | **Holds.** Only the upper triangle is stored. None of 18,480 off-diagonal entries is positive; each equals −θΔtK to 4.1e-10. Every diagonal exceeds its row's face weights by the storage slope plus the boundary weight, to 1.1e-9. The smallest storage slope was 909 ft². |
| 4. `AcceptedL2`, `AcceptedCellwise`, `InexactLinearSolve` | `2d/dw.rs:1253-1340` (test and exit), `:1722` (a first correction inside tolerance ends the inner loop untested) | **Holds for the cells the engine tests.** At the stage the last solve left, all 540 steps meet the 1e-3 ft tolerance on cells above their beds (largest 3.6e-7 ft). **At the returned stage 18 steps do not** (up to 1.1 ft): raising a drained cell to its bed changes the flows of its neighbours. A residual formed from returned stages is then not the one the engine accepted. |
| 5. `dt`, `bdry`, `src`, `g`, `p` | `2d/dw.rs:1026-1050,1140-1160` (stage faces: `p = K`, `g = −K z`), `2d/forcing.rs:763,1334` | **Holds** in the solver for inflow, withdrawal, sources of both signs, and stage faces flowing both ways. **The program's booked volume is another number for θ < 1:** a normal-depth face books θQₙ + (1−θ)Qₙ₋₁ while the solve takes Qₙ. The gap reached 7,383 ft³ in one step and summed to −0.0002 ft³ over the run. |
| 6. `AcceptedRun`: linked states, restart, step changes | `2d/dw.rs:809,1073` | **Holds where cells stay wet or dry.** Every step started from the stored state; a new engine started from that state returned the same bits in all 540 steps. Steps from 0.5 to 128 s kept the defect below 5e-8 ft³. Over 300 steps and 8.76 million ft³ moved, the drift was 2.9e-5 ft³. |
| 7. `P`: one fixed invertible linear map | `fast-unsteady-linalg/src/jacobi.rs`, `amg.rs:2571` | **Holds for Jacobi:** its first iterate is a multiple of D⁻¹b to 4e-16, with every diagonal positive. **Does not hold for multigrid:** with five levels P(u+v) leaves the span of Pu and Pv by 4.0e-9 (2e-16 with two levels, where the K-cycle does not run). MC.2e does not cover the `amg` solver. Both repeat bit for bit. |
| 8. `W`, `a`, `τ`: no dry-cell exemption | `2d/dw.rs:26,1213` (weight = larger of the storage slope and a tenth of the surface), `:2181` (tests stage > bed); `2d/geometry.rs:246-253` | **The exemption exists and matters.** 103 of 2,855 untested cell-steps kept a residual, and those carry the whole defect. MC.3b with that remainder held in all 540 steps. A zero reference area cannot occur: the reader refuses the cell. |
| 9. `StageShiftValid`: equal-volume inversion | `fast-unsteady-swe-mode2/src/kernels.rs:43` | **Holds with the largest table slope as `a`** in all samples. **Fails with the cell's surface area as `a`** in 24 samples of a table with a steeper segment. On a flat segment the inverse is not unique: it returned a stage 2 ft away. Diffusion wave does not invert the table; this kernel belongs to another scheme. |
| 10. `quantVol`: clustered tables | none: v0.6.0 has no table clustering | **A clustering made by the probe**, not an engine result. Errors ran from −10.5% to +13.3% with a mean of +0.4% (shallow, 268 samples) and +0.5% (deep, 479). MC.4d held while each cell's error stayed constant. In the deep run it varied by up to 12 points with stage, and **2 of 24 steps passed the one-factor bound**, as the ledger's exclusion says they may. |

## Krylov residual against mass

The same 12 wet steps with the engine's Jacobi conjugate gradients at three tolerances. Each step took two solves.

| Relative tolerance | Largest linear residual, ℓ² (ft³) | Largest defect of a returned step (ft³) | Net drift, 480,820 ft³ moved |
| ---: | ---: | ---: | ---: |
| 1e-2 | 10.4 | 5.8e-3 | −6.9e-3 |
| 1e-5 | 1.9e-4 | 1.9e-7 | −8.9e-8 |
| 1e-12 | 7.5e-8 | 1.5e-7 | −4.7e-8 |

A loose linear solve shows up as lost or made water; from 1e-5 on, rounding decides. MC.3d is an exact statement. Of 660 solves, 140 passed its bound by at most 1.1e-7 ft³, and none once the measured rounding of the right side and matrix was added.

## Mass where cells dry

| Run | Moved (ft³) | Made (ft³) | Largest step (ft³) |
| :--- | ---: | ---: | ---: |
| Library, wetting and drying, θ = 1 | 48,340 | 49 | 28 |
| Same with the opt-in strict test | 48,301 | 9.0 | 4.2 |
| Same with θ = 0.6 | 48,363 | 71 | 30 |
| Library, withdrawal from a dry bed | 12,237 | 8,417 | 1,200 |
| Same with the first knot below the bed | 12,696 | 9,073 | 1,200 |
| Library, tables scaled per cell | 48,330 | 64 | 32 |
| Library, tables clustered | 48,313 | 61 | 29 |
| Library, tables clustered, deep water | 1,012,755 | 1.3 | 1.3 |
| Program, `prism_wave` (no drying error) | 386,900 | 1e-9 | 6e-9 |
| Program, `subgrid_wave` | 250,200 | 66 | 30 |
| Program, `subgrid_courant` | 249,991 | 66 | 30 |
| Program, `subgrid_wide` | 4,841,000 | 594 | 186 |
| Program, `subgrid_withdrawal` | 182,700 | 42 | 28 |
| Program, `subgrid_theta_06` | 276,300 | 10,540 | 1,074 |
| Program, `knot_below_bed` (no cell was raised) | 158,500 | −4e-8 | 8e-9 |

"Moved" is boundary inflow plus outflow, sources included. The library withdrawal is a prescribed flux that the public step takes without limit. The program limits hydrograph withdrawals, so the two are not comparable. A normal-depth face takes its flow from the stage at the start of the step (`2d/forcing.rs:763`) with no such limit. The program rows are its default solver; the other two solvers gave the same figures to the digits shown, except where only rounding is left.

The strict test is experimental in this release. The program refused 5 of 7 plans with it, saying the volume balance did not converge, and wrote no output.

## Not tested

- Interior structures, breach-lowered beds, rain, infiltration, face hydraulics that change within a step, local grids, threads above one, and the GPU solvers.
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

The build stops if `FU_SRC` is not a clean checkout of the pinned commit. Another compiler or platform may change the last digits, and with them the hashes.
