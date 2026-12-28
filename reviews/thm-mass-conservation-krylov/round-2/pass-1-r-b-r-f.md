# Adversarial Referee Audit — Lanes R-B & R-F (`mass_conservation_krylov` L2 Boundary Probes)

- **Reviewed commit**: `e050995a0aceaede824c0fb161ba70e416c6e3ff` (`feat/domain-mass-conservation-krylov`, base `origin/main`)
- **Pinned engine**: `ras-commander-fast-unsteady` tag `v0.6.0`, commit `137af53e720ffa07bf11a5ff37ed805b07d23d46`
- **Reviewer**: Independent adversarial referee, Google Gemini (High), fresh context
- **Lanes & Verdicts**:
  - **Lane R-B (Wet/dry & positivity)**: **`REVISE`** (Controls: `C2 = FLAGGED`, `C3 = FLAGGED`; 1 Blocker, 1 Major)
  - **Lane R-F (Evidence & numbers)**: **`REVISE`** (2 Blockers, 2 Majors, 1 Minor)

---

## 1. Reproducibility, Build & Provenance Verification

All build, run, and hash checks succeeded with zero discrepancies against committed receipts:

1. **Probe rebuild & execution**: Built `domains/mass_conservation_krylov/probes/fast_unsteady_v060` with `cargo build --release --locked` (`rustc 1.99.1 (58cf8f9c3 2026-10-13)`) against the clean `v0.6.0` engine checkout. Running the rebuilt probe produced **62/62 raw files byte-identical** to `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/RAW_SHA256SUMS.txt` (0 mismatches). (The compiled Windows PE binary hash differs from `provenance.json` only because `build.rs:22` embeds the absolute `FU_SRC` path via `#[path = ...]`; all probe output bytes are identical.)
2. **Receipt reproduction**:
   - Running `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py` on the newly produced raw output yielded `analysis.json` **byte-identical** to the committed receipt (`37cf8faccf8fd9fb2ce44309a778bdef67f4d192de17470dd5ba8b196f952ed8`).
   - Running `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py` with the released `fast-unsteady.exe` yielded `release.json` **byte-identical** to the committed receipt (`64915a6d45e6d02089928f16842a41b793bdcf2aa6c7bb2d3abf73049212deb2`).
3. **Provenance & GitHub release hashes**:
   - `fast-unsteady-0.6.0-x86_64-pc-windows-msvc.zip`: `8de720eaa01c3d973765fc8837e3f4388e3217f4a5dd1cb0777dbe182f34374a` — matches `provenance.json`, the local `.sha256` sidecar, and the live GitHub release API digest and `.sha256` asset for tag `v0.6.0`.
   - `fast-unsteady.exe`: `ff3847e608aeaaf59752a5695ceb8aa91b9f40f940b8c307373b2a2e30b11cbe` — matches `provenance.json` and `release.json`.
   - All 11 probe source files match `provenance.json:probe.sources_sha256` under LF normalization (matching `record.py:21-22`).
   - All 3 receipt hashes in `provenance.json:receipts_sha256` and all 7 spec hashes in `domains/mass_conservation_krylov/spec/SHA256SUMS.txt` match.
4. **Recorder non-interference check**: In `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/trace.rs:21-51`, `Recorder::name()` returns `"l2-probe-recorder"`, which causes `variable_pattern_solver` (`crates/fast-unsteady-2d/src/dw_partial.rs:1156`) to return `None` and disables `ActiveDomain` wet-region submatrix solving (`crates/fast-unsteady-2d/src/dw_active.rs:256`). On the 20-cell grids `ActiveDomain` never triggers (5-hop BFS exceeds the 30% limit of 13 cells), while on `long_run` (240 physical cells, 76 ghosts, limit 94 cells) `ActiveDomain` is eligible on the early wetting steps (5 steps have `0 < wet <= 94`, with steps 2–3 within the 5-hop limit). Crucially, `backend_parity.json` verifies `plain_faer_bit_equal == steps` (`0.0` max stage difference) across all 11 non-Krylov cases including all 300 steps of `long_run`, confirming `Recorder` did not alter the computed stages.

---

## 2. Findings Ledger

### `RBF-01` — `BLOCKER` (Lane R-F): Released-program `"Moved (ft³)"` column is mislabelled and understates boundary inflow + outflow by 6.6× to 16.4×

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py:92-93`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/release.json` (all 7 plans)
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:54-71`
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:194`
- **Detail**: `evidence/fast_unsteady_v060/README.md:70` defines `"Moved" is boundary inflow plus outflow, sources included.` The 8 library rows compute this faithfully (`analyze.py:194`: `sum(dt * |Q_bdry|) + sum(dt * |S|)`). In the very same table, however, the 7 released-program rows sum `water_moved_in_ft3 + water_moved_out_ft3` from `run_release.py:92-93`:
  ```python
  "water_moved_in_ft3": float(sum(x for x in entered if x > 0)),
  "water_moved_out_ft3": float(-sum(x for x in entered if x < 0)),
  ```
  where `entered` is `net_in_ft3 = inflow_step - outflow_step` (`crates/fast-unsteady-2d/src/volume_balance.rs:23,133`). Simultaneous upstream inflow and downstream outflow cancel inside `net_in_ft3`, so `water_moved_in_ft3` equals peak net storage accumulation (e.g. `229,895.37 ft³` for `prism_wave`, identical to `largest_storage_ft3 = 229,895.37 ft³`) and `water_moved_out_ft3` equals subsequent net storage drainage (`157,031.36 ft³`). Recomputing true boundary inflow + outflow for the `channel::wave(400.0)` plans (240 × 30 s steps; true cumulative inflow = `1,310,508.2 ft³`):
  - `prism_wave`: true `2,548,152 ft³` (`1,310,508` in + `1,237,644` out) vs reported `386,900 ft³` (**6.59×** too low).
  - `subgrid_wave`: true `2,607,399 ft³` (`1,310,508` in + `1,296,891` out) vs reported `250,200 ft³` (**10.42×** too low).
  - `subgrid_theta_06`: true `2,617,728 ft³` (`1,310,508` in + `1,307,219` out) vs reported `276,300 ft³` (**9.48×** too low).
  - `knot_below_bed`: true `2,604,051 ft³` (`1,310,508` in + `1,293,543` out) vs reported `158,500 ft³` (**16.43×** too low).
  This directly contradicts the README's own definition of `"Moved"`, puts two incompatible metrics in one column, and makes the released-program relative water-creation ratio (`Made / Moved`) appear roughly an order of magnitude larger than it is relative to true boundary throughput.
- **Required**: Either compute actual boundary inflow + outflow in `run_release.py` (from the program's HDF volume accounting or boundary discharges) and regenerate `release.json` and the README table, or rename the JSON fields and clearly separate/relabel the program column as net storage turnover (`sum(|net_in_ft3|)`).

---

### `RBF-02` — `BLOCKER` (Lanes R-B & R-F): `analyze.py` ignores `strict = true`, misclassifying `wet_dry_strict`'s 136 tested dry cell-steps as "untested", falsifying Row 8 counts (`103 of 2,855`) and giving an incomplete account of drying-cell water creation

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:167-182`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` (`cases.wet_dry_strict`, `cases.knot_below_bed`)
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:5,29,33`
  - `domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean:40`
  - `crates/fast-unsteady-2d/src/dw.rs:1253-1256,2335-2349`
  - `crates/fast-unsteady-2d/src/htab.rs:433-440`
- **Detail**:
  1. **Wrong mask for `strict = true`**: When `strict_volume == true`, the engine evaluates `all_cell_residual(rhs, residual_area)` (`crates/fast-unsteady-2d/src/dw.rs:1253-1254`), testing **every** cell including dry cells. `analyze.py:167` ignores `t["strict"]` and unconditionally sets `wet = [z > b for z, b in zip(stages, beds)]`. Consequently, for `wet_dry_strict`:
     - `analysis.json` mislabels `136` tested dry cell-steps as `solved_untested_cells` (`14` as `solved_untested_cells_over_1e-6_ft3`) instead of `0`.
     - `analysis.json` reports `solved_tested_residual_ft = 2.739e-12 ft` instead of the engine's actual tested maximum **`6.444e-4 ft`** (still `< 1e-3 ft = τ`).
     - `evidence/fast_unsteady_v060/README.md:33` (Row 8) sums those misclassified cells into `"103 of 2,855 untested cell-steps kept a residual, and those carry the whole defect"`. Excluding `wet_dry_strict`, the actual pre-clamp non-strict totals are **89 of 2,719**.
     - `evidence/fast_unsteady_v060/README.md:29` (Row 4) leads with `"Holds for the cells the engine tests."` and cites `largest 3.6e-7 ft`, omitting `6.44e-4 ft` on `wet_dry_strict`'s engine-tested cells.
  2. **Incomplete/inaccurate account of how water is made in drying cells**: `README.md:5`, `README.md:33`, and `Spec/MassConservationKrylov.lean:40` blame all drying-cell water creation on dry-cell skipping (`"Where cells dry, the engine's volume test skips them and water is made"`, `"untested drying cells carry the defect"`). Independent step-by-step reconstruction from `raw/` shows **three distinct mechanisms**:
     - **Mechanism 1 — Dry-cell exemption (`strict = false`)**: Cells draining below bed are excluded from `residual_scan`, leaving positive residuals up to `9.359 ft³` (`wet_dry_front` step 13, defect `+27.513 ft³`) and `600.0 ft³/cell` (`withdraw_past_dry` steps 6–12, defect `+1,200.0 ft³/step`).
     - **Mechanism 2 — Sub-bed Jacobian slope + tolerance budget (`strict = true`, `wet_dry_strict`)**: Even with **zero** dry cells skipped, `wet_dry_strict` still creates **`+8.996 ft³`** (`+0.883` step 11, `+4.194` step 12, `+3.920` step 13). Below bed, `V(z) = 0` is flat (`dV/dz = 0`), while `cell_storage_with` (`htab.rs:433-440`) retains the first-segment slope `1500 ft²` on the Jacobian diagonal. Newton therefore under-steps and converges only linearly (residual ratio `~0.79/iter` in step 12: `1.28e-3 -> 1.02e-3 -> 8.10e-4 -> 6.44e-4 ft`) and terminates once every cell falls below `τ = 1e-3 ft`, leaving `+0.967 ft³` per cell (`+4.194 ft³` across 6 drying cells in step 12) **inside MC.3b's tested tolerance term `τ ∑_W a_i`**, not in an untested remainder.
     - **Mechanism 3 — Post-step stage clamp when `first_knot < bed` (`knot_below_bed`)**: In step 5 of `knot_below_bed`, the pre-clamp (`solved`) balance has **zero** defect (`-2.30e-10 ft³`, `0` untested cells `> 1e-6 ft³`), because cells 0 and 10 lie between `first_knot = 99.75` and `bed = 100.0`; the post-step clamp alone adds **`+673.228 ft³`** (`+336.614 ft³` per cell). In steps 6–12, pre-clamp untested residuals account for `450.0 ft³/step` and the stage clamp adds `+750.0 ft³/step` (`375.0 ft³` × 2 cells) to reach `1,200.0 ft³/step`. Hence `"those [103 untested cell-steps] carry the whole defect"` is false for both `wet_dry_strict` and `knot_below_bed` returned states.
  3. **Unqualified `MC.3b` claim in Row 8**: `README.md:33` states `"MC.3b with that remainder held in all 540 steps"`, omitting that this holds only on **pre-clamp (`solved`)** states. On **returned** states, 18 of 540 steps fail the wet-cell acceptance hypothesis `AcceptedCellwise` (`returned_tested_residual_ft` up to `1.112 ft > 1e-3 ft`), where `analyze.py:181` evaluates `accepted and abs(defect) > cellwise` vacuously to `False`.
- **Required**: Update `analyze.py:167` to use `tested = [True] * n if t["strict"] else [z > b ...]` for engine-tested metrics, regenerate `analysis.json`, correct Row 4 / Row 8 / intro / Spec ledger Row 8 to report `89 of 2,719` non-strict pre-clamp untested cell-steps, qualify `MC.3b` as holding on all 540 pre-clamp steps (522/540 returned steps accepted), and accurately document all three water-creation mechanisms (dry-cell exemption, strict-mode sub-bed Jacobian / tolerance budget, and `first_knot < bed` stage clamping).

---

### `RBF-03` — `MAJOR` (Lane R-F): Krylov table `"Largest linear residual, ℓ² (ft³)"` and `analysis.json` `linear_residual_*` measure rounded stage-update error `‖A(fl(z + δ) - z) - b‖₂`, inflating `krylov_tol_1e-12` by 40×

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:129-141`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` (`cases.*.largest.linear_residual_*`)
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:45-49`
- **Detail**: `analyze.py:129-130` sets `delta = [b - a for a, b in zip(before, after)]` (the stage change after float64 rounding `fl(z + dz)`) and feeds that rounded `delta` into `inner = A * delta - rhs` (`analyze.py:138-141`). While `after - before` is required to evaluate `MC.3d` against the stored post-update state `after`, reporting its norm as `"linear_residual_l2_ft3"` / `"linear_residual_relative"` and as `"Largest linear residual, ℓ² (ft³)"` in `README.md:45-49` conflates stage-addition rounding (`z ≈ 100 ft`, `ulp ≈ 1.42e-14`) with the Krylov solver's linear residual `‖A δ_solver - b‖₂`:
  - `krylov_tol_1e-12`: true `max ‖A δ_solver - b‖₂ = 1.902e-9 ft³` vs reported `7.526e-8 ft³` (**39.6× larger**).
  - Direct Cholesky (`faer`) runs (e.g., `table_scaled`, `signed_boundaries`, `wet_dry_front`): true `max ‖A δ_solver - b‖₂ / ‖b‖₂ = 1.0e-14` to `3.7e-14` vs reported `linear_residual_relative = 0.75` to `1.234` (caused by `fl(z + dz) == z` on tiny second-solve corrections).
- **Required**: Report `solver_linear_residual_l2_ft3` (using `system["delta"]`) separately from `stored_update_residual_l2_ft3` (using `after - before` for MC.3d), and update `README.md:45-49` accordingly (or explicitly label the column as the residual of the rounded stage update).

---

### `RBF-04` — `MAJOR` (Lane R-F): `run_release.py:booking()` uses `f64` `0.6`, `f64` `inflow()`, and 7-digit `step_error_ft3`, making Row 5's `"−0.0002 ft³"` booking sum a script precision artifact (true value `−1.32e-10 ft³`)

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py:39-63,107`
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/tables.rs:124`
  - `crates/fast-unsteady-2d/src/boundary.rs:119-135`
  - `crates/fast-unsteady-2d/src/volume_balance.rs:146`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/release.json` (`subgrid_theta_06.theta_split`)
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:30`
- **Detail**: `subgrid_theta_06` stores `2D Theta` as `0.6_f32` (`0.60000002384185791`, `tables.rs:124`), interpolates the inflow hydrograph in `f32` (`boundary.rs:119-135`), and writes `balance.csv` with 17-digit `storage_ft3`/`net_in_ft3` but 7-digit `step_error_ft3` (`volume_balance.rs:146`). `run_release.py:booking(rows, 0.6)` passes `f64` `0.6`, computes `inflow(end)` in `f64`, and reads the 7-digit `step_error_ft3`. Recomputing the split independently in exact `fractions.Fraction` using the engine's actual `theta = f32(0.6)`, `f32` `Hydrograph::at` (verified to `0.000e+00` against `net_in_ft3 / 30` across all 17 dry-outlet steps), and full-precision `(storage[k] - storage[k-1]) - net_in[k]`:
  - Confirmed to 4–5 significant digits: `water_made_ft3 = 10,540.494 ft³` (reported `10,540.493`), `largest_booking_error_ft3 = -7,383.021 ft³` (reported `-7,383.021`), `largest_water_made_in_a_step_ft3 = 1,074.227 ft³` (reported `1,074.227`), `steps_making_over_1_ft3 = 14` (reported `14`).
  - Discrepancy: `booking_sum_ft3` collapses 6 orders of magnitude from `-1.830e-4 ft³` (reported in Row 5 as `−0.0002 ft³`) to **`-1.320e-10 ft³`** (algebraically `0` because `dt = 30 s` is constant and the outlet is dry at both endpoints, `Q_0 = Q_240 = 0`), and `least_water_made_in_a_step_ft3` collapses from `-1.230e-3 ft³` to **`-4.384e-9 ft³`**.
- **Required**: Update `run_release.py:booking()` to use `f32(0.6)`, the exact `f32` hydrograph interpolation, and full-precision `storage[k] - storage[k-1] - net_in[k]`, regenerate `release.json`, and update Row 5 (`−0.0002 ft³` -> `0` to rounding, `−1.3e-10 ft³`).

---

### `RBF-05` — `MAJOR` (Lane R-B): Incomplete coverage of shared controls `C2` (no permanent dry high-ground cell) and `C3` (zero-storage-slope pivot guard `dw.rs:1217` untested)

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/trace.rs:149-192`
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/tables.rs:201-207`
  - `crates/fast-unsteady-2d/src/dw.rs:1215-1219`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:33,74-78`
- **Detail**:
  - **Control `C2` (dry high-ground cell)**: Across all 14 library traces, `always_dry_cells = 0` — every cell is wetted at some step. While transient `dry -> dry` cell-steps (`1,680` in `long_run`, `122` in `wet_dry_front`) maintain exact zero depth/volume/residual and drying/withdrawn cells properly flag artificial-volume creation, the canonical `C2` permanent high-ground cell (bed above every water surface for the full run) is not tested.
  - **Control `C3` (zero/NaN pivot)**: `library_zero_surface` tests and flags zero surface area (`Geometry::open` refuses `"Mesh: invalid cell 0"`), but no library step tests a zero storage slope (`d_i = 0`) or isolated dry cell exercising `dw.rs:1215-1218` (`if value == 0.0 { value = surface; }`) and the `MC.2c`/`MC.2d` boundary: the smallest `storage_slope_ft2` across all 660 recorded systems is `909.0 ft²`. Neither omission is listed under `"Not tested"`.
- **Required**: Add a permanent high-ground cell (`C2`) and a zero-storage-slope / isolated-dry-cell step (`C3`) to the probe suite, or explicitly disclose both under `"Not tested"` in `evidence/fast_unsteady_v060/README.md`.

---

### `RBF-06` — `MINOR` (Lane R-F): Unlogged parenthetical, undisclosed strict-mode iteration-cap difference, `analyze.py:217` dry-drain bug in MC.4d, and minor rounding/citation nits

- **Evidence**:
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:28,30,54,67,72`
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:217`
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/trace.rs:116`
  - `crates/fast-unsteady-cli/tests/common/channel.rs:321`
- **Detail**:
  1. `README.md:67` writes `Program, knot_below_bed (no cell was raised)`, which is not logged in `release.json` (inferred only from the `−4e-8 ft³` error and `7,500 ft³` initial storage below `bed`, not directly observed by `run_release.py`).
  2. `README.md:72` reports that the released program refused 5 of 7 plans under `strict_volume` without noting that the library `wet_dry_strict` run used `max_iterations = 60` (`trace.rs:116`, taking up to `17` solves in step 12) while the fixture plans for the released program set `2D Maximum Iterations = 20` (`channel.rs:321`).
  3. `analyze.py:217` (`factor = seen[i][-1] if held[i][1] > 0 else ZERO`) sets a cell's MC.4d factor `δ_i` to `0` whenever the cell drains completely dry (`V_exact(new) == 0` while `V_exact(old) > 0`), undercomputing `|δ_i| |ΔV_i|` on dry-drain steps (verified not to change the `0`/`0`/`2` violation counts on these three runs because `√N ‖R̃‖₂` dominates on those steps).
  4. Minor text/citation nits: `README.md:54` rounds `48,340.536 ft³` to `48,340` instead of `48,341`; `README.md:30` states `(stage faces: p = K, g = −K z)` which holds for `θ = 1`, whereas `θ < 1` (`wet_dry_theta_06`) uses `p = θ K`, `g = (1 − θ) K η_old − K z`; `README.md:28` cites `dw.rs:1213` (`residual_area`) instead of `dw.rs:1212,1219` (matrix diagonal).
- **Required**: Qualify `(no cell was raised)` as inferred or record floor counts directly; disclose the `60` vs `20` iteration cap between library and program strict-volume runs; fix `analyze.py:217` to use `old`'s factor when `new` is dry; fix `48,340 -> 48,341`, the `θ < 1` stage-face formula, and the `dw.rs:1212,1219` citation.

---

## 3. Independent Recomputations Summary

All 14 library cases (540 steps) and the `subgrid_theta_06` release balance CSV (240 steps) were independently recomputed in standalone exact `fractions.Fraction` Python scripts directly from `raw/` and the released program's CSV output:

| What | Independent value | Reported value | Agreement / Finding |
| :--- | :--- | :--- | :--- |
| `wet_dry_front` (24 steps) drift / max step / moved | `49.279917` / `27.512898` / `48,340.536 ft³` | `49.279917` / `27.512898` / `48,340.536 ft³` (`README`: `48,340`) | Exact to 12+ digits (`README` rounds `.536` to `48,340`) |
| `wet_dry_strict` (24 steps) drift / max step / engine-tested max residual / untested cells | `8.996495` / `4.194233 ft³` / `6.444e-4 ft` / `0` untested | `8.996495` / `4.194233 ft³` / `2.739e-12 ft` / `136` untested (`14` > 1e-6) | **Disagrees** on tested residual & untested count (`RBF-02`) |
| `wet_dry_theta_06` (24 steps) drift / max step / moved | `70.885968` / `29.837083` / `48,362.614 ft³` | `70.885968` / `29.837083` / `48,362.614 ft³` | Exact match |
| `withdraw_past_dry` (12 steps) drift / max step / moved | `8,417.423627` / `1,200.000000` / `12,237.433 ft³` | `8,417.423627` / `1,200.000000` / `12,237.433 ft³` | Exact match |
| `knot_below_bed` (12 steps) drift / step 5 pre- vs post-clamp / steps 6–12 pre- vs post-clamp | `9,073.227720` / `0` vs `+673.228` / `450` vs `1,200 ft³` | `9,073.227720` / `450` solved max, `1,200` returned max | Exact match; Row 8 prose omits clamp contribution (`RBF-02`) |
| `signed_boundaries` (24 wet steps) drift / max step / moved | `2.8629e-7` / `1.8124e-7` / `1,201,305.083 ft³` | `2.8629e-7` / `1.8124e-7` / `1,201,305.083 ft³` | Exact match |
| Non-strict untested cell-steps (pre-clamp, > 1e-6 ft³) | `89` of `2,719` | `103` of `2,855` (includes `wet_dry_strict`) | **Disagrees** (`RBF-02`) |
| `krylov_tol_1e-12` true `max ‖A δ_solver - b‖₂` vs rounded `‖A(fl(z+δ)-z) - b‖₂` | `1.902e-9 ft³` (true) / `7.526e-8 ft³` (rounded) | `7.526e-8 ft³` (`README`: `7.5e-8`) | **Disagrees** by 39.6× on label (`RBF-03`) |
| `prism_wave` & `subgrid_wave` true boundary inflow + outflow | `2,548,152 ft³` / `2,607,399 ft³` | `386,900 ft³` / `250,200 ft³` | **Disagrees** by 6.59× / 10.42× (`RBF-01`) |
| `subgrid_theta_06` booking split (`theta = f32(0.6)`, `f32` `Hydrograph::at`, full-prec `dS - net_in`) | `booking_sum = -1.320e-10 ft³`, `water_made = 10,540.494 ft³`, `max_book = -7,383.021 ft³`, `max_made = 1,074.227 ft³`, `min_made = -4.384e-9 ft³` | `booking_sum = -1.830e-4 ft³` (`README`: `−0.0002`), `water_made = 10,540.493`, `max_book = -7,383.021`, `max_made = 1,074.227`, `min_made = -1.230e-3` | Main split agrees; `booking_sum` & `min_made` off by `10^6×` due to `f64` `0.6` (`RBF-04`) |
| Preconditioners (`Jacobi` spread, `AMG` 2-level & 5-level span gap) | `3.959e-16`, `1.770e-16`, `4.033e-9` | `3.959e-16`, `1.556e-16`, `4.033e-9` | Agrees (2-level gap is floating-point noise `~1e-16`) |
| `MC.4d` one-factor violations (`table_clustered_deep`) | `2` of `24` steps (steps 12 and 16; step 16 violates even with `max(|δ_old|, |δ_new|)`) | `2` of `24` steps | Agrees (`analyze.py:217` minor dry-drain bug noted in `RBF-06`) |

---

## 4. Controls, Unfavourable Runs & Leak Scan

- **Control `C2` (`FLAGGED`)**: Drying cells, forced dry-cell withdrawals, and `first_knot < bed` stage clamping all create artificial volume and are flagged by the probe (`49.3` to `9,073 ft³` library; `42` to `10,540 ft³` program), and the L1 theorems do not falsely clear them. However, `wet_dry_strict` is misclassified as untested (`RBF-02`), and no permanent dry high-ground cell (`always_dry_cells = 0`) is present (`RBF-05`).
- **Control `C3` (`FLAGGED`)**: Zero surface area (`library_zero_surface`) is tested and refused by `Geometry::open` (`"Mesh: invalid cell 0"`). However, zero storage slope (`d_i = 0`, `dw.rs:1217`) is never exercised in `DiffusionWave::step` (`RBF-05`).
- **Unfavourable runs**: No runs were suppressed. All 14 library cases and all 28 released-program runs (including the 5 `strict_volume` refusals and the 2 `MC.4d` violations in `table_clustered_deep`) are disclosed in `analysis.json`, `release.json`, and `evidence/fast_unsteady_v060/README.md`.
- **Leak & hygiene scan**:
  - `python -I -B scripts/leak_scan.py --root .` exited `0` with **`0` hits**.
  - Independent regex inspection of all 24 files modified in commit `e050995a0aceaede824c0fb161ba70e416c6e3ff` found **0** local paths, drive letters, host names, IP addresses, personal/client names, or retired blanket-endorsement wording.
  - DCO `Signed-off-by:` trailer is present on commit `e050995a0aceaede824c0fb161ba70e416c6e3ff`.
  - `"What Lean Does NOT Prove"` table and explicit `L1` scope boundaries are present in `domains/mass_conservation_krylov/README.md:35-50`.
