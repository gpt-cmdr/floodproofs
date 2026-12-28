# Adversarial Referee Audit (Pass 2) — Lanes R-B & R-F (`mass_conservation_krylov` L2 Boundary Probes)

- **Reviewed commit**: `95b46e4e872fbf3e2528cf577b436d7c2e49be7e` (`feat/domain-mass-conservation-krylov`, base `origin/main`)
- **Pinned engine**: `ras-commander-fast-unsteady` tag `v0.6.0`, commit `137af53e720ffa07bf11a5ff37ed805b07d23d46`
- **Reviewer**: Independent adversarial referee, Google Gemini (High), fresh context
- **Lanes & Verdicts**:
  - **Lane R-B (Wet/dry & positivity)**: **`REVISE`** (Controls: `C2 = FLAGGED`, `C3 = FLAGGED`; 0 Blockers, 1 Major)
  - **Lane R-F (Evidence & numbers)**: **`REVISE`** (0 Blockers, 1 Major, 1 Minor)

---

## 1. Reproducibility, Build & Provenance Verification

All build, execution, receipt, and provenance checks succeeded with zero mismatches:

1. **Probe rebuild & execution**: Rebuilt `domains/mass_conservation_krylov/probes/fast_unsteady_v060` from the clean `v0.6.0` engine checkout with `cargo build --release --locked` (`rustc 1.99.1 (58cf8f9c3 2026-10-13)`). Running the rebuilt binary produced **105/105 raw files byte-identical** to `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/RAW_SHA256SUMS.txt` (`0` mismatches).
2. **Receipt reproduction**:
   - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py` on the reproduced output generated `analysis.json` **byte-identical** to `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` (`e2715672fffc675580b4111f4efc03309ec4fd19eaf511463458efd80f06bbc6`).
   - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py` with the released `fast-unsteady.exe` generated `release.json` **byte-identical** to `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/release.json` (`423a669bb7e8d8a1fde82a9ddee3cc9aa24789a1b986176f4269e4771a7356e9`).
3. **Provenance & GitHub release hashes**:
   - `fast-unsteady-0.6.0-x86_64-pc-windows-msvc.zip`: `8de720eaa01c3d973765fc8837e3f4388e3217f4a5dd1cb0777dbe182f34374a` — matches `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/provenance.json`, the local `.sha256` sidecar, and the live GitHub release API digest for tag `v0.6.0`.
   - `fast-unsteady.exe`: `ff3847e608aeaaf59752a5695ceb8aa91b9f40f940b8c307373b2a2e30b11cbe` — matches `provenance.json` and `release.json`.
   - All 11 probe source files match `provenance.json:probe.sources_sha256` (LF-normalized, per `domains/mass_conservation_krylov/probes/fast_unsteady_v060/record.py:21-22`).
   - All 3 receipt hashes in `provenance.json:receipts_sha256`, all 7 committed `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/release_runs/*_mkl.csv` files (LF-normalized against `raw/release_runs/`), and all 7 spec hashes in `domains/mass_conservation_krylov/spec/SHA256SUMS.txt` match.
4. **Recorder non-interference**: `domains/mass_conservation_krylov/probes/fast_unsteady_v060/src/trace.rs:51` names the wrapper `"l2-probe-recorder"`, disabling `ActiveDomain` submatrix solves (`Not tested` discloses this). Across all 17 non-Krylov cases (15 with accepted steps), `backend_parity.json` confirms `plain_faer_bit_equal == steps` (`546/546` steps, `0.0` max stage difference), and `restart_bit_equal == steps` (`582/582`) across all 20 cases.

---

## 2. Prior Findings Resolution (`RBF-01` – `RBF-06`)

| ID | Prior Severity | Resolved? | Independent Verification |
| :--- | :--- | :---: | :--- |
| `RBF-01` | `blocker` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py:39-57,114-118` computes boundary inflow from each plan's hydrograph using the engine's exact `f32` `Hydrograph::at` rule (`crates/fast-unsteady-2d/src/boundary.rs:119-135`) and outflow as `max(inflow, 0) * dt - net_in_ft3`. Verified against `crates/fast-unsteady-2d/src/forcing.rs:1334-1370` (`visit_boundary_volume`) for all 7 plans (including `subgrid_withdrawal` across the positive-to-negative transition at steps 110–120 and `subgrid_courant` adaptive steps; `least_outflow_in_a_step_ft3 >= -2.44e-11 ft³`). All 7 released-program `"Moved (ft³)"` rows in `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:79-85` match independent recomputations to the rounded integer. |
| `RBF-02` | `blocker` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:224` now respects `t["strict"]`, reporting `0` untested cells and `solved_tested_residual_ft = 6.444e-4 ft` for `wet_dry_strict` (`8.996 ft³` under `cells_the_test_covers`). `README.md:29,33,60-65` and `domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean:40` now document the strict-mode tolerance and `first_knot < bed` stage-clamp mechanisms (`5,923` + `3,150` = `9,073 ft³` in `knot_below_bed`) and qualify MC.3b on pre-clamp vs. returned steps. *(A new defect in how the newly added `dry_step_skipped` case interacts with `analyze.py:224`, `made_by_ft3`, and `README.md:29,33,62` is filed as `RBF2-01` below.)* |
| `RBF-03` | `major` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:185-194` reports `solver_residual_l2_ft3` / `solver_residual_relative` from `system["delta"]` separately from `stored_update_residual_l2_ft3` (used for MC.3d). Independently confirmed `krylov_tol_1e-12`: `1.902e-9 ft³` solver vs. `7.526e-8 ft³` stored, and direct Cholesky `solver_residual_relative` in `1.1e-15`–`3.7e-14`. Both columns appear cleanly in `README.md:50-53`. |
| `RBF-04` | `major` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/run_release.py:39-57,109-110,134` uses `Q(f32(0.6))`, exact `f32` `Hydrograph::at`, and full-precision `storage[k] - storage[k-1] - entered[k]`. Independent exact-rational deconvolution and telescoping check reproduce `booking_sum_ft3 = -1.319815e-10 ft³` (`README.md:30`: `−1.3e-10 ft³`), `largest_booking_error_ft3 = -7,383.020690 ft³`, `water_made_ft3 = 10,540.494018 ft³`, `largest_water_made_in_a_step_ft3 = 1,074.226777 ft³`, `least_water_made_in_a_step_ft3 = -4.383821e-9 ft³`, and `14` steps `> 1 ft³`. (Step 1 uses `step_error_ft3`, differing from full-precision `storage[0] - 0 - net_in[0]` by only `8.0e-16 ft³`.) |
| `RBF-05` | `major` | **Yes** | Added `high_ground` (C2: cell 15 and its 4 faces raised `+20 ft` to bed `118.5 ft`; verified exact `0` depth, `0` conductance, `0` flux, `0` volume, and `0` residual across all 24 steps while drying cells make `52.432 ft³`) and four zero-slope C3 cases: `zero_slope_anchored` (13/13 systems verified anchored and exact-LDLᵀ SPD; 6 steps balanced to `1.1e-9 ft³`), `zero_slope_everywhere` (non-SPD, `1ᵀ A 1 = -9.1e-13`, refused `"zero pivot at row 19"`), `zero_slope_isolated` (`1,158` substitute-diagonal rows in 146 solves, solved in up to 36 solves/step), and `zero_slope_light_rain` (refused after 61 identical solves). |
| `RBF-06` | `minor` | **Yes** | Removed unlogged `(no cell was raised)` and added explicit note at `README.md:88`; disclosed `20` vs. `60` strict-mode iteration limits and `17` max solves at `README.md:92`; fixed `analyze.py:290` (`seen[i][-1] if seen[i] else ZERO`, verified `0` dry-drain factor mismatches on all three table runs); fixed `48,341` (`README.md:70`), `θ < 1` stage-face formula `p = θK, g = (1−θ)Kη_old − Kz` (`README.md:30`), and `dw.rs:1212-1219` / `:1213` citations (`README.md:28,33`). |

---

## 3. New Findings Ledger

### `RBF2-01` — `MAJOR` (Lanes R-B & R-F): `analyze.py`, `analysis.json` (`made_by_ft3`), and `README.md` (Rows 4, 8, and "Where the water comes from") conflate unsolved skipped steps (`dry_step_skipped`) with dry-cell residual masking, contradicting `README.md:62`

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:114-115,220-250`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` (`cases.dry_step_skipped.counts`, `cases.dry_step_skipped.run.made_by_ft3`)
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:29,33,60-65`
  - `crates/fast-unsteady-2d/src/dw.rs:895-906`
- **Detail**:
  1. **Direct contradiction in `"Where the water comes from"` (`README.md:60-65`)**: Line 60 introduces the four mechanisms with `[analysis.json](analysis.json) splits the water made in each library run (made_by_ft3):`, and line 62 (bullet 1, **Cells the test skips**) asserts: *"A cell that drains below its bed drops out of the test and keeps its residual. This is all of the water in every default run with the first knot at the bed."* That statement is false for `dry_step_skipped`, which is a default run (`strict = false`) with the first knot at the bed (`Shape::Subgrid`), whose `3,600.0 ft³` is created by bullet 4 (**Steps not solved**, `dw.rs:895` `skip_dry_step`, `iterations == 0`), not by a cell draining below its bed during a solve.
  2. **`made_by_ft3` does not split out Mechanism 4**: `analyze.py:114-115,244-248` defines only four keys (`cells_the_test_covers`, `cells_the_test_skips`, `raising_stages_to_the_bed`, `boundary_flow_after_raising`) with no `steps_not_solved` bucket, dumping all `3,600.0 ft³` of `dry_step_skipped` into `cells_the_test_skips`.
  3. **Masked-step bug in `analyze.py:224`**: The comment at `analyze.py:222` states *"it skips the cells at or below their bed unless the strict test is on, and a skipped step tests nothing"*, yet line 224 computes `covered = [t["strict"] or z > b for z, b in zip(stages, beds)]` without checking `step["iterations"] > 0`. In the engine (`dw.rs:895-906`), `dry_step_skip` returns before `strict_volume` is ever evaluated, so a skipped step tests nothing even when `strict = true`. On `dry_step_skipped`, `covered` only happens to be all-`False` because `strict = false` and `z == b`.
  4. **Conflated / vacuous step and cell counts in Rows 4 and 8**:
     - Row 4 (`README.md:29`) states *"At the stage the last solve left, all 582 steps meet the 1e-3 ft tolerance on those cells"*. Six of those 582 steps (`dry_step_skipped`) had **no solve** (`iterations == 0`) and satisfy `analyze.py:228` only vacuously (`max([], default=0) <= 1e-3`). Only **576** steps were actually solved (and `551` of those `576` pass at the returned stage; `557` includes the `6` vacuously passing unsolved steps).
     - Row 8 (`README.md:33`) states *"Before the clamp, 107 of 3,132 untested cell-steps held a residual above 1e-6 ft³; after it, 114. MC.3b with that remainder held at all 582 solved stages, and at the 557 returned ones that pass the test."* Those counts lump `dry_step_skipped`'s **6 of 120** cell-steps from unsolved steps into the dry-cell-exemption counts. Across the `576` steps that ran the solver and its dry-cell test, the dry-cell exemption accounts for **101 of 3,012** pre-clamp untested cell-steps (`108` after the clamp), and `576` solved / `551` returned steps pass the test; the remaining `6` steps (`120` cell-steps, `6 > 1e-6 ft³`) were not solved at all.
- **Required**: Gate `covered` in `analyze.py:224` on `step["iterations"] > 0`, add a `steps_not_solved` bucket to `made_by_ft3` so `dry_step_skipped`'s `3,600 ft³` is separated from `cells_the_test_skips`, regenerate `analysis.json`, correct `README.md:62` to exclude unsolved steps, and distinguish the `576` solved steps (`101 of 3,012` / `108` untested cell-steps; `551` returned passing) from the `6` unsolved steps (`6 of 120`) in Rows 4 and 8.

---

### `RBF2-02` — `MINOR` (Lane R-F): Row 3's `"1,158 rows of one case"` omits the 610 substitute-diagonal rows in the refused step of `zero_slope_light_rain`, plus minor citation and sign nits

- **Evidence**:
  - `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:135,176-180,309-321`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:10,28,29,31`
  - `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` (`cases.zero_slope_isolated`, `cases.zero_slope_light_rain`, `cases.long_run`)
  - `crates/fast-unsteady-2d/src/dw.rs:1419-1478`
- **Detail**:
  1. **Omitted refused-step rows in Row 3 (`README.md:28`)**: Row 3 reports *"except where that sum is zero: the engine then writes the cell's surface area (1,158 rows of one case)"*. Because `analyze.py:135` iterates only over accepted steps (`891` systems), it omits the **610** substitute-diagonal rows in the `61` recorded refused solves of `zero_slope_light_rain` (all 10 odd cells in every solve have `slope = 0`, all off-diagonals `0`, and `diag = 10,000.0 = surface_area`), even though Row 3b immediately below cites `zero_slope_light_rain` as relying on that exact substitute diagonal. Similarly, `README.md:10` says `"891 recorded linear systems"` without noting that `62` additional systems (`1` + `61`) are recorded in the two refused steps.
  2. **Exit line citation (`README.md:29`)**: Row 4 cites `2d/dw.rs:1419-1478 (exit)`. Line `1419` is `} else {` inside the `if self.diag.enabled` diagnostic block; the actual outer-step exit condition and return are `2d/dw.rs:1435-1478` (with the inner-loop acceptance gate at `:1318-1324`).
  3. **Drift sign (`README.md:31`)**: Row 6 states `"the drift was 2.9e-5 ft³"`, dropping the minus sign on `cases.long_run.run.drift_ft3 = -2.8984e-5 ft³` (`−2.9e-5 ft³`).
- **Required**: Qualify Row 3 as `1,158 rows in accepted steps` (or include the `610` rows across the `61` refused solves of `zero_slope_light_rain`), note the `62` refused-step systems in `"What ran"` if desired, update `:1419-1478` to `:1435-1478` (and `:1318-1324`), and write `−2.9e-5 ft³` in Row 6.

---

## 4. Independent Recomputations Summary

All 20 library cases (`582` accepted steps + `2` refused steps, `891` + `62` linear systems), `preconditioners.json`, `storage_tables.json`, and all 28 released-program runs (`raw/release_runs/`) were independently recomputed in standalone exact `fractions.Fraction` Python scripts:

| What | Independent value | Reported value | Agreement / Finding |
| :--- | :--- | :--- | :--- |
| `wet_dry_front` (24 steps) drift / max step / moved / made_by | `49.279917` / `27.512898` / `48,340.536` / `skip=49.280 ft³` | `49.279917` / `27.512898` / `48,340.536` (`README`: `48,341`) / `skip=49.280 ft³` | Exact match |
| `wet_dry_strict` (24 steps) drift / tested max / untested / made_by | `8.996495` / `6.444e-4 ft` / `0` untested / `cov=8.996 ft³` | `8.996495` / `6.444e-4 ft` / `0` untested / `cov=8.996 ft³` | Exact match (`RBF-02` resolved) |
| `high_ground` (24 steps, C2) drift / cell 15 max `|z - bed|` / max `K` / max `|Q|` | `52.431825 ft³` / `0.0` / `0.0` / `0.0` | `52.431825 ft³`, `cells_never_wet = 1` | Exact match (`RBF-05` resolved) |
| `dry_step_skipped` (6 steps) drift / iterations / `made_by_ft3` | `3,600.0 ft³` / `0` (all 6 unsolved) / `3,600.0` from unsolved steps | `3,600.0 ft³` / `steps_without_a_solve = 6` / `cells_the_test_skips = 3,600.0` | Numbers match; attribution & Row 4/8 conflation flagged (`RBF2-01`) |
| `zero_slope_anchored` (6 steps, 13 systems, MC.2c) SPD / anchored / drift | `13/13` exact-LDLᵀ SPD, all zero-slope cells anchored, drift `2.752e-11 ft³` | `13/13` SPD, drift `2.752e-11 ft³` | Exact match (`RBF-05` resolved) |
| `zero_slope_everywhere` (refused, MC.2d) SPD / `1ᵀ A 1` | `False` / `-9.095e-13`, refused `"zero pivot at row 19"` | `False` / `-9.095e-13`, `"zero pivot at row 19"` | Exact match (`RBF-05` resolved) |
| `zero_slope_isolated` & `zero_slope_light_rain` (C3 substitute diag) | `1,158` rows (146 solves, up to 36/step, drift `9.551 ft³`) + `610` rows (61 identical refused solves) | `1,158` rows (`README` Row 3: `"1,158 rows of one case"`), `61` refused solves in Row 3b | Numbers match; `610` refused rows omitted from Row 3 (`RBF2-02`) |
| `knot_below_bed` (12 steps) split: `skip` / `raise` / `drift` | `3,150.000` / `5,923.228` / `9,073.228 ft³` | `3,150.000` / `5,923.228` / `9,073.228 ft³` (`README`: `3,150` / `5,923` / `9,073`) | Exact match (`RBF-02` resolved) |
| `signed_boundaries` (24 wet steps) drift / max step / moved | `2.8629e-7` / `1.8124e-7` / `1,201,305.083 ft³` | `2.8629e-7` / `1.8124e-7` / `1,201,305.083 ft³` | Exact match |
| `krylov_tol_1e-12` solver vs. stored residual (`ℓ²`) | `1.902356e-9 ft³` / `7.526005e-8 ft³` | `1.902356e-9 ft³` / `7.526005e-8 ft³` (`README`: `1.9e-9` / `7.5e-8`) | Exact match (`RBF-03` resolved) |
| Solved-step vs. all-step untested cells (`> 1e-6 ft³`) | `101 of 3,012` pre-clamp (`108` post-clamp) in `576` solved steps + `6 of 120` in `6` unsolved steps = `107 of 3,132` (`114` post-clamp) | `107 of 3,132` (`114` post-clamp) attributed to dry-cell exemption in Row 8 | Conflation flagged (`RBF2-01`) |
| Released-program `"Moved"` (all 7 plans, MKL, `ft³`) | `2,548,152` / `2,607,399` / `11,541,440` / `2,054,159` / `2,617,728` / `2,610,176` / `2,604,051` | Exact match on all 7 rows in `README.md:79-85` and `release.json` | Exact match (`RBF-01` resolved) |
| `subgrid_theta_06` booking split (`booking_sum` / `max_book` / `water_made` / `max_made` / `min_made`, `ft³`) | `-1.319815e-10` / `-7,383.020690` / `10,540.494018` / `1,074.226777` / `-4.383821e-9` (`14` steps `> 1 ft³`) | `-1.319815e-10` / `-7,383.020690` / `10,540.494018` / `1,074.226777` / `-4.383821e-9` (`14` steps `> 1 ft³`) | Exact match (`RBF-04` resolved) |

---

## 5. Controls, Unfavourable Runs & Leak Scan

- **Control `C2` (`FLAGGED`)**: `high_ground` keeps the permanent dry high-ground cell (cell 15, bed `118.5 ft`) at exact `0` depth, `0` volume, and `0` residual across all 24 steps while drying cells in the same run create `52.432 ft³`; wetting/drying, forced withdrawal, `knot_below_bed`, and `dry_step_skipped` all honestly flag artificial-volume creation.
- **Control `C3` (`FLAGGED`)**: `library_zero_surface` is refused by `Geometry::open` (`"Mesh: invalid cell 0"`); `zero_slope_anchored` verifies `MC.2c` (13/13 SPD); `zero_slope_everywhere` verifies `MC.2d` (refused `"zero pivot at row 19"`); `zero_slope_isolated` and `zero_slope_light_rain` exercise the `dw.rs:1217` substitute-diagonal guard (both convergence and non-convergence refusal).
- **Unfavourable runs**: No runs were suppressed. All 20 library cases (including both refused steps and both `MC.4d` violations in `table_clustered_deep`) and all 28 released-program runs (including the 5 `strict_volume` refusals) are disclosed in `analysis.json`, `release.json`, and `evidence/fast_unsteady_v060/README.md`. All three released-program solvers (`mkl`, `faer`, `amg`) agree to the digits shown in the table, except on rounding-only runs (`prism_wave`, `knot_below_bed`), exactly as `README.md:90` states.
- **Leak & hygiene scan**:
  - `python -I -B scripts/leak_scan.py --root .` exited `0` with **`0` hits**.
  - Independent regex scan over all domain and registry files touched since `origin/main` found **`0`** local paths, drive letters, host names, private IPs, or personal/client names.
  - DCO `Signed-off-by:` trailer is present on commit `95b46e4e872fbf3e2528cf577b436d7c2e49be7e`.
  - `"What Lean Does NOT Prove"` table and explicit `L1` scope boundaries are present in `domains/mass_conservation_krylov/README.md:35-50`.
