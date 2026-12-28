# Adversarial Referee Audit (Pass 3) — Lanes R-B & R-F (`mass_conservation_krylov` L2 Boundary Probes)

- **Reviewed commit**: `812a366531069ebb6b9d60c0f86e84511806b0a3` (`feat/domain-mass-conservation-krylov`, base `origin/main`; diff from prior reviewed commit `95b46e4e872fbf3e2528cf577b436d7c2e49be7e`)
- **Pinned engine**: `ras-commander-fast-unsteady` tag `v0.6.0`, commit `137af53e720ffa07bf11a5ff37ed805b07d23d46`
- **Reviewer**: Independent adversarial referee, Google Gemini (High), fresh context
- **Lanes & Verdicts**:
  - **Lane R-B (Wet/dry & positivity)**: **`CLEAR`** (Controls: `C2 = FLAGGED`, `C3 = FLAGGED`; 0 Blockers, 0 Majors, 0 Minors)
  - **Lane R-F (Evidence & numbers)**: **`CLEAR`** (0 Blockers, 0 Majors, 0 Minors)

---

## 1. Prior Findings Resolution (`RBF2-01` & `RBF2-02`)

| ID | Prior Severity | Resolved? | Independent Verification |
| :--- | :--- | :---: | :--- |
| `RBF2-01` | `major` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:129,240-276` now sets `ran = step["iterations"] > 0`, gates `covered` on `ran and (t["strict"] or z > b)`, branches unsolved steps into a dedicated `"not_solved"` record (`not_solved_steps = 6`, `not_solved_untested_cells = 120`, `not_solved_untested_cells_over_1e-6_ft3 = 6`, omitting `not_solved_steps_tested_within_tolerance`), and adds `made_by_ft3.steps_not_solved`, booking all `3,600.0 ft³` of `dry_step_skipped` there (`cells_the_test_skips = 0.0`). `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md:12,30,34,62,65` and `domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean:36` consistently separate the `576` solved steps (`551` returned passing, `25` failing; `101` of `3,012` pre-clamp and `108` post-clamp untested cell-steps `> 1e-6 ft³`) from the `6` unsolved steps (`6` of `120` cell-steps `> 1e-6 ft³`), and Bullet 1 of `"Where the water comes from"` (`README.md:62`) now qualifies its statement to solved runs with the first knot at the bed under the default test. |
| `RBF2-02` | `minor` | **Yes** | `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py:63-69,356-359` adds `replaced_rows` and reports `refused.zero_diagonals_replaced` (`0` in `zero_slope_everywhere`, `610` in `zero_slope_light_rain`). Independent check confirmed both values are exact: in both refused steps all stage-boundary weights are `0`, and in `zero_slope_light_rain` all `61` systems have identical `values` and `rhs` while cell 13 rises `0.0915 ft` inside its `0.5 ft` zero-slope segment. `README.md:12,28` now discloses the `62` refused-step systems and `(1,158 rows of the accepted steps, 610 of a refused one)`. `README.md:32` restores the minus sign on `long_run`'s drift (`−2.9e-5 ft³`, matching `-2.898403e-5 ft³`). **Disputed exit citation**: inspecting `crates/fast-unsteady-2d/src/dw.rs` at commit `137af53e720ffa07bf11a5ff37ed805b07d23d46` confirms **the builder is right** — line `1427` is `if stage_converged` (start of the outer-step exit condition returning at `dw.rs:1470-1478`), whereas line `1435` is `if self.diag.enabled {` nested inside `if outer2_skipped {` (`dw.rs:1433`). (Line `1419` from commit `95b46e4` was `} else {` inside `self.diag.enabled`; the inner-loop exit `if !aspin_blocks_exit ...` is at `dw.rs:1321-1326`.) |

---

## 2. Diff Audit (`95b46e4..812a366`) & Hash / Reproduction Verification

All six modified files in `95b46e4..812a366` were audited line-by-line:

1. `domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean:36`: Comment-only update in the Abstraction & Placeholder Ledger (`25 of 576 returned states do not; a step that starts dry and unfed is not solved`). Zero changes to Lean definitions or theorem statements.
2. `domains/mass_conservation_krylov/spec/SHA256SUMS.txt`: Updated SHA-256 of `Spec/MassConservationKrylov.lean` (`9ff375205fefe4770d304c1c7f2b9b245d29fd0df62811d0987d38c49736e11e`); all `7/7` hashes verified exact.
3. `domains/mass_conservation_krylov/probes/fast_unsteady_v060/analyze.py`: Added `replaced_rows` (`:63-69`), `steps_not_solved` bucket (`:129,270-272`), `ran = step["iterations"] > 0` gate and `not_solved_*` counters (`:240-276`), and `refused.zero_diagonals_replaced` (`:356-359`). Running `analyze.py` on the raw directory reproduced `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json` **byte-identically** (`f7f8762585c678e77d3efd9c867b7f58650b41ebc638843c9b7ea179296c2b42`). *(Note: `replaced_rows` evaluates slopes at `refused["old"]` because `src/trace.rs:306` omits `delta` on refused systems and does not separately check stage-boundary weights; on both refused cases in the raw records, stage weights are `0` everywhere and slopes are constant across all solves, so `0` and `610` are exact.)*
4. `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/analysis.json`: Byte-identical to fresh `analyze.py` output.
5. `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/provenance.json` and `RAW_SHA256SUMS.txt`:
   - `105/105` raw files match `RAW_SHA256SUMS.txt` (`0` mismatches, `0` extra or missing files).
   - `11/11` probe source files match `provenance.json:probe.sources_sha256` (LF-normalized per `probes/fast_unsteady_v060/record.py:21-22`).
   - `3/3` receipts (`analysis.json`, `release.json`, `RAW_SHA256SUMS.txt`) match `provenance.json:receipts_sha256` byte-for-byte.
   - `21/21` plan files in `release.json:plans_sha256` match raw plan files, and `7/7` committed `evidence/fast_unsteady_v060/release_runs/*_mkl.csv` match raw release CSVs (LF-normalized).
6. `domains/mass_conservation_krylov/evidence/fast_unsteady_v060/README.md`: Every updated figure, source line citation, and text claim was checked against the engine source at commit `137af53e720ffa07bf11a5ff37ed805b07d23d46` and the raw records. In particular, the new `"Not tested"` bullet at `README.md:99` (`2d/dw.rs:1508`: *"The local solves on part of the mesh with prepared face weights. The public step never takes them; the released program may."*) is confirmed by `crates/fast-unsteady-2d/src/dw.rs:809-824` (`DiffusionWave::step` passes `prepared = None`) and `dw.rs:1508` (`if let Some(prepared) = prepared`).

---

## 3. Independent Exact-Rational Recomputations

All 20 library traces (`582` accepted steps + `2` refused steps, `891` + `62` linear systems), `preconditioners.json`, `storage_tables.json`, and all 7 released-program MKL balance CSVs were independently recomputed from raw files using standalone exact `fractions.Fraction` Python code (without importing or running `analyze.py`).

### 3.1 Rows 4 & 8 Aggregate Counts

| Metric | Independent value | Reported value (`analysis.json` / `README.md`) | Match |
| :--- | :--- | :--- | :---: |
| Accepted / solved / not-solved steps | `582` / `576` / `6` | `582` / `576` / `6` (`README.md:12,30,34`) | Exact |
| Solved steps meeting `1e-3 ft` tolerance (default max / strict max) | `576` (`3.588e-7 ft` / `6.444e-4 ft`) | `576` (`3.6e-7 ft` / `6.4e-4 ft`, `README.md:30`) | Exact |
| Returned steps passing / failing (max returned tested residual) | `551` / `25` (`1.112 ft`) | `551` / `25` (`1.1 ft`, `README.md:30,34`, `Spec:36`) | Exact |
| Solved-step untested cell-steps (total / `> 1e-6 ft³` pre-clamp / post-clamp) | `3,012` / `101` / `108` | `3,012` / `101` / `108` (`README.md:34`) | Exact |
| Unsolved-step untested cell-steps (total / `> 1e-6 ft³`) | `120` / `6` | `120` / `6` (`analysis.json`, `README.md:30,34`) | Exact |
| MC.3b violations (576 solved stages / 551 passing returned stages) | `0` / `0` | `0` / `0` (`README.md:34`) | Exact |
| Zero-diagonal rows replaced (accepted steps / refused steps) | `1,158` / `610` | `1,158` / `610` (`README.md:28`, `analysis.json`) | Exact |

### 3.2 Water-Made Splits (`made_by_ft3`)

| Case | `cells_the_test_covers` | `cells_the_test_skips` | `steps_not_solved` | `raising_stages_to_the_bed` | `boundary_flow_after_raising` | Max diff vs. `analysis.json` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dry_step_skipped` | `0.0` | `0.0` | `3,600.0` | `0.0` | `0.0` | `0.0` |
| `knot_below_bed` | `-8.443e-10` | `3,150.000` | `0.0` | `5,923.228` | `0.0` | `0.0` |
| `wet_dry_front` | `9.847e-9` | `49.280` | `0.0` | `0.0` | `0.0` | `0.0` |
| `wet_dry_strict` | `8.996` | `0.0` | `0.0` | `0.0` | `0.0` | `0.0` |

### 3.3 Library Rows in `"Where the water comes from"` (`README.md:69-79`)

| Case | Independent Moved / Made / Max step (`ft³`) | Reported (`README.md:69-79`) | Match |
| :--- | :--- | :--- | :---: |
| `wet_dry_front` | `48,340.536` / `49.280` / `27.513` | `48,341` / `49` / `28` | Exact |
| `wet_dry_strict` | `48,300.686` / `8.996` / `4.194` | `48,301` / `9.0` / `4.2` | Exact |
| `wet_dry_theta_06` | `48,362.614` / `70.886` / `29.837` | `48,363` / `71` / `30` | Exact |
| `high_ground` | `48,228.543` / `52.432` / `28.800` | `48,229` / `52` / `29` | Exact |
| `withdraw_past_dry` | `12,237.433` / `8,417.424` / `1,200.000` | `12,237` / `8,417` / `1,200` | Exact |
| `knot_below_bed` | `12,695.562` / `9,073.228` / `1,200.000` | `12,696` / `9,073` / `1,200` | Exact |
| `dry_step_skipped` | `3,600.000` / `3,600.000` / `1,200.000` | `3,600` / `3,600` / `1,200` | Exact |
| `zero_slope_isolated` | `900.000` / `9.551` / `3.826` | `900` / `9.6` / `3.8` | Exact |
| `table_scaled` | `48,330.074` / `64.424` / `32.046` | `48,330` / `64` / `32` | Exact |
| `table_clustered` | `48,313.401` / `60.986` / `28.524` | `48,313` / `61` / `29` | Exact |
| `table_clustered_deep` | `1,012,755.259` / `1.302` / `1.302` | `1,012,755` / `1.3` / `1.3` | Exact |

All other numbers across `evidence/fast_unsteady_v060/README.md` (Rows 1–10, Krylov table, all 7 released-program rows, `subgrid_theta_06` booking split `−7,383.021` / `−1.320e-10` with outlet flow `1.4e-16` at step 1 and `1.1e-11` at step 240, `20` vs. `60` iteration limits verified at `crates/fast-unsteady-cli/tests/common/channel.rs:456` and `probes/fast_unsteady_v060/src/trace.rs:120`), `Spec/MassConservationKrylov.lean`, and `domains/mass_conservation_krylov/README.md` (`15` frozen theorems in `comparator.json`, explicit `"What Lean Does NOT Prove"` table) match the receipts and engine source. No unfavourable runs are omitted: the 9 library runs outside the `"Where the water comes from"` table are the 3 Krylov runs (in their own table, `README.md:42-48`), the 2 refused runs (in Rows 3 and 3b, `README.md:28-29`), and 4 all-wet runs whose drift is rounding-only (`<= 2.9e-5 ft³`, covered in Rows 3b, 5, and 6).

---

## 4. Controls (`C2`, `C3`), Causal Claims & Hygiene

- **Control `C2` (`FLAGGED`)**: `high_ground` raises cell 15 and its incident faces `+20 ft` to bed `118.5 ft`; across all 24 steps, cell 15 stays at exact `0` depth, `0` conductance, `0` flux, `0` volume, and `0` residual while drying cells in the same run make `52.432 ft³`. All wetting/drying, forced-withdrawal, `knot_below_bed`, and `dry_step_skipped` failures are transparently quantified and attributed.
- **Control `C3` (`FLAGGED`)**: `library_zero_surface` is refused by `Geometry::open` (`"Mesh: invalid cell 0"`, `crates/fast-unsteady-2d/src/geometry.rs:246-253`); `zero_slope_anchored` verifies `MC.2c` (`13/13` systems exact-LDLᵀ SPD with all zero-slope cells wet-connected to positive-slope cells); `zero_slope_everywhere` verifies `MC.2d` (refused `"zero pivot at row 19"`, `1ᵀ A 1 = -9.095e-13`); `zero_slope_isolated` (`1,158` substitute-diagonal rows, up to `36` solves/step) and `zero_slope_light_rain` (`610` substitute-diagonal rows across `61` refused solves) faithfully report both convergence and refusal under the `dw.rs:1217` guard.
- **Causal claims**: Checked every mechanism statement against raw records: Row 1's `31.145 cfs` max `θ = 1` interior discharge gap (`table_scaled`, step 11, face 2 between cells `0` and `1`) occurs beside cells raised to their beds; Row 2's `0.8454 ft` max floor depth (`withdraw_past_dry`) and `109` floored cells at-bed (`0.0 ft³` volume change) vs. `16` below-bed (`375.0 ft³`) match raw traces; Row 5's `subgrid_theta_06` outlet starts and ends dry (`1.4e-16` and `1.1e-11 cfs`); `zero_slope_isolated` and `table_clustered_deep` both make their `cells_the_test_skips` water when cells drain below bed (cell 13 on even steps; cell 11 on step 24).
- **Leak scan & hygiene**:
  - `python -I -B scripts/leak_scan.py --root .` exited `0` with **`0` hits**.
  - Independent regex scan across all changed files found **`0`** drive letters, local paths, host names, private IPs, or personal/client names.
  - DCO `Signed-off-by:` trailer is present on commit `812a366531069ebb6b9d60c0f86e84511806b0a3`.

---

## 5. New Findings

None (`0` Blockers, `0` Majors, `0` Minors). Both lanes **`R-B`** and **`R-F`** are **`CLEAR`**.
