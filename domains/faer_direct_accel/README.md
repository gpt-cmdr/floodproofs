# FloodLean Domain: `domains/faer_direct_accel` (`FloodLeanFaerDirectAccel`)

Standalone Lean `v4.36.0` package and paired `L2` executable probe suite for accelerated sparse direct solvers (`Eq-F32-LLT-PCG`, chord-Newton / cached-factor PCG safety, and subtree-parallel elimination-tree Cholesky determinism), isolated with its own `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `spec/headline.txt`, and `spec/SHA256SUMS.txt`.

> **Toolchain & Epistemic Status (`KERNEL-VERIFIED (EXACT ARITHMETIC)` — Tier A):**
> All 21 Lean `v4.36.0` theorems (`Spec/`, `Challenge/`, `Proof/`, `Witness/`) passed public Linux Tier A `bubblewrap --paranoid` verification (`leanchecker` + `lake comparator --paranoid` + `AxiomAudit.lean`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only, `0` `sorry`, `0` `native_decide`), recorded in [`registry/certificates/20261210T163908Z-117d5feb.json`](../../registry/certificates/20261210T163908Z-117d5feb.json) (`2026-12-10`, `FORMAL_TREE_SHA256 = 117d5feb25b728ac977db64bc3eb67027d7fccf2328a61e68aef392bc4440935`; frozen files unchanged since certification). All 10 paired Python `L2` probes pass locally, and `CN.1` is additionally paired with compiled-engine `L2` probes against `ras-commander-fast-unsteady` (`main @ 25f84f70` and `fix/dw-strict-volume-and-fenchel-g1 @ 908b4bbd`).

**Author & Attribution:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID: [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Dual Licensing:** Lean specifications, proofs, witnesses, and Python probes are **MIT** (`LICENSE`); this documentation is **CC-BY-4.0** (`LICENSE-DOCS`).

---

## Frozen Theorem Suites (21 Theorems Total, 7 Hypothesis Bundles, 7 Witnesses)

| Module | Theorems | `L1` Exact Arithmetic | `L2` Executable Probes | `L3` Trace Replay | `L4` Float Bounds |
| :--- | :---: | :--- | :--- | :---: | :---: |
| **`SymmetricEquilibration`** (`Eq-F32-LLT-PCG` diagonal congruence) | **8** | **Tier A `KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`20261210T163908Z-117d5feb`) | **`L2` PASS** (4/4 probes) | Not yet attempted | Not yet attempted |
| **`ChordNewtonRootEquivalence`** (residual gate, coercive root uniqueness & linear contraction) | **8** | **Tier A `KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`20261210T163908Z-117d5feb`) | **`L2` PASS** (3/3 Python probes); compiled `25f84f70`/`908b4bbd` runs are control and falsifier outcomes (opt-in modes fixed in PR #67; default preserves native pass-0 bypass, see ledger row below) | Not yet attempted | Not yet attempted |
| **`SubtreeDisjointCommutativity`** (e-tree bitwise schedule invariance) | **5** | **Tier A `KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`20261210T163908Z-117d5feb`) | **`L2` PASS** (3/3 probes) | Not yet attempted | Not yet attempted |

> **Scope clarification for `ChordNewtonRootEquivalence`:** `CN.1` (`residual_gate_conservation_bound`) holds for *any* iterate `z` whatsoever that passes `|F z i| ≤ ε` (independent of which linear solver or cached preconditioner produced `z`). Root equivalence across two iterates `z₁, z₂` is proved explicitly under an `l_inf`-coercivity bundle `CoerciveResidualValid F α` (`CN.2b`: `|z₁ i - z₂ i| ≤ (ε₁ + ε₂) / α`; `CN.2c`: `z₁ = z₂` at `ε₁ = ε₂ = 0`).

### Package Layout

- `FloodLeanFaerDirectAccel/Spec/` — Frozen trusted definitions with FloodLean v2.2 **Abstraction & Placeholder Ledgers** (`SymmetricEquilibration.lean`, `ChordNewtonRootEquivalence.lean`, `SubtreeDisjointCommutativity.lean`).
- `Challenge/` & `Challenge.lean` — Frozen theorem statements checked by `lake comparator`.
- `FloodLeanFaerDirectAccel/Proof/` — Zero-`sorry` Lean `v4.36.0` proofs with FloodLean v2.2 proof-plan headers and explicit `first_unjustified_step` annotations.
- `FloodLeanFaerDirectAccel/Witness/` — Concrete non-vacuity witnesses (`2x2` SPD M-matrix `[[4, -1], [-1, 9]]`, `2`-cell mass-balance root inhabiting both `ε = 1/1000` and `ε = 0`, coupled `2`-cell coercive M-matrix `[[2, -1/2], [-1/2, 2]]` with `α = 3/2`, scalar/matrix contraction witnesses, disjoint column-operator witness) audited by `gate/AxiomAudit.lean`.
- `probes/verify_faer_accel_l2.py` — Paired executable Python (`numpy` + `fractions` + `concurrent.futures`) magnitude, floating-point rounding, and boundary falsifier probes.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest.

---

## Abstraction & Placeholder Ledger Summary (FloodLean v2.2 §1 Rule 8)

Every abstract parameter, skipped branch, and boundary override declared in the three `Spec/*.lean` headers is paired with an executable probe in `probes/verify_faer_accel_l2.py`:

| Module | Placeholder / Omitted Mechanism | Kind | Paired `L2` Probe | Observed Local `L2` Outcome |
| :--- | :--- | :--- | :--- | :--- |
| `SymmetricEquilibration` | Exact `A : n → n → ℝ` matrix entries & heterogeneous scales | `abstract-input` | `probe_equilibration_condition_sweep` | Exact rational witness OK; scaling round-off sweep across `diag_span = 1e2..1e12` (`kappa_raw` up to `1.77e12`, invariant `kappa_hat = 30.33`): 2 PCG iters, `rel_res_orig <= 5.40e-15`, `rel_res_hat <= 7.39e-15`, `forward_err_inf <= 2.90e-10` |
| `SymmetricEquilibration` | Exact `s_i = 1 / sqrt(A_ii)` without IEEE-754 rounding | `abstract-input` | `probe_equilibration_sqrt_rounding_and_diag` | Max `|s_i^2 A_ii - 1|`: `2.22e-16` (`f64`), `1.79e-7` (`f32`) over `[1e-12, 1e12]` |
| `SymmetricEquilibration` | `f32` Cholesky cliff (`kappa(A_hat) >= 1e8` pivot loss or `f32` PCG stall) & automatic `f64` fallback | `skipped-branch` | `probe_equilibration_f32_cliff_and_f64_fallback` | `f32` PCG passes through `kappa_hat = 1e7`; `f32_nonpositive_pivot` fires at `1e8..1e12` (`f64` fallback gives `rel_res_orig <= 1.82e-18`, `rel_res_hat <= 2.85e-17`; forward error grows with conditioning to `3.45e-2` at `kappa_hat = 1e12`, confirming residual smallness != forward accuracy). Separate `64x64` SPD case (`kappa_hat = 4.94e7`, `ok_f32 = True`) triggers `f32_pcg_stall(iters=25)` and `f64` fallback recovers `rel_res_hat = 2.37e-16`, `forward_err_inf = 1.81e-9` |
| `SymmetricEquilibration` | Dry-cell zero / near-zero diagonal floor clamp (`A_ii <= diag_floor`) | `startup-override` | `probe_equilibration_near_zero_diagonal_guard` | Coupled 4x4 wet/dry M-matrix: unguarded `A_00 = 0` yields `inf`/`NaN`; `diag_floor = 1e-12` preserves symmetry & off-diagonal sign and wet-cell unit diagonal (`err = 0.0`), while explicitly forfeiting unit diagonal on clamped dry cells (`A_hat_00 = 0.0`, `A_hat_11 = 1e-3 < 1.0`) |
| `ChordNewtonRootEquivalence` | Exact nonlinear residual evaluation `F(z)` vs `f64` accumulation drift | `abstract-input` / `skipped-branch` | `probe_chord_newton_residual_gate_invariance` | Fresh Newton (3 iters) vs stale iter-0 Chord-Newton (8 iters): both pass `1e-12`, global defect `2.43e-13 <= 12*eps`, `root_diff_inf = 6.36e-14 <= cn2b_bound = 8.46e-14`; exact `Fraction` comparison bounds `f64` drift to `<= 1.74e-16` (~4 decades below `eps`) |
| `ChordNewtonRootEquivalence` | Frozen Jacobian `J` across wetting-front jumps (Control `C8`), `k_max` cap & `rho_crit` refactor trigger | `abstract-input` / `startup-override` | `probe_chord_newton_wetting_front_jump_c8` | Contraction regime `rho = 0.25` matches geometric bound; slow stale chord triggers `k_max = 6` refactor cap (`final_res = 5.91e-14`); nonlinear `C8` wetting jump gives `45.69x` residual jump (`rho_jump = 47.69`), tripping `rho_crit = 0.8` and converging to `2.56e-13` after refactoring `J(z_k)` |
| `ChordNewtonRootEquivalence` | `dw.rs:929` (now `dw.rs:1327-1402,1502,1807-1808` on `main @ 25f84f70`) pre-solve-in-tolerance inner-loop exit bypass (`accepted_before_correction`) | `skipped-branch` | `probe_chord_newton_pass0_exit_bypass_falsifier` + compiled `fast-unsteady-2d` `25f84f70` / `908b4bbd` suite | **Python model probe:** inner-loop bypass leaves post-wetting `residual_depth = 1.565`. **Compiled `main @ 25f84f70` binary (`faer` & `skyline`, English units `ft`/`cfs`/`ft³`, see [`docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md`](../../docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md)):** matched zero-inflow control (`0_control`) and linear cell (`1D_linear`) exit with `0.0 ft³` error; large jumps (`\|Δz\| >= stage_tol`, `Q_in = 1.0 cfs` or `dt = 2.0 s`) are **rescued by outer iteration 2** (`-5.58e-14 ft³` unless `max_iter = 1`), whereas sub-`stage_tol` dry-cell wetting across a subgrid kink (`1A_base`, `Q_in = 0.04 cfs`, `dt = 1.0 s`, `stage_tol = 0.01 ft`, `vol_tol = 0.005 ft`) exits after 1 solve (`status = 1`, stale `reported_res = 0.0 ft` vs. actual `6.65e-3 ft > vol_tol`) creating **`+0.664616 ft³` (`+1,661.54%`)** phantom mass (and **`+0.174672 ft³` / `+436.68%`** across an open interior face). At `25f84f70`, `strict_volume = true` at `vol_tol = 0.005 ft` (`C8-7`) still triggered the bypass via `RESIDUAL_AREA_FRACTION = 0.1`, and `fenchel_gate` (`G1`) skipped 100% of sub-threshold inflow (`0` solves, `-100%`). Both opt-in bugs are fixed on `fix/dw-strict-volume-and-fenchel-g1 @ 908b4bbd` (PR #67): unit test `strict_volume_rejects_pass0_subgrid_kink_overshoot` closes `C8-7` to `< 1e-9 ft³` and `EXP 2E` closes to `4.04e-9%` internal error while preserving default HEC-RAS 7.0.2 bitwise parity (`strict_volume` still allows post-solve residuals below `vol_tol * max(A_i, 0.1 * surface_area)`, as in `C8_5` and `EXP 2C`). |
| `SubtreeDisjointCommutativity` | Pure `Cols α` state map, sequential inner kernels, and dynamic multi-thread scheduler | `abstract-input` / `skipped-branch` | `probe_subtree_etree_schedule_bit_determinism` | 50/50 distinct sequential topological schedules AND 10/10 distinct real multi-threaded `ThreadPoolExecutor(max_workers=4)` runs on 15-col binary e-tree yield `0` ULP difference (`factor_residual_inf = 5.69e-16`) |
| `SubtreeDisjointCommutativity` | Parallel/reordered inner supernode floating-point reduction | `skipped-branch` | `probe_subtree_nonassociative_inner_reduction_boundary` | Reordered cancelling `f64` sum shifts `1.0` to `2.0`, confirming sequential inner kernels are required |
| `SubtreeDisjointCommutativity` | Ancestor separator barrier (`W_child cap R_parent != empty`) | `startup-override` | `probe_subtree_ancestor_dependency_ordering_falsifier` | Single-edge violation (`child=1 -> parent=8` with child 0 already run) corrupts Cholesky factor (`||L L^T - A||_inf = 3.79e-2`) |

---

## What Lean Does NOT Prove (`domains/faer_direct_accel`)

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **IEEE-754 `f32`/`f64` rounding, `sqrt` error, & cancellation** | No | Exact real-arithmetic proofs (`ℝ`) do not bound `f32` Cholesky pivot loss or PCG stall at high `kappa(A_hat)` or `f64` residual accumulation drift; tested empirically in `L2` probes (`L4` via `Init.Data.Float.Model` / `FloatLib` is future work). |
| **Diagonal floor clamps, `f64` fallback thresholds, & refactorization triggers** | No (outside modeled branch) | Guard clamps (`diag_floor`, which forfeit unit diagonal on clamped cells), `f32`-to-`f64` fallback logic (`f32_nonpositive_pivot` & `f32_pcg_stall`), and adaptive chord-Newton refactorization (`k_max` / `rho_crit`) are outside `L1` and verified via `L2` boundary probes. |
| **Nonlinear wetting-front Jacobian jumps & outer Newton loop branches** | No | `CN.3`–`CN.6` analyze linear frozen-Jacobian contraction (`rho < 1`); wetting-front jumps (Control `C8`) and the `dw.rs:929` pre-solve-in-tolerance exit bypass are explicitly falsified in `L2` probes. |
| **Parallel inner-supernode BLAS/SIMD non-associativity & shared-memory aliasing** | No | `ST.1`–`ST.5` assume pure deterministic sequential inner supernode kernels (`FootprintedOp`) without data races; inner-reduction non-associativity, multi-threaded `ThreadPoolExecutor` scheduling, and single-edge topological barrier violations are tested in `L2`. |
| **Public Tier A Linux multi-checker replay (`bubblewrap --paranoid` + SLSA)** | **Yes (Tier A)** | Recorded in [`registry/certificates/20261210T163908Z-117d5feb.json`](../../registry/certificates/20261210T163908Z-117d5feb.json) (`2026-12-10`, `FORMAL_TREE_SHA256 = 117d5feb...440935`); covers exact-arithmetic `Spec/` logic only, never compiled binary parity. |
| **Convergence on arbitrary real-world meshes, physical validation, or PE seal** | No | Code verification evidence (ASME V&V 20-2009 (R2021) / NASA-STD-7009B) only; never solution verification, physical validation, regulatory approval, or a Professional Engineer seal. |

---

## Verification Commands

```bash
# Paired L2 executable probes (zero bytecode pollution):
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/faer_direct_accel/probes/verify_faer_accel_l2.py

# Public Tier A (GitHub Actions Linux + bubblewrap --paranoid + SLSA Build Provenance):
# Run `.github/workflows/verify-domain.yml` with domain=faer_direct_accel

# Local Linux native bubblewrap / Docker (requires Lean v4.36.0 environment):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/faer_direct_accel
bash gate/runners/local_bwrap.sh --domain domains/faer_direct_accel
```
