# Kernel Acceptance Is Not Statement Fidelity: A Worked Hydraulic Explainer for FloodProofs

> **Draft Status & Claim Vocabulary (FloodProofs v2.2):**
> - **Formal `L1` domains cited:**
>   - [`domains/faer_direct_accel`](../domains/faer_direct_accel/README.md) (`CN.1` and 20 sibling theorems): **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** — Tier A Linux `bubblewrap --paranoid` pass certificate [`registry/certificates/20261210T163908Z-117d5feb.json`](../registry/certificates/20261210T163908Z-117d5feb.json) (`2026-12-10`, `FORMAL_TREE_SHA256 = 117d5feb...440935`; frozen files unchanged since certification).
>   - [`domains/subdomain_interface`](../domains/subdomain_interface/README.md) (`IF.2`, `IF.7`, and 35 sibling theorems): **`HYPOTHESIS`** (compiled locally on Windows; Linux Tier A `bubblewrap --paranoid` + SLSA attestation pending — the public `KERNEL-VERIFIED (EXACT ARITHMETIC)` label is **not** attached to `subdomain_interface`).
> - **Compiled-engine `L2` evidence (`ras-commander-fast-unsteady main @ 25f84f7057f58680af3a79c6c4962913ab7e92c4`, plus follow-on opt-in fixes on `fix/dw-strict-volume-and-fenchel-g1 @ 908b4bbd`):** `SURVIVED-CONTROLS` (`L2` compiled `fast-unsteady-2d` and `fast-unsteady` CLI tests with `faer` and `Skyline`, English units `ft` / `cfs` / `ft³` / `acre-ft`, SHA-256 hashed raw logs in local scratch artifacts; committed Python model probes live in `domains/faer_direct_accel/probes/verify_faer_accel_l2.py`).
> - **Scope framing (ASME VVUQ 1-2022 / Oberkampf & Roy 2010 / NASA-STD-7009B):** Code-verification evidence only; never solution verification, physical validation, regulatory approval, or a Professional Engineer (PE) seal.

---

## Plain-Language Executive Summary

A mathematical proof about a flood model can be completely airtight and still fail to protect a real simulation from creating or losing water. This explainer shows why using two concrete conservation rules and live runs of the compiled 2D diffusive-wave solver (`ras-commander-fast-unsteady`, `main @ 25f84f70`).

In plain physical terms, a 2D floodplain grid cell has an irregular bottom shaped by LiDAR terrain: a narrow low spot fills faster over its initial subgrid depth segment before widening across the cell floor. Under a synthetic stress case where a narrow trough widens abruptly after `0.001 ft`, a gentle trickle of water enters a dry cell, the solver takes a single linear step using the narrow bottom area, overshoots across the shelf into the wide part of the cell, and stops early because the wet cells already looked balanced *before* that step ran. Our smallest two-cell stress test turned `0.04 ft³` of real inflow into `0.705 ft³` of stored water — creating `0.665 ft³` (`+1,662%` of the inflow) out of thin air while reporting a `0.0 ft` residual and normal convergence. Conversely, when an opt-in early-skip rule (`Fenchel G1`) was turned on for a 20-second trickle of `0.03 cfs`, the solver skipped every single step and silently dropped 100% (`0.60 ft³`) of the hydrograph while leaving the receiving cells bone dry. During drainage, clamping a cell's water surface back up to its bed elevation added `4.89 ft³` of phantom water across five steps in default mode (cut to `0.197 ft³` under `strict_v0p005`); enabling the opt-in drying-mass correction (`ND-4`) closed the balance to `0.00%` by capping outflows, which changes the net boundary volume (`+0.004333 ft³` under `ND-4` versus `-4.8000 ft³` in default mode) rather than preserving the same drainage volume.

Practicing hydraulic engineers should never read "formally checked" as a blanket guarantee of mass balance on a production run. Always inspect the actual accepted-step water budget (ending storage minus starting storage minus net boundary volume), verify that subgrid wetting fronts and draining cells are not silently masking volume error, and note that semi-implicit runs (`theta = 0.6`) report end-of-step interior face flows that differ from the theta-weighted volumes actually moved across subdomain boundaries.

This explainer tests synthetic two-cell and four-cell subgrid meshes in the compiled Rust solver (`faer` and `Skyline`), verifies native HEC-RAS 7.0.2 parity head-to-head on the 354-cell `Chippewa_2D` diffusive-wave model, and measures real subgrid-trough prevalence on Louisiana (`Amite_WA3`) and Texas (`Spring`) Base Level Engineering (BLE) meshes in English units (`ft`, `cfs`, `ft³`, US survey feet). Full watershed BLE transient runs and Tier A Linux replay of `domains/subdomain_interface` are tracked separately.

---

## 1. Inspiration: Andrew Sutherland's Verification Process (`math.mit.edu/~drew/gln/`)

Andrew V. Sutherland's public verification page for the anonymous `constantterm/gln` Lean 4 library ([`https://math.mit.edu/~drew/gln/`](https://math.mit.edu/~drew/gln/)) separates formal verification into two cleanly distinct questions that map directly onto computational hydraulics:

1. **Isolated Replay (Kernel Acceptance):**
   - On a network-isolated build machine, the library is compiled and exported to an inert declaration stream (`lean4export` NDJSON).
   - On a separate, clean check machine that **never receives the original proof source code**, independent checking tools (`lake comparator`, Lean's kernel, and external checkers including `nanoda`, `con-leche`, and `con-ron` — Sutherland's page reports 6 of 8 checks passing, with both `con-ron` checks returning no verdict) verify that the inert export validly derives every theorem listed in `Challenge.lean` and `comparator.json` using only the three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - **What this establishes:** Logical validity of the proof tree *relative to the definitions in `Challenge.lean`*. It defends against tactics bugs, environment tampering, hidden axioms, and proof-script mistakes. *(This aligns directly with FloodProofs's Tier A / Tier A⁺ target in [`METHODOLOGY.md`](../METHODOLOGY.md) §4.)*
2. **Statement Fidelity (Human & Executable Audit):**
   - Even after isolated multi-checker replay passes with zero rejections, **no proof kernel can tell whether the custom definitions in `Challenge.lean` faithfully represent the intended mathematical object** (in `gln`, tens of thousands of lines of custom arithmetic-geometry definitions on top of Mathlib; in FloodProofs, the project-local `Spec/*.lean` definitions of hydraulic residual gates, interface fluxes, and rating curves).
   - In pure mathematics, statement fidelity requires expert human review of `Challenge.lean`. In computational hydraulics, we have an additional, decisive weapon: **executable `L2` controls and falsifiers run directly on the compiled solver binary**, paired line-for-line against the code-path assumptions omitted from `Spec/*.lean`.

```mermaid
flowchart LR
    subgraph L1["1. Kernel Acceptance (Sutherland Isolated Replay / FloodProofs Tier A+)"]
        S["Frozen Spec/ + Challenge.lean + comparator.json"]
        E["Inert NDJSON Export (network-cut build host)"]
        K["Fresh Check Host: Lean Kernel + External Checkers"]
        S --> E --> K
    end

    subgraph FID["2. Statement-Fidelity Bridge (Abstraction & Placeholder Ledger)"]
        A["Code-Path Assumptions NOT in Spec/"]
        A1["Wet-only mask + accepted_before_correction"]
        A2["RESIDUAL_AREA_FRACTION = 0.1 floor"]
        A3["finish_step bed clamp: stage.max(bed)"]
        A4["Fenchel G1 skip & theta=0.6 interior discharge"]
        A --> A1
        A --> A2
        A --> A3
        A --> A4
    end

    subgraph L2["3. Compiled L2 Controls (ras-commander-fast-unsteady @ 25f84f70)"]
        C0["Matched Zero-Inflow Control (0.0 ft^3 error)"]
        CF["Compiled Falsifiers: 1A (+1662%), 1B (+437%), 1E (+59.5%), B1-G1 (-100%)"]
        C0 --- CF
    end

    K -. "Proves logic of Spec/ ONLY" .-> FID
    FID --> L2
```

---

## 2. Three-Panel Worked Example (Frozen `L1` → Code-Path Assumptions → Compiled `L2`)

### Panel 1 — Frozen `L1` Statements (What Kernel Acceptance Guarantees)

FloodProofs freezes two clean exact-arithmetic conservation theorems across two isolated Lean `v4.36.0` packages (both restricting axioms in `comparator.json` strictly to `propext`, `Quot.sound`, `Classical.choice`):

1. **Exact-Residual Gate Conservation (`CN.1`, [`domains/faer_direct_accel`](../domains/faer_direct_accel/README.md), Tier A `KERNEL-VERIFIED (EXACT ARITHMETIC)`):**
   - Frozen [`Challenge/ChordNewtonRootEquivalence.lean`](../domains/faer_direct_accel/Challenge/ChordNewtonRootEquivalence.lean) (SHA-256 `4e0f24eb...f3b7f7`) & [`Spec/ChordNewtonRootEquivalence.lean`](../domains/faer_direct_accel/FloodLeanFaerDirectAccel/Spec/ChordNewtonRootEquivalence.lean) (SHA-256 `83303ec9...5db734a`):
     ```lean
     theorem residual_gate_conservation_bound {n : Type*} [Fintype n]
         (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (ε : ℝ)
         (h : ResidualGateValid F storageDiff netFlux source z ε) :
         (∀ i, |cellMassDefect storageDiff netFlux source z i| ≤ ε) ∧
         globalMassDefect (F z) ≤ (Fintype.card n : ℝ) * ε
     ```
   - **What it guarantees:** Whenever *every* cell `i` satisfies `|F(z)_i| ≤ ε` for the exact balance `F(z)_i = ΔV_i + Q_net,i − S_i`, the global mass defect is unconditionally bounded by `|n| · ε`, regardless of which linear solver or cached preconditioner produced `z`.
2. **Skew-Symmetric Interface Conservation (`IF.2` & `IF.7`, [`domains/subdomain_interface`](../domains/subdomain_interface/README.md), `HYPOTHESIS` — Tier A pending):**
   - Frozen [`Challenge/InterfaceFluxConservation.lean`](../domains/subdomain_interface/Challenge/InterfaceFluxConservation.lean) (SHA-256 `96df63b2...cfd1ef`) & [`Spec/InterfaceFluxConservation.lean`](../domains/subdomain_interface/FloodLeanSubdomainInterface/Spec/InterfaceFluxConservation.lean) (SHA-256 `43af4ea1...19d942c`):
     ```lean
     theorem global_mass_conservation {n : Type*} [Fintype n] (q : n → n → ℝ) (dt : ℝ)
         (h : SkewInterfaceExchange q dt) (V b : n → ℝ) :
         totalVolume (stepVolume V b q dt) - totalVolume V = dt * ∑ i, b i

     theorem subdomain_balance {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
         (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ)
         (V b : n → ℝ) (s : σ) :
         subdomainVolume part (stepVolume V b q dt) s - subdomainVolume part V s =
           dt * (subdomainForcing part b s -
             ∑ t ∈ Finset.univ.erase s, interfaceFlux part q s t)
     ```
   - **What it guarantees:** Whenever every interior face carries one skew-symmetric flux `q_ij = -q_ji` and each cell's new volume equals `V_i + dt · (b_i − ∑_j q_ij)`, both the global and every per-subdomain mass balance close with **zero** error.

---

### Panel 2 — Code-Path Assumptions (`ras-commander-fast-unsteady main @ 25f84f70`)

Inspecting the compiled production solver (`crates/fast-unsteady-2d/src/dw.rs` and `crates/fast-unsteady-2d/src/drying.rs` at `25f84f7057f58680af3a79c6c4962913ab7e92c4`) exposes **six concrete code-path mechanisms** that sit outside the frozen `L1` hypotheses `ResidualGateValid` and `SkewInterfaceExchange`:

| # | Mechanism in `dw.rs` / `drying.rs` (`25f84f70`) | Source Anchor | How It Departs From the Frozen `L1` Statement |
| :-: | :--- | :--- | :--- |
| **1** | **Wet-only residual mask** (`strict_volume = false`, default for HEC-RAS parity) | `dw.rs:1328-1331`, `dw.rs:2306-2310` | `residual_depth` scans only cells with `stage[i] > bed[i]`; dry cells (`stage[i] <= bed[i]`) with nonzero inflow or draining overdraft are invisible to the default gate. |
| **2** | **Pre-solve `accepted_before_correction` inner-loop bypass + `RESIDUAL_AREA_FRACTION = 0.1`** | `dw.rs:1338-1402`, `dw.rs:1807-1808`, `dw.rs:1286` | If pre-solve `residual_depth.0 < volume_tolerance`, the solver caches `accepted_before_correction` and skips the post-solve residual test after solve 0. Because `residual_area[i] = area.max(0.1 * surface_area)` shrinks the pre-solve depth residual on narrow subgrid troughs, at `25f84f70` this fired **even with `strict_volume = true` or a pre-wetted cell** (`C8-4`, `C8-7`). *(Fixed for `strict_volume` on `fix/dw-strict-volume-and-fenchel-g1 @ 908b4bbd`; default stays unchanged for HEC-RAS parity.)* |
| **3** | **Outer-loop `stage_converged` rescue threshold** | `dw.rs:1502-1509` | Large pass-0 wetting jumps (`\|Δz\| >= stage_tolerance`) fail `stage_converged`, forcing outer iteration 2 (which rescues mass balance unless `max_iterations == 1`). Small jumps (`\|Δz\| < stage_tolerance`) pass `stage_converged` and exit immediately with `status = 1` and stale `reported_res = 0.0 ft`. |
| **4** | **Post-acceptance positivity bed clamp (`finish_step`)** | `dw.rs:1998-2046` | After acceptance, `stage[i] = stage[i].max(bed[i])` lifts overdrawn cells back to bed without reducing the outflow already booked on faces (`ND-4` default behavior). |
| **5** | **Opt-in `ND-4` (`conserve_drying = true`) stage inversion** | `dw.rs:1945-1983`, `drying.rs:84-185` | `drying::close` caps outflows on overdrawn cells and inverts `stage_of` to enforce exact cellwise volume closure (`0.00%` error), but on a pass-0-bypassed *wetting* cell coupled across an interior face (`Suite A`), resetting `stage` without re-solving the interior face breaks head-discharge consistency (`Q_reported != k · Δz_final`). |
| **6** | **Opt-in `Fenchel G1` zero-solve skip & `theta < 1` interior face discharge reporting** | `dw.rs:1375-1388`, `dw.rs:2020-2035` | (a) At `25f84f70`, `fenchel_first` (`G1`) tested wet-masked `residual_depth` and `fenchel_certificate < kappa * stage_tol`; when a dry or wet cell received a gentle trickle `< kappa * stage_tol * A_i`, `G1` skipped solve 0 and dropped 100% of inflow. *(G1 removed and `strict_volume` closes G2 on `fix/dw-strict-volume-and-fenchel-g1 @ 908b4bbd`.)* (b) Under `theta = 0.6`, `finish_step` applies `stage_difference(theta, ...)` only to `FaceTerm::Stage`, reporting `FaceTerm::Interior` at end-of-step `z_final` rather than the theta-weighted flux actually solved — causing per-subdomain balances (`IF.7`) computed from reported `step.discharge` to show equal-and-opposite offsets (`±1.072 ft³` on `nd4`) even when global mass closes to `-7.00e-14 ft³`. |

---

### Panel 3 — Compiled `L2` Controls & Multi-Step Subdomain Ledger (`25f84f70`)

All compiled runs below executed the `ras-commander-fast-unsteady-2d` library (`main @ 25f84f70`, production `DiffusionWave::step` with `faer_solver()` and `SkylineSolver`) in local scratch test harnesses (not committed to `floodlean`; raw logs and hashes are archived locally under `SHA256SUMS.txt`). A read-only `#[cfg(test)]` trace observer recorded per-pass branches and pre-clamp stages while asserting **bitwise identity** (`to_bits()`) against the uninstrumented path. Committed Python model-level probes remain runnable directly in [`domains/faer_direct_accel/probes/verify_faer_accel_l2.py`](../domains/faer_direct_accel/probes/verify_faer_accel_l2.py).

- **Units & BLE CRS convention:** All geometry and balances use HEC-RAS US Customary English units (`ft`, `ft²`, `cfs`, `ft³`, `acre-ft = ft³ / 43,560`). For BLE models using a projected State Plane CRS in **US survey feet**, preserve US survey feet (`1 US survey ft = 1200/3937 m`) end-to-end when porting these synthetic meshes to real BLE HDFs.
- **Mesh fixtures:**
  - *2-cell mesh (`Suite A` & single-step `0`/`1A`–`C8`):* `100 ft²/cell`, `S0 = {cell 0}` (`bed 100.0 ft`, linear `100 ft²`), `S1 = {cell 1}` (`bed 100.5 ft`, subgrid kink `[100.5, 0] → [100.501, 0.005] → [102.501, 200.005]`, `A_dry ≈ 5.002748 ft²` in `f32` HTAB → `A_wet = 100 ft²`), interface `f2 = [0, 1]`.
  - *4-cell 2-subdomain strip (`Suites B0, B1, C`):* `100 ft²/cell`, `S0 = {0, 1}` (`beds 100.0 ft`, linear), `S1 = {2, 3}` (`beds 100.5 ft`, same subgrid kink), interior conductances `k = 10 ft²/s`, subdomain interface `f2 = [1, 2]`, `dt = 1.0 s`, `stage_tol = 0.01 ft`.

#### Table 3A — Single-Step Control, Neutral Cases, and Falsifiers (2-Cell Mesh, `dt = 1.0 s`, `theta = 1.0`, `vol_tol = 0.005 ft` unless noted; excerpt of 19 logged cases)

| Case | Mode / Variation | Branch (`inner` → `outer`) | Solves / Status | Reported vs. Actual Post-Solve `wet_d` (`ft`) | `ΔS` vs. `V_bc_net` (`ft³`) | Water-Budget Error (`ft³` / `%`) |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **`0_control`** | `Q_in = 0.0 cfs` (matched control) | `zero_balance_early_accept` → `stage_converged` | `0` / `7` | `0` vs. `0` | `0` vs. `0` | **`0.000000`** (exact early accept) |
| **`1D_linear`** | Linear cell 1 (no subgrid kink, `Q_in = +0.04 cfs`) | `accepted_before_correction_bypass` → `stage_converged` | `1` / `1` | `0` vs. `0` | `+0.040000` vs. `+0.040000` | **`0.000000`** (`0.00%`, neutral control: constant slope makes pass 0 exact) |
| **`1A_base`** | `Q_in = +0.04 cfs` (uncoupled, `faer` & `skyline`) | `accepted_before_correction_bypass` → `stage_converged` | `1` / `1` | **`0`** vs. **`6.65e-3`** | `+0.704616` vs. `+0.040000` | **`+0.664616`** (**`+1,661.54%`**; exceeds `vol_tol = 0.005 ft`) |
| **`C8_5`** | `1A` with HEC-RAS default `vol_tol = 0.01 ft` | `accepted_before_correction_bypass` → `stage_converged` | `1` / `1` | `0` vs. `6.65e-3` | `+0.704616` vs. `+0.040000` | `+0.664616` (post-solve `6.65e-3 ft` sits **within** `vol_tol = 0.01 ft`) |
| **`1C_large`** | `Q_in = +1.00 cfs` (`dz0 = 0.20 >= 0.01`) | `bypass` (o=1) → **`outer2` rescue** | `3` / `7` | `5.58e-16` vs. `5.58e-16` | `+1.000000` vs. `+1.000000` | **`-5.58e-14`** (`0.00%`) |
| **`C8-2`** | `dt = 2.0 s` on `1A` (`dz0 = 0.016 >= 0.01`) | `bypass` (o=1) → **`outer2` rescue** | `3` / `7` | `5.28e-15` vs. `5.28e-15` | `+0.080000` vs. `+0.080000` | **`-5.28e-13`** (`0.00%`, non-monotone vs `dt=1s`) |
| **`C8-7`** | `strict_volume = true` at `vol_tol = 0.005` (`25f84f70`) | `accepted_before_correction_bypass` → `stage_converged` | `1` / `1` | `4.00e-3` vs. `6.65e-3` | `+0.704616` vs. `+0.040000` | **`+0.664616`** (**`+1,661.54%`**; fixed on `908b4bbd` → `0.00%`) |
| **`C8-6b`** | `strict_volume = true` at `vol_tol = 0.001` | `post_solve_residual_depth_converged` | `2` / `1` | `6.87e-15` vs. `6.87e-15` | `+0.040000` vs. `+0.040000` | **`+6.87e-13`** (`0.00%`) |
| **`1E_clamp`** | Draining `prev_c1=100.505`, `Q_out=1.0` (default) | `post_solve` + bed clamp (`+0.005 ft`) | `1` / `7` | `0` vs. `0` (c1 dry) | `-0.405055` vs. `-1.000000` | **`+0.594945`** (**`+59.49%`**) |
| **`1E_nd4`** | Draining + `conserve_drying = true` | `post_solve` + `drying::close` | `1` / `7` | `0` (`Q_out` capped `0.4051`) | `-0.405055` vs. `-0.405055` | **`+5.55e-17`** (`0.00%`) |
| **`C8-9`** | `fenchel_gate = Some(1.0)` on `1A` (`25f84f70`) | `fenchel_g1_zero_solve_skip` | **`0`** / `7` | `0` vs. `0` (c1 stays dry) | `0.000000` vs. `+0.040000` | **`-0.040000`** (**`-100.00%`**; fixed on `908b4bbd`) |

#### Table 3B — Coupled Interface & 20-Step 2-Subdomain Conservation Ledger (Priority-Order Step Attribution)

In every row below, the harness check `|Q(S0→S1) + Q(S1→S0)| == 0.0 cfs` verifies single-valued face-discharge storage and opposite cell-face orientation signs (`+1`/`-1`) on the shared interior face (it checks orientation consistency rather than an independent two-sided flux calculation of `IF.3`/`IF.8`). Step-level attribution columns classify each step by priority order (`g1` → `clamp` → `bypass` → `other`), and the `bypass` step counter counts only steps whose step water-budget error exceeds `1e-9 ft³` (so `nd4_conserve_dry` reports `0` even when pass-0 bypass fired before `drying::close` closed the step's mass error).

| Suite & Mode | Solves (`bypass` / `clamp` / `g1`) | `ΔS_total` (`ft³`) [`S0`, `S1`] | `V_bc_net` (`ft³`) | `∫Q(S0→S1)dt` (`ft³`) | Global Error (`ft³` / `%`) | Step-Priority Attribution (`bypass` / `clamp` / `g1` / `other`, `ft³`) | Subdomain Err `[S0, S1]` (`ft³`) | Max Interface `\|Q_rep − k·Δz\|` (`cfs` / `%`) |
| :--- | :---: | :--- | :---: | :---: | :--- | :--- | :--- | :--- |
| **A (`1B` 1-step, `θ=1`)** `default` / `strict_0p005` | `1` (`1`/`0`/`0`) | `+0.214672` [`+0.0258`, `+0.1889`] | `+0.0400` | `-0.025801` | **`+0.174672`** (`+436.7%`) | `+0.174672` / `0` / `0` / `0` | `[0, +0.174672]` | `0.0` (`0.0%`) |
| **A (`1B`)** `strict_v0p001_ref` | `2` (`0`/`0`/`0`) | `+0.040000` [`+0.0112`, `+0.0288`] | `+0.0400` | `-0.011245` | **`+4.04e-13`** (`0.00%`) | `0` / `0` / `0` / `+4.04e-13` | `[0, 0]` | `0.0` (`0.0%`) |
| **A (`1B`)** `nd4_conserve_dry` | `1` (`0`/`0`/`0`) | `+0.040000` [`+0.0258`, `+0.0142`] | `+0.0400` | `-0.025801` | **`+2.96e-13`** (`0.00%`) | `0` / `0` / `0` / `+2.96e-13` | `[0, 0]` | **`1.747e-2`** (**`67.7%`**) |
| **A (`1B`)** `fenchel_g1_k1` | `0` (`0`/`0`/`1`) | `+0.000000` [`0`, `0`] | `+0.0400` | `0.000000` | **`-0.040000`** (`-100.0%`) | `0` / `0` / `-0.040000` / `0` | `[0, -0.040000]` | `0.0` (`0.0%`) |
| **B0 (20-step zero ctrl)** all 5 modes | `0` (`0`/`0`/`0`) | `0.000000` [`0`, `0`] | `0.0000` | `0.000000` | **`0.000000`** (`N/A`) | `0` / `0` / `0` / `0` | `[0, 0]` | `0.0` (`0.0%`) |
| **B1 (20-step `+0.03 cfs`, `θ=1`)** `default` / `strict_0p005` | `20` (`1`/`0`/`0`) | `+0.780995` [`+0.2250`, `+0.5560`] | `+0.6000` | `-0.225015` | **`+0.180995`** (`+30.17%`) | `+0.180995` / `0` / `0` / `1.5e-12` | `[0, +0.180995]` | `0.0` (`0.0%`) |
| **B1** `strict_v0p001_ref` | `21` (`1`/`0`/`0`) | `+0.613179` [`+0.1732`, `+0.4400`] | `+0.6000` | `-0.173203` | **`+0.013179`** (`+2.20%`) | `+0.003633` / `0` / `0` / `+0.00955` | `[0, +0.013179]` | `0.0` (`0.0%`) |
| **B1** `nd4_conserve_dry` | `20` (`0`/`0`/`0`) | `+0.600000` [`+0.1698`, `+0.4302`] | `+0.6000` | `-0.169805` | **`+4.43e-12`** (`0.00%`) | `0` / `0` / `0` / `+4.43e-12` | `[0, 0]` | **`6.579e-3`** (**`82.0%`**) |
| **B1** `fenchel_g1_k1` | **`0`** (`0`/`0`/`20`) | **`0.000000`** [`0`, `0`] | `+0.6000` | `0.000000` | **`-0.600000`** (**`-100.0%`**) | `0` / `0` / **`-0.600000`** / `0` | `[0, -0.600000]` | `0.0` (`0.0%`) |
| **C (20-step wet+drain, `θ=0.6`)** `default` | `30` (`1`/`5`/`0`) | `+0.484523` [`+0.4845`, `0`] | `-4.8000` | `-1.168869` | **`+5.284523`** (`+110.1%`) | `+0.394283` / `+4.890240` / `0` / `4e-13` | `[-0.684, +5.969]` | `0.0` (`0.0%`) |
| **C** `strict_v0p005` | `72` (`1`/`5`/`0`) | `-4.208961` [`-4.2090`, `0`] | `-4.8000` | `-2.036727` | **`+0.591039`** (`+12.31%`) | `+0.394283` / `+0.196757` / `0` / `4e-13` | `[-6.246, +6.837]` | `0.0` (`0.0%`) |
| **C** `strict_v0p001_ref` | `94` (`1`/`6`/`0`) | `-4.738696` [`-4.7387`, `0`] | `-4.8000` | `-2.056343` | **`+0.061304`** (`+1.28%`) | `+0.003491` / `+0.050396` / `0` / `+7.4e-3` | `[-6.795, +6.856]` | `0.0` (`0.0%`) |
| **C** `nd4_conserve_dry` | `29` (`0`/`6`/`0`) | `+0.004333` [`+0.0043`, `0`] | `+0.004333` | `-1.076509` | **`-7.00e-14`** (`0.00%`) | `0` / `0` / `0` / `-7.0e-14` | **`[-1.072, +1.072]`**† | **`8.127e-3`** (**`38.7%`**)‡ |
| **C** `fenchel_g1_k1` | `16` (`0`/`6`/`5`) | `-0.050210` [`-0.0502`, `0`] | `-4.8000` | `-1.020335` | **`+4.749790`** (`+98.95%`) | `0` / `+4.949790` / **`-0.200000`** / `-1e-12` | `[-1.071, +5.820]` | `0.0` (`0.0%`) |

† **Per-subdomain `theta = 0.6` reporting finding:** On `nd4_conserve_dry`, global water balance closes to `-7.00e-14 ft³` while integrating `step.discharge[iface]` across the `S0 | S1` interface yields exact equal-and-opposite subdomain offsets (`S0_err = -1.072176 ft³`, `S1_err = +1.072176 ft³`), because `dw.rs:2020-2035` reports `FaceTerm::Interior` at end-of-step `z_final` rather than the `theta`-weighted (`0.6·z_end + 0.4·z_start`) volume solved by the linear system. On `strict_v0p001_ref`, the same `theta = 0.6` interface reporting combines with the `+0.061304 ft³` global error to produce `S0_err = -6.795040 ft³` and `S1_err = +6.856343 ft³`.
‡ In Suite C `nd4_conserve_dry`, `38.7%` is the maximum per-step interface mismatch `|Q_rep - k*Δz_final|` over all 20 wet+drain steps (occurring after `drying::close` stage adjustment; not restricted to bypassed wetting steps).

#### Verification Receipts (Raw Logs Archived in Local Scratch Manifest, LF `SHA256SUMS.txt`)

| Artifact | SHA-256 | Notes |
| :--- | :--- | :--- |
| `dry_cell_probe_25f84f70.log` | `56aa06507f7081191e179e638a6517d175cbb67f5d489dfaa8bc178202d0f9c0` | **19** single-step base/control/`C8` cases (`faer` + `skyline`) on `main @ 25f84f70` |
| `subdomain_ledger_25f84f70.log` | `4586bbe19031b9b5156b7188c622cd7b504a4b05f764f3c7d1c73d4600c2aae0` | Suites A, B0, B1, C (20 runs across 5 solver modes) on `main @ 25f84f70` |
| `ras702_parity_25f84f70.log` | `64df6a5b5e3e3203d7b0d65dc02d5ef759193e9a34ba1445893ac1064cb9aa66` | Native HEC-RAS 7.0.2 vs. `fast-unsteady` (`25f84f70`, `--features faer`) on `Chippewa_2D` DW (`EXP 1`, `2A`, `2B`) |
| `ras702_dry_1a_25f84f70.log` | `44aab6f442e50654472536a88d69f9c0027d78fb3e8eaa03fff51d81a6702e21` | Native HEC-RAS 7.0.2 vs. `fast-unsteady` (`25f84f70`) dry-start `1A` shelf (`EXP 2C`) & unmodified `Chippewa_2D` HTAB (`EXP 2D`) |
| `ble_htab_audit.log` | `934c3d1414bd3a4408793f434b25d9bcc5324a535b1652971baa0faf7ce89099` | Read-only HTAB `A_cell / A_dry` and first-segment `dz` prevalence audit on `Amite_WA3` (`300,219` physical / `299,934` valid) and `Spring` (`340,882` / `339,615` valid) |
| `verify_fix_chippewa_after.log` | `ba7490bed7c53978f9acb9a62ac5ed043189de70714c69e8e6ffc159f639aaf1` | Post-fix (`908b4bbd`, logged binary SHA-256 `a02d01cbc79fc74bbc8be4ba4f6828f36c2926d946135d91b1472827ddb5aba4`) `EXP 1`–`2D` comparison against cached native HEC-RAS 7.0.2 HDFs |
| `verify_fix_exp2e_after.log` | `d72135198f133f29b797ab9d722c631598702ae146f1e97db1a32e09efa81de3` | Post-fix (`908b4bbd`, logged binary SHA-256 `a02d01cb...aba4`) `EXP 2E` (`100×` synthetic shelf, `Q = 4 cfs`, `vol_tol = 0.005 ft`) |
| `verify_nd6_rascmdr.log` | `a2074b943102d7e6cc80bfc7f548cc2fafcec88200ba1a15856ba95f0a01f27a` | Attempted native HEC-RAS 7.0.2 `RasCmdr.compute_plan` run on patched `EXP 2E` (`Pass 1` unmodified succeeded; `Pass 2` with `Run HTab=0` returned `False` in `READ_UN_HDF_XS_TAB`) |
| `verify_nd6_ras66.log` | `1e418a98a8a3e363fbc22d886e7c6e63a8fc81360d36133806a97c83e82b2af6` | Attempted native HEC-RAS 6.6 `RasCmdr.compute_plan` run on patched `EXP 2E` (returned `False`, verification failed before unsteady completion) |

---

## 3. Native HEC-RAS 7.0.2 Parity & Real BLE Subgrid-Kink Audit

To separate behavior inherited from native HEC-RAS 7.0.2 from bugs in Fast Unsteady's own opt-in modes, we audited two real US Customary BLE models (`NAD83` State Plane in **US survey feet**, `UNIT["Foot_US", 0.3048006096012192]`) and compared native HEC-RAS 7.0.2 against compiled `fast-unsteady` (`main @ 25f84f70` and fix branch `908b4bbd`, `--features faer`) on the 354-cell `Chippewa_2D` diffusive-wave model (English units `ft`/`cfs`/`ft³`/`ac-ft`):

- **Real BLE subgrid-trough ratio and thickness audit (`ble_htab_audit.log`):**
  - *Louisiana LWI BLE (`Amite_WA3`, `NAD_1983_StatePlane_Louisiana_North_FIPS_1701_Feet`, `300,219` physical cells / `299,934` with positive first-segment `dz, dV`):* `A_cell / A_dry` median `1,403.3×`, p90 `6,122.4×`, p99 `12,526.4×`; **`99.80%` (`299,321 / 299,934`) exceed `10×`**, `96.78%` (`290,288`) exceed `100×`. First-segment thickness: median `dz = 0.0491 ft`; only **`13 / 299,934` cells** combine `ratio >= 20×` with `dz < 0.01 ft`.
  - *Texas eBFE BLE (`Spring`, `NAD_1983_StatePlane_Texas_South_Central_FIPS_4204_Feet`, `340,882` physical cells / `339,615` valid):* `A_cell / A_dry` median `100.1×`, p90 `109.1×`, p99 `130.8×`; **`98.02%` (`332,880 / 339,615`) exceed `10×`**, `75.94%` (`257,911`) exceed `100×`. First-segment thickness: median `dz = 0.5213 ft`; **`0 / 339,615` cells** combine `ratio >= 20×` with `dz < 0.01 ft`.
  - **What this establishes and what it does NOT:** The `A_cell / A_dry` ratios confirm that `RESIDUAL_AREA_FRACTION = 0.1` exceeds the true dry-bed slope on `98%–99.8%` of real BLE cells. However, the `0.001 ft` dry-start shelf used in `1A` / `EXP 2C` / `EXP 2E` is a **synthetic stress case**, not representative of typical dry-bed first-segment thickness: real median `dz` (`0.0491 ft` / `0.5213 ft`) exceeds `stage_tol = 0.01 ft` (consistent with unmodified `Chippewa_2D` cell 342 in `EXP 2D`, which has `104.2×` ratio over `dz = 0.365 ft` and only `+0.02%` step-1 error). Partly filled troughs approaching an upper HTAB knot can still cross a slope jump within `< stage_tol`, which requires full transient BLE testing to quantify.

| Experiment (`Chippewa_2D` DW, `354` cells) | Native HEC-RAS 7.0.2 | `fast-unsteady` `default` (`25f84f70` & `908b4bbd` unless noted) | `strict_volume` (`=1`) | `nd4` (`--correct-drying-cell-mass`) | `fenchel_gate` (`=1`) | Interpretation (Zero Cherry-Picking) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`EXP 1`** (Unmodified 2 h, `60×2 min`) | `4.76e-5 ac-ft` (`1.20e-6%`) | **`0.0 ft` diff (`21,899/21,899` bitwise)**; `5.05e-5 ac-ft` | Bitwise identical (`21,899/21,899`) | `max diff 4.46e-3 ft`; `-1.21e-9 ac-ft` | `g2=19`; `max diff 1.10e-3 ft`, **`0.0448 ac-ft` (`888×` error jump, `0.00113%`)** | Native parity verified; `G2` bounds stage (`1.1e-3 ft`) while leaving `~1,951 ft³` unpolished outer-1 residual |
| **`EXP 2A`** (Unmodified HTAB, wet start, `Q=15 cfs`, `60×1 s`) | `dS = +808.3 ft³`; `-3.15e-7 ac-ft` | **`0.0 ft` diff (`21,899/21,899` bitwise)** | Bitwise identical | Bitwise identical (`2.95e-9 ac-ft`) | **`25f84f70`: `g1=60/60`, `dS=0.0 ft³` (`-100%` / `-900 ft³` lost!)** → **`908b4bbd`: bitwise native** | **Fast Unsteady-only bug** in `Fenchel G1` (even on wet cells!), fixed on `908b4bbd` |
| **`EXP 2B`** (Sharp `0.001 ft` shelf, **wet start**, `Q=73.09 cfs`, `60×1 s`) | `dS = +4,470.2 ft³`; `-2.62e-8 ac-ft` | **`0.0 ft` diff (`21,899/21,899` bitwise)** | Bitwise identical | `max diff 6.10e-5 ft`; `-3.72e-9 ac-ft` | **`25f84f70`: `g1=60/60`, `dS=0.0 ft³` (`-100%` lost!)** → **`908b4bbd`: bitwise native** | Neutral control for native pass-0 wetting (wet start has near-zero error); confirms `G1` bug and `908b4bbd` fix |
| **`EXP 2C`** (Dry start + `20×` `0.001 ft` shelf, `Q=15 cfs`, `60×1 s`, `vol_tol=0.005`) | Step 1 `dS=+246.24` vs `15 ft³` (`+1,541.6%`); 60 s `Error = +25.55%` (`+0.00528 ac-ft`) | **`0.0 ft` diff (`21,899/21,899` bitwise)**; identical `+25.55%` | **Unchanged (`+25.55%`) on both `25f84f70` and `908b4bbd`** (see note below) | Internal `-3.74e-12 ac-ft` (`1.81e-8%`); float32 WSE `dS` error `+1.2565 ft³` (`+0.14%`) | **`25f84f70`: `g1=60/60`, `-100%` lost** → **`908b4bbd`: bitwise native** | **Within-tolerance parity case:** cell 342 post-solve depth residual `231.24 / 51,844.1 = 0.00446 ft < 0.005 ft (vol_tol)`, so even a post-solve `vol_tol` check accepts it; does **not** establish a `vol_tol` violation |
| **`EXP 2D`** (Dry start + **100% unmodified `Chippewa_2D` HTAB**, `Q=15 cfs`, `60×1 s`) | Step 1 `+0.02%`; 60 s `Error = +0.8255%` (`+7.43 ft³`) | **`0.0 ft` diff (`21,899/21,899` bitwise)**; identical `+0.8255%` | **Unchanged (`+0.8255%`)** on both `25f84f70` and `908b4bbd` (within `vol_tol`) | Internal `3.30e-14 ac-ft` (`1.60e-10%`); WSE `dS` error `+0.0642 ft³` (`+0.01%`) | **`25f84f70`: `g1=36/60`, `-60%` lost, `0.1845 ft` drift** → **`908b4bbd`: bitwise native** | Real unmodified HTAB exposes `G1` (`-60%`, `0.185 ft` drift, fixed on `908b4bbd`); native `+0.8255%` stays within `vol_tol` (`default` and fixed `strict_volume` are bitwise identical on `EXP 2D`) |
| **`EXP 2E`** (Dry start + `100×` synthetic stress shelf, `Q=4 cfs`, `60×1 s`, `vol_tol=0.005`) | *Two `RasCmdr` attempts failed before unsteady completion* (`verify_nd6_rascmdr.log` 7.0.2 & `verify_nd6_ras66.log` 6.6) | *Logged on `908b4bbd` only:* Step 1 `+335.10 ft³` (`+8,377.5%`); 60 s **`140.214%`** (`0.007725 ac-ft`; `0.00646 ft > 0.005 ft`) | **`908b4bbd`: internal `4.04e-9%`** (`-2.23e-13 ac-ft`; float32 WSE `dS` `-7.93%` step 1 / `+0.42%` 60 s from `~3.16 ft³/ULP` on cell 342) | — | **`908b4bbd`: `0` skips**, matches `default` | Separates default pass-0 bypass from fixed post-solve `strict_volume` when post-solve `\|r\|/A_wet > vol_tol` (synthetic stress shelf only; native real-terrain `ND-6` test deferred to BLE runs) |

---

## 4. What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **Whether the compiled Rust binary implements `ResidualGateValid` or `SkewInterfaceExchange`** | No | Kernel acceptance proves logic of `Spec/` only; Panel 2 (`L2`) documents six production code-path mechanisms (`wet-only mask`, `accepted_before_correction` + `RESIDUAL_AREA_FRACTION = 0.1`, `stage_converged` rescue threshold, `finish_step` bed clamp, `drying::close` stage inversion, and `Fenchel G1` / `theta < 1` interior face discharge reporting) that sit outside `Spec/`. |
| **IEEE-754 `f64` rounding and `f32` HTAB / output truncation** | No | Exact real arithmetic (`ℝ`) in `L1`; e.g., `100.501_f32 - 100.5_f32` shifts the compiled trough slope from `5.0` to `5.002748 ft²`, and float32 WSE output on cell 342 quantizes storage by `~3.16 ft³/ULP` (`EXP 2E` internal `4.04e-9%` vs. WSE-reconstructed `+0.42%`). Machine-checked `L4` float bounds remain future work. |
| **Head-discharge consistency after `ND-4` (`drying::close`) stage inversion** | No | `IF.2`/`IF.7` prove volume bookkeeping only; Suite A (`67.7%`), Suite B1 (`82.0%`), and Suite C (`38.7%`) show `drying::close` can close global volume to `~1e-13 ft³` while leaving `step.discharge` inconsistent with `k·(z_a - z_b)`. |
| **Per-subdomain flux accounting from reported `step.discharge` at `theta < 1`** | No | `IF.7` assumes the booked interface flux equals the flux used in the volume update; `dw.rs:2020-2035` reports end-of-step `FaceTerm::Interior` discharge at `theta = 0.6` (`±1.072 ft³` exact equal-and-opposite offset on `nd4`, `-6.795 / +6.856 ft³` on `strict_v0p001_ref`). |
| **Tier A multi-checker Lean replay (`bubblewrap --paranoid` + SLSA)** | `faer_direct_accel`: **Yes (Tier A)**; `subdomain_interface`: Pending CI | `domains/faer_direct_accel` holds Tier A certificate `20261210T163908Z-117d5feb.json` (`KERNEL-VERIFIED (EXACT ARITHMETIC)`); `domains/subdomain_interface` remains `HYPOTHESIS` until Linux Tier A CI passes. |
| **Full watershed BLE transient runs, physical validation, or PE seal** | No | Native HEC-RAS 7.0.2 parity was verified on 354-cell `Chippewa_2D` DW (`EXP 1`, `2A`–`2D`) and subgrid kink prevalence was measured on full BLE meshes (`Amite_WA3`, `Spring`); full watershed BLE hydrograph runs, physical validation, and PE seal remain outside code verification (ASME VVUQ 1-2022 / NASA-STD-7009B). |
