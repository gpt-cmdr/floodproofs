# `domains/fenchel_zero_solve_cert` — Proof-Carrying Zero-Solve Skipping & Early-Exit Certificates for Subgrid Diffusion Wave

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI not yet run).

## Scope & Architecture

Structured around Bram Cohen's 4 Lean engineering principles (**Modularize** shared graph-Laplacian, Bregman, Fenchel, and M-matrix algebra in `Common.lean`; **Memoize** repeated excess and Taylor expansions; **Program** a computable `Rat` early-exit checker proved sound once; **Derive** multi-cell test networks programmatically):

1. **`FC.1` — Casulli Energy Convexity & Uniqueness Under Non-Convex `V_i`:**
   - `casulliEnergy_convexOn_and_root_min`: `Φ(η) = ∑ Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η` is convex and every root `η*` of `V(η*) + L_C η* = b` is a global minimizer with exact Bregman + Laplacian-energy excess identity, requiring **only** monotone non-decreasing `V_i = Ψ_i'` (no convexity of `V_i`).
   - `casulliEnergy_strictConvexOn_and_unique_root`: strict convexity and unique global minimizer/root under coercivity.
   - `c4_decreasing_slope_survives_fc1`: Control `C4` survival witness proving a piecewise-linear storage curve with decreasing segment slopes (`A_1 = 10 > A_2 = 2`) is explicitly non-convex on `[0, ∞)` yet satisfies `FC.1a` and `FC.1b`.
2. **`FC.2` — Fenchel–Rockafellar Flux-Space Primal–Dual Error Certificate (`κ`-Independent):**
   - `fenchel_primal_dual_gap_bound`: exact condition-number-free upper bound `Φ(η̂) - Φ(η) ≤ E_dual(η̂, q)` for every admissible flux `q` and comparison stage `η`, proved via cellwise Fenchel–Young and edgewise completing-the-square.
   - `fenchel_primal_dual_gap_exact_at_root`: strong duality / zero gap at any exact root `(η*, C Δ η*)`.
3. **`FC.3` — Zero-Solve Skipping Soundness:**
   - `zero_solve_skip_soundness`: for any untrusted fast predictor `(η̂, q)` satisfying the `O(|V| + |E|)` certificate `E_dual(η̂, q) ≤ ε`, both `(1/2) ‖η̂ - η*‖_{L_C}² ≤ ε` (unconditionally) and `(1/2) ∑_{i ∈ W} m_i (η̂_i - η*_i)² ≤ ε` on wet cells `W` hold with **zero sparse linear solves executed**.
4. **`FC.4` — Componentwise Monotone Inexactness Lemma & Normwise Counterexample:**
   - `inexact_newton_componentwise_monotone`: under convex `V_i`, inverse-positive Jacobian `A = D + T`, and `F(η) ≥ 0`, an inexact Newton step with `0 ≤ r ≤ F(η)` componentwise preserves `F(η_next) ≥ r ≥ 0` and `η* ≤ η_next ≤ η`.
   - `sdd_zmatrix_invPos`: strictly diagonally dominant Z-matrices are inverse-positive.
   - `inexact_newton_normwise_counterexample`: for every `ε > 0`, a coupled 2-cell convex SDD M-matrix Casulli system with `F(η) > 0` and normwise residual `‖r‖₂² < ε²` violates both `F(η_next) ≥ 0` and `η* ≤ η_next`.
5. **`FC.5` — Brugnano–Sestini Singular-`T` Dry-Basin Trichotomy:**
   - `dry_basin_trichotomy`: on a connected pure-Neumann closed sub-basin (`∑ (L_C η)_i = 0`, `V_i(η_i) = 0` for `η_i ≤ z₀_i`), solvability of `V(η) + L_C η = b` is governed strictly by `∑ b_i`: infeasible for `< 0`, non-unique infinite downward dry ray for `= 0`, and unique solution (`∃!`) for `> 0`.
6. **`FC.6` — Verified Computable `Rat` Checker (`Program` + `Derive`):**
   - `verifyZeroSolveGap_sound`: soundness of the computable `Rat` early-exit checker `verifyZeroSolveGap` against `FC.2` and `FC.3`.
   - `cascade5_checker_verified` & `cascade5_zero_solve_error_bound`: programmatically derived 5-cell heterogeneous sloping cascade (`mkCascadeNetwork 3`) with perturbed predictor `η̂ = η_ref ± 1/100` discharged via `norm_num` evaluation of the computable `Rat` checker, yielding `(1/2) ‖η̂ - η*‖_{L_C}² ≤ 1/250` with zero sparse linear solves.

## Extension — Row-Sum and Schur–Collatz Error Certificates

[`Challenge/SchurCollatzSliverBound.lean`](Challenge/SchurCollatzSliverBound.lean) adds four proved theorems that bound the error `e` of `A e = r` from the residual `r`. The `FC.1`–`FC.6` statements are unchanged.

- `row_sum_slack_bound`: `|e_i| ≤ max_j |r_j| / s_j`, where `s = rowSum A > 0`.
- `schur_collatz_sliver_bound`: `|e_i| ≤ ρ_wet + δ_max` for an independent sliver set `S`. Exactly dry cells (`s_j = 0`) are allowed on `S`.
- `schur_collatz_cluster_bound`: the same shape when cells of `S` are adjacent, if each has exterior margin `γ_j > 0`.
- `rtz_entrywise_sdd_preservation`: truncating off-diagonal weights toward zero keeps the Z-matrix sign and never shrinks a row margin.

Inverse-positivity of `A` is a hypothesis of the first three. `sdd_zmatrix_invPos` supplies it only when every row sum is strictly positive, so it must be justified separately when `S` contains dry cells. The sliver and cluster bounds also assume `s_j ≥ 0` on `S`.

**Gate coverage.** These theorems are not listed in `comparator.json`. `gate/gate.sh` pins the file by hash and builds it in step 7, but its axiom audit and kernel replay (steps 5 and 6) cover only `FloodLeanFenchelZeroSolveCert/`. Check the module directly with `lake build --wfail Challenge.SchurCollatzSliverBound` and `lake env leanchecker Challenge.SchurCollatzSliverBound`.

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 `f32`/`f64` rounding, catastrophic cancellation, or GPU `atomicAdd` non-determinism | No | `L1` uses exact real (`ℝ`) and exact rational (`Rat`) arithmetic; production early-exit checks require FP64 rounding-slack analysis (`PENDING-L2` / future `L4`) |
| Stage-dependent face conductance updates (`C_e(η)` across outer iterations) or dynamic wet/dry face activation (`C_e = 0`) | No | `FenchelDualAdmissible` and `DryBasinValid` hold `C_e > 0` fixed on active edges (guarding `q_e / C_e` against `x / 0 = 0`, Control `C3`); dry faces must be pruned with `q_e = 0` (`PENDING-L2`) |
| Multi-knot piecewise-linear volume tables in `verifyZeroSolveGap` | No (`FC.6` models single-slope `A_i max(0, η - z_i)`; `FC.1`–`FC.3` cover arbitrary differentiable monotone `V_i`) | Extending the computable `Rat` checker to multi-knot `Ψ*` tables requires a piecewise-conjugate lookup (`PENDING-L2`) |
| External rating-curve boundary inflows, finish-phase bed-invert clamps, or non-M-matrix momentum terms | No | Omitted from `CasulliEnergyValid` and `InexactNewtonValid`; requires paired compiled-engine differential parity tests (`PENDING-L2`) |
| Predictor accuracy or skip-rate speedup on arbitrary real-world 2D meshes | No (`FC.3` proves soundness when the certificate passes, not how often an untrusted predictor passes) | Empirical skip-rate & parity sweeps on representative 2D meshes (`PENDING-L2`) |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
