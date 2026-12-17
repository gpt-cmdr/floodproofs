# `domains/courant_gpu_mp_agmg` — Courant Adaptive Timestep Scaling & Row-Normalized Coarse AGMG Invariants

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI not yet run).

## Scope & Honest Refutation Included

1. **`CourantDtScalingInvariance` (`DT.1`–`DT.6`, `L1`):**
   - Exact symmetry (`DT.1`), strict diagonal dominance with `dt`-independent margin `D_i` and M-matrix sign structure (`DT.2`), and interior face-flux telescoping column-sum identity (`DT.5`) of `A(dt) = D + θ·dt·L_C` for all `dt > 0`.
   - Exact `dt`-scale invariance of AMG off-diagonal strong coupling (`DT.3`) and the storage-free off-diagonal ratio (`DT.4`), **paired with a machine-checked refutation (`notay_full_mu_not_dt_invariant`)** showing that the storage-coupled Notay pairwise quality `μ(dt)` computed in the coarse-grid solver **strictly changes** with `dt` — proving mathematically why Frozen-`P` reuse across Courant transitions still requires an iteration-degradation rebuild trigger.
   - Euclidean residual-norm non-worsening for a residual-guarded warm-start (`DT.6`), paired with both a `C8` step-doubling counterexample (`unguarded_warmStart_c8_counterexample`) and a referee-supplied counterexample (`euclidean_guard_does_not_bound_energy_norm`) showing the Euclidean residual guard does NOT bound `A`-energy error.
2. **`MixedPrecisionFcgPrecond` (`MP.1`–`MP.6`, `L1`):**
   - Outer high-precision true-residual root-distance bound including the engine's `c_acc ≥ 0` acceptance slack (`MP.1`, matching `1.05 * tol² * ‖b‖²` in the coarse-grid solver).
   - General Galerkin SPD preservation (`MP.2`), **Boolean-aggregation Galerkin preservation of symmetric SDD M-matrix structure with exact coarse margin `D_c(I) = ∑_{agg i = I} D_i` (`MP.3`)**, and **strict row-normalized bounds `-1 < A_c I J / A_c I I ≤ 0` and `∑_{J ≠ I} |A_c I J / A_c I I| < 1` (`MP.4`)** matching `D⁻¹ A` storage in the coarse-grid solver.
   - Single-step exact `A`-energy line-search identity and strict descent along any nonzero direction `d` with `⟨r, d⟩ ≠ 0` (`MP.5`–`MP.6`).

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 `f32`/`f64` rounding, SPD loss in `f32`, or `atomicAdd` non-determinism | No | `f32` rounding can destroy SPD on near-singular pairs; coarsest Cholesky (`1e-15` shift) and dot products MUST stay `f64` (`PENDING-L2`) |
| Dry cells (`D_i = 0`) with floating wet components, stage-BC outer diagonal weights, or finish-phase bed-invert clamps | No | Omitted from `CasulliValid` (`hDPos`); requires paired compiled-engine `L2` tests |
| Multi-step Krylov/FCG convergence rate or direction-orthogonalization updates | No (`MP.5`–`MP.6` cover single-step exact line search only) | Empirical iteration & parity sweeps on real 292k–980k meshes |
| Wetting-front conductance changes (`C` varying with `η`) or borderline `f32` Courant `dt`-ladder flips | No | Compiled-engine `L2` differential parity tests on real Courant runs |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
