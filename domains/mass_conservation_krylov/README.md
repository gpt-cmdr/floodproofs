# Finite-volume mass balance, Krylov subspaces and table bias

**L1 · HYPOTHESIS** under Lean 4.36.0. The trusted [definitions](FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean) and [Challenge](Challenge/MassConservationKrylov.lean) model exact real arithmetic. The [independent blind translation](../../reviews/thm-mass-conservation-krylov/round-1/statement_dossier.md) and [statement audit](../../reviews/thm-mass-conservation-krylov/round-1/audit.md) cover the mathematics. [Boundary probes](evidence/fast_unsteady_v060/README.md) of fast-unsteady v0.6.0 at one pinned commit map each abstract input to source lines and record where the engine departs from it. A [second review round](../../reviews/thm-mass-conservation-krylov/round-2/README.md) covers the probes. The public label `KERNEL-VERIFIED (EXACT ARITHMETIC)` requires separate Tier A evidence.

## Theorems (15 frozen in `comparator.json`, all L1)

Write N for the cell count, B for the face-by-cell incidence matrix and A for `diag(d) + α Bᵀ diag(t) B`. MC.2a, b and e assume `α > 0`, `d > 0` and `t ≥ 0` componentwise. For MC.3 and MC.4d, R is the vector of volume changes plus time-integrated net outflows minus sources. D is the global defect, equal to the sum of R. Every internal face uses one shared flux.

| ID | Lean name | Statement |
| :--- | :--- | :--- |
| MC.1a | `fv_internal_flux_telescoping` | Summing signed internal fluxes over all cells gives zero for any face data. |
| MC.1b | `fv_subdomain_flux_balance` | Over a finite cell subset only crossing faces contribute, with sign set by orientation. |
| MC.2a | `casulli_stelling_linearization_spd_hilbert` | For N > 0, A is symmetric positive definite, `xᵀAx ≥ (min d) ‖x‖₂²`, and the inner product `xᵀAy` gives a Hilbert space. |
| MC.2b | `casulli_stelling_krylov_subspace_valid` | The spaces `K_m(A,r)` are nested, have dimension ≤ m and map under A into the next space. The unique solution of `Ax = r` belongs to `K_N`. Each space has a unique minimizer of the A-energy of the error. |
| MC.2c | `casulli_stelling_anchored_spd` | For α > 0 and d,t ≥ 0, positive definiteness and the Hilbert structure follow if every cell reaches positive storage along zero or more positive-weight faces. |
| MC.2d | `zero_storage_not_posDef` | For N > 0 and every dᵢ zero, A fails positive definiteness for any α,t. |
| MC.2e | `casulli_stelling_preconditioned_krylov_valid` | With one fixed invertible P, a solution of `Ax = r` lies in `K_N(PA,Pr)`. Each `K_m(PA,Pr)` has a unique minimizer of the A-energy of the error. |
| MC.3a | `discrete_global_mass_conservation_bound` | `‖R‖₂ ≤ ε` gives `\|D\| ≤ √N ε`. If every residual vanishes, D = 0. |
| MC.3b | `cellwise_tolerance_mass_bound` | If `\|Rᵢ\| ≤ τ aᵢ` on W then `\|D\| ≤ τ ∑_W aᵢ + ∑_{i∉W} \|Rᵢ\|`. W can be empty. |
| MC.3c | `multi_step_mass_drift_bound` | For the first K steps of an `AcceptedRun` with common storage, linked stages and one Euclidean tolerance, accumulated absolute net imbalance is bounded by `K √N ε`. |
| MC.3d | `linearized_step_mass_conservation_bound` | For the frozen update below, `‖Aδ + R(η)‖₂ ≤ εLin` bounds absolute linearized imbalance by `√N εLin` and updated absolute defect by `√N εLin + ∑ \|eᵢ\|`. |
| MC.4a | `subgrid_table_quantization_error_bound` | With `\|δᵢ\| ≤ b < 1` and nonnegative volumes, total error is `∑ δᵢ Vᵢ`, bounded in magnitude by `b ∑ Vᵢ`. The signed upper bound is attained when every positive volume gets δᵢ = b. For affine storage with positive slopes the equal-volume absolute shift is `\|δᵢ\| (ηᵢ−zᵢ)/(1+δᵢ)`. |
| MC.4b | `one_percent_table_shift_at_ten_feet` | For positive constant area and a **+1%** multiplier error at depth 10, equal volume implies absolute stage shift `10/101`, strictly between 0.099 and 0.1. |
| MC.4c | `table_stage_shift_lower_bound` | If V is globally a-Lipschitz, a > 0, δ > −1, V(η) ≥ 0 and `(1+δ)V(η′) = V(η)`, the absolute shift is at least `\|δ\| V(η)/((1+δ)a)`. |
| MC.4d | `quantized_table_step_mass_bound` | If `‖R̃‖₂ ≤ ε` on the perturbed table, `\|D̃\| ≤ √N ε`. The reference-table bound for the same step is `\|D\| ≤ √N ε + ∑ \|δᵢ\| \|ΔVᵢ\|`. |

## Reading limits

- **Acceptance.** The returned state needs its own residual bound. MC.3b uses absolute volume residuals with real weights. The unchecked part can dominate even at zero tolerance. MC.3c assumes acceptance for every natural step index.
- **Frozen update.** MC.3d uses `Q = q₀ + diag(t)Bη`, boundary `g + pη`, α = dt and diagonal contribution `d + dt p`. The updated residual is `Aδ + R(η) + e` with `eᵢ = Vᵢ(ηᵢ+δᵢ) − Vᵢ(ηᵢ) − dᵢδᵢ`. Exact endpoint increments remove e. Solver termination alone supplies no such equality.
- **Krylov.** A full Newton Jacobian can lose symmetry. MC.2e requires no symmetry of PA and gives no CG recurrence, flexible preconditioning or convergence result.
- **Tables.** MC.4d holds states, fluxes, sources and boundary data fixed, with one multiplier per cell across both stages. It compares two evaluations of one step. Mixed signs can cancel. For MC.4b, choosing feet gives a ratio of `1000/101` to an illustrative engineering tolerance of 0.01 ft. Lean assigns no units or regulatory threshold.
- **Dependencies.** Spec → FluxBalance (MC.1, MC.3) → KrylovSpd (MC.2) and TableQuantization (MC.4) → Witness. The eight bundle witnesses and two negative controls are supplemented by concrete checks for MC.2e, MC.3d, MC.4b and MC.4d.

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 rounding, reduction order, GPU nondeterminism | No | Exact real arithmetic; telescoping holds only up to rounding in floating point. The probes measure that rounding on named runs and bound nothing |
| That an engine uses one discharge per face for both cells | No (built into the model) | `L2` [row 1](evidence/fast_unsteady_v060/README.md): holds in the balance of the probed runs. The reported interior discharge can differ |
| That an engine's returned step satisfies any acceptance bundle | No (hypothesis) | `L2` [rows 4 and 8](evidence/fast_unsteady_v060/README.md): cells that dry are not tested, a dry step is not solved, and the engine made water in both |
| Table lookup, extrapolation, wet/dry branches, stage clamps | No (`vol` is abstract) | `L2` [row 2](evidence/fast_unsteady_v060/README.md): the clamp adds volume when the first knot lies below the bed |
| PCG/AMG iteration counts, finite-precision Krylov behavior, preconditioner quality | No | `L2` [row 7](evidence/fast_unsteady_v060/README.md) tests linearity only: the multigrid cycle is outside MC.2e |
| Accuracy or convergence of the diffusion-wave or shallow-water discretization | No | Conservation does not imply accuracy |
| Error statistics of any real table-clustering scheme | No | `L2` [row 10](evidence/fast_unsteady_v060/README.md): a clustering made by the probe. The engine has none |
| Physical validation, PE seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
| Outer nonlinear iteration, changing coefficients or discarded final corrections | No | Only the specified residual and update are bounded |
| Informal derivations and proof-path equivalence | No | The comparator checks the formal statements |

The rung stays L1. The `L2` probes cover small models and one platform. No engine parity, L3 trace replay or L4 floating-point bound is claimed.
