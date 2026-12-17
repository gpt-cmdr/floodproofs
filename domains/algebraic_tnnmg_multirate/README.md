# FloodLean Domain: `domains/algebraic_tnnmg_multirate` (`FloodLeanAlgebraicTnnmgMultirate`)

Standalone Lean `v4.36.0` + Mathlib `v4.36.0` package formalizing **Algebraic TNNMG Descent, Positivity-Preserving Multirate Flux Registers, and L-Stable Volume-Space Parareal** (`TM.1`–`TM.6`) for 2D Casulli subgrid diffusion-wave solvers.

> **Epistemic status: `HYPOTHESIS` (`L1` exact-arithmetic Lean `v4.36.0` pack; compiled-engine `L2` differential parity and Tier A SLSA CI pending).**
> Every theorem in this package is scoped strictly to exact arithmetic (`ℝ` / `ℚ`) over the declared trusted `Spec/` definitions. Status remains `HYPOTHESIS` until Tier A Linux `bubblewrap --paranoid` + SLSA attestation and fresh-context cross-family adversarial review close with zero open Blockers and zero open Majors.

---

## Frozen Theorem Suites (25 Theorems, 9 Hypothesis Bundles, 10 Witnesses/Counterexamples)

Shared quadratic-energy, skew-symmetric flux-cancellation, Padé/exponential, and computable `Rat` checker soundness lemmas are factored into `FloodLeanAlgebraicTnnmgMultirate/{Spec,Proof}/Common.lean` with zero duplicated proofs.

| ID | Module | Theorem(s) | Claim Rung | Summary |
| :--- | :--- | :--- | :---: | :--- |
| **`TM.1`** | `AlgebraicTnnmgDescent` | `casulli_stationary_is_global_min`, `tnnmg_guarded_coarse_monotone`, `tnnmg_composite_strict_descent` | `L1` | Stationary points of Casulli's convex energy `Φ(η) = ∑ Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η` are global minimizers; composing any monotone nonlinear smoother with ANY algebraic coarse correction `η' = η̃ + α P c` (such as a frozen-`P` AMG V-cycle) and an energy-monotone line search yields strict global descent `Φ(η') < Φ(η)` at every non-stationary state. |
| **`TM.2`** | `AlgebraicTnnmgDescent` | `multicolor_decoupling_identity`, `multicolor_simultaneous_min_iff`, `multicolor_coordinate_descent_strict`, `multicolor_sweep_is_monotone_smoother`, `coupled_uncolored_update_increases_energy` | `L1` | On any independent color set `S ⊂ V` (`C_{ij} = 0` for `i ≠ j ∈ S`), simultaneous updates decouple identically into independent 1D scalar problems (`Φ(update) - Φ(η) = ∑_{i ∈ S} (φ_i(t_i) - φ_i(η_i))`), strictly decrease `Φ` whenever any `i₀ ∈ S` is non-stationary, and compose over a proper `k`-coloring into an `IsMonotoneSmoother` for `TM.1`. Paired counterexample proves uncolored coupled simultaneous 1D descent (`1.55 → 0.2`) can increase global energy (`2.1 → 8.4`). |
| **`TM.3`** | `MultirateFluxRegister` | `fineSubsteps_closed_form`, `fluxRegister_sum_eq_total`, `multirate_flux_register_global_conservation`, `multirate_unregistered_async_defect` | `L1` | Coarse subdomain `Ω_C` stepping at `ΔT = m Δt` coupled to fine subdomain `Ω_F` taking `m` sub-steps of `Δt` with accumulated interface flux register `R_j = ∑_{s=0}^{m-1} Δt ∑_{i ∈ Ω_F} q_if^{(s)}(i, j)` achieves exact `0.0%` global discrete volume conservation (`∑ V^{n+1} = ∑ V^n + ∑ sources`). Paired counterexample demonstrates `+1` volume creation when coarse synchronization freezes sub-step-0 flux instead of accumulating `R`. |
| **`TM.4`** | `MultirateFluxRegister` | `coupled_buffer_single_step_positivity`, `coupled_buffer_flatbed_positivity`, `coupled_buffer_multistep_positivity`, `unbuffered_explicit_flux_negative_volume` | `L1` | Including the 1-ring coarse boundary cells `∂Ω_C` implicitly inside every fine sub-step on `A = Ω_F ∪ ∂Ω_C` with monotone bed-anchored subgrid volume `V_i` and Casulli dry-upwind conductance (or flat-bed discrete minimum principle) guarantees `V_i^{(s)} ≥ 0` and `η_i^{(s)} ≥ z_i` across all `m` sub-steps. Paired concrete 2-cell counterexample (`A₀ = 4, A₁ = 1, C₀₁ = 2, Δt = 1, m = 2`) proves explicit one-way flux subtraction without the buffer drives coarse cell volume strictly negative (`V₁^{sync} = -11/9 < 0`), whereas the coupled 1-ring buffer on the identical mesh maintains `V₀^{(2)} = 36/49 > 0`, `V₁^{(2)} = 13/49 > 0`, `V₀ + V₁ = 1`. |
| **`TM.5`** | `LStableParareal` | `theta_parareal_stiff_limit`, `theta_parareal_stiff_divergence`, `theta_parareal_witness_three_fifths`, `theta_parareal_witness_seven_tenths` | `L1` | Machine-checked refutation of same-`θ` Parareal: for `R_θ(z) = (1 - (1 - θ) z)/(1 + θ z)`, `1/2 < θ < 1`, and even `m ≥ 2`, `ρ(θ, θ, m, z) → (a + a^m)/(1 - a)` (`a = (1 - θ)/θ`) as `z → +∞`, strictly exceeding `1` for all `θ ∈ (1/2, 2/3]` (hence finite-`z` divergence for all sufficiently stiff modes). Computable `Rat` checkers (`decide`) witness divergence at `θ = 3/5, m = 2` (`ρ(∞) = 10/3 > 1`, `ρ(100) > 1`) and `θ = 7/10, m = 2` (`ρ(∞) = 15/14 > 1`, `ρ(100) > 1`). |
| **`TM.6`** | `LStableParareal` | `exp_backward_euler_discrepancy_bound`, `backward_euler_parareal_contraction`, `lstable_coarse_parareal_uniform_contraction`, `dyadic_courant_slab_alignment`, `unaligned_doubling_overshoots_slab` | `L1` | Pairing fine `θ_F ∈ [3/5, 1]` with an L-stable Backward-Euler coarse propagator (`θ_G = 1`, `R_1(z) = (1 + z)⁻¹`) yields strict uniform contraction for all `z > 0`: `|e^{-u} - (1 + u)⁻¹| ≤ 3/10` (`ρ ≤ 1/3`), discrete `θ_F = 1, m ≥ 2` satisfies `|R_1(z)^m - R_1(m z)| ≤ 3/10` and `ρ ≤ 1/3`, and general `θ_F ∈ [3/5, 1]` with even `m ≥ 2` satisfies `|R_{θF}(z)^m - R_1(m z)| ≤ 1/2` and `ρ ≤ 8/15 < 1`. Additionally proves dyadic Courant slab alignment (`2^{e_k} ∣ n_k` and exact hitting of every `m · 2^K · Δt_min` when doubling occurs only on multiples of `2 Δt`), paired with an unaligned-doubling overshoot counterexample. |

---

## Package Layout

- `FloodLeanAlgebraicTnnmgMultirate/Spec/Common.lean` — Shared frozen exact-arithmetic definitions and computable `ℚ` checkers.
- `FloodLeanAlgebraicTnnmgMultirate/Spec/{AlgebraicTnnmgDescent,MultirateFluxRegister,LStableParareal}.lean` — Frozen trusted specifications, each with an Abstraction & Placeholder Ledger.
- `Challenge.lean` & `Challenge/*.lean` — Frozen theorem statements (`sorry` stubs) checked by `lake comparator`.
- `FloodLeanAlgebraicTnnmgMultirate/Proof/Common.lean` — Shared reusable proof lemmas (convex energy expansion, skew-sum cancellation, Bernoulli/exp/Padé bounds, `Rat` checker soundness).
- `FloodLeanAlgebraicTnnmgMultirate/Proof/*.lean` — Zero-`sorry` proofs with proof-plan headers and `first_unjustified_step:` declarations.
- `FloodLeanAlgebraicTnnmgMultirate/Witness/*.lean` — Non-vacuity witnesses for all 9 hypothesis bundles plus computable `Rat` flux-register check.
- `Solution.lean` — Declaration-free import root over `FloodLeanAlgebraicTnnmgMultirate`.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifests.

---

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **IEEE-754 `f32`/`f64` rounding, line-search cancellation, and long-horizon register drift** | No | Exact real (`ℝ`) and rational (`ℚ`) arithmetic only; `L4` floating-point bounds are not proved here (`PENDING-L2`). |
| **Dry flat storage plateaus (`dV_i / dη_i = 0`), inexact 1D Newton solves, and outer Picard conductance updates `C(η)`** | No | `TM.2` strict descent assumes strict subgrid convexity `CasulliStrictConvex` and exact 1D stationary solves `Is1DStationary` at fixed `C` (`PENDING-L2`). |
| **Quantitative convergence rate of TNNMG or frozen-`P` AMG coarse corrections** | No | `TM.1` proves monotone global energy descent and strict decrease at non-stationary states for arbitrary coarse steps `P c`, not mesh-independent convergence rate (`PENDING-L2`). |
| **Active extraction sinks (`b < 0`), finite nonlinear solver residuals, or dynamic mid-step fine/coarse re-partitioning** | No | `TM.4` assumes exact coupled implicit step balance and `b ≥ 0`; sinks/evaporation require separate flux limiters (`PENDING-L2`). |
| **Complex / advective shallow-water eigenvalues, nonlinear Parareal coupling, or odd sub-step ratios `m`** | No | `TM.5`–`TM.6` analyze real positive Dahlquist stiffness `z > 0` (parabolic/diffusion-wave regime) and even `m ≥ 2` for general `θ_F ∈ [3/5, 1]` (`PENDING-L2`). |
| **Floating-point timestamp accumulation when `Δt_min` is non-dyadic in binary IEEE-754** | No | `dyadic_courant_slab_alignment` proves exact integer tick alignment `n_k · Δt_min = m · 2^K · Δt_min` in exact arithmetic; implementations should track integer ticks (`PENDING-L2`). |
| **Physical validation, compiled-engine parity, regulatory approval, or a Professional Engineer seal** | No | Code-verification model evidence only (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B). |

---

## Literature Context (Public Sources Only)

- V. Casulli (2009), *A high-resolution wetting and drying algorithm for free-surface hydrodynamics*, International Journal for Numerical Methods in Fluids, 60(4), 391–408, DOI [`10.1002/fld.1896`](https://doi.org/10.1002/fld.1896).
- C. Gräser and R. Kornhuber (2009), *Multigrid methods for obstacle problems*, Journal of Numerical Mathematics, 17(3), 183–215, DOI [`10.1515/JNUM.2009.011`](https://doi.org/10.1515/JNUM.2009.011).
- M. J. Berger and P. Colella (1989), *Local adaptive mesh refinement for shock hydrodynamics*, Journal of Computational Physics, 82(1), 64–84, DOI [`10.1016/0021-9991(89)90035-1`](https://doi.org/10.1016/0021-9991(89)90035-1).
- J.-L. Lions, Y. Maday, and G. Turinici (2001), *Résolution d'EDP par un schéma en temps « pararéel »*, Comptes Rendus de l'Académie des Sciences — Series I — Mathematics, 332(7), 661–668, DOI [`10.1016/S0764-4442(00)01793-6`](https://doi.org/10.1016/S0764-4442(00)01793-6).
- M. J. Gander and S. Vandewalle (2007), *Analysis of the Parareal time-parallel time-integration method*, SIAM Journal on Scientific Computing, 29(2), 556–578, DOI [`10.1137/05064607X`](https://doi.org/10.1137/05064607X).
- W. L. Oberkampf and C. J. Roy (2010), *Verification and Validation in Scientific Computing*, Cambridge University Press, DOI [`10.1017/CBO9780511760396`](https://doi.org/10.1017/CBO9780511760396); ASME VVUQ 1-2022; NASA-STD-7009B.
