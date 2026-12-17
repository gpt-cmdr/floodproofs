# `domains/wetting_front_nl_predictor` — Point-Implicit Nonlinear Wetting-Front Prediction (`NL-Jacobi-WFP`) & Localized Front Clusters (`Front-ASPIN-Lite`)

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI runs on PR via `verify-domain.yml`).

## Scope & Architecture

Structured around Bram Cohen's four Lean engineering principles (**Modularize** shared finite multi-knot piecewise-linear subgrid tables, point-implicit diagonal operators, and rational fold primitives in `Common.lean`; **Memoize** reusable table-inversion and order-reflection lemmas; **Program** an executable exact `Rat` multi-knot `NL-Jacobi-WFP` scalar/network solver verified sound against `WF.3` and `WF.4`; **Derive** concrete high-Fourier breakline sliver test networks programmatically):

1. **`WF.1` — Explicit Sliver Overshoot Counterexample & `IC.5` Zero-Support Obstruction:**
   - `explicit_wfp_sliver_overshoot_counterexample`: explicit hypothesis-free counterexample on a `Fo = 2,000` breakline sliver cell (`A = 50`, `w = 100,000`, `z_min = 0`, wet neighbor `z_nbr = 2`) proving 1-step explicit flux extrapolation gives `z_exp = 4,000 > 1,000 * z_nbr` (`2,000x` overshoot), whereas point-implicit `NL-Jacobi-WFP` gives `z_wfp = 4,000 / 2,001 ∈ (0, 2)`.
   - `pod_zero_support_obstruction`: exact `IC.5` linear-subspace obstruction proving that any reduced basis whose modes vanish on a newly-wetting cell leaves that cell frozen for all coefficients.
2. **`WF.2` — `NL-Jacobi-WFP` Strict Monotonicity, Unique Invertibility & Isotonicity:**
   - `pointImplicit_strictMono_and_bijective`: for any continuous monotone storage curve `V_i` and diagonal conductance `T_ii ≥ 0` with `0 < T_ii` (allowing flat dry plateaus) or strictly increasing surjective `V_i`, `φ_i(z) = V_i(z) + T_ii * z` is strictly increasing, bijective, and uniquely invertible on `ℝ`.
   - `pwl_pointImplicit_strictMono_and_inv`: for any valid finite multi-knot piecewise-linear subgrid table `RatPwlTable` and `T_ii > 0`, `z ↦ realPwlEval tab z + T_ii * z` is continuous, strictly increasing, bijective, and inverted identically (left and right inverse) by the executable `Rat` bracket-walk solver `ratPwlPhiInv`.
   - `nlJacobiStep_monotone`: order-preservation (isotonicity) of the multi-cell point-implicit nonlinear Jacobi operator `nlJacobiStep`.
3. **`WF.3` — Unconditional Discrete Maximum Principle (Overshoot-Free at Arbitrary `Fo`):**
   - `nlJacobi_unconditional_dmp`: for any non-negative conductances `w_ij ≥ 0` (`Fo → ∞`), the zero-source `NL-Jacobi-WFP` update satisfies `L ≤ z_i^WFP ≤ U` whenever `L ≤ z_j ≤ U` for all `j`, and in particular `min_j z_j ≤ z_i^WFP ≤ max_j z_j`.
   - `nlJacobi_fo_1e12_sliver_no_overshoot`: concrete `Fo = 10^12` sliver witness confirming zero overshoot (`0 < z_0^WFP < 2`).
4. **`WF.4` — Strict 1-Ring Wetting Guarantee (Defeating `IC.5`):**
   - `nlJacobi_strict_one_ring_wetting`: for any dry cell `i` (`z_i = z_min,i`) with non-negative source, active-face dry-sill consistency (`0 < w_ij → z_min,i ≤ z_j`), and at least one wet neighbor `j` with `w_ij > 0` and `z_j > z_min,i`, `NL-Jacobi-WFP` strictly wets cell `i` (`z_i^WFP > z_min,i`) before linear solve #1.
5. **`WF.5` — Rising-Limb Sub-Solution Sandwich & `Front-ASPIN-Lite` Local Cluster Theorem:**
   - `rising_limb_subsolution_sandwich`: under rising-limb sub-solution forcing (`z^0 ≤ z*`, exact global Casulli root `G(z*) = 0`, and `G(z^0) ≤ 0`), iterating `𝓙 = nlJacobiStep V w b` preserves the exact monotone sandwich `z^0 ≤ 𝓙^m(z^0) ≤ 𝓙^{m+1}(z^0) ≤ z*` for all `m : ℕ`.
   - `front_aspin_local_existence_uniqueness_sandwich`: `Front-ASPIN-Lite` local nonlinear cluster theorem proving unique existence of a local equilibrium `z_S` on any exterior-coupled (or strictly monotone) front subset `S` satisfying `z^0 ≤ z_S ≤ z*`.
6. **`WF.6` — Computable `Rat` `NL-Jacobi-WFP` Verifier Soundness & `Fo = 2,000` Sliver Examples:**
   - `ratNlJacobiStep_sound` & `ratNlJacobiStep_wetting_sound`: soundness of the computable `Rat` multi-cell `NL-Jacobi-WFP` solver (`ratNlJacobiStep`) and checkers (`verifyRatWfpInstance`, `verifyRatWfpWetting`) against `WF.3` and `WF.4`.
   - `sliver_fo2000_rat_verified`: exact `Rat` verification on both the 2-cell `Fo = 2,000` sliver (`mkSliverFront2 50 100000 2` → `4000 / 2001 ∈ (0, 2)`) and the 3-cell multi-knot `10x` subgrid notch sliver (`mkNotchSliverFront3` → `4009 / 2010 ∈ (1, 2)`, crossing the `z = 1` notch kink with zero overshoot and strict 1-ring wetting).

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 `f32`/`f64` rounding, division precision, or GPU `AoSoA` warp-shuffle ordering | No | `L1` uses exact real (`ℝ`) and exact rational (`Rat`) arithmetic; production scalar inversion requires FP64 rounding-margin verification (`PENDING-L2` / future `L4`) |
| Stage-dependent face conductance updates (`w_ij(z)`) across outer steps or non-zero dry-face cutoff epsilons | No | `NlJacobiSystemValid` and `DryCellWettingValid` hold `w_ij` fixed within a timestep and assume exact dry-sill zeroing (`w_ij = 0` when `z_j < z_min,i`, Control `C3`; `PENDING-L2`) |
| Falling-limb / recession-limb drainage reversals (`G(z^0) > 0`) or negative net sources (`S_i < 0`) | No (`WF.5` assumes rising-limb sub-solution `G(z^0) ≤ 0`; `WF.4` assumes `S_i ≥ 0`) | Recession-limb damping and net-outflow behavior require paired compiled-engine probes (`PENDING-L2`) |
| Global outer-Newton iteration counts, Cholesky refactorization counts, or wall-clock speedup on real 2D meshes | No (`WF.1`–`WF.6` prove mathematical safety, wetting, and monotonicity properties, not empirical iteration reduction) | Compiled-engine Newton/factorization parity and timing benchmarks (`PENDING-L2`) |
| BFS cluster-size capping, local dense Cholesky conditioning, or shared-memory sizing in `Front-ASPIN-Lite` | No (`WF.5b` proves exact local cluster well-posedness and sandwich bounds) | Local cluster sizing and linear-algebra stability sweeps (`PENDING-L2`) |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
