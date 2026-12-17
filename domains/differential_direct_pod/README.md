# FloodLean Domain: `domains/differential_direct_pod` (`FloodLeanDifferentialDirectPod`)

Standalone Lean `v4.36.0` package for differential direct-solver reuse and
energy-optimal subspace prediction in semi-implicit stage systems of the form
`A = D + T` (positive diagonal storage `D`, fixed symmetric positive-semidefinite
conveyance part `T`). It is isolated with its own `lakefile.toml`,
`lake-manifest.json`, `comparator.json`, `spec/headline.txt`, and
`spec/SHA256SUMS.txt`, mirroring the layout of the neighbouring verified domains.

> **Claim level:** `L1` (`Model-Proved`) only, and only once the gate below passes on
> a Linux runner. Required public label after a passing gate:
> `KERNEL-VERIFIED (EXACT ARITHMETIC)`. This is model-level evidence supporting code
> verification; it is not solution verification, physical validation, a professional
> seal, or any approval for engineering use.

**Dual licensing:** Lean specifications, proofs, and witnesses are MIT (`LICENSE`);
this documentation is CC-BY-4.0 (`LICENSE-DOCS`).

## Frozen theorem suite (6 theorems, 6 hypothesis bundles, 6 witnesses)

| ID | Theorem | Content |
| :--- | :--- | :--- |
| `DD.1` | `fixedLLT_rayleigh_bound` | For `A0 = diag(d0) + T`, `Ak = diag(dk) + T` with `T ⪰ 0`, `d0, dk > 0`, any bounds `lo ≤ 1 ≤ hi` with `lo ≤ dk i / d0 i ≤ hi` for all `i` (in particular `lo = min(1, min_i dk i / d0 i)`, `hi = max(1, max_i dk i / d0 i)`) bound the Rayleigh quotient `(xᵀ Ak x)/(xᵀ A0 x)` for all nonzero `x`. No conditioning quantity of `T` appears. |
| `DD.2` | `untouched_subtree_chol_invariance` | On a block-bordered sum index type, a diagonal update supported outside the leading subtree block leaves that block of the exact positive-diagonal Cholesky factor entrywise unchanged (via block restriction plus Cholesky uniqueness `chol_unique`). |
| `DD.3` | `dt_shift_congruence_invariance` | Generalized eigenvectors `L_C u = λ (D_V ⊙ u)` satisfy `A(α) u = (1 + αλ)(D_V ⊙ u)` for all `α > 0`, and `Uᵀ A(α₂) U = Uᵀ diag(D_V) U + α₂ (Uᵀ L_C U)` exactly for every basis `U`. |
| `DD.4` | `pod_galerkin_pythagorean` | The Galerkin predictor `x_pod = x0 + U c`, `(Uᵀ A U) c = Uᵀ r`, satisfies `‖x_pod − x*‖²_A = ‖x0 − x*‖²_A − ‖x_pod − x0‖²_A ≤ ‖x0 − x*‖²_A` and minimizes `A`-energy error over `x0 + range(U)`. |
| `DD.5` | `piecewise_newton_one_step_exact` | If predictor and exact solution lie on one affine storage segment in every cell, one diagonal Newton step equals the exact solution. |
| `DD.6` | `outer2_skip_exact` | If the unmasked residual at the converged stage is zero under recomputed coefficients, or the recomputed matrix equals one the stage already solves, a second outer pass is the identity. |

Shared algebra (quadratic forms, bilinear symmetry, diagonal splitting, projected
Gram identity `gram_system_eq`, Cholesky uniqueness, and soundness of the computable
rational checkers `ratRayleighCheck` / `ratEnergyLeCheck`) is proved once in
`Proof/Common.lean` and reused by every headline proof; concrete rational instances
are discharged by `decide` in the witness module. Practical readings of `DD.1` (for
example reusing a factorization while the largest diagonal ratio stays below a chosen
cap such as `16`) and of `DD.3`--`DD.6` are engineering policies layered on top of
these exact identities; the policies themselves, their thresholds, and their
floating-point behaviour are not proved here.

## What Lean Does NOT Prove (`domains/differential_direct_pod`)

| Aspect | Covered by `L1` Lean proof? | Scope note |
| :--- | :---: | :--- |
| IEEE-754 rounding in factorization, triangular solves, Gram assembly, and residual evaluation | No | All results are exact real/rational arithmetic. Rounding can break factor reuse, energy descent, and one-step termination in floating point. |
| Existence/uniqueness of Galerkin coefficients from full column rank (`DD.4`) | No | `PodValid` assumes coefficients `c` solving the projected system and records basis injectivity; it does not prove the projected matrix is invertible. |
| That a computed predictor actually lies on the exact solution's storage segment (`DD.5`) | No | The affine-segment relation between predictor and solution is a hypothesis. Segment membership of a tabulated storage curve is not modeled. |
| Factor-reuse, skip, and timestep-shift policies and thresholds in a running solver | No | Guards, masking, clamps, wetting/drying branches, iteration caps, and refactor triggers are outside the model. `DD.6` requires the *unmasked* residual. |
| That `T` stays fixed, diagonals stay positive, or a mesh ordering is block-bordered as assumed | No | These are bundle hypotheses (`FixedLLTValid`, `UntouchedSubtreeValid`), discharged by callers, not proved about any mesh or assembly code. |
| Convergence rates, iteration counts, wall-clock speed-ups, or physical accuracy | No | The theorems are exact identities and bounds. They do not bound solver runtime or validate any physical model. |
| Equivalence with any compiled solver implementation | No | No differential (`L2`), trace-replay (`L3`), or float (`L4`) evidence is included in this domain yet; paired probes are listed as `PENDING-L2` in the `Spec/` ledgers. |

## Verification

```bash
# From the repository root on a Linux host with Lean v4.36.0:
python scripts/leak_scan.py --root domains/differential_direct_pod
(cd domains/differential_direct_pod && lake build Challenge Solution)
GATE_SKIP_CACHE=1 GATE_UNSANDBOXED=1 bash gate/gate.sh --domain domains/differential_direct_pod
```
