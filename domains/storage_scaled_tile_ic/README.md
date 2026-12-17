# Storage-scaled tile dropping for incomplete Cholesky

This isolated Lean 4.36.0 package models disconnected wet components, symmetric
dropping and prediction on newly wet cells. It carries six L1 statements.
Registry status is **HYPOTHESIS** pending independent review and attestation.

## What the statements say

| ID | Exact-arithmetic result |
| --- | --- |
| IC.1 | Given two lower triangular factors with positive diagonals, their direct sum factors the block matrix. A global solution is equivalent to two independent solutions. |
| IC.2 | Reducing symmetric off-diagonal magnitudes in a diagonally dominant Z-matrix preserves weak dominance and any existing positive definiteness. Strict dominance gives positive pivots throughout any finite sequence of drops and Schur steps. |
| IC.3 | For positive diagonal storage D and symmetric PSD T, a symmetric perturbation with absolute row sums at most δ Dᵢ bounds every ratio of generalized Rayleigh quotients by (1+δ)/(1−δ) for 0 ≤ δ < 1. At δ = 1/10 the bound is 11/9. |
| IC.4 | For every positive diagonal tolerance and proposed bound K, a four-cell chain passes the tolerance while its conductance contrast and quotient spread both exceed K. |
| IC.5 | Any linear combination of historical snapshots vanishes outside their joint support. On every nonempty new front outside that support, the peak absolute prediction error equals the peak absolute forcing. |
| IC.6 | The rational checker transfers an accepted row budget to IC.3. A three-cell chain with edge weights 1,000,000 and 1 and storage 10 accepts deletion of the weak off-diagonal pair at 1/10 and rejects it at 1/11. |

### Reading the model

IC.1 uses the dense scalar operation count n(n+1)(2n+1)/6, counting a square
root or division as one operation. The identity saves ab(a+b+1) operations
on blocks of sizes a and b. It makes no sparse ordering or timing prediction.

For a symmetric matrix with nonpositive off-diagonals, each row sum equals
its diagonal dominance margin. A symmetric drop increases or preserves this
margin. A Schur update subtracts a nonpositive multiple of the pivot margin.
The isolated pivot stays on the diagonal. Weak dominance alone allows the
singular two-cell Laplacian with diagonal 1 and off-diagonal −1, even if the
drop set is empty. IC.2 therefore distinguishes strict inputs from weak
inputs for which positive definiteness is supplied separately.

IC.3 uses E = A − B, with A = D + T and B the candidate preconditioner.
Symmetry and 2|xᵢxⱼ| ≤ xᵢ² + xⱼ² give |xᵀEx| ≤ δ xᵀDx ≤ δ xᵀAx.
The resulting sandwich controls the spectral condition number via the spread
of xᵀAx / xᵀBx over nonzero x. No condition estimate for T enters the proof.
The checker tests E, D and δ. Its caller supplies symmetry and positive
semidefiniteness of T, discharged by a sum of squares for the cascade.

IC.4 uses unit storage and conductances g, t, g. Deleting the middle
off-diagonal pair leaves the endpoint mode's quotient at 1. The constant
mode's quotient becomes 4/(4+2t). Increasing g can make the dropped fraction
of each affected diagonal arbitrarily small even as their ratio 1+t/2 grows.

## Replay

From the repository root with the pinned toolchain and Mathlib available, run

```sh
GATE_PARANOID=1 bash gate/gate.sh --domain domains/storage_scaled_tile_ic
```

The trusted statement surface comprises `Challenge.lean`, `Challenge/TileIC.lean`
and `FloodLeanStorageScaledTileIC/Spec/Model.lean`. The freeze in
`spec/SHA256SUMS.txt` also binds the comparator, witness inventory,
toolchain and Lake dependency pins.
The challenge uses the repository's statement-only placeholders. The independent
solution and witnesses have no proof holes. Only `propext`, `Quot.sound`
and `Classical.choice` are permitted. IC.4 and IC.6 are closed statements.

## What Lean Does NOT Prove

| Aspect | Scope boundary |
| --- | --- |
| Floating-point arithmetic | No rounding, cancellation or underflow guarantee. |
| Guard clamps | No wet/dry cutoff, mask construction or tolerance policy. |
| Unmodeled branches | No extraction from compiled code, nonlinear outer loop, or derivation of a factor residual from a particular implementation. |
| Solver convergence | No iteration count, wall time or performance claim. IC.5 concerns direct prediction error. Applying a coupled operator may change the residual. |
| Physical validation | No mesh accuracy, engineering approval or regulatory claim. |

Compiled-engine probes and independent back-translation remain pending.
