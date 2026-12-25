# Pressure iteration, graph reduction and edge energy

A pressure solve can use a nonlinear storage table directly. On a frozen graph,
add the row degree times stage to each storage curve before inverting it. A
positive lower bound on the slope makes this **plain** simultaneous iteration
contract, even across kinks. The bound deteriorates as storage vanishes.
The package name refers to the broader solver family. The results do not
cover Chebyshev extrapolation.

This is an **L1** exact-arithmetic model package. Its trusted statement surface
consists of [Graph](FloodLeanProxChebKronConservation/Spec/Graph.lean)
and [Steps](FloodLeanProxChebKronConservation/Spec/Steps.lean).
The [reference root](Challenge/Conservation.lean) imports only those definitions.
The separate [solution root](Solution.lean) imports the three proof modules and
[concrete witnesses](FloodLeanProxChebKronConservation/Witness/Conservation.lean).
The [comparator list](comparator.json) binds the six theorem names. The
[headline list](spec/headline.txt) binds each hypothesis bundle to its witness.

## Six statements

| L1 theorem | Interpretation |
|---|---|
| `prox_casulli_fixed_point_and_contraction` | On a finite nonempty graph, continuous storage has all secants bounded below by the same positive `s`. Each scalar map is bijective. Fixed points solve the Casulli equations in both directions. The order-preserving iteration converges from any initial stage to a unique solution. The sup distance contracts by at most `maxᵢ dᵢ/(s+dᵢ) < 1`. |
| `weighted_edge_charge_coercivity` | With positive prices and storage, charge each row `Σⱼ wᵢⱼ(1+vⱼ/vᵢ)`. If this fits `4(1−ε)Sᵢ` with `0 ≤ ε < 1`, a square identity gives the same upper bound on the Laplacian quadratic form relative to storage. The equivalent lower bound on the slack is strict for nonzero vectors if ε is positive. At ε = 0 it only guarantees semidefiniteness. |
| `kron_degree1_schur_conservation_and_mmatrix` | Eliminate one vertex of any degree. The reduced weights are symmetric and nonnegative. The Laplacian kills constants and has nonnegative quadratic form. Interior fluxes cancel in aggregate. Both systems balance stored volume against total load. Storage stays strictly positive and nonnegative reduced loads force nonnegative stages. The reduced equations and back-substitution are equivalent to the full equations. |
| `drag_damped_explicit_stability_bound` | For `0 < γ ≤ 1` and nonnegative half-eigenvalue `σ`, both roots of `z² − (1+γ−2σ)z + γ` lie in the closed unit disk exactly when `σ ≤ 1+γ`. At `γ=1/20, σ=3/2` a root lies outside. Bundling this fixed example with the general bound keeps the regression case in the same comparator target. |
| `volume_chord_multirate_mass_and_energy` | For one accepted edge substep, the same signed volume leaves one cell and enters the other. The potential and kinetic energy together change by `−hν((q+q′)/2)²`. Zero drag gives exact conservation. |
| `walk_survival_schur_bound` | Partition any finite, nonnegative, strictly row-substochastic walk into retained and eliminated states. The interior block of `I−P` is invertible. The reduced kernel is again nonnegative with all row sums strictly below one. At every natural power the reduced survival vector is bounded above by the original survival on retained states. |

## Reading the hypotheses

The scalar inverse is total because continuity rules out jumps. For example,
`V(x) = x + 1[x ≥ 0]` has lower secant slope one but misses the value one half.
The real product metric on finitely many cells is the sup metric. An isolated
cell has contraction factor zero. A dry plateau violates the positive slope
floor.

For a pivot with storage `s`, incident weights `a` and load `t`, write
`p = s + Σ aᵢ`. A leaf transfers `aᵢs/p` to retained storage and `aᵢt/p`
to the load. In a chain, the new weight `aᵢaⱼ/p` adds to any existing
parallel edge. Diagonal fill multiplies a zero difference. It still counts toward degree,
the contraction factor and price budgets. Remove it for a loop-free splitting. Positive storage
plus a symmetric nonnegative graph Laplacian gives the strictly diagonally
dominant Stieltjes form. The zero row sum concerns the Laplacian alone.

The modal criterion concerns root moduli. At `γ=1, σ=2`, the double root
`−1` permits the growing sequence `(−1)ⁿ n`. For the drag counterexample,
the polynomial changes sign between −2 and −1.

A chord uses the potential difference divided by the signed volume change.
At coincident volumes the supplied stage does zero work. The hypothesis
includes the midpoint momentum equation. The identity is local to a fixed
metric. Summing losses over accepted substeps requires consistent states
and the same Hamiltonian throughout. No existence of an admissible transfer
or nonnegative-volume guarantee follows.

The walk acts on columns. One reduced transition includes the entire
excursion through eliminated states until the next retained visit.
The estimate compares survival probabilities for the same exponent,
including zero. It needs no reversibility. A spectral condition number
estimate would require further analysis.

## Reproduce

From this package with Lean and Mathlib 4.36.0, run

```sh
python -I -B falsify/controls.py
sha256sum --check --strict spec/SHA256SUMS.txt
lake exe cache get
lake build --wfail
lake build --wfail Challenge Solution
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanProxChebKronConservation
```

The [rational controls](falsify/controls.py) exercise a kink and abrupt
weight changes, tight star budgets, leaves and parallel fill, a repeated
root, zero and positive drag and a holding state. These are model examples.
For the sandboxed Linux gate, run
`GATE_PARANOID=1 bash gate/gate.sh --domain domains/prox_cheb_kron_conservation`
from the repository root. The local results carry no Tier A attestation.

## What Lean Does NOT Prove

| Outside the L1 statements | Evidence still needed |
|---|---|
| IEEE-754 arithmetic, cancellation or finite precision inverses | L4 bounds or compiled comparisons |
| Wetting, clipping, guard tolerances and startup overrides | L2 boundary tests |
| Assembly, implementation branches and time histories | L2 differential checks and L3 traces |
| Accelerated iteration, changing weights or outer solver convergence | Separate analysis and real-mesh tests |
| Runtime savings, implicit cell counts and selector iteration counts | Matched benchmarks |
| Informal derivations, physical validation or regulatory acceptance | Independent mathematical and engineering assessment |
