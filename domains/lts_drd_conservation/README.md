# Conservation in local time stepping and state redistribution

Two cells sharing a face can book different volumes at the first tick.
For example, a flux of 3 held over two half-unit ticks costs the fast
cell 3/2 at each tick. The slow cell receives 3 at the first tick and
nothing at the second. Their changes cancel when the clocks synchronize.
If the face reverses from +1 to −1 between two unit ticks while the slow
cell still books both ticks at once, that cell records 2 instead of 0.

This package studies when interior transfers cancel and what survives
redistribution. Its **L1** models use exact arithmetic. The trusted definitions
are [Lts](FloodLeanLtsDrdConservation/Spec/Lts.lean) and
[Redistribution](FloodLeanLtsDrdConservation/Spec/Redistribution.lean).
The [reference](Challenge/Conservation.lean) and
[solution](FloodLeanLtsDrdConservation/Proof/Conservation.lean) repeat the
same derivation in separate compilation roots. Neither imports the other.
The [six input witnesses](FloodLeanLtsDrdConservation/Witness/Conservation.lean)
are linked to the [headline declarations](spec/headline.txt).

## What each statement covers

| L1 result | Exact conclusion |
|---|---|
| T1 · `lts_substep_mass_telescoping` | A level ℓ cell books every 2^ℓ ticks starting at zero. A shared signed flux can change at each face block. With positive tick duration and cell periods dividing the face period, both endpoints integrate the same volume. The signed face sum gives each cell's macro-step change and the total is zero. Zero flux leaves every cell unchanged at every tick. |
| T2 · `lts_halo_admissibility_and_work_bound` | Take the smaller raw level on each face, then the smallest incident face level at each cell. Isolated cells keep their raw level. The result is admissible and costs exactly Σᵢ 2^(top − levelᵢ) cell updates. One positive final level suffices for strict savings against updating every cell at every tick. |
| T3 · `drd_srd_mass_conservation_and_operator_psd` | Self-inclusion and positive storage make every divisor positive. The rows of P sum to one. Both state redistribution (SRD) and delta redistribution (DRD) preserve the sum of the input volume changes. The symmetric operator has quadratic form Σⱼ ((Pᵀv)ⱼ)² / Ŝⱼ. It can have a nonzero null vector. |
| T4 · `srd_equals_drd_plus_antisymmetric_exchange_and_blend` | SRD adds an antisymmetric old-state exchange to DRD. Arbitrary symmetric real weights preserve mass. Uniform weights interpolate affinely from DRD at zero to SRD at one. In the two-cell test, blending independently by cell gives a change of 3 for an input of 2. |
| T5 · `drd_lake_at_rest_vs_srd_disturbance` | DRD preserves every zero increment state. SRD preserves a constant stage. With unit weights, bed elevations (0, 3) and still stages (1, 3), SRD produces (2, 2). The dry cell ends below its bed. |
| T6 · `srd_merged_volume_positivity_and_drd_nonpositivity_witness` | Nonnegative merged provisional volumes imply nonnegative SRD depths. A provisional sliver depth of −7 can recover to 1. In a separate withdrawal with provisional depths (1, 1), DRD gives −3/5 on the small cell. |

## Reading the models

Membership `M i j` places cell i in neighborhood j. Each cell belongs to its
own neighborhood and divides its contribution equally among all neighborhoods
containing it. Membership may be asymmetric. With Nᵢ such memberships, Pᵢⱼ is
1/Nᵢ on a membership and zero elsewhere. The merged storage Ŝⱼ is the sum
of SᵢPᵢⱼ. The DRD increment is P diag(1/Ŝ) Pᵀ ΔV. SRD instead merges the
provisional states Uᵢ + ΔVᵢ/Sᵢ and averages them back to cells.

The stage example assigns positive coefficients on both sides of the shoreline.
A dry storage curve with zero derivative is outside that model. The sign result
uses depth over constant positive plan areas. A negative DRD output shows why
positivity needs a separate condition or safeguard. It does not select a limiter.

For T4–T6, the first projection is universal and the second supplies the
closed example without extra parameters. The two reviews cover the mathematical
statements and witnesses before proof construction. [Round 1](../../reviews/thm-lts-drd-conservation/round-1/audit.md)
requested changes. [Round 2](../../reviews/thm-lts-drd-conservation/round-2/audit.md)
accepted the [revised statements](../../reviews/thm-lts-drd-conservation/round-2/statements.md).

## Reproduce

From this package, with Lean and Mathlib v4.36.0, run

```sh
python -I -B falsify/controls.py
sha256sum --check --strict spec/SHA256SUMS.txt
lake exe cache get
lake build --wfail
lake build --wfail Challenge Solution
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanLtsDrdConservation
```

For the Linux sandbox gate, run
`GATE_PARANOID=1 bash gate/gate.sh --domain domains/lts_drd_conservation`
from the repository root. The local Windows comparator ran without sandbox
isolation. The inventory records a local hypothesis pending Tier A attestation.
The [rational controls](falsify/controls.py) use only the Python standard library.

## What Lean Does NOT Prove

| Outside the six L1 claims | Evidence still needed |
|---|---|
| Floating-point rounding, summation order and cancellation | Compiled comparisons or L4 analysis |
| Wet/dry thresholds, clamps, rollback and donor limits | Boundary tests with the actual decision rules |
| Flux generation, reconstruction, source terms, boundary inflows and other branches | L2 implementation checks and L3 traces |
| Convergence, nonlinear stability, runtime savings or parallel scheduling | Separate analysis and representative measurements |
| Equivalence with informal derivations, physical validation or regulatory acceptance | Independent mathematical and engineering assessment |
