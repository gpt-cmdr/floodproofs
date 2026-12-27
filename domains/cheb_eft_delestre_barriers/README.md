# Smoothers, rounding, bed steps, rare events and volume updates

Water one centimetre deep runs down an 18 percent slope. On one metre cells the
bed drops 18 cm between neighbors, far more than the depth. Hydrostatic
reconstruction then sees a dry lower side, and its driving term stops growing
with the slope. Here it is 1/36 of the gravity term, so equal quadratic drag
gives one sixth of the speed.

That is one of five discrete questions in this package. Each **L1** result uses
exact arithmetic. The trusted definitions are
[Operator](FloodLeanChebEftDelestreBarriers/Spec/Operator.lean),
[Rounding](FloodLeanChebEftDelestreBarriers/Spec/Rounding.lean),
[Reconstruction](FloodLeanChebEftDelestreBarriers/Spec/Reconstruction.lean),
[RareEvent](FloodLeanChebEftDelestreBarriers/Spec/RareEvent.lean) and
[Volume](FloodLeanChebEftDelestreBarriers/Spec/Volume.lean).
The [reference](Challenge/Barriers.lean) and
[solution](FloodLeanChebEftDelestreBarriers/Proof/Barriers.lean) repeat the same
derivation in separate compilation roots. Neither imports the other. The
[five input witnesses](FloodLeanChebEftDelestreBarriers/Witness/Barriers.lean)
are linked to the [headline declarations](spec/headline.txt).

## What each statement covers

| L1 result | Exact conclusion |
|---|---|
| T1 · `lottes_fourth_kind_chebyshev_spd_and_gershgorin_bound` | For a symmetric matrix with nonpositive off-diagonal entries and positive row excess, the eigenvalues scaled by the diagonal lie strictly between 0 and 2. With that fixed bound, every positive degree of the fourth-kind Chebyshev smoother is symmetric positive definite. No lower eigenvalue estimate enters. The energy form stays below twice the operator's own. |
| T2 · `eft_twosum_exact_and_portable_mmatrix_enclosure` | Four exactness conditions suffice for the rounded six-operation TwoSum, even if the intermediate b' is inexact. A compensated sum has an error bound that is quadratic in u when η = 0. Inflating that bound with two ordinary roundings gives a safe upper bound. A positive comparison vector turns it into a componentwise error bound for the linear system. An odd, idempotent rounding rule shows that the error bound alone does not make TwoSum exact. |
| T3 · `delestre_steep_slope_hydrostatic_stall_vs_tilted_drive` | Once the bed step reaches the lower cell's depth, the reconstructed source is g h² / (2 dx) at any slope. The gravity source is 2Δz/h times larger, with no upper limit as the step grows. For smaller steps the deficit is g Δz² / (2 dx). The full stage difference recovers the gravity source for uniform depth and vanishes for still water in two wet cells. |
| T4 · `cvis_rare_event_unbiased_and_linear_cv_collapse` | Importance sampling is unbiased with or without a control variate. Its exact variance change is a weighted sum over the event. The variance cannot rise if the proposal dominates p there. With equal event probabilities μ, a unit control coefficient raises variance exactly when 2 P(both) < μ(1 + μ). |
| T5 · `stelling_vce_single_solve_positivity_and_conservation` | One linear solve with nonnegative donor rates has a unique solution for any positive time step. It conserves total volume including inflow, and no cell volume is negative. Rates may differ by direction. |

## Reading the models

**TwoSum.** The exactness clause is stated for any function fl. It does not prove
Knuth's theorem for binary formats, which shows that such conditions hold for
them. The compensated sum takes the exact correction as its input. The error
radius is a real expression that is rounded only at the end.

**The sampling example.** Both events have probability 1/100 and overlap with
probability 1/400. The plain variance is 99/10000 and the unit control variate
gives 3/200. A defensive mixture built from the same low-fidelity event also
loses to plain sampling, because it seldom visits the part of the target event
that the low-fidelity model misses. A uniform proposal gives 3/20000. An
optimal control coefficient is outside the statement.

**The volume step.** The model is a conservative corrector of the kind described
by Stelling (2022). That method also has a predictor, which is not modeled. In a
two-cell example with time step 2 the explicit update leaves −1 in the first
cell, while the implicit one gives volumes 3/5 and 2/5.

**Bed slope.** The still-water result needs two wet cells. A dry bank above a
pool needs its own rule.

Two blind reviews covered the statements and witnesses before proof
construction. [Round 1](../../reviews/thm-cheb-eft-delestre-barriers/round-1/audit.md)
requested changes. [Round 2](../../reviews/thm-cheb-eft-delestre-barriers/round-2/audit.md)
accepted the [revised statements](../../reviews/thm-cheb-eft-delestre-barriers/round-2/statements.md).

## Reproduce

From this package, with Lean and Mathlib v4.36.0, run

```sh
python -I -B falsify/controls.py
sha256sum --check --strict spec/SHA256SUMS.txt
lake exe cache get
lake build --wfail
lake build --wfail Challenge Solution
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanChebEftDelestreBarriers
```

For the Linux sandbox gate, run
`GATE_PARANOID=1 bash gate/gate.sh --domain domains/cheb_eft_delestre_barriers`
from the repository root. The inventory records a local hypothesis pending
Tier A attestation. The [rational controls](falsify/controls.py) use only the
Python standard library.

## What Lean Does NOT Prove

| Outside the five L1 claims | Evidence still needed |
|---|---|
| TwoSum exactness in an IEEE 754 format, overflow and compiler reordering | L4 analysis or compiled comparisons |
| Smoother speed, convergence rate and behavior in single precision | Representative solves with measured iteration counts |
| Momentum flux, higher-order reconstruction, friction laws and wetting fronts | L2 comparison of the full cell update |
| Sampling cost, estimated coefficients and estimated normalizing constants | Repeated runs at equal cost |
| Rates that change during the step, withdrawals, open boundaries and inexact solves | Boundary tests with the actual update |
| Physical validation or regulatory acceptance | Independent engineering assessment |

## Sources

- Lottes (2023), Optimal polynomial smoothers for multigrid V-cycles, [doi:10.1002/nla.2518](https://doi.org/10.1002/nla.2518).
- Ogita, Rump and Oishi (2005), Accurate sum and dot product, [doi:10.1137/030601818](https://doi.org/10.1137/030601818).
- Ozaki, Ogita, Miyajima, Oishi and Rump (2007), A method of obtaining verified solutions for linear systems suited for Java, [doi:10.1016/j.cam.2005.08.034](https://doi.org/10.1016/j.cam.2005.08.034).
- Ogita, Oishi and Ushiro (2001), Fast verification of solutions for sparse monotone matrix equations, [doi:10.1007/978-3-7091-6217-0_14](https://doi.org/10.1007/978-3-7091-6217-0_14).
- Delestre, Cordier, Darboux and James (2012), A limitation of the hydrostatic reconstruction technique for Shallow Water equations, [doi:10.1016/j.crma.2012.08.004](https://doi.org/10.1016/j.crma.2012.08.004).
- Chakroborty, Dhulipala and Shields (2025), Covariance-free bifidelity control variates importance sampling for rare event reliability analysis, [doi:10.1137/24M1658498](https://doi.org/10.1137/24M1658498).
- Stelling (2022), Boosted robustness of semi-implicit subgrid methods for shallow water flash floods in hills, [doi:10.1016/j.compfluid.2022.105645](https://doi.org/10.1016/j.compfluid.2022.105645).
