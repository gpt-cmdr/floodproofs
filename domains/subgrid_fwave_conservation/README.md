# Subgrid lake balance, HLL donors and centered IMEX damping

A cell can receive nonzero pressure on every wet face and still stay at rest.
Subtract the static thrust evaluated on the **same** face table. Across two
ponds at different levels the shared sill must be dry on both sides.

This package targets **L1** in exact real arithmetic. Its trusted statement
surface is [Hydraulics](FloodLeanSubgridFwaveConservation/Spec/Hydraulics.lean)
and [Dynamics](FloodLeanSubgridFwaveConservation/Spec/Dynamics.lean).
The [Challenge](Challenge/Conservation.lean) carries complete reference proofs
so it can be compiled on its own. The solution uses only the separate
[Proof](FloodLeanSubgridFwaveConservation/Proof) and
[Witness](FloodLeanSubgridFwaveConservation/Witness) trees. The two roots
declare the same six names in separate environments.

## Statements and dependencies

| L1 target | Inputs and conclusion |
|---|---|
| `multi_pond_c_property` | One stage per mesh cell induces two traces per face. Equal stages or two dry sides give identical states. A consistent flux returns zero mass and both static thrusts, so each cell has zero mass and force residuals. |
| `subgrid_mass_telescoping` | Each oriented face contributes once per endpoint with opposite signs. Summing the update leaves only the outward boundary term, even with parallel faces. A closed boundary conserves total volume. |
| `secant_thrust_identity_and_bounds` | Integrate monotone nonnegative area from a dry datum to define thrust per unit gravity. For either ordering of stages, the thrust difference equals the interval mean times the signed stage difference. Endpoint areas bound the mean, with the point value on the diagonal. Reversing the stages preserves the mean. |
| `hll_branch_free_positivity` | Ordered bounding speeds and nonnegative areas give two nonnegative donors. The outward flux is their difference. A nonnegative step that fits the sum of own donors in the available volume leaves a nonnegative volume. Strict slack gives a strictly positive remainder. |
| `hll_vs_fwave_sonic_defect` | With distinct speeds bracketing zero, HLL minus the incoming two-wave mass trace equals the Roe defect divided by the speed gap. Equality is equivalent to zero defect. The theorem gives both sonic endpoint formulas. |
| `switching_damped_energy_dissipation` | Testing the fixed linear recurrence against the two-step increment gives an exact loss from the implicit edges and the current centered PSD damping matrix. Under `Coercive`, energy is nonnegative. For any sequence of PSD damping matrices, the initial energy bounds all later energies. |

The geometry proof uses integral additivity and comparison with constants,
then applies the bounds at the dry datum. This covers piecewise-affine
profiles even if their slope drops. For example, the area capped at one
has endpoint values 0 and 1 at stages 0 and 2, but midpoint area 1.
An assumption of convex area would exclude this profile.

## Two boundary checks

For left and right speeds `l < r`, put `L = min(l,0)`, `R = max(r,0)`.
Both outward donors use the positive divisor `R − L`.

```text
D_left  = a R (u − L) / (R − L)
D_right = b (−L) (R − v) / (R − L)
Q_HLL   = D_left − D_right
```

At `(a,b,u,v,l,r) = (1,1,2,1,1,3)` the left donor is 2. Using the
unclipped middle-branch estimate would give 3/2. With volume 2 and step 1
the cell drains exactly. A dry cell with a positive own donor may have no
admissible positive step. To orient a shared face toward the other cell,
swap the areas and use velocities `−v,−u` and speeds `−r,−l`. This swaps
the donors and negates the flux. The controls check this reversal. Omit
zero-flux dry pairs with coincident speeds from the donor sum. The rest
condition still requires consistency on identical dry states.

For momentum flux jump `m`, the defect is
`ψ = m − (l+r) ΔQ + l r Δa`. At `r = 0` the second wave is excluded. At `l = 0` the incoming trace assigns
the **full** first wave to the left, continuing the interior formula.
With unit area, velocity and gravity on the left, a dry right state,
`r = 3` and `m = −3/2`, HLL gives 1 and the trace gives 1/2.
Other zero-wave assignments can give different values. Speed widening
alone does not imply a nonzero defect.

## Energy and scope

Let `S` be storage. Edge weights include the squared timestep. The
implicit and explicit Laplacians `I,E` use the fixed weights multiplied by
`θ` and `1−θ`. Only the symmetric positive semidefinite matrix `D`
may be reselected at each step. A PSD edge Laplacian is a special case.
With `d = z−y` the recurrence and energy balance are

```text
(S+I)z − (2S−E)x + Sy + Dd = 0
B = S + (I−E)/4
energy(z,x) = (z−x)ᵀ B (z−x) + (z+x)ᵀ (I+E) (z+x)/4
energy(z,x) − energy(x,y) = −dᵀ (I/2 + D) d ≤ 0.
```

`Coercive` requires only positive semidefiniteness of `B`. The midpoint term
vanishes on constants on unanchored components. A decreasing quadratic form
can be negative without `Coercive`, and decrease alone gives no norm bound.
Moving the split, changing storage or changing timestep requires separate
accounting for the change of metric.

## Replay

From this directory with the pinned Lean and Mathlib 4.36.0 toolchain, run

```sh
python -I -B falsify/controls.py
sha256sum --check --strict spec/SHA256SUMS.txt
lake exe cache get
lake build --wfail
lake build --wfail Challenge Solution
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanSubgridFwaveConservation
```

From the repository root on a supported Linux host, run
`GATE_REQUIRE_PINNED_SUMS=1 GATE_PARANOID=1 bash gate/gate.sh --domain domains/subgrid_fwave_conservation`.
The five hypothesis bundles have explicit witnesses. The mass identity
has no physical premise. The rational controls include reversal, both
sonic boundaries and a three-cell recurrence with alternating damping.
They are examples, with no compiled-engine comparison.

## What Lean Does NOT Prove

| Scope | Evidence still needed |
|---|---|
| IEEE-754 rounding and cancellation | L4 bounds on an implemented arithmetic path |
| Wet/dry tolerances, guards, startup and clamps | L2 boundary probes on compiled code |
| Solver branches, table reconstruction and nonlinear iterations | Source correspondence and L2 comparisons |
| Instrumented time histories | L3 trace replay |
| Informal derivations or convergence on real meshes | Independent review and separate convergence analysis |
| Physical validation or regulatory acceptance | Field observations and engineering assessment |

This draft supplies no L2, L3 or L4 result. Formal publication status follows
the repository's verification receipts.
