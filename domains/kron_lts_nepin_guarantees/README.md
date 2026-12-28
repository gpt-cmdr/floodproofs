# Kron reduction, local time stepping and nonlinear face updates

A fast cell has three units of water and requests two on each of two ticks.
The first transfer goes through. At the second tick only one unit remains,
so the donor factor is one half. A slower receiver records the first two
units in a register, then settles all three when its interval closes.
The two cell volumes alone need not balance between updates. At synchronization
the registers are empty and the volume changes sum to zero.

This pack contains six **L1 exact-arithmetic models**. The local replay
classification is **HYPOTHESIS** pending the separate public attestation
process. The [reviewed signatures](../../reviews/thm-kron-lts-nepin-guarantees/round-2/statements.md)
give the full hypotheses and quantifiers. The six linked specifications below
are the trusted statement surface.

| Model | What follows from the stated hypotheses |
|---|---|
| [T1 · Kron reduction](FloodLeanKronLtsNepinGuarantees/Spec/Kron.lean) | A degree-zero, one or two pivot on the current weighted graph creates at most one edge and never increases the edge count. Positive storage and symmetric nonnegative conductances survive. Recovery solves the original equations exactly when the core vector solves the reduced equations. A positive uniform error bound is strict on eliminated rows. |
| [T2 · Staggered transfers](FloodLeanKronLtsNepinGuarantees/Spec/Transfers.lean) | The donor spends the smaller of settled stock and outgoing cell-step demand. Admissible clocks integrate the raw face rates exactly. Delayed credits preserve positivity and balance at synchronization. For the misaligned control, independent endpoint sampling loses two units even with unit limiter factors. |
| [T3 · Wave energy](FloodLeanKronLtsNepinGuarantees/Spec/Waves.lean) | Oppositely signed adjoint couplings conserve modified energy. A weighted degree bound gives two-sided estimates. Strictly below the threshold these bound physical energy for all iterates. At equality a nonzero state has zero modified energy. Above the bound a two-cell mode grows by a factor of −2 each step. |
| [T4 · Conductance](FloodLeanKronLtsNepinGuarantees/Spec/Face.lean) | Lagging a capped conductance alternates exactly between stages 1 and 2. For a monotone bounded Lipschitz law on a nonnegative band with bracketed residual, the majorized iteration contracts and converges monotonically to its unique root. |
| [T5 · Restart](FloodLeanKronLtsNepinGuarantees/Spec/Fork.lean) | A complete state and history snapshot reproduces a deterministic run after a common forcing prefix. Under identical new forcing the full restart gives 7 and the reset-history restart gives 5. |
| [T6 · Diffusion](FloodLeanKronLtsNepinGuarantees/Spec/Diffusion.lean) | Repeating the initial rate across fine updates is one explicit step over the full duration. In the example, initial depths (1, 0) become (−1, 1) while the unique implicit pair is (1/2, 1/4). Both conserve storage-weighted mass. |

## Reading the bounds

* **Kron.** A pivot with storage S and diagonal d reduces the sum of storage
  coefficients by S²/d. The invariant is the storage-weighted balance with
  its load included. Laplacian flux sums to zero. A core value can attain
  the error bound because recovery leaves it untouched.
* **Time stepping.** A level l has period 2^l. Face rates stay fixed within
  a block. Limiting occurs on the donor clock and can change mid-block.
  Settled stock excludes incoming credits until the next cell update.
* **Waves.** The gradient is left minus right. The stage step subtracts
  its adjoint and the discharge step adds the new gradient. Only active
  edges with positive weights enter the reciprocal energy. The local row
  condition is sufficient. The expanding mode is a concrete example.
* **Face law.** NEPIN stands for Nonlinear Elimination Preconditioned Inexact
  Newton. The modeled operation is a scalar diagonal majorant. If the upper
  stage is b and the conductance is L-Lipschitz, the added term M must cover
  bL. The diagonal also includes the positive storage and a conductance cap.
  A complete multidimensional method lies outside this model.

## Verification

[Challenge](Challenge.lean) and [Solution](Solution.lean) compile the same
derivations in separate environments. Each root includes the six approved
signatures verbatim. Repeating a derivation supplies a comparison target
and does not constitute an independent second proof. The solution imports
the [graph witnesses](FloodLeanKronLtsNepinGuarantees/Witness/Graphs.lean) and
[other model witnesses](FloodLeanKronLtsNepinGuarantees/Witness/Models.lean).
The [headline list](spec/headline.txt) binds each theorem to its hypothesis
bundle and concrete example. The [manifest](spec/SHA256SUMS.txt) freezes the
reference sources, definitions, comparison configuration, headline list and pins.

The independent [first review](../../reviews/thm-kron-lts-nepin-guarantees/round-1/audit.md)
requested three major and seven minor revisions. The
[second review](../../reviews/thm-kron-lts-nepin-guarantees/round-2/audit.md) approved the revised
statement surface before proof construction. These were mathematical statement
reviews. No compiled-engine parity or Tier A attestation is asserted here.

From this directory with Lean and Mathlib v4.36.0, run

```sh
lake build --wfail FloodLeanKronLtsNepinGuarantees Challenge Solution
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanKronLtsNepinGuarantees
python -I -B falsify/controls.py
```

For the full sandboxed check on a compatible Linux host, run from the repository root

```sh
GATE_PARANOID=1 bash gate/gate.sh --domain domains/kron_lts_nepin_guarantees
```

The [rational controls](falsify/controls.py) exercise weak storage, changing
duration, donor exhaustion, reversed flow, the wave threshold, the area kink,
history loss and the coarse diffusive limit. They check the models only.

## What Lean Does NOT Prove

| Outside the L1 models | Further evidence needed |
|---|---|
| Floating-point error, cancellation or overflow | Arithmetic analysis on the implemented operations |
| Guard tolerances, floor clamps and wetting decisions | Boundary tests against the implementation |
| Unmodeled branches, retries and snapshot serialization | Compiled-engine comparisons and restart traces |
| Convergence of an arbitrary coupled solver | Analysis and experiments for that solver and mesh |
| Physical validation, regulatory acceptance or engineering approval | Independent observations and appropriate professional review |
