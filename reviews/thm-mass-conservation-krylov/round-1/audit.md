# Independent statement review · R-A · round 1

**Mathematical result** — All 15 L1 statements agree with the corrected claim map below. No contradictory hypothesis bundle or false formal conclusion surfaced. The [blind dossier](statement_dossier.md) records the types in mathematical English before comparison. Its SHA-256 is `c4f27a76340355e2c2f4673f7cc3375dd7ee4622ed5b0b936ea5230257e91375`.

**Track 2 verdict — REVISE.** One open major concerns correspondence and missing compiled probes, recorded in [the ledger](ledger.json). No solver revision is pinned in this pack. The review cannot establish source correspondence or executable parity. The package arrived with proofs already written. This retrospective review cannot establish the original two-turn stop. A separate fresh R-0 and the remaining merge reviews are still required. No schema-2 acceptance, human vetting, Tier A or Tier A⁺ is asserted.

The reviewer (OpenAI family) received the original builder's work (Anthropic family) without the builder conversation. The brief identified the subject and high-risk claims. I read comment-stripped definitions and statement types before the README, proof scripts and claim prose, then compared the [trusted Spec](../../../domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean), [Challenge](../../../domains/mass_conservation_krylov/Challenge/MassConservationKrylov.lean), [README](../../../domains/mass_conservation_krylov/README.md), registry summary and site metadata. There is no companion paper in this change. The table here maps each L1 claim to the Challenge line and blind entry. All definition bodies, theorem types, proofs of the 15 results and the comparator list are unchanged. Comment corrections in two trusted files required new file hashes.

## Claim map and comparison

| L1 | Challenge line | Dossier | Finding or check |
| --- | ---: | ---: | --- |
| MC.1a | 22 | 1 | Shared Q cancels by opposite signs. Equal endpoints give sign zero. Independent side evaluations require agreement. |
| MC.1b | 28 | 2 | Restricted “any set” to a finite subset. Both orientations are counted with their signs. |
| MC.2a | 93 | 7 | The minimum needs nonempty C. Positive diagonal storage gives the coercivity constant, even with zero face weights. |
| MC.2b | 108 | 8 | Solution inclusion is at N. In smaller spaces only optimality is assured. Zero start dimension and zero RHS are allowed. |
| MC.2c | 137 | 10 | Nonnegative slopes and weights and positive scaling are essential hypotheses. A dry, isolated cell with zero slope fails the path condition. |
| MC.2d | 143 | 11 | The type concludes failure of positive definiteness. The previous singularity wording exceeded this conclusion. |
| MC.2e | 125 | 9 | One invertible P, energy measured by A. Identity P need not change any space. No flexible CG or claim of CG convergence. |
| MC.3a | 35 | 3 | Removed a possible converse. With R = (1,−1), the net defect vanishes and the residual vector does not. |
| MC.3b | 45 | 4 | The complement contributes absolute residuals. With zero reference area the tested residual must vanish. No division by area occurs. |
| MC.3c | 51 | 5 | A prefix of an accepted run uses the same V and linked endpoints. K = 0 gives zero on both sides. |
| MC.3d | 65 | 6 | The matrix diagonal includes dt times the boundary slope. The storage remainder survives an exact solve. Applying a correction alone establishes no acceptance test. |
| MC.4a | 160 | 12 | The upper-bound equality uses +δmax on every positive volume. Mere absence of cancellation does not require uniform errors. The affine branch needs positive slopes. |
| MC.4b | 174 | 13 | A positive 1% error gives 10/101. The ratio to 0.01 is 1000/101, strictly between 9.9 and 10. Feet and the engineering comparator are illustrative. |
| MC.4c | 180 | 14 | Global Lipschitz assumption and equal-volume premise yield a lower bound only. The constant a need not be an attained area. |
| MC.4d | 187 | 15 | Perturbed residual acceptance is a premise. Replaced unconditional conservation language with both same-step bounds. No stage-dependent multiplier or second solve. |

## Vacuity, witnesses and controls

The [witness file](../../../domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Witness/MassConservationKrylov.lean) has eight named witnesses for the 11 theorem/bundle links. Four remaining comparator entries have no named bundle. MC.4b still has scalar hypotheses. The two flux identities allow the two-cell mesh, and MC.2d uses a nonempty type. At N = 0 the sum bounds are harmless, and MC.2a and d explicitly exclude that case. In MC.4a, |δᵢ| < 1 ensures 1+δᵢ > 0 wherever indexed. MC.4c requires δ > −1 and a > 0. MC.4d even permits δᵢ = −1 because no division occurs.

| L1 witness or control | Independent check against its construction |
| --- | --- |
| Lines 38, 43 | Unit coefficients give positive storage. With d = (1,0), one positive face anchors cell 1 to cell 0. |
| Lines 56, 65 | The volume changes (−1,1) cancel flux (1,−1). Zero residual meets ε = 0 and τ = 1/100 on both cells. |
| Line 73 | Each step increments both stages by one with matching unit sources, for every natural index. |
| Line 82 | The first column (2,−1) cancels the supplied RHS residual (−2,1). |
| Lines 97, 105 | Volume 10 and +1/100 attain the cap. Scaling 1000/101 by 101/100 gives 10 exactly. |
| Line 112 | Only cell 0 is tested. The unit defect in cell 1 attains the complement term. |
| Line 123 | Positive volumes 10 and 10 with errors ±1/100 give +1/10 and −1/10. The total change is zero. |

Four added Lean examples exercise the missing concrete instances. Identity P is invertible. The scalar equal-volume equation is inhabited. For storage x+x² and correction (1,0), the actual frozen residual gives a zero linear residual but updated defect 1. A factor 101/100 with unit reference increment and source 101/100 gives zero perturbed residual but reference defect −1/100. Both extra terms can be sharp.

A separate arithmetic check covered the 25 pairs in {−2,…,2}² with all four cell masks (unit tolerance and weights equal to absolute residuals), and the same 25 increment pairs with 16 multiplier-error pairs from {−1,−1/100,0,1/100}². No counterexample occurred. **C6 FLAGGED** on a synthetic binary64 control. Evaluating (2⁵³ + 1) − 2⁵³ in that order gives 0 versus exact 1. No compiled-engine C6 clearance follows.

## Abstraction ledger audit

The first unjustified step is identifying the returned engine state and its residual, including scaling and skipped branches, with the formal data. The proof plans also flag shared flux, matrix assembly and table bias. The ledger now names ten boundaries. All probes remain **PENDING-L2**.

| Spec input | Evidence needed outside L1 |
| --- | --- |
| Face flux | Check the same discharge reaches both residuals after limiting. |
| Storage | Inspect extrapolation and clamp effects on volume on both sides of the first knot. |
| t, q₀, d | Verify frozen assembly, sign restrictions and symmetry. Derivative terms can break symmetry. |
| Acceptance | Recompute the residual after the last correction. Check linear and nonlinear criteria separately. |
| Time, boundaries and sources | Check units, sign convention and the affine boundary slope. |
| Accepted run | Check storage and endpoint continuity at startup, restart and step growth. |
| P | Establish one repeatable linear invertible application throughout the solve. |
| Test mask and weights | Record untested residuals and behavior at zero reference area. |
| Inverse storage | Check equal-volume inversion and the Lipschitz assumption near plateaus and knots. |
| Table multiplier | Measure signed errors at both stages and check whether a single multiplier applies. |

## Replay evidence

[Expanded types](types.txt) show all 15 Challenge declarations followed by the helper, witnesses and controls from Solution. The first 15 entries are byte-identical between Challenge and Solution and to the pre-edit printout. [Axiom output](axioms.txt) covers all 26 named declarations. To regenerate, run `lake build Challenge Solution` in the domain, then `lake env lean ../../reviews/thm-mass-conservation-krylov/round-1/Inspect.lean`. To print just the Challenge portion, use `import Challenge` and the first 15 checks only.

The [development gate](gate.txt) uses the frozen comparator list. The [additional comparison](witness-comparator.txt) uses a temporary Challenge with the two fixture definitions and the 11 original witness-module signatures, the same allowed axioms and unchanged Solution. It tests proof validity for these declarations separately. Its statement inputs were derived from the witness file and have no independent freeze. Both local runs disable the comparator sandbox. Only CI can supply the requested public verification artifacts.
