# Independent statement review · Round 1

**REVISE** · 2026-12-25 · Gemini family · one blocker, three major and four minor findings

This is a condensed public receipt. The reviewer translated the definitions and
witnesses before reading the proposed statements. The original review has SHA-256
`fb72c73f66f640401be6f271e5721ed411bdb367e8d8d7e7c54803e771e1490e`.
The review concerned the mathematical statements before proof implementation.

The reviewer judged all six original implications mathematically true. The
principal concern was that a decreasing quadratic form can be negative. Calling
it a metric could imply a stability result without a sufficient timestep bound.

## Counterexample to unconditional nonnegative energy

Take two cells, unit storage, one explicit edge of weight eight and no extra
damping. In cell order let the previous, current and next vectors be
`y = (0,1)`, `x = (0,−1)` and `z = (−8,5)`. The storage term is
`(−8,8)` and the edge term is `(8,−8)`, so the recurrence holds.
Both energies equal −4. A zero change therefore cannot establish
nonnegative energy or bounded trajectories.

## Findings recorded before revision

| ID | Severity | Requested action |
|---|---|---|
| B1 | Blocker | Distinguish dissipation from positivity. Require a positive semidefinite difference form for nonnegative energy. |
| M1 | Major | Quantify over a sequence of damping matrices with one fixed backbone. |
| M2 | Major | Relate stages to mesh cells. Give a symmetric two-input rest witness and state the identical dry-state assumption. |
| M3 | Major | Complete the separate Challenge root after reviewing the statements. |
| m1 | Minor | Include the right sonic endpoint and specify how the stationary wave is assigned. |
| m2 | Minor | Document outward orientation, reversal and the coincident-speed exclusion. |
| m3 | Minor | Exercise a mixed explicit and implicit chain. Explain why the physical assumptions exceed those needed by the algebra. |
| m4 | Minor | State the symmetry of the mean area. |

The unconstrained mass identity needed no revision. See the [second review](../round-2/audit.md)
for the disposition of these findings.
