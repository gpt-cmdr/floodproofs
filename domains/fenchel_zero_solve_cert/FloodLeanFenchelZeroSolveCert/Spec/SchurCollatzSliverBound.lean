module

public import FloodLeanFenchelZeroSolveCert.Spec.Common

/-!
# Spec `SchurCollatzSliverBound` — Row-Sum and Schur–Collatz Error Certificate Quantities

Exact-real certificate quantities of the residual `r` that bound the error `e` of a linear system
`A e = r`, over the `matVec`, `InvPos` and `SddZMatrix` definitions of `Spec/Common.lean`. They
state:

1. `row_sum_slack_bound` — `|e_i| ≤ max_j |r_j| / s_j`, with `s = rowSum A > 0` everywhere.
2. `schur_collatz_sliver_bound` — `|e_i| ≤ ρ_wet + δ_max` for an independent sliver set `S`,
   allowing `s_j = 0` (an exactly dry cell) on `S`.
3. `schur_collatz_cluster_bound` — the same shape when cells of `S` may be adjacent, if `γ_j > 0`.
4. `rtz_entrywise_sdd_preservation` — entrywise truncation keeps the Z-sign and the row margins.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `SchurCollatzSliverBound`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `InvPos A` with `rowSum A j = 0` on `S` | abstract-input | Casulli Jacobian with coupled dry cells | `tests/test_schur_collatz_l2_probes.py::test_dry_cell_inverse_positivity_and_disconnected_rejection` |
| `0 ≤ rowSum A j` on `S` (needed: `A = [[1, -2], [0, 1]]`, `S = {0}`, `r = (0, 1)` gives `e_0 = 2 > 1`) | abstract-input | Non-negative storage slope on the diagonal | `tests/test_schur_collatz_l2_probes.py::test_negative_row_slack_counterexample_and_rejection` |
| `r` is the exact residual `A e` | abstract-input | Krylov stopping test on a recursive residual | `tests/test_schur_collatz_l2_probes.py::test_true_vs_recursive_residual_drift_margin` |
| Choice of `S` (any finite set meeting the hypotheses) | abstract-input | Sliver and dry-cell selector | `tests/test_schur_collatz_l2_probes.py::test_selector_independence_and_cluster_margin` |
| `⨆` over an empty index type is `0` on `ℝ` (`S = ∅` or `S = univ`) | startup-override | Empty-set reduction in a certificate kernel | `tests/test_schur_collatz_l2_probes.py::test_empty_sliver_and_all_sliver_boundary_cases` |
-/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

noncomputable section

/-! ### Certificate quantities -/

/-- Row sum (slack) `s_i = ∑ j, A i j`. -/
def rowSum {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, A i j

/-- Exterior-weighted wet bound `max_{k ∉ S} (|r_k| + ∑_{j ∈ S} (-A_kj) δ_j) / s_k`. -/
def rhoWetOf {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (S : Finset ι) (r δ : ι → ℝ) : ℝ :=
  ⨆ k : {k : ι // k ∉ S}, (|r k| + ∑ j ∈ S, -A k j * δ j) / rowSum A k

/-- Wet bound `ρ_wet` of the independent sliver certificate, with `δ_j = |r_j| / A_jj`. -/
def rhoWet {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (S : Finset ι) (r : ι → ℝ) : ℝ :=
  rhoWetOf A S r fun j => |r j| / A j j

/-- Sliver increment `δ_max = max_{j ∈ S} |r_j| / A_jj`. -/
def deltaMax {ι : Type*} (A : ι → ι → ℝ) (S : Finset ι) (r : ι → ℝ) : ℝ :=
  ⨆ j : {j : ι // j ∈ S}, |r j| / A j j

/-- Exterior-to-`S` dominance margin `γ_j = A_jj - ∑_{m ∈ S, m ≠ j} (-A_jm)`. -/
def clusterMargin {ι : Type*} [DecidableEq ι] (A : ι → ι → ℝ) (S : Finset ι) (j : ι) : ℝ :=
  A j j - ∑ m ∈ S.erase j, -A j m

/-- Cluster increment `δ_max^cl = max_{j ∈ S} |r_j| / γ_j`. -/
def deltaMaxCluster {ι : Type*} [DecidableEq ι] (A : ι → ι → ℝ) (S : Finset ι) (r : ι → ℝ) : ℝ :=
  ⨆ j : {j : ι // j ∈ S}, |r j| / clusterMargin A S j

/-- Cluster wet bound `ρ_wet^cl`, using the uniform increment `δ_max^cl` on all of `S`. -/
def rhoWetCluster {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (S : Finset ι) (r : ι → ℝ) : ℝ :=
  rhoWetOf A S r fun _ => deltaMaxCluster A S r

/-- Unit-diagonal operator `1 - w` assembled from normalized off-diagonal weights
`w_ij = -A_ij / A_ii`. -/
def unitDiagMat {ι : Type*} [DecidableEq ι] (w : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 1 else -w i j

end

end FloodLeanFenchelZeroSolveCert
