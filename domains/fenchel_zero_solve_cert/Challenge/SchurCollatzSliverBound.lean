module

public import FloodLeanFenchelZeroSolveCert.Spec.SchurCollatzSliverBound

/-! Frozen challenge statements for `SchurCollatzSliverBound`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

/-- Row-sum slack certificate (`thm:cert`): for an inverse-positive strictly dominant Z-matrix and
`A e = r`, every error component satisfies `|e_i| ≤ max_j |r_j| / s_j`. -/
theorem row_sum_slack_bound {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (e r : ι → ℝ)
    (hInv : InvPos A) (hSdd : SddZMatrix A) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ ⨆ j, |r j| / rowSum A j := sorry

/-- Schur–Collatz sliver certificate (Fix 2): for an independent set `S` with positive diagonal and
non-negative row sums (`rowSum A j = 0` is allowed) and positive row sums off `S`,
`|e_i| ≤ ρ_wet + δ_max`. -/
theorem schur_collatz_sliver_bound {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (S : Finset ι) (e r : ι → ℝ)
    (hInv : InvPos A) (hOff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hIndep : ∀ j ∈ S, ∀ m ∈ S, j ≠ m → A j m = 0)
    (hDiag : ∀ j ∈ S, 0 < A j j) (hSlack : ∀ j ∈ S, 0 ≤ rowSum A j)
    (hWet : ∀ k, k ∉ S → 0 < rowSum A k) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ rhoWet A S r + deltaMax A S r := sorry

/-- Schur–Collatz cluster certificate: cells of `S` may be adjacent, provided each has positive
exterior-to-`S` margin `γ_j > 0` and non-negative row sum; then `|e_i| ≤ ρ_wet^cl + δ_max^cl`. -/
theorem schur_collatz_cluster_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (S : Finset ι) (e r : ι → ℝ)
    (hInv : InvPos A) (hOff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hMargin : ∀ j ∈ S, 0 < clusterMargin A S j) (hSlack : ∀ j ∈ S, 0 ≤ rowSum A j)
    (hWet : ∀ k, k ∉ S → 0 < rowSum A k) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ rhoWetCluster A S r + deltaMaxCluster A S r := sorry

/-- Entrywise round-toward-zero truncation `0 ≤ ŵ ≤ w` of normalized off-diagonal weights keeps the
Z-matrix sign, never shrinks a row margin `1 - ∑ w`, and so keeps the operator in `SddZMatrix`. -/
theorem rtz_entrywise_sdd_preservation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w wHat : ι → ι → ℝ)
    (hNonneg : ∀ i j, i ≠ j → 0 ≤ wHat i j) (hLe : ∀ i j, i ≠ j → wHat i j ≤ w i j)
    (hMargin : ∀ i, 0 < 1 - ∑ j ∈ univ.erase i, w i j) :
    (∀ i j, i ≠ j → unitDiagMat wHat i j ≤ 0) ∧
    (∀ i, 1 - ∑ j ∈ univ.erase i, w i j ≤ 1 - ∑ j ∈ univ.erase i, wHat i j ∧
      0 < 1 - ∑ j ∈ univ.erase i, wHat i j) ∧
    SddZMatrix (unitDiagMat wHat) := sorry

end FloodLeanFenchelZeroSolveCert
