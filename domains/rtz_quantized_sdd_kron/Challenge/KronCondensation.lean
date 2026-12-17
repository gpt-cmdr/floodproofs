module

public import FloodLeanRtzQuantizedSddKron.Spec.KronCondensation

/-! Frozen challenge statements for `KronCondensation` (`RQ.3`, `RQ.4`, `RQ.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanRtzQuantizedSddKron.KronCondensation

/-- RQ.3a One-node Kron reduction (the `1 × 1`-block Schur complement) of an SDD M-matrix on
the active set `F` is an SDD M-matrix on `F \ {p}`, with non-decreasing row margins. -/
theorem kron_step_preserves_sdd_m_matrix {n : Type*} [DecidableEq n]
    (F : Finset n) (A : n → n → ℝ) (p : n) (hA : SddMMatrixOn F A) (hp : p ∈ F) :
    SddMMatrixOn (F.erase p) (kronElim A p) ∧
      ∀ i ∈ F.erase p, rowMargin F A i ≤ rowMargin (F.erase p) (kronElim A p) i := sorry

/-- RQ.3b Sliver condensation: eliminating ANY duplicate-free list of active sliver pivots
one at a time keeps a symmetric SDD M-matrix on the remaining nodes, and every remaining row
margin is at least its original margin. -/
theorem kron_sliver_condensation_preserves_sdd_m_matrix {n : Type*} [DecidableEq n]
    (F : Finset n) (A : n → n → ℝ) (ps : List n)
    (hA : SddMMatrixOn F A) (hNodup : ps.Nodup) (hSub : ∀ p ∈ ps, p ∈ F) :
    SddMMatrixOn (ps.foldl Finset.erase F) (ps.foldl kronElim A) ∧
      ∀ i ∈ ps.foldl Finset.erase F,
        rowMargin F A i ≤ rowMargin (ps.foldl Finset.erase F) (ps.foldl kronElim A) i := sorry

/-- RQ.4a Sliver back-substitution `x_S = A_SS⁻¹ (b_S - A_SF x_F)` zeroes the residual on
EVERY eliminated sliver row, for any interface value `x_F`. -/
theorem sliver_back_substitution_residual_zero {s f : Type*}
    [Fintype s] [DecidableEq s] [Fintype f]
    (ASS Sinv : s → s → ℝ) (ASF : s → f → ℝ) (bS : s → ℝ) (xF : f → ℝ)
    (hInv : SliverInverse ASS Sinv) :
    ∀ i, bS i - matVec ASS (backSubst Sinv ASF bS xF) i - matVec ASF xF i = 0 := sorry

/-- RQ.4b Exact Kron condensation: if `x_F` solves the condensed system
`S_F x_F = b_F - A_FS A_SS⁻¹ b_S`, then `(x_S, x_F)` with back-substituted `x_S` solves the
full block system exactly (zero residual on sliver AND kept rows). -/
theorem kron_back_substitution_exact {s f : Type*}
    [Fintype s] [DecidableEq s] [Fintype f]
    (ASS Sinv : s → s → ℝ) (ASF : s → f → ℝ) (AFS : f → s → ℝ) (AFF : f → f → ℝ)
    (bS : s → ℝ) (bF : f → ℝ) (xF : f → ℝ)
    (hInv : SliverInverse ASS Sinv)
    (hSchur : ∀ i, matVec (schurComplement Sinv ASF AFS AFF) xF i = condensedRhs Sinv AFS bS bF i) :
    (∀ i, bS i - matVec ASS (backSubst Sinv ASF bS xF) i - matVec ASF xF i = 0) ∧
      (∀ i, bF i - matVec AFS (backSubst Sinv ASF bS xF) i - matVec AFF xF i = 0) := sorry

/-- RQ.6a Permutation congruence `P A Pᵀ` preserves symmetry. -/
theorem perm_congruence_preserves_symmetric {n : Type*}
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : IsSymmetric A) :
    IsSymmetric (permCong σ A) := sorry

/-- RQ.6b Permutation congruence `P A Pᵀ` preserves strict positive definiteness. -/
theorem perm_congruence_preserves_spd {n : Type*} [Fintype n]
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : IsStrictPosDef A) :
    IsStrictPosDef (permCong σ A) := sorry

/-- RQ.6c Permutation congruence `P A Pᵀ` preserves the SDD M-matrix structure exactly,
permuting the row margins. -/
theorem perm_congruence_preserves_sdd_m_matrix {n : Type*} [Fintype n]
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : SddMMatrix A) :
    SddMMatrix (permCong σ A) ∧
      ∀ i, rowMargin Finset.univ (permCong σ A) i = rowMargin Finset.univ A (σ i) := sorry

/-- RQ.6d Decoupled dry tiles are exact: every solution of `A δ = b` has `δ_i = 0` on every
decoupled dry row (`A_DD` diagonal, `A_DW = 0`, `b_D = 0`). -/
theorem dry_tile_exact_zero {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b : n → ℝ) (dry : Finset n) (hD : DryDecoupled A b dry)
    (x : n → ℝ) (hx : ∀ i, matVec A x i = b i) :
    ∀ i ∈ dry, x i = 0 := sorry

end FloodLeanRtzQuantizedSddKron.KronCondensation
