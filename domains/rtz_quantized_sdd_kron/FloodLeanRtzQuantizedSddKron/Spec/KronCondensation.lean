module

public import FloodLeanRtzQuantizedSddKron.Spec.Common

/-!
# Spec `KronCondensation` (Exact Kron / Schur Sliver Condensation, Back-Substitution & Reordering)

Formal exact-arithmetic specification of:
1. One-node Kron reduction (Gaussian elimination of pivot `p`, the `1 × 1`-block Schur
   complement) `A' i j = A i j - A i p A p j / A p p` and its iteration over an arbitrary
   duplicate-free list of sliver pivots, acting on the shrinking active node set `F`.
2. Block back-substitution `x_S = A_SS⁻¹ (b_S - A_SF x_F)` and the condensed system
   `S_F x_F = b_F - A_FS A_SS⁻¹ b_S` with `S_F = A_FF - A_FS A_SS⁻¹ A_SF`.
3. Symmetric permutation congruence `(P A Pᵀ)_{i j} = A (σ i) (σ j)` and decoupled dry blocks.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `KronCondensation`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Multi-node Kron reduction is modelled as sequential one-pivot elimination (`List.foldl kronElim`); its equality with the dense block formula `A_FF - A_FS A_SS⁻¹ A_SF` is NOT formalized | abstract-input | proposed `Bounded-Kron-32` sliver condensation | `PENDING-L2: sequential vs dense block Schur parity probe` |
| `Sinv` is any exact right inverse of `A_SS`; how the engine factors the (≤ 32-node) sliver block, and its rounding, are not modelled | abstract-input | proposed `Bounded-Kron-32` sliver solve | `PENDING-L2: sliver factorization residual probe` |
| Sliver selection rules (which cells are "slivers", the 32-node bound) are not modelled; any duplicate-free pivot list inside the active set is allowed | skipped-branch | proposed sliver detector | `PENDING-L2: sliver detector coverage probe` |
| Dry-cell classification is an input set `dry`; wetting/drying transitions are not modelled | abstract-input | proposed dry-tile skip | `PENDING-L2: dry-tile skip parity probe` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.KronCondensation

/-- One-node Kron reduction (Gaussian elimination of pivot `p`):
`kronElim A p i j = A i j - A i p * A p j / A p p`. -/
def kronElim {n : Type*} (A : n → n → ℝ) (p : n) (i j : n) : ℝ :=
  A i j - A i p * A p j / A p p

/-- `Sinv` is an exact right inverse of the sliver block `A_SS`: `A_SS Sinv = I`. -/
structure SliverInverse {s : Type*} [Fintype s] [DecidableEq s] (ASS Sinv : s → s → ℝ) : Prop where
  hInv : ∀ i j, matMul ASS Sinv i j = if i = j then 1 else 0

/-- Schur complement `S_F = A_FF - A_FS A_SS⁻¹ A_SF`. -/
def schurComplement {s f : Type*} [Fintype s] (Sinv : s → s → ℝ) (ASF : s → f → ℝ)
    (AFS : f → s → ℝ) (AFF : f → f → ℝ) (i j : f) : ℝ :=
  AFF i j - matMul AFS (matMul Sinv ASF) i j

/-- Condensed right-hand side `b_F - A_FS A_SS⁻¹ b_S`. -/
def condensedRhs {s f : Type*} [Fintype s] (Sinv : s → s → ℝ) (AFS : f → s → ℝ)
    (bS : s → ℝ) (bF : f → ℝ) (i : f) : ℝ :=
  bF i - matVec AFS (matVec Sinv bS) i

/-- Sliver back-substitution `x_S = A_SS⁻¹ (b_S - A_SF x_F)`. -/
def backSubst {s f : Type*} [Fintype s] [Fintype f] (Sinv : s → s → ℝ) (ASF : s → f → ℝ)
    (bS : s → ℝ) (xF : f → ℝ) : s → ℝ :=
  matVec Sinv (fun k => bS k - matVec ASF xF k)

/-- Symmetric permutation congruence `(P A Pᵀ)_{i j} = A (σ i) (σ j)`. -/
def permCong {n : Type*} (σ : Equiv.Perm n) (A : n → n → ℝ) (i j : n) : ℝ :=
  A (σ i) (σ j)

/-- Decoupled dry block: every dry row has a nonzero diagonal, no other nonzero entry
(`A_DD` diagonal and `A_DW = 0`), and a zero right-hand side. -/
structure DryDecoupled {n : Type*} (A : n → n → ℝ) (b : n → ℝ) (dry : Finset n) : Prop where
  hDiag : ∀ i ∈ dry, A i i ≠ 0
  hDecoupled : ∀ i ∈ dry, ∀ j, j ≠ i → A i j = 0
  hRhs : ∀ i ∈ dry, b i = 0

end FloodLeanRtzQuantizedSddKron.KronCondensation
