module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# Spec `Common` — shared exact-arithmetic matrix and graph-Laplacian vocabulary

One compact vocabulary reused by every module of `domains/rtz_quantized_sdd_kron`:
dense real matrices are functions `n → n → ℝ` over a finite index type, vectors are
functions `n → ℝ`, and every sum is an exact `Finset` sum (no floating point anywhere).

* `dot`, `normSq`, `matVec`, `matMul`, `quadForm` — Euclidean / matrix primitives.
* `IsSymmetric`, `IsStrictPosDef` — symmetry and strict positive definiteness.
* `offDiag`, `offRowSum` — off-diagonal part and off-diagonal row sum `∑_{j ≠ i} w i j`.
* `rowMargin F A i = ∑_{j ∈ F} A i j` — the strict-diagonal-dominance margin of row `i`
  restricted to an active node set `F` (for an M-matrix sign pattern this equals
  `A i i - ∑_{j ∈ F, j ≠ i} |A i j|`).
* `SddMMatrixOn F A` / `SddMMatrix A` — symmetric strictly diagonally dominant M-matrix
  on the active node set `F` / on all nodes.

## Abstraction & Placeholder Ledger — Common

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Exact real matrix operations and finite sums | abstract-input | `matVec`, `matMul`, `quadForm` | PENDING-L2 compare small sparse products with a rational reference at cancellation boundaries |
| Active node set and strict row margins | abstract-input | `rowMargin`, `SddMMatrixOn` | PENDING-L2 check masked rows and zero-margin cases before and after elimination |

Definitions only. Trusted statement surface; provers never edit this file.
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def dot {n : Type*} [Fintype n] (u v : n → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, u i * u i`. -/
def normSq {n : Type*} [Fintype n] (u : n → ℝ) : ℝ :=
  dot u u

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j` for a (possibly rectangular) block. -/
def matVec {m n : Type*} [Fintype n] (A : m → n → ℝ) (x : n → ℝ) (i : m) : ℝ :=
  ∑ j, A i j * x j

/-- Matrix-matrix product `(A B)_{i j} = ∑ k, A i k * B k j` for rectangular blocks. -/
def matMul {l m n : Type*} [Fintype m] (A : l → m → ℝ) (B : m → n → ℝ) (i : l) (j : n) : ℝ :=
  ∑ k, A i k * B k j

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Symmetry predicate `A i j = A j i`. -/
def IsSymmetric {n : Type*} (A : n → n → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Strict positive-definiteness predicate `xᵀ A x > 0` for every nonzero `x`. -/
def IsStrictPosDef {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  ∀ x : n → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Off-diagonal part: `offDiag w i j = w i j` for `i ≠ j` and `0` on the diagonal. -/
def offDiag {n : Type*} [DecidableEq n] (w : n → n → ℝ) (i j : n) : ℝ :=
  if i = j then 0 else w i j

/-- Off-diagonal row sum `∑_{j ≠ i} w i j`. -/
def offRowSum {n : Type*} [Fintype n] [DecidableEq n] (w : n → n → ℝ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j

/-- Row margin on an active node set `F`: `rowMargin F A i = ∑_{j ∈ F} A i j`. -/
def rowMargin {n : Type*} (F : Finset n) (A : n → n → ℝ) (i : n) : ℝ :=
  ∑ j ∈ F, A i j

/-- Symmetric strictly diagonally dominant M-matrix on the active node set `F`:
symmetric on `F`, non-positive off-diagonals on `F`, and strictly positive row margin
`∑_{j ∈ F} A i j > 0` for every active row (equivalently `A i i > ∑_{j ∈ F, j ≠ i} |A i j|`). -/
structure SddMMatrixOn {n : Type*} (F : Finset n) (A : n → n → ℝ) : Prop where
  hSymm : ∀ i ∈ F, ∀ j ∈ F, A i j = A j i
  hOffNonpos : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → A i j ≤ 0
  hMarginPos : ∀ i ∈ F, 0 < rowMargin F A i

/-- Symmetric strictly diagonally dominant M-matrix on all nodes. -/
def SddMMatrix {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  SddMMatrixOn Finset.univ A

end FloodLeanRtzQuantizedSddKron
