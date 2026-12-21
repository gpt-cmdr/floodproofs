module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Spec `Common` — Shared Quadratic Forms, Block Partitions, Cholesky States & Rational Primitives

Shared exact-arithmetic primitives reused across all theorems (`BL.1`–`BL.6`) in
`domains/compensated_blr_cholesky` following Bram Cohen's Modularize / Memoize / Program / Derive
discipline:
- Quadratic forms, symmetric positive definiteness, SDD M-matrices, and SPSD Laplacians.
- Exact and arbitrary tile-drop incomplete Cholesky elimination states (`BL.1`).
- Block partitions, block bilinear forms, Euclidean block norms, and storage-scaled
  compensating block-diagonal shift forms (`BL.3`–`BL.4`).
- Symmetric `2 × 2` block matrices, trailing Schur complements, and Loewner order (`BL.5`).
- Structurally recursive computable `Rat` fold primitives (`finSum`, `finAll`) for kernel-reducible
  certificates.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `IsSddMMatrix` / `exactCholState` / `incompleteCholState` (exact scalar pivot updates under symmetric drop mask `P`; omits floating-point rounding and supernodal panel blocking) | abstract-input | M-matrix tile-drop incomplete Cholesky (`BL.1`, Meijerink–van der Vorst) | `PENDING-L2: FP64 supernodal tile-drop pivot positivity & fill-in monotonicity sweep` |
| `IsSpsdLaplacian` / `diagMat d + T` (abstract symmetric PSD operator `T` plus positive diagonal storage `d`; omits nonlinear outer-step storage updates) | abstract-input | Semi-implicit 2D diffusion-wave SPD linear system `A = D + T` | `PENDING-L2: assembled 2D DW matrix symmetry, SPD margin, and Rayleigh quotient probe` |
| `blkNorm` / `blkBilinear` / `compensatedShiftQuad` (exact Euclidean block norms and exact `Real.sqrt (dmin I / dmin J)` scaling; omits RRQR Householder rounding and FP64 square-root error) | abstract-input | Storage-scaled compensated BLR (`SS-CBLR`, `BL.3`–`BL.4`) | `PENDING-L2: top-3 ND separator RRQR residual norm & FP64 compensation shift parity probe` |
| `blockMat` / `schurComp` (`A22 - A12ᵀ * A11⁻¹ * A12` over `ℝ`; omits block-triangular `TRSM`/`SYRK` floating-point backward error) | abstract-input | Elimination-tree frontal Schur complement update (`BL.5`) | `PENDING-L2: frontal Schur complement SPD survival across nested-dissection separator levels` |
| `finSum` / `finAll` (exact `Rat` structural folds over `Fin n`; omits fixed-width `f64` summation order) | startup-override | Computable rational `SS-CBLR` certificate evaluator | `PENDING-L2: exact Rat certificate vs FP64 Frobenius budget check parity probe` |
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

/-! ### Computable rational fold primitives -/

/-- Structurally recursive exact rational sum over `Fin n` (avoids `Multiset` quotients in kernel
reduction). -/
def finSum : {n : ℕ} → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structurally recursive universal Boolean check over `Fin n`. -/
def finAll : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll (fun i : Fin n => p i.castSucc) && p (Fin.last n)

/-! ### Real matrix lifts from exact rational tables -/

/-- Lift a rational vector `Fin n → ℚ` into `Fin n → ℝ`. -/
noncomputable def liftVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ :=
  fun i => (v i : ℝ)

/-- Lift a rational matrix `Fin n → Fin n → ℚ` into `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def liftMat {n : ℕ} (M : Fin n → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (M i j : ℝ)

noncomputable section

/-! ### Quadratic forms, SPD matrices, Laplacians & M-matrices -/

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, x i * A i j * x j

/-- Diagonal matrix with diagonal entries `d`. -/
def diagMat {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal d

/-- Symmetric positive definiteness: `Aᵀ = A` and `0 < xᵀ A x` for every nonzero `x`. -/
def IsSymPosDef {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : ι → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Symmetric positive semidefinite Laplacian / conductance matrix. -/
def IsSpsdLaplacian {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ quadForm T x

/-- Symmetric strictly diagonally dominant M-matrix (Z-matrix with strictly positive row sums). -/
def IsSddMMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j : Fin n, i ≠ j → A i j ≤ 0) ∧ (∀ i : Fin n, 0 < ∑ j : Fin n, A i j)

/-- Generalized Rayleigh quotient `(xᵀ B x) / (xᵀ A x)`. -/
def rayleighQuot {ι : Type*} [Fintype ι] (B A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  quadForm B x / quadForm A x

/-! ### Exact and tile-drop incomplete Cholesky elimination states (`BL.1`) -/

/-- Apply a symmetric off-diagonal drop mask `P` to `M` (diagonal entries untouched; off-diagonal
entry `(i, j)` is retained iff `P i j && P j i = true`). -/
def applyDrop {n : ℕ} (P : Fin n → Fin n → Bool) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then M i j
    else if P i j && P j i then M i j
    else 0

/-- Single Gaussian / Cholesky Schur elimination step at pivot `k` updating trailing entries
`i > k, j > k`. -/
def schurElimStep {n : ℕ} (k : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val ≤ k.val ∨ j.val ≤ k.val then M i j
    else M i j - M i k * M k j / M k k

/-- Exact Cholesky trailing-submatrix state after `t` elimination steps. -/
def exactCholState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | t + 1 =>
    if h : t < n then schurElimStep ⟨t, h⟩ (exactCholState A t)
    else exactCholState A t

/-- Exact Cholesky pivot at index `k`. -/
def exactCholPivot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  exactCholState A k.val k k

/-- Incomplete Cholesky trailing-submatrix state under arbitrary tile-drop mask `P`,
dropping off-diagonal entries outside `P` initially and after every Schur elimination step. -/
def incompleteCholState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → Fin n → Bool) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => applyDrop P A
  | t + 1 =>
    if h : t < n then applyDrop P (schurElimStep ⟨t, h⟩ (incompleteCholState A P t))
    else incompleteCholState A P t

/-- Incomplete Cholesky pivot at index `k` under tile-drop mask `P`. -/
def incompleteCholPivot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Fin n → Bool) (k : Fin n) : ℝ :=
  incompleteCholState A P k.val k k

/-! ### Block partitions & Storage-Scaled Compensated BLR forms (`BL.3`–`BL.4`) -/

/-- Squared Euclidean norm `‖x_I‖₂²` of block `I` of `x` under partition `blk : Fin n → Fin p`. -/
def blkNormSq {n p : ℕ} (blk : Fin n → Fin p) (I : Fin p) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => blk i = I), (x i) ^ 2

/-- Euclidean norm `‖x_I‖₂` of block `I` of `x`. -/
def blkNorm {n p : ℕ} (blk : Fin n → Fin p) (I : Fin p) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (blkNormSq blk I x)

/-- Block bilinear form `x_Iᵀ E_{IJ} x_J`. -/
def blkBilinear {n p : ℕ} (blk : Fin n → Fin p)
    (E : Matrix (Fin n) (Fin n) ℝ) (I J : Fin p) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => blk i = I),
    ∑ j ∈ Finset.univ.filter (fun j => blk j = J), x i * E i j * x j

/-- Storage-scaled compensating block-diagonal quadratic form
`xᵀ Δ x = ∑_I (∑_{J ≠ I} √(dmin_I / dmin_J) ε_{IJ}) ‖x_I‖₂²`. -/
def compensatedShiftQuad {n p : ℕ} (blk : Fin n → Fin p)
    (dmin : Fin p → ℝ) (ε : Fin p → Fin p → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ I : Fin p,
    (∑ J ∈ Finset.univ.erase I, Real.sqrt (dmin I / dmin J) * ε I J) * blkNormSq blk I x

/-- Off-block-diagonal symmetric perturbation bound: `E` is symmetric, vanishes on diagonal blocks
`blk i = blk j`, `ε` is symmetric non-negative with zero diagonal, and every off-diagonal block
satisfies `|x_Iᵀ E_{IJ} x_J| ≤ ε_{IJ} ‖x_I‖₂ ‖x_J‖₂`. -/
def BlkNormBound {n p : ℕ} (blk : Fin n → Fin p)
    (E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ) : Prop :=
  E.IsSymm ∧
  (∀ i j : Fin n, blk i = blk j → E i j = 0) ∧
  (∀ I J : Fin p, 0 ≤ ε I J) ∧
  (∀ I J : Fin p, ε I J = ε J I) ∧
  (∀ I : Fin p, ε I I = 0) ∧
  (∀ I J : Fin p, ∀ x : Fin n → ℝ, I ≠ J →
    |blkBilinear blk E I J x| ≤ ε I J * blkNorm blk I x * blkNorm blk J x)

/-! ### Symmetric `2 × 2` block matrices & trailing Schur complement (`BL.5`) -/

/-- Symmetric `2 × 2` block matrix `[[A11, A12], [A12ᵀ, A22]]` indexed by `Fin m ⊕ Fin k`. -/
def blockMat {m k : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ)
    (A12 : Matrix (Fin m) (Fin k) ℝ) (A22 : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
  Matrix.fromBlocks A11 A12 A12.transpose A22

/-- Trailing Schur complement `S = A22 - A12ᵀ * A11⁻¹ * A12`. -/
def schurComp {m k : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ)
    (A12 : Matrix (Fin m) (Fin k) ℝ) (A22 : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  A22 - A12.transpose * A11⁻¹ * A12

/-- Loewner order `blockMat A11 A12 A22 ⪯ blockMat A11' A12' A22'` via quadratic forms. -/
def BlockLoewnerLe {m k : ℕ}
    (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ) (A22 : Matrix (Fin k) (Fin k) ℝ)
    (A11' : Matrix (Fin m) (Fin m) ℝ) (A12' : Matrix (Fin m) (Fin k) ℝ) (A22' : Matrix (Fin k) (Fin k) ℝ) :
    Prop :=
  ∀ z : Fin m ⊕ Fin k → ℝ,
    quadForm (blockMat A11 A12 A22) z ≤ quadForm (blockMat A11' A12' A22') z

end

end FloodLeanCompensatedBlrCholesky
