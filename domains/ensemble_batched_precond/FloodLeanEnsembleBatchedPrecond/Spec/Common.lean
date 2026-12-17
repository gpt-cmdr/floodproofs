module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Spec `Common` — Shared Exact-Arithmetic Hydraulic Operator, Boolean Galerkin, and Rational Primitives

Shared finite-dimensional exact-arithmetic definitions reused across theorems `EN.1`–`EN.6` and the
computable rational ensemble verifier in `domains/ensemble_batched_precond` (Modularize & Memoize).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `casulliMat d w` (exact real SPD SDD/M-matrix `D + T` with fixed within-step face conductances `w`; omits nonlinear stage-dependent storage/conductance assembly across outer Newton iterations) | abstract-input | Semi-implicit 2D diffusion-wave batched matrix assembly (`AoSoA-32×B`) | `PENDING-L2: outer-Newton conductance refresh & multi-storm matrix parity sweep` |
| `quadForm` / `edgeEnergy` / `boolGalerkin` (exact real finite sums; omits IEEE-754 `f32`/`f64` rounding, `DGEMM`/`TRSM` blocking order, and GPU `atomicAdd` non-determinism) | abstract-input | Batched `E-MM-PCG` triangular solve & `Ensemble-AGMG` Galerkin coarsening | `PENDING-L2: FP64/FP32 batched TRSM & coarse-grid residual parity test` |
| `geomMeanMat` (`Real.sqrt` exact real geometric mean entrywise; omits floating-point `sqrt` ULP error and wet-union dry-threshold epsilon guards) | abstract-input | Cluster geometric-mean reference preconditioner assembly | `PENDING-L2: FP64 geometric-mean assembly vs dry-floor threshold sweep` |
| `finSum` / `finAll` / `ratCasulliMat` (exact `Rat` structural folds for kernel `decide` reflection; omits finite-width floating-point arithmetic in runtime checkers) | startup-override | Computable rational ensemble spectral verifier | `PENDING-L2: rational vs FP64 spectral ratio margin check` |
-/

@[expose] public section

open Finset

namespace FloodLeanEnsembleBatchedPrecond

/-! ### Computable rational fold & matrix primitives (for kernel `decide` reflection) -/

/-- Structurally recursive exact rational sum over `Fin n` (avoids `Multiset` quotients in kernel
reduction). -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structurally recursive universal Boolean check over `Fin n`. -/
def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll (fun i : Fin n => p i.castSucc) && p (Fin.last n)

/-- Computable rational weighted graph Laplacian `(T_w)_{ij}`. -/
def ratLapMat {n : Nat} (w : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  if i = j then finSum (fun k : Fin n => if k = i then 0 else w i k) else -(w i j)

/-- Computable rational Casulli hydraulic matrix `(D + T_w)_{ij}`. -/
def ratCasulliMat {n : Nat} (d : Fin n → Rat) (w : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  (if i = j then d i else 0) + ratLapMat w i j

/-- Computable rational quadratic form `xᵀ A x`. -/
def ratQuadForm {n : Nat} (A : Fin n → Fin n → Rat) (x : Fin n → Rat) : Rat :=
  finSum (fun i : Fin n => finSum (fun j : Fin n => x i * A i j * x j))

noncomputable section

/-! ### Real quadratic forms, hydraulic diffusion-wave matrices, and M-matrix structure -/

/-- Real quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, x i * A i j * x j

/-- Diagonal storage quadratic form `∑ i, d i * x_i²`. -/
def diagQuad {ι : Type*} [Fintype ι] (d x : ι → ℝ) : ℝ :=
  ∑ i : ι, d i * (x i) ^ 2

/-- Symmetric edge-conductance Dirichlet energy `(1/2) ∑_i ∑_j w_{ij} (x_i - x_j)²`. -/
def edgeEnergy {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i : ι, ∑ j : ι, w i j * (x i - x j) ^ 2

/-- Weighted graph Laplacian matrix `T_w` with `(T_w)_{ii} = ∑_{k ≠ i} w_{ik}` and
`(T_w)_{ij} = -w_{ij}` for `i ≠ j`. -/
def lapMat {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -(w i j)

/-- Semi-implicit 2D diffusion-wave (Casulli) SPD hydraulic operator `A = D + T_w`. -/
def casulliMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (w : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => (if i = j then d i else 0) + lapMat w i j

/-- Matrix symmetry predicate `A_{ij} = A_{ji}`. -/
def IsSymmetric {ι : Type*} (A : ι → ι → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Strict positive-definiteness predicate `xᵀ A x > 0` for all nonzero `x`. -/
def IsStrictPosDef {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Symmetric strictly diagonally dominant M-matrix with explicit positive storage margin `d i > 0`:
`A_{ii} = d_i + ∑_{j ≠ i} (-A_{ij})` and `A_{ij} ≤ 0` for `i ≠ j`. -/
structure SddMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (d : ι → ℝ) : Prop where
  hSymm : IsSymmetric A
  hDPos : ∀ i, 0 < d i
  hOffNonpos : ∀ i j, i ≠ j → A i j ≤ 0
  hDiagEq : ∀ i, A i i = d i + ∑ j ∈ Finset.univ.erase i, (-A i j)

/-- Entrywise geometric-mean ensemble preconditioner `Ā = D̄ + T_{w̄}` with
`d̄_i = √(dLo_i * dHi_i)` and `w̄_{ij} = √(wLo_{ij} * wHi_{ij})`. -/
def geomMeanMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dLo dHi : ι → ℝ) (wLo wHi : ι → ι → ℝ) : ι → ι → ℝ :=
  casulliMat (fun i => Real.sqrt (dLo i * dHi i)) (fun i j => Real.sqrt (wLo i j * wHi i j))

/-- Entrywise arithmetic-mean preconditioner `(A₁ + A₂) / 2`. -/
def arithMeanMat {ι : Type*} (A₁ A₂ : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => (A₁ i j + A₂ i j) / 2

/-- Generalized Rayleigh quotient `(xᵀ A x) / (xᵀ M x)`. -/
def rayleighRatio {ι : Type*} [Fintype ι] (A M : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  quadForm A x / quadForm M x

/-- Diagonal-weighted squared norm `‖u‖_{D_A}² = ∑_i A_{ii} u_i²` used in two-grid AMG
approximation bounds. -/
def diagNormSq {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i : ι, A i i * (u i) ^ 2

/-! ### Shared piecewise-constant Boolean aggregation (`P`) and Galerkin coarsening -/

/-- Piecewise-constant Boolean prolongation `(P y)_i = y (agg i)`. -/
def boolProlong {ι κ : Type*} (agg : ι → κ) (y : κ → ℝ) : ι → ℝ :=
  fun i => y (agg i)

/-- Boolean-aggregation Galerkin operator `(Pᵀ A P)_{I, J}`. -/
def boolGalerkin {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (A : ι → ι → ℝ) (agg : ι → κ) : κ → κ → ℝ :=
  fun I J => ∑ i : ι, ∑ j : ι, if agg i = I ∧ agg j = J then A i j else 0

/-- Coarse aggregate storage `d_c(I) = ∑_{agg i = I} d_i`. -/
def coarseStorage {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (d : ι → ℝ) (agg : ι → κ) : κ → ℝ :=
  fun I => ∑ i : ι, if agg i = I then d i else 0

/-- Coarse aggregate inter-aggregate conductance `w_c(I, J) = ∑_{agg i = I, agg j = J} w_{ij}` for
`I ≠ J` and `0` on the diagonal. -/
def coarseConductance {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (w : ι → ι → ℝ) (agg : ι → κ) : κ → κ → ℝ :=
  fun I J =>
    if I = J then 0 else ∑ i : ι, ∑ j : ι, if agg i = I ∧ agg j = J then w i j else 0

end

end FloodLeanEnsembleBatchedPrecond
