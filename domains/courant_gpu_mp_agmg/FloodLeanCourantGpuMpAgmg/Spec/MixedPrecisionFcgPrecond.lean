module

public import Mathlib.Tactic

/-!
# Spec `MixedPrecisionFcgPrecond` (Coarse-Level Row/Symmetric Scaling & Exact Line-Search Descent)

Formal exact-arithmetic specification of:
1. Outer high-precision true-residual error bound (including the engine's `c_acc ≥ 1` acceptance
   slack, e.g., `1.05 * tol² * ‖b‖²`) independent of preconditioner precision or variability.
2. Boolean-aggregation Galerkin coarsening `A_c = Pᵀ A P` preserving symmetry, strict diagonal
   dominance, M-matrix sign structure, and strict row-normalized bounds `-1 < A_c I J / A_c I I ≤ 0`
   and `∑_{J ≠ I} |A_c I J / A_c I I| < 1` (matching `D⁻¹ A` storage in the coarse-grid solver).
3. Symmetric diagonal equilibration `S_c A_c S_c` preserving SPD with `|M_IJ| < 1` (for proposed
   symmetrically equilibrated storage).
4. Exact `A`-energy identity and strict monotone `A`-energy line-search descent along any
   non-orthogonal search direction `d` (`⟨r, d⟩ ≠ 0`) for Krylov/FCG updates.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `MixedPrecisionFcgPrecond`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `A : n → n → ℝ` (exact real SPD/SDD operator; omits IEEE-754 FP64 outer SpMV and `atomicAdd` reduction non-determinism) | abstract-input | outer Krylov & reductions | `PENDING-L2: FP64 outer true-residual & determinism check` |
| `agg : n → m` (surjective Boolean aggregation map; omits unaggregated dry rows & diagonal-only coarsest fallback) | abstract-input | pairwise aggregation & coarsest fallback | `PENDING-L2: coarse Galerkin SDD & row-norm verification on real meshes` |
| IEEE-754 `f32` rounding inside coarse smoothers/SpMVs (note: `f32` rounding CAN destroy SPD on near-singular pairs such as `[[1,-(1-1e-9)],[-(1-1e-9),1]]`) | skipped-branch | mixed-precision coarse cycle | `PENDING-L2: FP32 coarse V-cycle convergence & fallback test` |
| Coarsest dense Cholesky pivot shift `1e-15` (below `f32` epsilon; coarsest Cholesky and all dot products MUST stay FP64) | skipped-branch | dense factorization | `PENDING-L2: coarsest FP64 Cholesky stability sweep` |
| Multi-step Krylov direction update (`V-PCG` escalating to `FCG(1)` in current source; proposed `FCG(4)` for comparison): `MP.5`/`MP.6` prove single-step exact line-search energy descent only, NOT global convergence rate | startup-override | preconditioned and flexible Krylov updates | `PENDING-L2: FCG(m) vs V-PCG iteration & parity comparison` |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def dot {n : Type*} [Fintype n] (u v : n → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, u i * u i`. -/
def normSq {n : Type*} [Fintype n] (u : n → ℝ) : ℝ :=
  dot u u

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Symmetry predicate `A i j = A j i`. -/
def IsSymmetric {n : Type*} (A : n → n → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Strict positive-definiteness predicate `xᵀ A x > 0` for all nonzero `x`. -/
def IsStrictPosDef {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  ∀ x : n → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Coercivity with lower spectral bound `lam > 0`: `lam * ‖e‖₂² ≤ eᵀ A e`. -/
structure Coercive {n : Type*} [Fintype n] (A : n → n → ℝ) (lam : ℝ) : Prop where
  hLamPos : 0 < lam
  hBound : ∀ e : n → ℝ, lam * normSq e ≤ quadForm A e

/-- Symmetric strictly diagonally dominant M-matrix with explicit margin `D i > 0`:
`A i i = D i + ∑_{j ≠ i} (-A i j)` and `A i j ≤ 0` for `i ≠ j`. -/
structure SddMMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℝ) (D : n → ℝ) : Prop where
  hSymm : IsSymmetric A
  hDPos : ∀ i, 0 < D i
  hOffNonpos : ∀ i j, i ≠ j → A i j ≤ 0
  hDiagEq : ∀ i, A i i = D i + ∑ j ∈ Finset.univ.erase i, (-A i j)

/-- Boolean-aggregation Galerkin operator `(Pᵀ A P)_{I, J}` for surjective aggregate map `agg : n → m`. -/
def boolGalerkin {n m : Type*} [Fintype n] [DecidableEq m]
    (A : n → n → ℝ) (agg : n → m) : m → m → ℝ :=
  fun I J =>
    ∑ i : n, ∑ j : n, if agg i = I ∧ agg j = J then A i j else 0

/-- Coarse aggregate storage margin `D_c(I) = ∑_{i : agg i = I} D i`. -/
def coarseMargin {n m : Type*} [Fintype n] [DecidableEq m]
    (D : n → ℝ) (agg : n → m) (I : m) : ℝ :=
  ∑ i : n, if agg i = I then D i else 0

/-- General Galerkin coarse operator `(Pᵀ A P)_{I, J} = ∑ i, ∑ j, P i I * A i j * P j J`. -/
def galerkinMat {n m : Type*} [Fintype n] (A : n → n → ℝ) (P : n → m → ℝ) : m → m → ℝ :=
  fun I J => ∑ i, ∑ j, P i I * A i j * P j J

/-- Full-column-rank predicate for prolongator `P`: `P y = 0 → y = 0`. -/
def FullColRank {n m : Type*} [Fintype m] (P : n → m → ℝ) : Prop :=
  ∀ y : m → ℝ, (∃ I, y I ≠ 0) → ∃ i, (∑ I, P i I * y I) ≠ 0

/-- Energy-minimizing line-search step length `α = ⟨r, d⟩ / (dᵀ A d)`. -/
def fcgAlpha {n : Type*} [Fintype n] (A : n → n → ℝ) (r d : n → ℝ) : ℝ :=
  dot r d / quadForm A d

/-- One line-search iterate update `x_next = x + α d`. -/
def fcgNext {n : Type*} [Fintype n] (A : n → n → ℝ) (x r d : n → ℝ) : n → ℝ :=
  fun i => x i + fcgAlpha A r d * d i

end FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond
