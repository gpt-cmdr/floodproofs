module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic

/-!
# Spec `Common` — Shared Weighted-Graph, M-Matrix, Convex Potential, and Rational Primitives

Shared exact-arithmetic primitives reused across all theorems (`FC.1`–`FC.5`) and the computable
rational certificate verifier in `domains/fenchel_zero_solve_cert` (following a modularize-once
architecture so graph Laplacian identities, Bregman divergences, Fenchel conjugates, and
inverse-positivity predicates are defined once and reused everywhere).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `WeightedGraph ι E` (static face conductances `C : E → ℝ`; omits stage-dependent conductance updates across outer nonlinear iterations) | abstract-input | Semi-implicit 2D subgrid diffusion-wave face conductance assembly | `PENDING-L2: outer-iter conductance freezing vs fresh face-table evaluation` |
| `edgeDiv` / `laplacian` (exact real finite sums; omits IEEE-754 `f64` summation order and GPU `atomicAdd` non-determinism) | abstract-input | Sparse face-flux gather/scatter assembly kernel | `PENDING-L2: FP64 summation parity & determinism sweep` |
| `fenchelConj ψ s` (`sSup` over exact reals; requires `BddAbove` admissibility so dual forcing stays in `dom(Ψ*)`, e.g., `s ≥ 0` for dry-capable subgrid cells) | abstract-input | Cell-local Legendre–Fenchel dual evaluation | `PENDING-L2: negative-dual-forcing admissibility rejection probe` |
| `SddZMatrix` / `InvPos` (exact-arithmetic M-matrix inverse-positivity; omits floating-point breakdown on extreme conductance contrast) | abstract-input | Casulli Jacobian `D + T` assembly | `PENDING-L2: high-contrast M-matrix sign preservation probe` |
| `finSum` / `finAll` (exact `Rat` structural folds for kernel-checked reflection; omits `f32`/`f64` rounding in production runtime checkers) | startup-override | Rational certificate checker prototype | `PENDING-L2: rational vs FP64 dual-gap rounding margin sweep` |
-/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

/-! ### Computable rational fold primitives (for kernel `decide` reflection) -/

/-- Structurally recursive exact rational sum over `Fin n` (avoids `Multiset` quotients in kernel
reduction). -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structurally recursive universal Boolean check over `Fin n`. -/
def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll (fun i : Fin n => p i.castSucc) && p (Fin.last n)

noncomputable section

/-! ### Weighted directed-incidence graph and discrete operators -/

/-- Oriented finite weighted graph representing 2D subgrid cells `ι` and active interior faces `E`
with face conductances `C : E → ℝ`. Edge orientation is arbitrary; the Laplacian `L_C` and energy
form depend only on edge squares `(Δ_e η)^2`. -/
structure WeightedGraph (ι E : Type*) where
  src : E → ι
  dst : E → ι
  C : E → ℝ

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, u i * u i`. -/
def normSq {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  dot u u

/-- Discrete face gradient `Δ_e η = η (src e) - η (dst e)`. -/
def edgeGrad {ι E : Type*} (G : WeightedGraph ι E) (η : ι → ℝ) (e : E) : ℝ :=
  η (G.src e) - η (G.dst e)

/-- Discrete flux divergence `(B q)_i = ∑_{src e = i} q_e - ∑_{dst e = i} q_e`, adjoint to
`edgeGrad`. -/
def edgeDiv {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (q : E → ℝ) (i : ι) : ℝ :=
  ∑ e : E, ((if G.src e = i then q e else 0) - (if G.dst e = i then q e else 0))

/-- Weighted graph Laplacian action `(L_C η)_i = (B (C * Δ η))_i`. -/
def laplacian {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η : ι → ℝ) (i : ι) : ℝ :=
  edgeDiv G (fun e => G.C e * edgeGrad G η e) i

/-- Weighted graph Laplacian quadratic energy `ηᵀ L_C η = ∑_e C_e (Δ_e η)^2`. -/
def laplacianEnergy {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (η : ι → ℝ) : ℝ :=
  ∑ e : E, G.C e * (edgeGrad G η e) ^ 2

/-- Undirected adjacency relation between cells in `G`. -/
def GraphAdj {ι E : Type*} (G : WeightedGraph ι E) (i j : ι) : Prop :=
  ∃ e : E, (G.src e = i ∧ G.dst e = j) ∨ (G.src e = j ∧ G.dst e = i)

/-- Graph connectedness: every pair of cells is linked by a finite chain of active faces. -/
def GraphConnected {ι E : Type*} (G : WeightedGraph ι E) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (GraphAdj G) i j

/-! ### Matrices and M-matrix inverse-positivity -/

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, A i j * x j

/-- Inverse-positivity (`A⁻¹ ≥ 0` in operator form): `A v ≥ 0` componentwise implies `v ≥ 0`
componentwise. -/
def InvPos {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ matVec A v i) → ∀ i, 0 ≤ v i

/-- Strictly diagonally dominant Z-matrix (a canonical M-matrix class): non-positive off-diagonals
and strictly positive row sums. -/
structure SddZMatrix {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop where
  hOffNonpos : ∀ i j, i ≠ j → A i j ≤ 0
  hRowSumPos : ∀ i, 0 < ∑ j : ι, A i j

/-! ### Scalar Bregman divergence and Legendre–Fenchel conjugate -/

/-- First-order Bregman excess `D_ψ(y, x) = ψ(y) - ψ(x) - v(x) * (y - x)` for a potential `ψ`
with derivative `v`. -/
def bregman (ψ v : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ψ y - ψ x - v x * (y - x)

/-- Legendre–Fenchel convex conjugate `ψ*(s) = sup_{u ∈ ℝ} (s * u - ψ(u))`. -/
def fenchelConj (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (Set.range fun u : ℝ => s * u - ψ u)

/-- Standard piecewise-linear subgrid cell storage `V(η) = A * max(0, η - z)` (dry below bed `z`,
surface area `A` above `z`). -/
def subgridV (A z x : ℝ) : ℝ :=
  A * max 0 (x - z)

/-- Exact antiderivative subgrid potential `Ψ(η) = (A / 2) * max(0, η - z)²` satisfying
`Ψ'(η) = subgridV A z η` everywhere on `ℝ`. -/
def subgridPsi (A z x : ℝ) : ℝ :=
  (A * (max 0 (x - z)) ^ 2) / 2

end

end FloodLeanFenchelZeroSolveCert
