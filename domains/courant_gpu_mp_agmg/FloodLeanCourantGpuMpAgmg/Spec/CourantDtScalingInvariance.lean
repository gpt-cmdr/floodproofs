module

public import Mathlib.Tactic

/-!
# Spec `CourantDtScalingInvariance` (Courant Adaptive Timestep Scaling of Semi-Implicit 2D Diffusion Wave)

Formal exact-arithmetic specification of the Casulli semi-implicit 2D diffusion-wave
linear system matrix `A(dt) = diag(D) + (θ * dt) * L_C` where `D_i > 0` is the subgrid cell
storage derivative (`dV_i / dη_i`), `C_{ij} ≥ 0` are symmetric non-negative face conductances,
`θ > 0` is the implicitness weight, and `dt > 0` is the adaptive Courant timestep.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `CourantDtScalingInvariance`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `D : n → ℝ` (strictly positive cell storage `D_i > 0`; omits dry cells with `D_i = 0` where a floating wet component can be singular) | abstract-input | diagonal assembly | `PENDING-L2: dry-cell floating-component guard sweep` |
| `C : n → n → ℝ` (symmetric non-negative face conductances held fixed under pure `dt ↦ α * dt`; omits stage-dependent wetting-front conductance jumps) | abstract-input | conductance assembly | `PENDING-L2: Courant dt halving/doubling & wetting-front rebuild sweep` |
| Stage-boundary diagonal weights (which change after outer iteration 1) | skipped-branch | outer-iter boundary weights | `PENDING-L2: stage-BC outer-iteration diagonal check` |
| `dt : ℝ` (exact positive timestep; omits IEEE-754 `f32` Courant threshold rounding and relative `D_i / A_ii` loss below `f32` epsilon at large `dt`) | abstract-input | step controller | `PENDING-L2: borderline f32 Courant threshold & large-dt contrast sweep` |
| Full Notay aggregation quality `μ(dt)` including storage `D` (which DOES vary with `dt`, unlike the storage-free ratio; witnessed by `notay_full_mu_not_dt_invariant`) | skipped-branch | pairwise matching | `PENDING-L2: Frozen-P iteration growth across dt transitions` |
| Proposed residual-guarded warm-start (`x` is currently zeroed before solve; Euclidean `‖r‖₂` guard does NOT guarantee `A`-energy decrease) | startup-override | outer Krylov init | `PENDING-L2: C8 step-doubling warm-start guard test` |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance

/-- Casulli semi-implicit 2D diffusion-wave matrix `A(dt) = D + θ * dt * L_C`:
diagonal `D i + θ * dt * ∑_{k ≠ i} C i k`, off-diagonal `-(θ * dt * C i j)`. -/
def casulliMat {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ) : n → n → ℝ :=
  fun i j =>
    if i = j then
      D i + θ * dt * ∑ k ∈ Finset.univ.erase i, C i k
    else
      -(θ * dt * C i j)

/-- Validity bundle for a semi-implicit 2D diffusion-wave linear system at timestep `dt`. -/
structure CasulliValid {n : Type*} [Fintype n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ) : Prop where
  hDPos : ∀ i, 0 < D i
  hCSymm : ∀ i j, C i j = C j i
  hCNonneg : ∀ i j, 0 ≤ C i j
  hThetaPos : 0 < θ
  hDtPos : 0 < dt

/-- Sum of negated off-diagonal entries `-A i k` over `k ≠ i` (the off-diagonal row sum `t_i`). -/
def offDiagSum {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℝ) (i : n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, (-A i k)

/-- AMG strength-of-connection comparison `-A i j ≥ β * (-A i k)` between edges `(i, j)` and `(i, k)`. -/
def isStrongCoupling {n : Type*} (A : n → n → ℝ) (β : ℝ) (i j k : n) : Prop :=
  (-A i j) ≥ β * (-A i k)

/-- Storage-free off-diagonal ratio `max(t_i, t_j) / (-A i j)` (NOTE: excludes cell storage `D`;
distinct from the storage-coupled Notay pairwise quality `notayFullMu` below). -/
def storageFreeOffDiagRatio {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℝ) (i j : n) : ℝ :=
  max (offDiagSum A i) (offDiagSum A j) / (-A i j)

/-- Storage-coupled Notay pairwise quality `μ = a_harm / (w + s_harm)` matching the coarse-grid solver,
where `a_harm = 1 / (1/A_ii + 1/A_jj)`, `s_harm = 1 / (1/s_i + 1/s_j)` with `s_i = A_ii - t_i`,
and `w = -A_ij`. -/
def notayFullMu {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℝ) (i j : n) : ℝ :=
  let aii := A i i
  let ajj := A j j
  let si := aii - offDiagSum A i
  let sj := ajj - offDiagSum A j
  let w := -A i j
  let aHarm := (aii * ajj) / (aii + ajj)
  let sHarm := (si * sj) / (si + sj)
  aHarm / (w + sHarm)

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def dot {n : Type*} [Fintype n] (u v : n → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Squared Euclidean norm `‖u‖₂² = ∑ i, u i * u i`. -/
def normSq {n : Type*} [Fintype n] (u : n → ℝ) : ℝ :=
  dot u u

/-- Linear residual `r = b - A x`. -/
def residual {n : Type*} [Fintype n] (A : n → n → ℝ) (b x : n → ℝ) : n → ℝ :=
  fun i => b i - matVec A x i

/-- Residual-guarded warm-start selector: accepts candidate `x0` strictly when
`‖b - A x0‖₂² < ‖b‖₂²`, and resets to `0` otherwise. Note: guards Euclidean residual norm
only, NOT `A`-energy error norm. -/
def guardedWarmStart {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x0 : n → ℝ) : n → ℝ :=
  if normSq (residual A b x0) < normSq b then x0 else (fun _ => 0)

end FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance
