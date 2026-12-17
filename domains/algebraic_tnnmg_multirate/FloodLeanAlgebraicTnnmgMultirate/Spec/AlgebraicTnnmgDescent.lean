module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.Common

/-!
# Spec `AlgebraicTnnmgDescent` (`TM.1`–`TM.2`)

Formal exact-arithmetic specification of **Algebraic Truncated Nonsmooth Newton Multigrid
(TNNMG)** descent and **multicolor parallel nonlinear coordinate descent** for Casulli's
convex subgrid free-surface energy:
  `Φ(η) = ∑_i Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η`
where `Ψ_i` is the convex antiderivative of cell `i`'s monotone subgrid volume `V_i(η_i)`,
`L_C` is the symmetric weighted face-conductance graph Laplacian (`C_{ij} = C_{ji} ≥ 0`),
and `b` is the right-hand-side storage/forcing vector.

Definitions only. Trusted statement surface; provers never edit this file.

Literature context (public): V. Casulli (2009), *Int. J. Numer. Meth. Fluids* 60(4), 391–408,
DOI `10.1002/fld.1896`; C. Gräser & R. Kornhuber (2009), *J. Numer. Math.* 17(3), 183–215,
DOI `10.1515/JNUM.2009.011` (TNNMG global convergence via monotone smoother + coarse line search).

## Abstraction & Placeholder Ledger — `AlgebraicTnnmgDescent`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Cell subgrid potential `Ψ_i` and volume `V_i` via first-order subgradient convexity `Ψ_i(y) ≥ Ψ_i(x) + V_i(x)(y - x)` (omits piecewise-linear table lookup rounding and dry flat plateaus where `V_i` is only weakly monotone) | abstract-input | Nonlinear subgrid stage-volume table & Casulli energy formulation (analytical L1 model) | `PENDING-L2: subgrid kink & dry-bed plateau TNNMG line-search sweep` |
| Symmetric non-negative face conductance `C_{ij}` held fixed within an inner TNNMG step (outer wetting-front Picard updates to `C(η)` are omitted) | abstract-input | Diffusion-wave face conductance assembly (analytical L1 model) | `PENDING-L2: outer Picard conductance-update energy monitor` |
| Arbitrary algebraic prolongator `P : n → m → ℝ` and coarse vector `c : m → ℝ` (models frozen-`P` AMG / V-cycle output without proving coarse convergence rate) | abstract-input | Algebraic coarse-grid V-cycle correction (analytical L1 model) | `PENDING-L2: frozen-P AMG V-cycle TNNMG iteration-count benchmark` |
| Energy-monotone line search (`guardedCoarseStep` / `IsMonotoneLineSearch`, omitting backtracking Armijo step-size heuristics and IEEE-754 cancellation near convergence) | skipped-branch | TNNMG damped coarse-correction line search (analytical L1 model) | `PENDING-L2: fp64 line-search acceptance & cancellation probe` |
| Exact 1D scalar subproblem solve `Is1DStationary` on each vertex of an independent color class (omits finite-iteration 1D Newton/bisection tolerances) | abstract-input | Parallel GPU multicolor 1D nonlinear smoother kernel (analytical L1 model) | `PENDING-L2: inexact 1D Newton tolerance vs energy-descent audit` |
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent

/-- Validity bundle for Casulli's convex energy functional:
symmetric non-negative face conductances `C` and convex cell potentials `Ψ_i`
with subgradient (monotone subgrid volume) `V_i`. -/
structure CasulliEnergyValid {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (V : n → ℝ → ℝ) (C : n → n → ℝ) : Prop where
  hCSymm : ∀ i j, C i j = C j i
  hCNonneg : ∀ i j, 0 ≤ C i j
  hSubgrad : ∀ i x y, Ψ i x + V i x * (y - x) ≤ Ψ i y

/-- Strictly convex Casulli energy bundle: `CasulliEnergyValid` plus strict subgradient
convexity of every cell potential `Ψ_i` (holds for strictly positive wet storage derivative
`dV_i/dη_i > 0` or strict regularization). -/
structure CasulliStrictConvex {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (V : n → ℝ → ℝ) (C : n → n → ℝ) : Prop where
  hValid : CasulliEnergyValid Ψ V C
  hStrict : ∀ i x y, x ≠ y → Ψ i x + V i x * (y - x) < Ψ i y

/-- Monotone nonlinear smoother predicate: never increases `Φ`, and strictly decreases `Φ`
at every non-stationary state `¬ IsStationary V C b η`. -/
def IsMonotoneSmoother {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ)
    (S : (n → ℝ) → (n → ℝ)) : Prop :=
  (∀ η, casulliEnergy Ψ C b (S η) ≤ casulliEnergy Ψ C b η) ∧
  (∀ η, ¬ IsStationary V C b η → casulliEnergy Ψ C b (S η) < casulliEnergy Ψ C b η)

/-- Algebraic prolongation `(P c)_i = ∑ J, P i J * c J` from coarse space `m` to fine space `n`. -/
def prolongate {n m : Type*} [Fintype m] (P : n → m → ℝ) (c : m → ℝ) : n → ℝ :=
  fun i => ∑ J, P i J * c J

/-- Algebraic coarse correction `ηTilde + α * (P c)`. -/
def coarseCorrected {n m : Type*} [Fintype m]
    (ηTilde : n → ℝ) (P : n → m → ℝ) (c : m → ℝ) (α : ℝ) : n → ℝ :=
  fun i => ηTilde i + α * prolongate P c i

/-- Energy-monotone line-search admissibility for step size `α` along coarse direction `P c`. -/
def IsMonotoneLineSearch {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b ηTilde : n → ℝ)
    (P : n → m → ℝ) (c : m → ℝ) (α : ℝ) : Prop :=
  casulliEnergy Ψ C b (coarseCorrected ηTilde P c α) ≤ casulliEnergy Ψ C b ηTilde

/-- Concrete energy-guarded line-search step size: accepts trial step `α₀` when it does not
increase Casulli energy, and falls back to `0` otherwise. -/
def guardedAlpha {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b ηTilde : n → ℝ)
    (P : n → m → ℝ) (c : m → ℝ) (α₀ : ℝ) : ℝ :=
  if casulliEnergy Ψ C b (coarseCorrected ηTilde P c α₀) ≤ casulliEnergy Ψ C b ηTilde
  then α₀ else 0

/-- Independent color set `S ⊆ V`: no nonzero conductance edges connect distinct vertices in `S`. -/
def IsIndependentColorSet {n : Type*} (C : n → n → ℝ) (S : Finset n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → C i j = 0

/-- Simultaneous coordinate update on color set `S`: replaces `η i` with `t i` for `i ∈ S`,
leaving all vertices outside `S` unchanged. -/
def colorUpdate {n : Type*} [DecidableEq n] (S : Finset n) (η t : n → ℝ) : n → ℝ :=
  fun i => if i ∈ S then t i else η i

/-- Decoupled 1D scalar energy at cell `i` holding neighbor elevations `η_j` (`j ≠ i`) fixed:
`φ_i(η; t) = Ψ_i(t) + (1/2) (L_C)_{ii} t^2 - (b_i + ∑_{j ≠ i} C_{ij} η_j) t`. -/
def scalarEnergy1D {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) (i : n) (t : ℝ) : ℝ :=
  Ψ i t + (1 / 2) * graphLaplacian C i i * t ^ 2 -
    (b i + ∑ j ∈ Finset.univ.erase i, C i j * η j) * t

/-- Exact 1D scalar stationarity condition for cell `i`:
`V_i(t) + (L_C)_{ii} t = b_i + ∑_{j ≠ i} C_{ij} η_j`. -/
def Is1DStationary {n : Type*} [Fintype n] [DecidableEq n]
    (V : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) (i : n) (t : ℝ) : Prop :=
  V i t + graphLaplacian C i i * t = b i + ∑ j ∈ Finset.univ.erase i, C i j * η j

/-- Proper `k`-coloring of the conductance graph `C`: any two distinct vertices with
nonzero coupling `C i j ≠ 0` receive distinct colors. -/
structure ProperColoring {n : Type*} (C : n → n → ℝ) (k : ℕ) (col : n → Fin k) : Prop where
  hProper : ∀ i j, i ≠ j → C i j ≠ 0 → col i ≠ col j

/-- Vertex set of color `c` under coloring `col`. -/
def colorClass {n : Type*} [Fintype n] (k : ℕ) (col : n → Fin k) (c : Fin k) : Finset n :=
  Finset.univ.filter (fun i => col i = c)

/-- Single parallel color-class step applying a 1D solver `step1D` simultaneously to all `i ∈ S`. -/
def colorSweepStep {n : Type*} [DecidableEq n]
    (step1D : (n → ℝ) → n → ℝ) (S : Finset n) (η : n → ℝ) : n → ℝ :=
  colorUpdate S η (step1D η)

/-- Sequential sweep over a list of color classes. -/
def multicolorSweep {n : Type*} [DecidableEq n]
    (step1D : (n → ℝ) → n → ℝ) : List (Finset n) → (n → ℝ) → (n → ℝ)
  | [], η => η
  | S :: rest, η => multicolorSweep step1D rest (colorSweepStep step1D S η)

/-- Full `k`-color sweep associated with a coloring `col : n → Fin k`. -/
def fullColorSweep {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (col : n → Fin k) (step1D : (n → ℝ) → n → ℝ) (η : n → ℝ) : n → ℝ :=
  multicolorSweep step1D ((List.finRange k).map (colorClass k col)) η

end FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent
