module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic

/-!
# Spec `MassConservationKrylov` — Finite-Volume Mass Balance, SPD Krylov Validity, Table Bias

Exact-arithmetic definitions for:
- `MC.1`: single-valued oriented face fluxes on a finite-volume mesh (`FaceMesh`, `netFlux`).
- `MC.2`: the frozen-coefficient Casulli–Stelling matrix `A = diag d + α Bᵀ diag(t) B`
  (`casulliStelling`), its energy inner product, and its Krylov subspaces (`krylov`).
- `MC.3`: the discrete nonlinear volume residual (`nlResidual`) and the global volume defect
  (`massDefect`) of one finite-volume step, under several acceptance tests.
- `MC.4`: relative perturbation of a subgrid volume table (`quantVol`).

Everything here concerns the DISCRETE step. No statement refers to a continuous PDE, to a hyperbolic
flux function, or to the accuracy of the computed stages.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `MassConservationKrylov`

The probes ran on fast-unsteady v0.6.0, commit `137af53e720ffa07bf11a5ff37ed805b07d23d46`. Row numbers
refer to `evidence/fast_unsteady_v060/README.md`, which gives source lines, figures and what was not
tested. They describe named runs of small models. No theorem here depends on them.

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `FvStep.flux` (one number per face, used with opposite signs by its two cells; independent side values must agree after any limiting) | abstract-input | Face discharge evaluation of the semi-implicit 2D step | `L2` row 1: one flow per face in the balance; reported interior discharge can differ |
| `FvStep.vol` (arbitrary cell storage function; table lookup, extrapolation, and bed clamping are not modelled) | abstract-input | Cell volume-elevation table lookup and post-step stage clamp | `L2` row 2: holds when the first knot is at the bed, fails when it is below |
| `t`, `q0`, `d` (transmissivities and storage slopes frozen inside one linear solve, so `A` is symmetric; a full Newton Jacobian with `∂t/∂η` terms can break symmetry) | abstract-input | Within-step face weight and storage-slope assembly | `L2` rows 3, 3b: symmetric, no positive off-diagonal; a zero diagonal is replaced by the surface area |
| `AcceptedL2`, `AcceptedCellwise`, `InexactLinearSolve` (the acceptance tests are HYPOTHESES; a final correction alone guarantees none of these tests) | skipped-branch | Inner and outer convergence tests of the step | `L2` row 4: tested cells pass before the clamp; 25 of 576 returned states do not; a step that starts dry and unfed is not solved |
| `dt`, `bdry`, `src`, `g`, `p`, `S` (outward boundary flux, inward sources and affine boundary updates) | abstract-input | Boundary assembly and forcing | `L2` row 5: holds in the solve; booked volume differs for theta below one |
| `AcceptedRun` (common storage and consecutive states, no unaccounted resets) | startup-override | Initialization, restarts and changes in step size | `L2` row 6: same bits from a new engine object given the state in memory; restart files not tested |
| `P` (one fixed invertible linear map) | abstract-input | Preconditioner application | `L2` row 7: Jacobi is a fixed map, the multigrid cycle is not |
| `W`, `a`, `τ` (no automatic dry-cell exemption) | skipped-branch | Residual masking and scaling | `L2` row 8: drying cells go untested and keep a defect; the tolerance and the clamp add more; zero area is refused |
| `StageShiftValid` (global Lipschitz constant and matched volume) | abstract-input | Inverse table lookup | `L2` row 9: needs the largest table slope; not unique on a plateau |
| `quantVol` (one relative factor per cell, same at every stage; stage-dependent errors are outside this model) | abstract-input | Hypothetical clustered volume tables | `L2` row 10: clustering made by the probe; stage-dependent error passes the bound |
-/

@[expose] public section

open Finset Matrix

namespace FloodLeanMassConservationKrylov

/-! ### `MC.1` — Oriented face mesh and net face flux -/

/-- Internal faces of a finite-volume mesh: face `f` is oriented from cell `left f` to cell
`right f`. No geometry is assumed. -/
structure FaceMesh (C F : Type*) where
  left : F → C
  right : F → C

namespace FaceMesh

variable {C F : Type*} [DecidableEq C]

/-- Orientation sign `s_{i,f}` is the left indicator minus the right, zero on a self-loop. -/
def sgn (M : FaceMesh C F) (i : C) (f : F) : ℝ :=
  (if M.left f = i then 1 else 0) - (if M.right f = i then 1 else 0)

/-- Internal faces `F_int(i)` incident to cell `i`. -/
def facesOf [Fintype F] (M : FaceMesh C F) (i : C) : Finset F :=
  univ.filter fun f => M.left f = i ∨ M.right f = i

/-- Net outward internal face flux of cell `i`: `∑ f ∈ F_int(i), s_{i,f} Q_f`. -/
def netFlux [Fintype F] (M : FaceMesh C F) (Q : F → ℝ) (i : C) : ℝ :=
  ∑ f ∈ M.facesOf i, M.sgn i f * Q f

/-- Face-by-cell incidence matrix `B`, so `(B η)_f = η_{L(f)} - η_{R(f)}`. -/
def incidence (M : FaceMesh C F) : Matrix F C ℝ :=
  Matrix.of fun f i => M.sgn i f

/-- Frozen-coefficient Casulli–Stelling matrix `A = diag d + α Bᵀ diag(t) B`. -/
def casulliStelling [Fintype F] [DecidableEq F] (M : FaceMesh C F) (α : ℝ) (d : C → ℝ)
    (t : F → ℝ) : Matrix C C ℝ :=
  Matrix.diagonal d + α • (M.incidenceᵀ * Matrix.diagonal t * M.incidence)

omit [DecidableEq C] in
/-- Cells `i` and `j` share an internal face with strictly positive transmissivity. -/
def WetAdj (M : FaceMesh C F) (t : F → ℝ) (i j : C) : Prop :=
  ∃ f, 0 < t f ∧ ((M.left f = i ∧ M.right f = j) ∨ (M.left f = j ∧ M.right f = i))

end FaceMesh

/-! ### `MC.2` — Energy, Hilbert space, Krylov subspaces -/

/-- Energy `xᵀ A x`. -/
def energy {C : Type*} [Fintype C] (A : Matrix C C ℝ) (x : C → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

/-- `(x, y)_A := xᵀ A y` is a real inner product on `ℝ^C`, and `ℝ^C` is complete in its norm:
together, a Hilbert space. -/
def InducesHilbertSpace {C : Type*} [Fintype C] (A : Matrix C C ℝ) : Prop :=
  ∃ ip : InnerProductSpace.Core ℝ (C → ℝ),
    (∀ x y : C → ℝ, ip.inner x y = x ⬝ᵥ A *ᵥ y) ∧
    @CompleteSpace (C → ℝ)
      ip.toNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace

/-- Krylov subspace `K_m(A, r) = span {r, A r, …, A^(m-1) r}`. -/
def krylov {C : Type*} [Fintype C] [DecidableEq C] (A : Matrix C C ℝ) (r : C → ℝ) (m : ℕ) :
    Submodule ℝ (C → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin m => (A ^ (k : ℕ)) *ᵥ r)

/-- `MC.2` hypothesis bundle: `α > 0`, every storage slope positive, transmissivities `≥ 0`. -/
structure CasulliStellingValid {C F : Type*} (α : ℝ) (d : C → ℝ) (t : F → ℝ) : Prop where
  hAlphaPos : 0 < α
  hStoragePos : ∀ i, 0 < d i
  hTransNonneg : ∀ f, 0 ≤ t f

/-- Weaker `MC.2` bundle: storage slopes may vanish, provided every cell is linked through faces of
positive transmissivity to some cell with a positive storage slope. -/
structure AnchoredStorageValid {C F : Type*} (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ) :
    Prop where
  hAlphaPos : 0 < α
  hStorageNonneg : ∀ i, 0 ≤ d i
  hTransNonneg : ∀ f, 0 ≤ t f
  hAnchored : ∀ i, ∃ j, 0 < d j ∧ Relation.ReflTransGen (M.WetAdj t) i j

/-! ### `MC.3` — One finite-volume step -/

/-- Data of one discrete step. `flux` and `vol` are arbitrary: nothing records how the new stage or
the fluxes were computed. Boundary flux is positive OUT of the cell, sources positive IN. -/
structure FvStep (C F : Type*) where
  vol : C → ℝ → ℝ
  dt : ℝ
  etaOld : C → ℝ
  etaNew : C → ℝ
  flux : F → ℝ
  bdry : C → ℝ
  src : C → ℝ

/-- Nonlinear volume residual of cell `i`:
`V_i(η_i^{n+1}) - V_i(η_i^n) + Δt ∑_f s_{i,f} Q_f + Δt Q_bdry,i - Δt S_i`. -/
def nlResidual {C F : Type*} [DecidableEq C] [Fintype F] (M : FaceMesh C F) (s : FvStep C F)
    (i : C) : ℝ :=
  s.vol i (s.etaNew i) - s.vol i (s.etaOld i) + s.dt * M.netFlux s.flux i + s.dt * s.bdry i
    - s.dt * s.src i

/-- Global volume defect: storage change plus boundary outflow minus sources. No internal face
appears in it. -/
def massDefect {C F : Type*} [Fintype C] (s : FvStep C F) : ℝ :=
  ∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) + s.dt * ∑ i, s.bdry i - s.dt * ∑ i, s.src i

/-- Euclidean norm written out: `√(∑ r_i²)`. -/
noncomputable def l2norm {C : Type*} [Fintype C] (r : C → ℝ) : ℝ := Real.sqrt (∑ i, r i ^ 2)

/-- `MC.3` acceptance test in the Euclidean norm: `‖r(η^{n+1})‖₂ ≤ ε`. -/
structure AcceptedL2 {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]
    (M : FaceMesh C F) (s : FvStep C F) (ε : ℝ) : Prop where
  hResidual : l2norm (nlResidual M s) ≤ ε

/-- `MC.3` cellwise acceptance test: on `W` the absolute volume residual is at most
`τ * a_i`. Neither factor has a separate sign constraint. Cells outside `W` are untested. -/
structure AcceptedCellwise {C F : Type*} [DecidableEq C] [Fintype F]
    (M : FaceMesh C F) (s : FvStep C F) (W : Finset C) (a : C → ℝ) (τ : ℝ) : Prop where
  hResidual : ∀ i ∈ W, |nlResidual M s i| ≤ τ * a i

/-- The step evaluated at stage `η` with frozen transmissivities `t`: internal face flux
`q0_f + t_f (η_L - η_R)` and boundary outflow `g_i + p_i η_i` (`p_i = 0` for a flux boundary). -/
def frozenStep {C F : Type*} (M : FaceMesh C F) (V : C → ℝ → ℝ) (dt : ℝ) (etaOld : C → ℝ)
    (t q0 : F → ℝ) (g p S : C → ℝ) (η : C → ℝ) : FvStep C F where
  vol := V
  dt := dt
  etaOld := etaOld
  etaNew := η
  flux := fun f => q0 f + t f * (η (M.left f) - η (M.right f))
  bdry := fun i => g i + p i * η i
  src := S

/-- `MC.3` inexact inner solve: the correction `δ` satisfies `A δ ≈ -r` with Euclidean linear
residual at most `ε`. Any solver may produce `δ`. -/
structure InexactLinearSolve {C : Type*} [Fintype C] (A : Matrix C C ℝ) (r δ : C → ℝ) (ε : ℝ) :
    Prop where
  hLinResidual : l2norm (fun i => (A *ᵥ δ) i + r i) ≤ ε

/-- `MC.3` hypothesis bundle for a run of steps: same storage function, each step starts from the
stage the previous one ended at, and each step is accepted at the same tolerance. -/
structure AcceptedRun {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]
    (M : FaceMesh C F) (V : C → ℝ → ℝ) (η : ℕ → C → ℝ) (s : ℕ → FvStep C F) (ε : ℝ) : Prop where
  hVol : ∀ n, (s n).vol = V
  hOld : ∀ n, (s n).etaOld = η n
  hNew : ∀ n, (s n).etaNew = η (n + 1)
  hAccepted : ∀ n, l2norm (nlResidual M (s n)) ≤ ε

/-! ### `MC.4` — Relative perturbation of a subgrid volume table -/

/-- Perturbed table `Ṽ_i(η) = (1 + δ_i) V_i(η)`. -/
def quantVol {C : Type*} (δ : C → ℝ) (V : C → ℝ → ℝ) (i : C) (η : ℝ) : ℝ := (1 + δ i) * V i η

/-- The same step evaluated on the perturbed table. -/
def FvStep.onPerturbedTable {C F : Type*} (s : FvStep C F) (δ : C → ℝ) : FvStep C F :=
  { s with vol := quantVol δ s.vol }

/-- `MC.4` hypothesis bundle: `|δ_i| ≤ δmax < 1` and nonnegative stored volumes. -/
structure QuantizedTableValid {C : Type*} (V : C → ℝ → ℝ) (η δ : C → ℝ) (δmax : ℝ) : Prop where
  hMaxLtOne : δmax < 1
  hBound : ∀ i, |δ i| ≤ δmax
  hVolNonneg : ∀ i, 0 ≤ V i (η i)

/-- `MC.4` hypothesis bundle for one cell: storage `V` is globally `a`-Lipschitz, `a > 0`, `δ > -1`,
stored volume is nonnegative, and stage `η'` in the perturbed table holds the volume that stage `η`
holds in the exact table. -/
structure StageShiftValid (V : ℝ → ℝ) (a δ η η' : ℝ) : Prop where
  hAreaPos : 0 < a
  hLipschitz : ∀ x y, |V x - V y| ≤ a * |x - y|
  hVolNonneg : 0 ≤ V η
  hDelta : -1 < δ
  hSameVolume : (1 + δ) * V η' = V η

end FloodLeanMassConservationKrylov
