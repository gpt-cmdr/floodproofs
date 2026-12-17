module

public import FloodLeanDifferentialDirectPod.Spec.Common

/-!
# Spec `DifferentialDirectPod` (`DD.1`--`DD.6` hypothesis bundles)

Exact-arithmetic specification of differential direct-solver reuse and energy-optimal
subspace prediction for semi-implicit stage systems `A = D + T`: a fixed-factor
Rayleigh bound independent of the conditioning of `T` (`DD.1`), exact invariance of an
untouched elimination-tree subtree Cholesky block (`DD.2`), exact congruence invariance
under timestep shifts with an affine Ritz--Gram update (`DD.3`), energy-optimal
Galerkin subspace prediction with a Pythagorean identity (`DD.4`), exact one-step
termination of piecewise-linear Newton iteration inside one active segment (`DD.5`),
and exactness of skipping a second outer pass at zero unmasked residual (`DD.6`).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `DifferentialDirectPod`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `T ⪰ 0` assembled once and held fixed while only the positive diagonal `D` changes (`DD.1`) | abstract-input | stage matrix assembly with fixed conveyance graph | `PENDING-L2: diagonal-ratio sweep at fixed conveyance` |
| Block-bordered ordering with one subtree block first; coupling only through the trailing separator block (`DD.2`) | abstract-input | elimination-tree subtree ordering | `PENDING-L2: subtree factor bitwise-reuse probe` |
| Generalized eigenvector relation and Gram matrices assumed assembled exactly (`DD.3`) | abstract-input | timestep-shifted stage matrices | `PENDING-L2: timestep halving/doubling Gram replay` |
| Galerkin coefficients `c` solving the projected system are assumed to exist; existence from full column rank is recorded, not proved (`DD.4`) | abstract-input | subspace predictor assembly | `PENDING-L2: rank-deficient basis falsifier` |
| Predictor and exact solution lying on one affine storage segment is a hypothesis, not a proved property of a tabulated storage curve (`DD.5`) | abstract-input | piecewise-linear subgrid storage table | `PENDING-L2: segment-crossing predictor sweep` |
| Second outer pass modeled as one exact linear solve with recomputed coefficients (`DD.6`); masking, clamps, and iteration caps are outside the model | skipped-branch | outer conveyance update loop | `PENDING-L2: masked-residual and clamp sweep` |
| IEEE-754 rounding in factorization, triangular solves, and Gram assembly | skipped-branch | floating-point solver kernels | `PENDING-L2: float factor-reuse residual sweep` |
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanDifferentialDirectPod.Common

namespace FloodLeanDifferentialDirectPod.DifferentialDirectPod

/-- Fixed-conveyance stage matrix `A(d) = diag(d) + T`. -/
def fixedMat {n : Type*} [DecidableEq n] (d : n → ℝ) (T : n → n → ℝ) : n → n → ℝ :=
  addMat (diagMat d) T

/-- `DD.1` bundle: symmetric positive-semidefinite fixed part `T` and two strictly
positive diagonals `d0, dk` (the previously factored and current stage diagonals). -/
structure FixedLLTValid {n : Type*} [Fintype n] [DecidableEq n]
    (T : n → n → ℝ) (d0 dk : n → ℝ) : Prop where
  hTsymm : IsSymmetric T
  hTpsd : IsPosSemidef T
  hd0 : ∀ i, 0 < d0 i
  hdk : ∀ i, 0 < dk i

/-- Block order on a sum index type: every subtree (`inl`) index precedes every
trailing separator/rest (`inr`) index; `Fin` order inside each block. -/
def leIdx {a b : ℕ} : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop
  | Sum.inl i, Sum.inl j => i ≤ j
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr i, Sum.inr j => i ≤ j

/-- Exact Cholesky factor record on a block-bordered sum index type: `L` is lower
triangular for the block order, has strictly positive diagonal, and `A = L Lᵀ`. -/
structure CholFactorSum {a b : ℕ} (A L : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ) : Prop where
  hLower : ∀ i j, ¬ leIdx j i → L i j = 0
  hDiagPos : ∀ i, 0 < L i i
  hFac : ∀ i j, A i j = matMul L (transposeMat L) i j

/-- Diagonal update: add `Δ i` to diagonal entry `i`, leave off-diagonals unchanged. -/
def diagUpdate {n : Type*} [DecidableEq n] (A : n → n → ℝ) (Δ : n → ℝ) : n → n → ℝ :=
  fun i j => if i = j then A i i + Δ i else A i j

/-- `DD.2` bundle: two block-bordered matrices with exact Cholesky factors, related by
a diagonal update `Δ` supported outside the `inl` subtree block. -/
structure UntouchedSubtreeValid {a b : ℕ}
    (A A' L L' : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ)
    (Δ : (Fin a ⊕ Fin b) → ℝ) : Prop where
  hFac : CholFactorSum A L
  hFac' : CholFactorSum A' L'
  hUpdate : A' = diagUpdate A Δ
  hSupport : ∀ i : Fin a, Δ (Sum.inl i) = 0

/-- Timestep-shifted stage matrix `A(α) = diag(D_V) + α • L_C` with `α = θ • Δt`. -/
def alphaMat {n : Type*} [DecidableEq n] (DV : n → ℝ) (LC : n → n → ℝ) (α : ℝ) :
    n → n → ℝ :=
  addMat (diagMat DV) (smulMat α LC)

/-- `DD.3` bundle: strictly positive storage diagonal and an exact generalized
eigenvector relation `L_C u = λ • (D_V ⊙ u)` for a nonzero vector `u`. -/
structure DtShiftValid {n : Type*} [Fintype n] [DecidableEq n]
    (DV : n → ℝ) (LC : n → n → ℝ) (u : n → ℝ) (lam : ℝ) : Prop where
  hDVpos : ∀ i, 0 < DV i
  hEig : ∀ i, matVec LC u i = lam * (DV i * u i)
  huNe : ∃ i, u i ≠ 0

/-- Subspace predictor `x_pod = x0 + U c`. -/
def podVec {n r : Type*} [Fintype r] (x0 : n → ℝ) (U : r → n → ℝ) (c : r → ℝ) :
    n → ℝ :=
  vadd x0 (corrVec U c)

/-- `DD.4` bundle: symmetric strictly positive-definite `A`, exact solution `xstar` of
`A x = b`, full-column-rank basis `U` (recorded as injectivity of `c ↦ U c`), and
Galerkin coefficients `c` satisfying `(U p)ᵀ A (U c) = (U p)ᵀ r` for every `p`, where
`r = b - A x0`. By `gram_system_eq` this is exactly `(Uᵀ A U) c = Uᵀ r`. -/
structure PodValid {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (b x0 xstar : n → ℝ) (U : r → n → ℝ) (c : r → ℝ) : Prop where
  hSymm : IsSymmetric A
  hSPD : IsStrictPosDef A
  hStar : ∀ i, matVec A xstar i = b i
  hGram : ∀ p, dot (U p) (matVec A (corrVec U c)) = dot (U p) (residualVec A b x0)
  hUInj : ∀ d : r → ℝ, corrVec U d = (fun _ => 0) → ∀ p, d p = 0

/-- One diagonal (per-cell slope) Newton step from predictor `ηhat` whose storage
evaluation is `vhat`, toward target `rhs`, with positive slopes `D`. -/
def newtonStep {n : Type*} (ηhat vhat D rhs : n → ℝ) : n → ℝ :=
  fun i => ηhat i + (rhs i - vhat i) / D i

/-- `DD.5` bundle: predictor `ηhat` and exact solution `ηstar` lie on one affine
storage segment with slopes `D > 0`, i.e. `V(ηstar) = V(ηhat) + D ⊙ (ηstar - ηhat)`
pointwise, and `ηstar` solves `V(η) = rhs` exactly. -/
structure PiecewiseNewtonValid {n : Type*}
    (V : (n → ℝ) → (n → ℝ)) (D ηhat ηstar rhs : n → ℝ) : Prop where
  hDpos : ∀ i, 0 < D i
  hAffine : ∀ i, V ηstar i = V ηhat i + D i * (ηstar i - ηhat i)
  hSol : ∀ i, V ηstar i = rhs i

/-- `DD.6` bundle: symmetric strictly positive-definite recomputed-coefficient matrix
`A1`, a converged stage `η1`, and a second outer pass result `η2` defined by the exact
linear solve `A1 η2 = b1` for the same discrete right-hand side `b1`. -/
structure OuterSkipValid {n : Type*} [Fintype n]
    (A1 : n → n → ℝ) (b1 η1 η2 : n → ℝ) : Prop where
  hSymm : IsSymmetric A1
  hSPD : IsStrictPosDef A1
  hStep : ∀ i, matVec A1 η2 i = b1 i

end FloodLeanDifferentialDirectPod.DifferentialDirectPod
