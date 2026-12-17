module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Spec `Common` — Shared Piecewise-Linear Subgrid Table, Point-Implicit Operator & Rational Primitives

Shared exact-arithmetic primitives reused across all theorems (`WF.1`–`WF.6`) in
`domains/wetting_front_nl_predictor` (modularize-once architecture covering finite multi-knot
piecewise-linear subgrid storage tables, the point-implicit scalar operator
`φ(z) = V(z) + T_ii * z`, the multi-cell nonlinear Jacobi wetting-front predictor, the localized
nonlinear front-cluster step, and exact computable `Rat` table evaluation and inversion).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `RatPwlTable` (`z0`, finite bracket list `(dz, area)`, `topArea`) | abstract-input | Subgrid cell volume-elevation table storage (`V_i(z)`) | `PENDING-L2: multi-knot HTAB table evaluation vs FP64 interpolation parity probe` |
| `ratPwlPhiInv` (exact rational scalar bracket inversion for `T_ii > 0`; omits FP64 division rounding and knot-search binary-search hint cache) | startup-override | Point-implicit scalar wetting-front predictor kernel (`NL-Jacobi-WFP`) | `PENDING-L2: FP64 vs exact Rat scalar inversion rounding & high-Fo sliver sweep` |
| `diagCond` / `offDiagFlux` (`w : Fin n → Fin n → ℝ` held fixed within a timestep; omits outer-step lagged face-conductance updates and dry-face tolerance cutoffs) | abstract-input | Semi-implicit 2D diffusion-wave face conductance assembly | `PENDING-L2: fixed-conductance inner Newton vs outer-step conductance update parity probe` |
| `nlJacobiStep` (exact real inverse `Function.invFun (pointImplicitPhi (V i) (diagCond w i))`; omits finite-precision stopping tolerance and under-relaxation guards) | abstract-input | Point-implicit nonlinear Jacobi wetting-front sweep | `PENDING-L2: single-sweep and multi-sweep NL-Jacobi-WFP convergence & parity probe` |
| `frontAspinStep` (localized nonlinear cluster operator holding `Ω \ S` fixed; omits BFS cluster size cap and warp shared-memory Cholesky rounding) | skipped-branch | Localized front-cluster nonlinear pre-solve (`Front-ASPIN-Lite`) | `PENDING-L2: disconnected front-cluster size-cap & local Newton parity probe` |
-/

@[expose] public section

open Finset

namespace FloodLeanWettingFrontNlPredictor

/-! ### Computable rational fold primitives -/

/-- Structurally recursive exact rational sum over `Fin n` (avoids `Multiset` quotients in kernel
reduction). -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structurally recursive universal Boolean check over `Fin n`. -/
def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll (fun i : Fin n => p i.castSucc) && p (Fin.last n)

/-- Structurally recursive existential Boolean check over `Fin n`. -/
def finAny : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => finAny (fun i : Fin n => p i.castSucc) || p (Fin.last n)

/-! ### Finite multi-knot piecewise-linear subgrid storage tables (`Rat`) -/

/-- Finite multi-knot piecewise-linear subgrid storage table in exact `Rat` arithmetic:
dry plateau `V(z) = 0` for `z ≤ z0`, finite elevation brackets `(dz_k, A_k)` of width `dz_k > 0`
and non-negative wetted slope `A_k ≥ 0`, and top linear extension of slope `topArea ≥ 0`. -/
structure RatPwlTable where
  z0 : Rat
  segments : List (Rat × Rat)
  topArea : Rat
  deriving DecidableEq

/-- Computable segment-list validity: every finite bracket has strictly positive width `dz > 0`
and non-negative slope `a ≥ 0`. -/
def ratPwlSegsValid : List (Rat × Rat) → Bool
  | [] => true
  | (dz, a) :: rest => decide (0 < dz) && decide (0 ≤ a) && ratPwlSegsValid rest

/-- Computable validity check for a `RatPwlTable`. -/
def ratPwlValid (tab : RatPwlTable) : Bool :=
  ratPwlSegsValid tab.segments && decide (0 ≤ tab.topArea)

/-- Recursive exact `Rat` evaluation of the clamped piecewise-linear bracket sum starting at `z0`. -/
def ratPwlEvalAux (z0 : Rat) : List (Rat × Rat) → Rat → Rat → Rat
  | [], topA, z => topA * max 0 (z - z0)
  | (dz, a) :: rest, topA, z =>
      a * min dz (max 0 (z - z0)) + ratPwlEvalAux (z0 + dz) rest topA z

/-- Exact computable `Rat` subgrid storage volume `V(z)` for a multi-knot `RatPwlTable`. -/
def ratPwlEval (tab : RatPwlTable) (z : Rat) : Rat :=
  ratPwlEvalAux tab.z0 tab.segments tab.topArea z

/-- Exact computable `Rat` point-implicit scalar operator `φ(z) = V(z) + T_ii * z`. -/
def ratPwlPhi (tab : RatPwlTable) (Tii z : Rat) : Rat :=
  ratPwlEval tab z + Tii * z

/-- Recursive exact `Rat` bracket-walk solver for `v0 + ratPwlEvalAux z0 segs topA z + Tii * z = beta`
under `Tii > 0`. Walks each knot without division by zero (`Tii > 0` and `a + Tii > 0`). -/
def ratPwlPhiInvAux (z0 v0 : Rat) : List (Rat × Rat) → Rat → Rat → Rat → Rat
  | [], topA, Tii, beta =>
      if beta ≤ v0 + Tii * z0 then
        (beta - v0) / Tii
      else
        z0 + (beta - (v0 + Tii * z0)) / (topA + Tii)
  | (dz, a) :: rest, topA, Tii, beta =>
      if beta ≤ v0 + Tii * z0 then
        (beta - v0) / Tii
      else if beta ≤ (v0 + a * dz) + Tii * (z0 + dz) then
        z0 + (beta - (v0 + Tii * z0)) / (a + Tii)
      else
        ratPwlPhiInvAux (z0 + dz) (v0 + a * dz) rest topA Tii beta

/-- Computable exact `Rat` scalar inverse of `z ↦ ratPwlEval tab z + Tii * z` for `Tii > 0`. -/
def ratPwlPhiInv (tab : RatPwlTable) (Tii beta : Rat) : Rat :=
  ratPwlPhiInvAux tab.z0 0 tab.segments tab.topArea Tii beta

noncomputable section

/-! ### Real-valued piecewise-linear embedding and point-implicit operators -/

/-- Real-valued recursive evaluation of the clamped piecewise-linear bracket sum starting at `z0`. -/
def realPwlEvalAux (z0 : ℝ) : List (Rat × Rat) → ℝ → ℝ → ℝ
  | [], topA, z => topA * max 0 (z - z0)
  | (dz, a) :: rest, topA, z =>
      (a : ℝ) * min (dz : ℝ) (max 0 (z - z0)) + realPwlEvalAux (z0 + (dz : ℝ)) rest topA z

/-- Real-valued subgrid storage curve embedded from a finite multi-knot `RatPwlTable`. -/
def realPwlEval (tab : RatPwlTable) (z : ℝ) : ℝ :=
  realPwlEvalAux (tab.z0 : ℝ) tab.segments (tab.topArea : ℝ) z

/-- Scalar point-implicit Casulli diagonal operator `φ_i(z) = V_i(z) + T_ii * z`. -/
def pointImplicitPhi (V : ℝ → ℝ) (Tii z : ℝ) : ℝ :=
  V z + Tii * z

/-- Diagonal conductance `T_ii = ∑_{j ≠ i} w_{ij}` from an off-diagonal conductance matrix `w`. -/
def diagCond {n : Nat} (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j

/-- Off-diagonal neighbor flux coupling `∑_{j ≠ i} w_{ij} * z_j`. -/
def offDiagFlux {n : Nat} (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, w i j * z j

/-- Discrete nonlinear Casulli residual
`G_i(z) = V_i(z_i) + T_ii * z_i - ∑_{j ≠ i} w_{ij} * z_j - b_i`. -/
def casulliResidual {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (i : Fin n) : ℝ :=
  pointImplicitPhi (V i) (diagCond w i) (z i) - offDiagFlux w z i - b i

/-- Exact global equilibrium predicate `G(z) = 0` for the fixed-conductance Casulli system. -/
def IsCasulliRoot {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, casulliResidual V w b z i = 0

/-- Relational characterization of a point-implicit `NL-Jacobi-WFP` update `z'` from `z`. -/
def IsNlJacobiUpdate {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z z' : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, pointImplicitPhi (V i) (diagCond w i) (z' i) = b i + offDiagFlux w z i

/-- Canonical multi-cell point-implicit nonlinear Jacobi map `𝓙`: on each cell `i`, inverts
`φ_i(z'_i) = b_i + ∑_{j ≠ i} w_{ij} z_j`. -/
def nlJacobiStep {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (i : Fin n) : ℝ :=
  Function.invFun (pointImplicitPhi (V i) (diagCond w i)) (b i + offDiagFlux w z i)

/-- Zero-source 1-step `NL-Jacobi-WFP` predictor with RHS `b_i = V_i(z_i^n)`. -/
def nlJacobiStepZeroSource {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (z : Fin n → ℝ) : Fin n → ℝ :=
  nlJacobiStep V w (fun i => V i (z i)) z

/-- Localized `Front-ASPIN-Lite` nonlinear Jacobi step on front cluster `S`: updates `i ∈ S`
via `nlJacobiStep` while holding exterior cells `i ∉ S` fixed at `z0 i`. -/
def frontAspinStep {n : Nat} (S : Finset (Fin n)) (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z0 z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ S then nlJacobiStep V w b z i else z0 i

end

end FloodLeanWettingFrontNlPredictor
