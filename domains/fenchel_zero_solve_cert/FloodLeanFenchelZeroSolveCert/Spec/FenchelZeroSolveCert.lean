module

public import FloodLeanFenchelZeroSolveCert.Spec.Common

/-!
# Spec `FenchelZeroSolveCert` — Proof-Carrying Zero-Solve Skipping, Monotone Inexact Newton & Dry-Basin Trichotomy

Formal exact-arithmetic specification of:
1. `FC.1` — Casulli subgrid diffusion-wave energy functional `Φ(η) = ∑ Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η`:
   convexity and global root optimality requiring only monotone non-decreasing `V_i = Ψ_i'`
   (explicitly surviving Control `C4` decreasing segment slopes `A_{k+1} < A_k`), plus strict
   convexity and uniqueness under coercivity.
2. `FC.2` — `κ`-independent Fenchel–Rockafellar flux-space primal–dual gap certificate
   `E_dual(η̂, q)` bounding `Φ(η̂) - Φ(η)` for every `η`, and vanishing identically at any exact
   root `(η*, C Δ η*)`.
3. `FC.3` — Zero-solve skipping soundness: any untrusted candidate `(η̂, q)` passing
   `E_dual(η̂, q) ≤ ε` satisfies `(1/2) ‖η̂ - η*‖_{L_C}² ≤ ε` and weighted wet-cell `L²` error
   `≤ ε` with zero sparse linear solves executed.
4. `FC.4` — Componentwise monotone inexactness for Casulli Newton steps with `0 ≤ r ≤ F(η)` under
   an inverse-positive M-matrix Jacobian `D + T`, paired with a parametric normwise-residual
   counterexample showing arbitrarily small `‖r‖₂` does NOT preserve componentwise monotonicity.
5. `FC.5` — Brugnano–Sestini singular-`T` dry-basin trichotomy on a connected pure-Neumann closed
   sub-basin governed strictly by total forcing `∑ b_i` (`< 0` infeasible, `= 0` infinite dry ray,
   `> 0` unique solution).
6. `FC.6` — Computable `Rat` zero-solve gap verifier `verifyZeroSolveGap` with soundness theorem
   and programmatically derived multi-cell test cascade (`mkCascadeNetwork`).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `FenchelZeroSolveCert`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `Ψ, V : ι → ℝ → ℝ` (exact real subgrid potential/storage; omits `float32` volume-table quantization and piecewise lookup rounding) | abstract-input | Subgrid cell volume-elevation table evaluation | `PENDING-L2: FP32 table quantization vs exact potential gap probe` |
| `G.C : E → ℝ` with `∀ e, 0 < G.C e` in `FenchelDualAdmissible` / `DryBasinValid` (dry/closed faces with `C_e = 0` omitted from active edge set `E` to guard `q_e / C_e` against `x / 0 = 0`, Control `C3`) | skipped-branch | Active wet-face filter before flux/conductance assembly | `PENDING-L2: zero-conductance face pruning & zero-flux guard probe` |
| `b : ι → ℝ` (fixed right-hand side per nonlinear step; omits stage-dependent external rating-curve boundary inflows and finish-phase bed-invert clamps) | abstract-input | Semi-implicit diffusion-wave RHS & boundary forcing assembly | `PENDING-L2: rating-curve boundary & bed-clamp parity sweep` |
| `T : ι → ι → ℝ` and `InvPos (jacobianMat D T)` in `FC.4` (exact inverse-positivity; omits floating-point linear solver rounding and non-M-matrix momentum terms) | abstract-input | Outer Newton linear Jacobian `D + T` | `PENDING-L2: componentwise residual vs Krylov normwise stopping probe` |
| `verifyZeroSolveGap` / `RatSubgridInstance` (single-slope linear-above-bed subgrid cell storage `A_i max(0, η - z_i)` in exact `Rat`; omits multi-knot piecewise-linear tables and FP64 rounding slack) | startup-override | Computable zero-solve early-exit verifier prototype | `PENDING-L2: multi-knot FP64 early-exit threshold sweep` |
-/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

/-! ### Computable rational zero-solve checker & derived multi-cell cascade (Principles 3 & 4) -/

/-- Oriented edge with exact rational conductance `cond`. -/
structure RatEdge (n : Nat) where
  src : Fin n
  dst : Fin n
  cond : Rat
  deriving DecidableEq

/-- Finite subgrid diffusion-wave network instance in exact rational arithmetic (`n` cells,
`m` active edges), with per-cell wet surface area `area`, bed elevation `bed`, and RHS `rhs`. -/
structure RatSubgridInstance (n m : Nat) where
  area : Fin n → Rat
  bed : Fin n → Rat
  rhs : Fin n → Rat
  edges : Fin m → RatEdge n

/-- Computable exact rational discrete flux divergence `(B q)_i` over an edge table. -/
def ratEdgeDiv {n m : Nat} (edges : Fin m → RatEdge n) (q : Fin m → Rat) (i : Fin n) : Rat :=
  finSum fun e : Fin m =>
    (if (edges e).src = i then q e else 0) -
    (if (edges e).dst = i then q e else 0)

/-- Computable discrete flux divergence for a `RatSubgridInstance`. -/
def ratDiv {n m : Nat} (inst : RatSubgridInstance n m) (q : Fin m → Rat) (i : Fin n) : Rat :=
  ratEdgeDiv inst.edges q i

/-- Computable subgrid potential `Ψ(x) = A * max(0, x - z)^2 / 2` in exact `Rat`. -/
def ratPsi (A z x : Rat) : Rat :=
  let d := max 0 (x - z)
  (A * d * d) / 2

/-- Computable Legendre–Fenchel conjugate `Ψ*(s) = s * z + s^2 / (2 * A)` for `s ≥ 0, A > 0`. -/
def ratPsiConj (A z s : Rat) : Rat :=
  s * z + (s * s) / (2 * A)

/-- Computable `O(|V| + |E|)` Fenchel–Rockafellar primal–dual gap `E_dual(η̂, q)` in exact `Rat`. -/
def ratDualGap {n m : Nat} (inst : RatSubgridInstance n m)
    (etaHat : Fin n → Rat) (q : Fin m → Rat) : Rat :=
  let cellTerm := finSum fun i : Fin n =>
    let s := inst.rhs i - ratDiv inst q i
    ratPsi (inst.area i) (inst.bed i) (etaHat i) +
      ratPsiConj (inst.area i) (inst.bed i) s - etaHat i * s
  let edgeTerm := finSum fun e : Fin m =>
    let ed := inst.edges e
    let diff := (etaHat ed.src - etaHat ed.dst) - q e / ed.cond
    (ed.cond * diff * diff) / 2
  cellTerm + edgeTerm

/-- Computable `Rat` zero-solve early-exit verifier: checks positivity of cell areas and edge
conductances, non-negativity of cell dual forcings `b_i - (Bq)_i ≥ 0` (admissibility in `dom(Ψ*)`),
and `ratDualGap inst etaHat q ≤ eps`. -/
def verifyZeroSolveGap {n m : Nat} (inst : RatSubgridInstance n m)
    (etaHat : Fin n → Rat) (q : Fin m → Rat) (eps : Rat) : Bool :=
  finAll (fun i => decide (0 < inst.area i)) &&
  finAll (fun e => decide (0 < (inst.edges e).cond)) &&
  finAll (fun i => decide (0 ≤ inst.rhs i - ratDiv inst q i)) &&
  decide (ratDualGap inst etaHat q ≤ eps)

/-- Programmatically derived edges for a `(k + 2)`-cell sloping cascade channel (`k + 1` faces). -/
def mkCascadeEdges (k : Nat) : Fin (k + 1) → RatEdge (k + 2) :=
  fun e =>
    { src := ⟨e.val, by omega⟩
      dst := ⟨e.val + 1, by omega⟩
      cond := ((e.val + 2 : Nat) : Rat) }

/-- Programmatically derived reference stage profile `η_ref(i) = bed(i) + 1` for the `(k + 2)`-cell
cascade. -/
def mkCascadeRef (k : Nat) : Fin (k + 2) → Rat :=
  fun i => (((k + 1 - i.val : Nat) : Rat) / 2) + 1

/-- Programmatically derived Darcy face flux `q_ref(e) = C_e * (1 / 2)` for the `(k + 2)`-cell
cascade. -/
def mkCascadeFlux (k : Nat) : Fin (k + 1) → Rat :=
  fun e => ((e.val + 2 : Nat) : Rat) / 2

/-- Programmatically derived `(k + 2)`-cell heterogeneous sloping subgrid cascade network
(`area_i = i + 1`, `bed_i = (k + 1 - i) / 2`, `cond_e = e + 2`, balanced RHS `rhs = V(η_ref) + B q_ref`). -/
def mkCascadeNetwork (k : Nat) : RatSubgridInstance (k + 2) (k + 1) :=
  let edges := mkCascadeEdges k
  let qRef := mkCascadeFlux k
  let area : Fin (k + 2) → Rat := fun i => ((i.val + 1 : Nat) : Rat)
  let bed : Fin (k + 2) → Rat := fun i => ((k + 1 - i.val : Nat) : Rat) / 2
  { area := area
    bed := bed
    rhs := fun i => area i * max 0 (mkCascadeRef k i - bed i) + ratEdgeDiv edges qRef i
    edges := edges }

/-- Programmatically derived perturbed predictor `η̂(i) = η_ref(i) ± 1/100` (untrusted candidate
with nonzero prediction error, checked with zero sparse linear solves). -/
def mkCascadePred (k : Nat) : Fin (k + 2) → Rat :=
  fun i =>
    mkCascadeRef k i + (if i.val % 2 = 0 then (1 : Rat) / 100 else -(1 : Rat) / 100)

noncomputable section

/-! ### `FC.1` — Casulli Energy Convexity & Uniqueness Under Non-Convex `V_i` -/

/-- Casulli subgrid diffusion-wave energy functional
`Φ(η) = ∑_i Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η`. -/
def casulliEnergy {ι E : Type*} [Fintype ι] [Fintype E]
    (G : WeightedGraph ι E) (Ψ : ι → ℝ → ℝ) (b η : ι → ℝ) : ℝ :=
  (∑ i : ι, Ψ i (η i)) + (1 / 2) * laplacianEnergy G η - dot b η

/-- Nonlinear Casulli diffusion-wave equilibrium condition `V(η) + L_C η = b`. -/
def IsCasulliRoot {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (V : ι → ℝ → ℝ) (b η : ι → ℝ) : Prop :=
  ∀ i : ι, V i (η i) + laplacian G η i = b i

/-- Validity bundle for `FC.1a`: non-negative face conductances and monotone non-decreasing storage
`V_i = Ψ_i'`. Explicitly requires NO convexity of `V_i` (survives Control `C4`). -/
structure CasulliEnergyValid {ι E : Type*}
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) : Prop where
  hCNonneg : ∀ e : E, 0 ≤ G.C e
  hDeriv : ∀ (i : ι) (x : ℝ), HasDerivAt (Ψ i) (V i x) x
  hMono : ∀ i : ι, Monotone (V i)

/-- Strict coercivity bundle for `FC.1b`: `CasulliEnergyValid` plus every nonzero difference
`η₁ - η₂` either carries positive Laplacian energy or hits a cell with strictly monotone `V_i`. -/
structure CasulliEnergyCoercive {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) : Prop where
  hValid : CasulliEnergyValid G Ψ V
  hCoerc : ∀ η₁ η₂ : ι → ℝ, η₁ ≠ η₂ →
    0 < laplacianEnergy G (fun i => η₁ i - η₂ i) ∨
      ∃ i : ι, η₁ i ≠ η₂ i ∧ StrictMono (V i)

/-- Control `C4` non-convex piecewise-linear storage curve with decreasing segment slopes
`A_1 = 10` (`x ≤ 1`) dropping to `A_2 = 2 < A_1` (`x > 1`). -/
def c4StrictStorage (x : ℝ) : ℝ :=
  if x ≤ 1 then 10 * x else 10 + 2 * (x - 1)

/-- Exact antiderivative potential `Ψ_C4` of `c4StrictStorage`: convex on `ℝ` despite non-convex
`c4StrictStorage`. -/
def c4StrictPotential (x : ℝ) : ℝ :=
  if x ≤ 1 then 5 * x ^ 2 else 5 + 10 * (x - 1) + (x - 1) ^ 2

/-! ### `FC.2` — Fenchel–Rockafellar Flux-Space Primal–Dual Error Certificate -/

/-- Exact `κ`-independent Fenchel–Rockafellar flux-space primal–dual gap certificate
`E_dual(η̂, q) = ∑_i (Ψ_i(η̂_i) + Ψ_i*(b_i - (Bq)_i) - η̂_i (b_i - (Bq)_i))
              + (1/2) ∑_e C_e (Δ_e η̂ - q_e / C_e)²`. -/
def fenchelDualGap {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ : ι → ℝ → ℝ) (b ηHat : ι → ℝ) (q : E → ℝ) : ℝ :=
  (∑ i : ι, (Ψ i (ηHat i) + fenchelConj (Ψ i) (b i - edgeDiv G q i) -
    ηHat i * (b i - edgeDiv G q i))) +
  (1 / 2) * ∑ e : E, G.C e * (edgeGrad G ηHat e - q e / G.C e) ^ 2

/-- Admissibility bundle for `FC.2`: active edges have positive conductance (avoiding `q_e / 0`)
and every cell dual forcing `b_i - (Bq)_i` has a finite Fenchel conjugate (`BddAbove`). -/
structure FenchelDualAdmissible {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ : ι → ℝ → ℝ) (b : ι → ℝ) (q : E → ℝ) : Prop where
  hCPos : ∀ e : E, 0 < G.C e
  hBdd : ∀ i : ι, BddAbove (Set.range fun u : ℝ => (b i - edgeDiv G q i) * u - Ψ i u)

/-! ### `FC.3` — Zero-Solve Skipping Soundness -/

/-- Bundle for `FC.3`: valid Casulli energy, admissible dual flux `q`, certificate passing
`E_dual(η̂, q) ≤ ε`, and lower wet-cell slope bounds `m_i > 0` on `W` above beds `z₀`. -/
structure ZeroSolveCertValid {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b ηHat : ι → ℝ) (q : E → ℝ) (ε : ℝ)
    (W : Finset ι) (z₀ m : ι → ℝ) : Prop where
  hEnergy : CasulliEnergyValid G Ψ V
  hDual : FenchelDualAdmissible G Ψ b q
  hGap : fenchelDualGap G Ψ b ηHat q ≤ ε
  hWetPos : ∀ i ∈ W, 0 < m i
  hWetSlope : ∀ i ∈ W, ∀ x y : ℝ, z₀ i ≤ x → x ≤ y → m i * (y - x) ≤ V i y - V i x

/-! ### `FC.4` — Componentwise Monotone Inexactness Lemma -/

/-- Nonlinear Casulli residual `F(η)_i = V_i(η_i) + (T η)_i - b_i`. -/
def casulliResidual {ι : Type*} [Fintype ι]
    (V : ι → ℝ → ℝ) (T : ι → ι → ℝ) (b η : ι → ℝ) (i : ι) : ℝ :=
  V i (η i) + matVec T η i - b i

/-- Casulli Newton Jacobian `A = diag(D) + T`. -/
def jacobianMat {ι : Type*} [DecidableEq ι] (D : ι → ℝ) (T : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => (if i = j then D i else 0) + T i j

/-- Bundle for `FC.4`: convex differentiable `V_i`, inverse-positive Jacobian `A = D + T`,
exact root `η*`, non-negative residual `F(η) ≥ 0`, and inexact Newton step `A δ = F(η) - r`
satisfying `0 ≤ r ≤ F(η)` componentwise. -/
structure InexactNewtonValid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → ℝ → ℝ) (D : ι → ℝ) (T : ι → ι → ℝ) (b η ηStar δ r : ι → ℝ) : Prop where
  hVConvex : ∀ i : ι, ConvexOn ℝ Set.univ (V i)
  hVDeriv : ∀ i : ι, HasDerivAt (V i) (D i) (η i)
  hInvPos : InvPos (jacobianMat D T)
  hRoot : ∀ i : ι, casulliResidual V T b ηStar i = 0
  hResNonneg : ∀ i : ι, 0 ≤ casulliResidual V T b η i
  hStep : ∀ i : ι, matVec (jacobianMat D T) δ i = casulliResidual V T b η i - r i
  hInexact : ∀ i : ι, 0 ≤ r i ∧ r i ≤ casulliResidual V T b η i

/-! ### `FC.5` — Brugnano–Sestini Singular-`T` Dry-Basin Trichotomy -/

/-- Bundle for `FC.5`: nonempty connected pure-Neumann closed sub-basin (`∑ (L_C η)_i = 0`) with
positive edge conductances and continuous subgrid storage `V_i = Ψ_i'` vanishing on `(-∞, z₀ i]`,
strictly increasing on `[z₀ i, ∞)`, and diverging to `+∞` as `η → +∞`. -/
structure DryBasinValid {ι E : Type*} [Fintype ι] [Fintype E]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (z₀ : ι → ℝ) : Prop where
  hNonempty : Nonempty ι
  hCPos : ∀ e : E, 0 < G.C e
  hConn : GraphConnected G
  hDeriv : ∀ (i : ι) (x : ℝ), HasDerivAt (Ψ i) (V i x) x
  hCont : ∀ i : ι, Continuous (V i)
  hDry : ∀ (i : ι) (x : ℝ), x ≤ z₀ i → V i x = 0
  hWetStrict : ∀ (i : ι) (x y : ℝ), z₀ i ≤ x → x < y → V i x < V i y
  hTop : ∀ i : ι, Filter.Tendsto (V i) Filter.atTop Filter.atTop

/-! ### `FC.6` — Real Embedding of `RatSubgridInstance` and Checker Validity Bundle -/

/-- Real-valued weighted graph embedded from a `RatSubgridInstance`. -/
def realGraph {n m : Nat} (inst : RatSubgridInstance n m) : WeightedGraph (Fin n) (Fin m) where
  src := fun e => (inst.edges e).src
  dst := fun e => (inst.edges e).dst
  C := fun e => ((inst.edges e).cond : ℝ)

/-- Real-valued piecewise-linear subgrid storage embedded from a `RatSubgridInstance`. -/
def realV {n m : Nat} (inst : RatSubgridInstance n m) (i : Fin n) (x : ℝ) : ℝ :=
  subgridV (inst.area i : ℝ) (inst.bed i : ℝ) x

/-- Real-valued subgrid potential embedded from a `RatSubgridInstance`. -/
def realPsi {n m : Nat} (inst : RatSubgridInstance n m) (i : Fin n) (x : ℝ) : ℝ :=
  subgridPsi (inst.area i : ℝ) (inst.bed i : ℝ) x

/-- Real-valued RHS vector embedded from a `RatSubgridInstance`. -/
def realRhs {n m : Nat} (inst : RatSubgridInstance n m) (i : Fin n) : ℝ :=
  (inst.rhs i : ℝ)

/-- Bundle wrapping a passing invocation of the computable rational checker `verifyZeroSolveGap`. -/
structure RatCheckerValid {n m : Nat} (inst : RatSubgridInstance n m)
    (etaHat : Fin n → Rat) (q : Fin m → Rat) (eps : Rat) : Prop where
  hPass : verifyZeroSolveGap inst etaHat q eps = true

end

end FloodLeanFenchelZeroSolveCert
