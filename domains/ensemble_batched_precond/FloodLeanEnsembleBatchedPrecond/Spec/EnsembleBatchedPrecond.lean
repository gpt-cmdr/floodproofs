module

public import FloodLeanEnsembleBatchedPrecond.Spec.Common

/-!
# Spec `EnsembleBatchedPrecond` — Multi-Storm Ensemble Preconditioning & Shared Hierarchy (`EN.1`–`EN.6`)

Formal exact-arithmetic specifications for:
- `EN.1`: Geometric-mean uniform spectral equivalence across `B` heterogeneous SPD SDD/M-matrix
  hydraulic operators sharing a common mesh (`EnsembleBoxValid`).
- `EN.2`: Scalar unique minimax optimality of the geometric mean (`PositiveRangeValid`) and
  operator-level `√R` condition-number bound on monotone return-period endpoints
  (`MonotoneEndpointsValid`).
- `EN.3`: Hypothesis-free matrix counterexamples showing arithmetic-mean preconditioning degrades
  linearly as `(1 + R) / 2` (exact ratio `50.5` vs `10` at `R = 100`).
- `EN.4`: Simultaneous preservation of symmetry, SDD M-matrix structure, SPD, exact coarse
  Laplacian discrete volume conservation `1ᵀ (Pᵀ T^(s) P) = 0ᵀ`, total storage conservation, and
  constant near-nullspace under a single shared Boolean prolongator `P` (`SharedHierarchyValid`).
- `EN.5`: Hypothesis-free dry-edge counterexamples proving unbounded preconditioner condition-number
  blowup (`1 + 2 W`) and unbounded AMG two-grid approximation blowup (`≥ W / 4`) when a non-envelope
  single-storm template misses a storm-active edge.
- `EN.6`: `G`-cluster logarithmic partitioning bound (`R^(1/(2G))`, `LogClusterValid`) paired with
  a computable `Rat` spectral verifier (`verifyEnsembleCert`, `RatEnsembleCertValid`) and a
  programmatically derived 4-cell, 4-storm coupled return-period watershed (`mkReturnPeriodEnsemble`).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `EnsembleBatchedPrecond`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `EnsembleBoxValid` (static entrywise positive storage bounds `dLo ≤ d^(s) ≤ dHi` and symmetric nonnegative face bounds `wLo ≤ w^(s) ≤ wHi` with uniform ratio `R`; omits per-step wet/dry active-set reassignment when `wLo = 0 < wHi`) | abstract-input | Dynamic cluster wet-union envelope builder in `E-MM-PCG` | `PENDING-L2: wet-union edge activation & dynamic cluster re-partitioning probe` |
| `MonotoneEndpointsValid` (Loewner-ordered extreme storms `A_lo ⪯ Ā ⪯ A_hi`; note that intermediate non-uniform storms in a `B ≥ 3` box can reach condition number `R` rather than `√R` if spatial regions saturate out of order) | abstract-input | Return-period ensemble clustering heuristic | `PENDING-L2: multi-return-period eigenvalue & PCG iteration sweep across 8-storm suites` |
| `SharedHierarchyValid` (surjective Boolean aggregation `agg : ι → κ` on a fixed active mesh; omits multi-level coarsening stopping criteria, unaggregated dry-cell pruning, and double-pairwise Notay weights) | abstract-input | Max-envelope Boolean aggregation hierarchy (`Ensemble-AGMG-B8`) | `PENDING-L2: multi-level max-envelope Galerkin mass balance & cycle-convergence test` |
| `LogClusterValid` (exact real logarithmic bin partitioning `R^(k/G)` for scalar contrast ratio `R`; omits greedy multi-dimensional storm-clustering heuristics on high-dimensional watershed vectors) | abstract-input | Log-ratio dynamic ensemble cluster scheduler | `PENDING-L2: G=1..4 cluster iteration count vs factorization overhead benchmark` |
| `verifyEnsembleCert` / `mkReturnPeriodEnsemble` (computable exact `Rat` verifier for rational-square geometric means on finite ensembles; omits IEEE-754 `f64` rounding slack and hardware BLAS-3 `TRSM`/`GEMM` throughput modeling) | startup-override | Offline rational ensemble certificate checker | `PENDING-L2: FP64 vs rational spectral bound & BLAS-3 TRSM parity probe` |
-/

@[expose] public section

open Finset

namespace FloodLeanEnsembleBatchedPrecond

/-! ### Hypothesis bundles for `EN.1`, `EN.2`, `EN.4`, `EN.6` -/

/-- `EN.1` hypothesis bundle: `B` symmetric diffusion-wave operators on a shared mesh `ι` lying in
an entrywise positive-storage, nonnegative-conductance box `[dLo, dHi] × [wLo, wHi]` of dynamic
range at most `R ≥ 1`. -/
structure EnsembleBoxValid {ι : Type*} {B : ℕ}
    (d : Fin B → ι → ℝ) (w : Fin B → ι → ι → ℝ)
    (dLo dHi : ι → ℝ) (wLo wHi : ι → ι → ℝ) (R : ℝ) : Prop where
  hRGeOne : 1 ≤ R
  hDLoPos : ∀ i, 0 < dLo i
  hDLoLeHi : ∀ i, dLo i ≤ dHi i
  hDBnd : ∀ b i, dLo i ≤ d b i ∧ d b i ≤ dHi i
  hDRatio : ∀ i, dHi i ≤ R * dLo i
  hWLoNonneg : ∀ i j, 0 ≤ wLo i j
  hWLoLeHi : ∀ i j, wLo i j ≤ wHi i j
  hWSymm : ∀ b, IsSymmetric (w b)
  hWLoSymm : IsSymmetric wLo
  hWHiSymm : IsSymmetric wHi
  hWBnd : ∀ b i j, wLo i j ≤ w b i j ∧ w b i j ≤ wHi i j
  hWRatio : ∀ i j, wHi i j ≤ R * wLo i j

/-- `EN.2a` hypothesis bundle: positive scalar range `0 < aLo ≤ aHi`. -/
structure PositiveRangeValid (aLo aHi : ℝ) : Prop where
  hLoPos : 0 < aLo
  hLoLeHi : aLo ≤ aHi

/-- `EN.2b` hypothesis bundle: monotone extreme hydraulic operators `(dLo, wLo) ≤ (dHi, wHi)` with
entrywise dynamic range at most `R ≥ 1`. -/
structure MonotoneEndpointsValid {ι : Type*}
    (dLo dHi : ι → ℝ) (wLo wHi : ι → ι → ℝ) (R : ℝ) : Prop where
  hRGeOne : 1 ≤ R
  hDLoPos : ∀ i, 0 < dLo i
  hDLe : ∀ i, dLo i ≤ dHi i
  hDRatio : ∀ i, dHi i ≤ R * dLo i
  hWLoNonneg : ∀ i j, 0 ≤ wLo i j
  hWLoSymm : IsSymmetric wLo
  hWHiSymm : IsSymmetric wHi
  hWLe : ∀ i j, wLo i j ≤ wHi i j
  hWRatio : ∀ i j, wHi i j ≤ R * wLo i j

/-- `EN.4` hypothesis bundle: a single surjective Boolean aggregation map `agg : ι → κ` applied
simultaneously across `B` hydraulic operators with positive cell storages and symmetric nonnegative
face conductances. -/
structure SharedHierarchyValid {ι κ : Type*} {B : ℕ}
    (agg : ι → κ) (d : Fin B → ι → ℝ) (w : Fin B → ι → ι → ℝ) : Prop where
  hSurj : Function.Surjective agg
  hDPos : ∀ b i, 0 < d b i
  hWNonneg : ∀ b i j, 0 ≤ w b i j
  hWSymm : ∀ b, IsSymmetric (w b)

/-- `EN.6a` hypothesis bundle: positive cluster count `G > 0` and total dynamic range `R ≥ 1`. -/
structure LogClusterValid (G : ℕ) (R : ℝ) : Prop where
  hGPos : 0 < G
  hRGeOne : 1 ≤ R

/-! ### `EN.6b`–`EN.6d`: Computable `Rat` Ensemble Certificate Verifier (`Program` + `Derive`) -/

/-- Finite rational multi-storm hydraulic ensemble with envelope bounds and candidate exact rational
geometric-mean preconditioner `(dGeom, wGeom)`. -/
structure RatEnsembleInstance (n B : Nat) where
  d : Fin B → Fin n → Rat
  w : Fin B → Fin n → Fin n → Rat
  dLo : Fin n → Rat
  dHi : Fin n → Rat
  wLo : Fin n → Fin n → Rat
  wHi : Fin n → Fin n → Rat
  dGeom : Fin n → Rat
  wGeom : Fin n → Fin n → Rat

/-- Computable exact-rational verifier checking that an ensemble lies in `[dLo, dHi] × [wLo, wHi]`
with dynamic range `R = sBound²`, symmetric conductances, and exact geometric-mean preconditioner
`(dGeom, wGeom)`. Verified inside Lean's kernel via `norm_num`. -/
def verifyEnsembleCert {n B : Nat} (inst : RatEnsembleInstance n B)
    (sBound R : Rat) : Bool :=
  decide (1 ≤ sBound) &&
  decide (1 ≤ R) &&
  decide (sBound * sBound = R) &&
  finAll (fun i : Fin n =>
    decide (0 < inst.dLo i) &&
    decide (inst.dLo i ≤ inst.dHi i) &&
    decide (inst.dHi i ≤ R * inst.dLo i) &&
    decide (0 < inst.dGeom i) &&
    decide (inst.dGeom i * inst.dGeom i = inst.dLo i * inst.dHi i)) &&
  finAll (fun b : Fin B =>
    finAll (fun i : Fin n =>
      decide (inst.dLo i ≤ inst.d b i) && decide (inst.d b i ≤ inst.dHi i))) &&
  finAll (fun i : Fin n =>
    finAll (fun j : Fin n =>
      decide (0 ≤ inst.wLo i j) &&
      decide (inst.wLo i j = inst.wLo j i) &&
      decide (inst.wHi i j = inst.wHi j i) &&
      decide (inst.wLo i j ≤ inst.wHi i j) &&
      decide (inst.wHi i j ≤ R * inst.wLo i j) &&
      decide (0 ≤ inst.wGeom i j) &&
      decide (inst.wGeom i j = inst.wGeom j i) &&
      decide (inst.wGeom i j * inst.wGeom i j = inst.wLo i j * inst.wHi i j))) &&
  finAll (fun b : Fin B =>
    finAll (fun i : Fin n =>
      finAll (fun j : Fin n =>
        decide (inst.w b i j = inst.w b j i) &&
        decide (inst.wLo i j ≤ inst.w b i j) &&
        decide (inst.w b i j ≤ inst.wHi i j))))

/-- Hypothesis bundle asserting that the computable rational ensemble verifier passes. -/
structure RatEnsembleCertValid {n B : Nat} (inst : RatEnsembleInstance n B)
    (sBound R : Rat) : Prop where
  hPass : verifyEnsembleCert inst sBound R = true

/-! ### Programmatically derived 4-cell, 4-storm coupled return-period watershed (`Derive`) -/

/-- Helper encoding a symmetric tridiagonal 4-cell transect `(0-1, 1-2, 2-3)` from three edge
conductances `(w01, w12, w23)`. -/
def mkTransect4 (w01 w12 w23 : Rat) (i j : Fin 4) : Rat :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => w01
  | 1, 2 | 2, 1 => w12
  | 2, 3 | 3, 2 => w23
  | _, _ => 0

/-- Programmatically derived 4-cell channel-to-floodplain watershed across 4 return-period storms
(10%, 2%, 1%, and 0.2% ACE) with dynamic range `R = 100` and exact rational geometric-mean
preconditioner (`√R = 10`):
- Cell 0 (incised mainstem channel, bankfull storage constant at `100`)
- Cell 1 (inner overbank bench: `4, 9, 16, 36`; geom mean `12`)
- Cell 2 (mid floodplain: `1, 4, 16, 64`; geom mean `8`)
- Cell 3 (outer ponding basin: `1, 4, 25, 100`; geom mean `10`)
- Faces `(0-1, 1-2, 2-3)`: `(1,1,1,1)`, `(1,4,9,36)`, `(1,4,16,100)` with geom means `(1, 6, 10)`. -/
def mkReturnPeriodEnsemble : RatEnsembleInstance 4 4 where
  d := fun b i =>
    match b.val, i.val with
    | 0, 0 => 100 | 0, 1 => 4  | 0, 2 => 1  | 0, 3 => 1
    | 1, 0 => 100 | 1, 1 => 9  | 1, 2 => 4  | 1, 3 => 4
    | 2, 0 => 100 | 2, 1 => 16 | 2, 2 => 16 | 2, 3 => 25
    | _, 0 => 100 | _, 1 => 36 | _, 2 => 64 | _, _ => 100
  w := fun b =>
    match b.val with
    | 0 => mkTransect4 1 1 1
    | 1 => mkTransect4 1 4 4
    | 2 => mkTransect4 1 9 16
    | _ => mkTransect4 1 36 100
  dLo := fun i =>
    match i.val with
    | 0 => 100 | 1 => 4 | 2 => 1 | _ => 1
  dHi := fun i =>
    match i.val with
    | 0 => 100 | 1 => 36 | 2 => 64 | _ => 100
  wLo := mkTransect4 1 1 1
  wHi := mkTransect4 1 36 100
  dGeom := fun i =>
    match i.val with
    | 0 => 100 | 1 => 12 | 2 => 8 | _ => 10
  wGeom := mkTransect4 1 6 10

noncomputable section

/-- Real-valued lift of storm storage `d` from a `RatEnsembleInstance`. -/
def realD {n B : Nat} (inst : RatEnsembleInstance n B) (b : Fin B) (i : Fin n) : ℝ :=
  (inst.d b i : ℝ)

/-- Real-valued lift of storm conductance `w` from a `RatEnsembleInstance`. -/
def realW {n B : Nat} (inst : RatEnsembleInstance n B) (b : Fin B) (i j : Fin n) : ℝ :=
  (inst.w b i j : ℝ)

/-- Real-valued lift of lower storage envelope `dLo`. -/
def realDLo {n B : Nat} (inst : RatEnsembleInstance n B) (i : Fin n) : ℝ :=
  (inst.dLo i : ℝ)

/-- Real-valued lift of upper storage envelope `dHi`. -/
def realDHi {n B : Nat} (inst : RatEnsembleInstance n B) (i : Fin n) : ℝ :=
  (inst.dHi i : ℝ)

/-- Real-valued lift of lower conductance envelope `wLo`. -/
def realWLo {n B : Nat} (inst : RatEnsembleInstance n B) (i j : Fin n) : ℝ :=
  (inst.wLo i j : ℝ)

/-- Real-valued lift of upper conductance envelope `wHi`. -/
def realWHi {n B : Nat} (inst : RatEnsembleInstance n B) (i j : Fin n) : ℝ :=
  (inst.wHi i j : ℝ)

/-- Real-valued lift of rational geometric-mean storage `dGeom`. -/
def realDGeom {n B : Nat} (inst : RatEnsembleInstance n B) (i : Fin n) : ℝ :=
  (inst.dGeom i : ℝ)

/-- Real-valued lift of rational geometric-mean conductance `wGeom`. -/
def realWGeom {n B : Nat} (inst : RatEnsembleInstance n B) (i j : Fin n) : ℝ :=
  (inst.wGeom i j : ℝ)

end

end FloodLeanEnsembleBatchedPrecond
