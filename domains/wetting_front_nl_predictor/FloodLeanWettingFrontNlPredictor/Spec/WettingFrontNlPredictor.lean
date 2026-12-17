module

public import FloodLeanWettingFrontNlPredictor.Spec.Common

/-!
# Spec `WettingFrontNlPredictor` — Exact-Arithmetic Specification for `NL-Jacobi-WFP` & `Front-ASPIN-Lite`

Formal exact-arithmetic specification of `WF.1`–`WF.6`:
1. `WF.1` — Explicit wetting-front predictor overshoot counterexample on a `Fo = 2,000` breakline
   sliver cell (`> 1,000x` overshoot above wet neighbor) and the `IC.5` linear-subspace
   zero-support wetting-front obstruction.
2. `WF.2` — Strict monotonicity, bijectivity, and unique invertibility of the scalar point-implicit
   operator `φ_i(z) = V_i(z) + T_ii * z` (both for general continuous monotone `V_i` and on any
   finite multi-knot piecewise-linear subgrid table `RatPwlTable`), plus isotonicity of the
   multi-cell map `nlJacobiStep`.
3. `WF.3` — Unconditional Discrete Maximum Principle (`min_j z_j ≤ z_i^WFP ≤ max_j z_j`) at
   arbitrary non-negative conductances (`Fo → ∞`), paired with an explicit `Fo = 10^12` sliver
   overshoot-free witness.
4. `WF.4` — Strict 1-ring wetting guarantee (`z_i^WFP > z_min,i` before linear solve #1) for any
   dry cell with an active wet neighbor and dry-sill-consistent face conductances, defeating the
   `IC.5` zero-support obstruction.
5. `WF.5` — Rising-limb monotone sub-solution sandwich (`z^n ≤ 𝓙^m(z^n) ≤ 𝓙^{m+1}(z^n) ≤ z*` for
   all `m ≥ 0`), plus `Front-ASPIN-Lite` local front-cluster nonlinear existence, uniqueness, and
   rising-limb sandwich `z^n ≤ z_S ≤ z*`.
6. `WF.6` — Executable `Rat` multi-cell `NL-Jacobi-WFP` solver (`ratNlJacobiStep`) and verifiers
   (`verifyRatWfpInstance`, `verifyRatWfpWetting`) proved sound against `WF.3` and `WF.4`,
   instantiated on derived `Fo = 2,000` single-bracket and multi-knot notch sliver networks.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `WettingFrontNlPredictor`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `PointImplicitValid` (`Monotone V`, `Continuous V`, `0 < T_ii` or `StrictMono V ∧ Surjective V`) | abstract-input | Diagonal Casulli equation `V_i(z) + T_ii z = β_i` | `PENDING-L2: dry-plateau & non-convex subgrid curve inversion probe` |
| `DryCellWettingValid.hSillActive` (`j ≠ i → 0 < w i j → zmin i ≤ z j`; dry faces to lower dry cells carry zero conductance `w_ij = 0`, Control `C3`) | skipped-branch | Active wet-face conductance assembly (`C_f = 0` on dry faces) | `PENDING-L2: dry-sill face conductance cutoff & cliff-neighbor probe` |
| `RisingLimbSubsolutionValid` (fixed RHS `b` and conductances `w` with sub-solution `G(z0) ≤ 0` and `z0 ≤ zStar`; omits falling-limb / drainage reversals and stage-dependent `w(z)`) | abstract-input | Semi-implicit rising-limb nonlinear Casulli step | `PENDING-L2: rising-limb vs recession-limb wetting-front Newton count sweep` |
| `FrontAspinValid.hCoupledOrStrict` (every cluster cell in `S` has strictly monotone `V_i` or positive exterior conductance `∑_{j ∉ S} w_ij > 0`) | skipped-branch | Disconnected front-cluster assembly in `Front-ASPIN-Lite` | `PENDING-L2: isolated dry-island pruning & front-cluster solver parity probe` |
| `RatWfpInstance` / `ratNlJacobiStep` (exact `Rat` multi-knot PWL inversion; omits FP64 rounding slack and GPU AoSoA memory layout) | startup-override | Computable rational `NL-Jacobi-WFP` verifier prototype | `PENDING-L2: FP64 vs exact Rat sliver wetting-front residual & parity probe` |
-/

@[expose] public section

open Finset

namespace FloodLeanWettingFrontNlPredictor

/-! ### Computable `Rat` multi-cell `NL-Jacobi-WFP` solver & derived sliver test networks -/

/-- Finite multi-cell wetting-front network instance in exact `Rat` arithmetic (`n` cells):
each cell carries a multi-knot piecewise-linear storage table `tables i`, off-diagonal face
conductance matrix `w`, initial stage `z`, and external volume source `source`. -/
structure RatWfpInstance (n : Nat) where
  tables : Fin n → RatPwlTable
  w : Fin n → Fin n → Rat
  z : Fin n → Rat
  source : Fin n → Rat

/-- Computable exact `Rat` diagonal conductance `T_ii = ∑_{j ≠ i} w_{ij}`. -/
def ratDiagCond {n : Nat} (w : Fin n → Fin n → Rat) (i : Fin n) : Rat :=
  finSum fun j : Fin n => if j = i then 0 else w i j

/-- Computable exact `Rat` off-diagonal neighbor flux `∑_{j ≠ i} w_{ij} * z_j`. -/
def ratOffDiagFlux {n : Nat} (w : Fin n → Fin n → Rat) (z : Fin n → Rat) (i : Fin n) : Rat :=
  finSum fun j : Fin n => if j = i then 0 else w i j * z j

/-- Computable exact `Rat` point-implicit `NL-Jacobi-WFP` scalar update on cell `i`. -/
def ratNlJacobiCell {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : Rat :=
  let Tii := ratDiagCond inst.w i
  let beta := ratPwlEval (inst.tables i) (inst.z i) + inst.source i + ratOffDiagFlux inst.w inst.z i
  if Tii ≤ 0 then inst.z i else ratPwlPhiInv (inst.tables i) Tii beta

/-- Computable exact `Rat` multi-cell `NL-Jacobi-WFP` sweep across all `n` cells. -/
def ratNlJacobiStep {n : Nat} (inst : RatWfpInstance n) : Fin n → Rat :=
  fun i => ratNlJacobiCell inst i

/-- Computable `Rat` DMP-admissibility checker: valid PWL tables, non-negative conductances,
strictly positive diagonal conductance on every cell, and zero external source. -/
def verifyRatWfpInstance {n : Nat} (inst : RatWfpInstance n) : Bool :=
  finAll (fun i => ratPwlValid (inst.tables i)) &&
  finAll (fun i => finAll (fun j => decide (0 ≤ inst.w i j))) &&
  finAll (fun i => decide (0 < ratDiagCond inst.w i)) &&
  finAll (fun i => decide (inst.source i = 0))

/-- Computable `Rat` 1-ring strict-wetting checker for dry cell `i`: verifies valid tables,
non-negative conductances, positive diagonal conductances, non-negative source on `i`,
cell `i` starts dry at bed `z0`, dry-sill consistency for all active faces of `i`, and
existence of at least one strictly higher wet neighbor with positive conductance. -/
def verifyRatWfpWetting {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : Bool :=
  finAll (fun k => ratPwlValid (inst.tables k)) &&
  finAll (fun k => finAll (fun j => decide (0 ≤ inst.w k j))) &&
  finAll (fun k => decide (0 < ratDiagCond inst.w k)) &&
  decide (0 ≤ inst.source i) &&
  decide (inst.z i = (inst.tables i).z0) &&
  finAll (fun j => decide (j = i ∨ inst.w i j = 0 ∨ (inst.tables i).z0 ≤ inst.z j)) &&
  finAny (fun j => decide (j ≠ i ∧ 0 < inst.w i j ∧ (inst.tables i).z0 < inst.z j))

/-- Programmatically derived 2-cell breakline sliver wetting-front network (`Derive`):
cell `0` is dry at `z0 = 0` with slope `aSliver`, cell `1` is wet at `zWet` with floodplain
slope `5000`, coupled by face conductance `wFace`. For `aSliver = 50, wFace = 100000, zWet = 2`,
the cell Fourier number is `Fo = wFace / aSliver = 2,000`. -/
def mkSliverFront2 (aSliver wFace zWet : Rat) : RatWfpInstance 2 where
  tables := fun i =>
    if i = 0 then
      { z0 := 0, segments := [], topArea := aSliver }
    else
      { z0 := 0, segments := [], topArea := 5000 }
  w := fun i j => if i = j then 0 else wFace
  z := fun i => if i = 0 then 0 else zWet
  source := fun _ => 0

/-- Programmatically derived 3-cell multi-knot subgrid micro-notch `Fo = 2,000` sliver network:
- Cell `0`: dry breakline sliver at `z0 = 0` with a 2-bracket subgrid notch table (`A_0 = 50`
  on `[0, 1]` jumping `10x` to `A_1 = 500` above `z = 1`; initial `Fo = 100000 / 50 = 2,000`).
- Cell `1`: wet mainstem channel at `z = 2` (`A = 5000`), coupled to Cell `0` by `w = 100,000`
  and to Cell `2` by `w = 100`.
- Cell `2`: dry overbank cell at `z = 0` (`A = 5000`), uncoupled from dry Cell `0` (`w = 0`). -/
def mkNotchSliverFront3 : RatWfpInstance 3 where
  tables := fun i =>
    if i = 0 then
      { z0 := 0, segments := [(1, 50)], topArea := 500 }
    else
      { z0 := 0, segments := [], topArea := 5000 }
  w := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 100000
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 100
    else 0
  z := fun i => if i = 1 then 2 else 0
  source := fun _ => 0

noncomputable section

/-! ### Real embeddings of `RatWfpInstance` -/

/-- Real-valued subgrid storage curves embedded from a `RatWfpInstance`. -/
def realTables {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : ℝ → ℝ :=
  realPwlEval (inst.tables i)

/-- Real-valued conductance matrix embedded from a `RatWfpInstance`. -/
def realWeights {n : Nat} (inst : RatWfpInstance n) (i j : Fin n) : ℝ :=
  (inst.w i j : ℝ)

/-- Real-valued initial stage vector embedded from a `RatWfpInstance`. -/
def realStage {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : ℝ :=
  (inst.z i : ℝ)

/-- Real-valued external source vector embedded from a `RatWfpInstance`. -/
def realSource {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : ℝ :=
  (inst.source i : ℝ)

/-! ### Hypothesis bundles for `WF.1`–`WF.6` -/

/-- Bundle for `WF.1b` (`IC.5` zero-support obstruction): a linear subspace basis `U` whose
every mode vanishes on cell `i₀`. -/
structure ZeroSupportValid {n m : Nat} (U : Fin m → Fin n → ℝ) (i₀ : Fin n) : Prop where
  hDryMode : ∀ k : Fin m, U k i₀ = 0

/-- Bundle for `WF.2a`: well-posedness of the scalar point-implicit operator
`φ(z) = V(z) + T_ii * z` for continuous monotone storage `V` (allowing flat dry plateaus
whenever `0 < T_ii`, or strictly increasing surjective `V` when `T_ii = 0`). -/
structure PointImplicitValid (V : ℝ → ℝ) (Tii : ℝ) : Prop where
  hMono : Monotone V
  hCont : Continuous V
  hTNonneg : 0 ≤ Tii
  hStrictOrPos : 0 < Tii ∨ (StrictMono V ∧ Function.Surjective V)

/-- Bundle for `WF.2b`: valid finite multi-knot `RatPwlTable` paired with strictly positive
diagonal conductance `Tii > 0`. -/
structure RatPwlPhiValid (tab : RatPwlTable) (Tii : Rat) : Prop where
  hTabValid : ratPwlValid tab = true
  hTPos : 0 < Tii

/-- Bundle for `WF.2c` and `WF.3a`: multi-cell conductance network with non-negative face
conductances and well-posed scalar point-implicit operator on every cell. -/
structure NlJacobiSystemValid {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) : Prop where
  hWNonneg : ∀ i j : Fin n, 0 ≤ w i j
  hPhiValid : ∀ i : Fin n, PointImplicitValid (V i) (diagCond w i)

/-- Bundle for `WF.4`: dry cell `i` (`z i = zmin i`) in a valid `NL-Jacobi-WFP` system with
non-negative source `S i ≥ 0`, active-face dry-sill consistency (`0 < w i j → zmin i ≤ z j`
for `j ≠ i`), and at least one strictly higher wet neighbor `j ≠ i` with `w i j > 0`. -/
structure DryCellWettingValid {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (zmin z S : Fin n → ℝ) (i : Fin n) : Prop where
  hSys : NlJacobiSystemValid V w
  hDryAt : z i = zmin i
  hSourceNonneg : 0 ≤ S i
  hSillActive : ∀ j : Fin n, j ≠ i → 0 < w i j → zmin i ≤ z j
  hWetNbr : ∃ j : Fin n, j ≠ i ∧ 0 < w i j ∧ zmin i < z j

/-- Bundle for `WF.5a`: rising-limb monotone sub-solution (`z0 ≤ zStar`, exact global Casulli
root `zStar`, and non-positive residual `G(z0) ≤ 0` on every cell). -/
structure RisingLimbSubsolutionValid {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z0 zStar : Fin n → ℝ) : Prop where
  hSys : NlJacobiSystemValid V w
  hRoot : IsCasulliRoot V w b zStar
  hSub : ∀ i : Fin n, z0 i ≤ zStar i
  hSubSol : ∀ i : Fin n, casulliResidual V w b z0 i ≤ 0

/-- Bundle for `WF.5b` (`Front-ASPIN-Lite`): rising-limb sub-solution on a front cluster
`S : Finset (Fin n)` where every cluster cell `i ∈ S` either has strictly monotone storage
`V_i` or positive conductance to the fixed exterior `Ω \ S`. -/
structure FrontAspinValid {n : Nat} (S : Finset (Fin n)) (V : Fin n → ℝ → ℝ)
    (w : Fin n → Fin n → ℝ) (b z0 zStar : Fin n → ℝ) : Prop where
  hRise : RisingLimbSubsolutionValid V w b z0 zStar
  hCoupledOrStrict : ∀ i ∈ S, StrictMono (V i) ∨ 0 < ∑ j ∈ Finset.univ \ S, w i j

/-- Bundle for `WF.6a`: passing invocation of the computable `Rat` DMP verifier. -/
structure RatWfpValid {n : Nat} (inst : RatWfpInstance n) : Prop where
  hPass : verifyRatWfpInstance inst = true

/-- Bundle for `WF.6b`: passing invocation of the computable `Rat` 1-ring wetting verifier. -/
structure RatWfpWettingValid {n : Nat} (inst : RatWfpInstance n) (i : Fin n) : Prop where
  hPass : verifyRatWfpWetting inst i = true

end

end FloodLeanWettingFrontNlPredictor
