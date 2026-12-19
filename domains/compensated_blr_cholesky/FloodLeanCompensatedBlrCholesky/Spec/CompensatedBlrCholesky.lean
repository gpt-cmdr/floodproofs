module

public import FloodLeanCompensatedBlrCholesky.Spec.Common

/-!
# Spec `CompensatedBlrCholesky` — Hypothesis Bundles, Computable `Rat` Checker & Derived Witness

Trusted specification layer for `domains/compensated_blr_cholesky` (`BL.1`–`BL.6`):
- Named hypothesis bundles (`SddMMatrixValid`, `StorageScaledIcValid`, `CompensatedBlrShiftValid`,
  `CompensatedBlrValid`, `BlockLoewnerSchurValid`, `RatCompensatedBlrValid`) audited for
  non-vacuity via `spec/headline.txt` and `gate/AxiomAudit.lean`.
- Computable `Rat` verifier `verifyCompensatedBlrRat` checking exact block Frobenius-norm bounds
  `‖E_{IJ}‖_F² ≤ ε_{IJ}²`, rational lower-bound square-root certificates `sqrtLo_I² ≤ dmin_I`,
  and the storage-scaled budget `∑_{J ≠ I} ε_{IJ} / (sqrtLo_I * sqrtLo_J) ≤ δmax` using pure
  kernel-checked rational arithmetic (no floating-point or native evaluation).
- Programmatically derived 4-cell, 2-block sliver-vs-floodplain test instance
  `mkSliverFloodplainBlr4` exercising the `δmax = 1 / 20` (`κ_prec ≤ 11 / 10 = 1.10`) regime.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `CompensatedBlrCholesky`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `SddMMatrixValid` (`BL.1` hypothesis bundle: exact SDD M-matrix + arbitrary drop mask `P`) | abstract-input | M-matrix tile-drop incomplete Cholesky (`BL.1`) | `PENDING-L2: supernodal tile-drop pivot positivity probe on 2D DW watersheds` |
| `StorageScaledIcValid` (`BL.2` hypothesis bundle: `∑_{j ≠ i} |E_ij| / √(d_i d_j) ≤ δ < 1`) | abstract-input | Storage-scaled incomplete Cholesky spectral bound (`BL.2`) | `PENDING-L2: storage-scaled IC(tau) generalized eigenvalue spread vs exact Cholesky` |
| `CompensatedBlrShiftValid` / `CompensatedBlrValid` (`BL.3`–`BL.4` bundles: off-block perturbation bounded by `ε_{IJ}`, block storage floor `dmin_I ≤ d_i`, budget `δmax ≥ 0`) | abstract-input | Storage-scaled compensated BLR (`SS-CBLR`) top-separator compression (`BL.3`–`BL.4`) | `PENDING-L2: top-3 ND separator SS-CBLR PCG condition number & iteration count audit (2.5M-10M+ regime)` |
| `BlockLoewnerSchurValid` (`BL.5` bundle: `A11 ≻ 0` and block Loewner inequality `A ⪯ A'`) | abstract-input | Elimination-tree frontal Schur monotonicity (`BL.5`) | `PENDING-L2: multi-level separator Schur complement SPD survival check` |
| `verifyCompensatedBlrRat` / `mkSliverFloodplainBlr4` (computable exact `Rat` Frobenius & budget checker + 4-cell sliver-floodplain witness; omits RRQR column pivoting and FP64 rounding) | startup-override | Computable `SS-CBLR` certificate verifier (`BL.4-Program`/`Derive`) | `PENDING-L2: Rust/FP64 SS-CBLR tile compression budget verifier vs exact Rat checker` |
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-! ### Hypothesis bundles for `BL.1`–`BL.5` -/

/-- `BL.1` hypothesis bundle: `A` is a symmetric strictly diagonally dominant M-matrix. -/
def SddMMatrixValid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSddMMatrix A

/-- `BL.2` hypothesis bundle: positive storage `d`, SPSD Laplacian `T`, symmetric zero-diagonal
perturbation `E`, and storage-scaled row budget `δ ∈ [0, 1)`. -/
def StorageScaledIcValid {n : ℕ} (d : Fin n → ℝ) (T E : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : Prop :=
  (∀ i : Fin n, 0 < d i) ∧
  IsSpsdLaplacian T ∧
  E.IsSymm ∧
  (∀ i : Fin n, E i i = 0) ∧
  0 ≤ δ ∧
  δ < 1 ∧
  (∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| / Real.sqrt (d i * d j) ≤ δ)

/-- `BL.3` hypothesis bundle: positive block storage floors `dmin` and off-block-diagonal norm
bounds `BlkNormBound blk E ε`. -/
def CompensatedBlrShiftValid {n p : ℕ} (blk : Fin n → Fin p) (dmin : Fin p → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ) : Prop :=
  (∀ I : Fin p, 0 < dmin I) ∧ BlkNormBound blk E ε

/-- `BL.4` hypothesis bundle: storage floor `0 < dmin (blk i) ≤ d i`, SPSD Laplacian `T`,
off-block perturbation norm bound `BlkNormBound blk E ε`, and storage-scaled budget `δmax ≥ 0`
(no restriction `δmax < 1`: holds for ALL `δmax ≥ 0`!). -/
def CompensatedBlrValid {n p : ℕ} (blk : Fin n → Fin p) (d : Fin n → ℝ) (dmin : Fin p → ℝ)
    (T E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ) (δmax : ℝ) : Prop :=
  (∀ I : Fin p, 0 < dmin I) ∧
  (∀ i : Fin n, dmin (blk i) ≤ d i) ∧
  IsSpsdLaplacian T ∧
  BlkNormBound blk E ε ∧
  0 ≤ δmax ∧
  (∀ I : Fin p, ∑ J ∈ Finset.univ.erase I, ε I J / Real.sqrt (dmin I * dmin J) ≤ δmax)

/-- `BL.5` hypothesis bundle: `A11` is symmetric PD, `A11'`, `A22`, `A22'` are symmetric, and
the `2 × 2` block matrices satisfy the Loewner inequality `blockMat A11 A12 A22 ⪯ blockMat A11' A12' A22'`. -/
def BlockLoewnerSchurValid {m k : ℕ}
    (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ) (A22 : Matrix (Fin k) (Fin k) ℝ)
    (A11' : Matrix (Fin m) (Fin m) ℝ) (A12' : Matrix (Fin m) (Fin k) ℝ) (A22' : Matrix (Fin k) (Fin k) ℝ) :
    Prop :=
  IsSymPosDef A11 ∧
  A11'.IsSymm ∧
  A22.IsSymm ∧
  A22'.IsSymm ∧
  BlockLoewnerLe A11 A12 A22 A11' A12' A22'

end

/-! ### Computable `Rat` `SS-CBLR` checker (`Program` & `Derive`) -/

/-- Exact rational squared Frobenius norm `‖E_{IJ}‖_F²` of block `(I, J)` under partition `blk`. -/
def ratBlkFrobSq {n p : ℕ} (blk : Fin n → Fin p)
    (E : Fin n → Fin n → ℚ) (I J : Fin p) : ℚ :=
  finSum fun i : Fin n =>
    if blk i = I then
      finSum fun j : Fin n =>
        if blk j = J then E i j * E i j else 0
    else 0

/-- Exact rational row budget upper bound `∑_{J ≠ I} ε_{IJ} / (sqrtLo_I * sqrtLo_J)` using
rational lower-bound square-root certificates `sqrtLo_I ≤ √dmin_I`. -/
def ratBlockBudget {p : ℕ} (sqrtLo : Fin p → ℚ) (ε : Fin p → Fin p → ℚ) (I : Fin p) : ℚ :=
  finSum fun J : Fin p =>
    if J = I then 0 else ε I J / (sqrtLo I * sqrtLo J)

/-- Computable exact `Rat` verifier for `SS-CBLR` certificates:
checks positivity of rational square-root lower bounds `0 < sqrtLo_I`, `(sqrtLo_I)² ≤ dmin_I`,
cell storage floors `dmin (blk i) ≤ d i`, symmetry and zero diagonal blocks of `E`, symmetry and
non-negativity of `ε`, exact block Frobenius norm bounds `‖E_{IJ}‖_F² ≤ ε_{IJ}²` (which imply
operator-2-norm bounds `|x_Iᵀ E_{IJ} x_J| ≤ ε_{IJ} ‖x_I‖₂ ‖x_J‖₂` by Cauchy–Schwarz), and the
storage-scaled budget `ratBlockBudget sqrtLo ε I ≤ δmax`. -/
def verifyCompensatedBlrRat {n p : ℕ} (blk : Fin n → Fin p)
    (d : Fin n → ℚ) (dmin : Fin p → ℚ) (sqrtLo : Fin p → ℚ)
    (E : Fin n → Fin n → ℚ) (ε : Fin p → Fin p → ℚ) (δmax : ℚ) : Bool :=
  decide (0 ≤ δmax) &&
  finAll (fun I : Fin p => decide (0 < sqrtLo I) && decide (sqrtLo I * sqrtLo I ≤ dmin I)) &&
  finAll (fun i : Fin n => decide (dmin (blk i) ≤ d i)) &&
  finAll (fun i : Fin n => finAll (fun j : Fin n =>
    decide (E i j = E j i) && (if blk i = blk j then decide (E i j = 0) else true))) &&
  finAll (fun I : Fin p =>
    decide (ε I I = 0) &&
    finAll (fun J : Fin p =>
      decide (0 ≤ ε I J) &&
      decide (ε I J = ε J I) &&
      (if I = J then true else decide (ratBlkFrobSq blk E I J ≤ ε I J * ε I J)))) &&
  finAll (fun I : Fin p => decide (ratBlockBudget sqrtLo ε I ≤ δmax))

/-- Hypothesis bundle for soundness of `verifyCompensatedBlrRat` paired with any SPSD Laplacian `T`. -/
noncomputable def RatCompensatedBlrValid {n p : ℕ} (blk : Fin n → Fin p)
    (d : Fin n → ℚ) (dmin : Fin p → ℚ) (sqrtLo : Fin p → ℚ)
    (T : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin n → Fin n → ℚ) (ε : Fin p → Fin p → ℚ) (δmax : ℚ) : Prop :=
  IsSpsdLaplacian T ∧ verifyCompensatedBlrRat blk d dmin sqrtLo E ε δmax = true

/-! ### Derived 4-cell, 2-block sliver-vs-floodplain `SS-CBLR` test instance -/

/-- Block partition for the 4-cell, 2-block sliver-vs-floodplain test instance:
cells `0, 1` form sliver block `0`; cells `2, 3` form floodplain block `1`. -/
def sliverFloodplainBlk : Fin 4 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

/-- Cell storage vector `d = ![1, 4, 100, 100]` (`100×` sliver-to-floodplain contrast). -/
def sliverFloodplainD : Fin 4 → ℚ := ![1, 4, 100, 100]

/-- Block storage floors `dmin = ![1, 100]`. -/
def sliverFloodplainDmin : Fin 2 → ℚ := ![1, 100]

/-- Exact rational square-root lower bounds `sqrtLo = ![1, 10]`. -/
def sliverFloodplainSqrtLo : Fin 2 → ℚ := ![1, 10]

/-- Symmetric off-block-diagonal low-rank truncation error `E` with entries `±1/4` in the `(0,1)`
block (`‖E_{01}‖_F² = 4 * (1/16) = 1/4 = (1/2)²`). -/
def sliverFloodplainE : Fin 4 → Fin 4 → ℚ :=
  ![![0, 0, 1 / 4, -1 / 4],
    ![0, 0, -1 / 4, 1 / 4],
    ![1 / 4, -1 / 4, 0, 0],
    ![-1 / 4, 1 / 4, 0, 0]]

/-- Block error envelope `ε_{01} = ε_{10} = 1/2`, giving `ε_{01} / √(1 * 100) = 1 / 20 = 0.05`. -/
def sliverFloodplainEps : Fin 2 → Fin 2 → ℚ :=
  ![![0, 1 / 2], ![1 / 2, 0]]

/-- Stiff graph Laplacian `T` on the 4-cell sliver-floodplain mesh (`w = 10^8` across the sliver
edge `(0, 1)` and `w = 10^4` on the bridge `(1, 2)` and floodplain edge `(2, 3)`). -/
noncomputable def sliverFloodplainLaplacian : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(100000000 : ℝ), -100000000, 0, 0;
     -100000000, 100010000, -10000, 0;
     0, -10000, 20000, -10000;
     0, 0, -10000, 10000]

end FloodLeanCompensatedBlrCholesky
