module

public import FloodLeanCompensatedBlrCholesky.Spec.CompensatedBlrCholesky

/-!
# Challenge `CompensatedBlrCholesky` — Frozen L1 Statements (`BL.1`–`BL.6`)

Frozen theorem statements for `domains/compensated_blr_cholesky`, checked against `Solution.lean`
by `lake comparator --paranoid`. Trusted; provers never edit this file.
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-- `BL.1`: Meijerink–van der Vorst breakdown-free arbitrary tile-drop in M-matrix Cholesky.
Every exact and incomplete Cholesky pivot remains strictly positive, and dropping non-positive
off-diagonal entries monotonically increases (or preserves) every pivot. -/
theorem meijerink_tile_drop_m_matrix
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → Fin n → Bool)
    (hM : SddMMatrixValid A) :
    ∀ k : Fin n,
      0 < exactCholPivot A k ∧
      0 < incompleteCholPivot A P k ∧
      exactCholPivot A k ≤ incompleteCholPivot A P k := sorry

/-- `BL.2`: Storage-scaled `κ(T)`-independent spectral bound for tile-drop `IC(τ)`. -/
theorem storage_scaled_ic_spectral_bound
    {n : ℕ} (d : Fin n → ℝ) (T E : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (h : StorageScaledIcValid d T E δ) :
    IsSymPosDef (diagMat d + T) ∧
    IsSymPosDef (diagMat d + T + E) ∧
    (∀ x : Fin n → ℝ,
      (1 - δ) * quadForm (diagMat d + T) x ≤ quadForm (diagMat d + T + E) x ∧
      quadForm (diagMat d + T + E) x ≤ (1 + δ) * quadForm (diagMat d + T) x) ∧
    (∀ x y : Fin n → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighQuot (diagMat d + T + E) (diagMat d + T) x /
        rayleighQuot (diagMat d + T + E) (diagMat d + T) y ≤ (1 + δ) / (1 - δ)) := sorry

/-- `BL.3`: Unconditional PSD perturbation under storage-scaled BLR block-diagonal compensation
(`E + Δ ⪰ 0` and `E + Δ ⪯ 2 Δ` for ALL non-negative block error bounds `ε`). -/
theorem compensated_blr_psd_shift
    {n p : ℕ} (blk : Fin n → Fin p) (dmin : Fin p → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ)
    (h : CompensatedBlrShiftValid blk dmin E ε) :
    ∀ x : Fin n → ℝ,
      |quadForm E x| ≤ compensatedShiftQuad blk dmin ε x ∧
      0 ≤ quadForm E x + compensatedShiftQuad blk dmin ε x ∧
      quadForm E x + compensatedShiftQuad blk dmin ε x ≤ 2 * compensatedShiftQuad blk dmin ε x := sorry

/-- `BL.4`: `κ(T)`-independent spectral condition bound `1 + 2 δmax` for `SS-CBLR` holding for
ALL `δmax ≥ 0` (including `δmax ≥ 1`!), completely independent of `κ(T)`. -/
theorem compensated_blr_kappa_free_condition
    {n p : ℕ} (blk : Fin n → Fin p) (d : Fin n → ℝ) (dmin : Fin p → ℝ)
    (T E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ) (δmax : ℝ)
    (h : CompensatedBlrValid blk d dmin T E ε δmax) :
    (∀ x : Fin n → ℝ,
      quadForm (diagMat d + T) x ≤
        quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ∧
      quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ≤
        (1 + 2 * δmax) * quadForm (diagMat d + T) x) ∧
    (∀ x y : Fin n → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      ((quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x) /
          quadForm (diagMat d + T) x) /
        ((quadForm (diagMat d + T + E) y + compensatedShiftQuad blk dmin ε y) /
          quadForm (diagMat d + T) y) ≤ 1 + 2 * δmax) ∧
    (δmax = 1 / 20 → 1 + 2 * δmax = 11 / 10) ∧
    (δmax = 1 / 4 → 1 + 2 * δmax = 3 / 2) := sorry

/-- `BL.5`: Loewner Schur-complement monotonicity guaranteeing inductive pivot survival across
the elimination tree under any PSD-preserving perturbation `A ⪯ A'`. -/
theorem schur_monotonicity_under_psd_shift
    {m k : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ)
    (A22 : Matrix (Fin k) (Fin k) ℝ)
    (A11' : Matrix (Fin m) (Fin m) ℝ) (A12' : Matrix (Fin m) (Fin k) ℝ)
    (A22' : Matrix (Fin k) (Fin k) ℝ)
    (h : BlockLoewnerSchurValid A11 A12 A22 A11' A12' A22') :
    IsSymPosDef A11' ∧
    (∀ y : Fin k → ℝ,
      quadForm (schurComp A11 A12 A22) y ≤ quadForm (schurComp A11' A12' A22') y) ∧
    (IsSymPosDef (blockMat A11 A12 A22) →
      IsSymPosDef (schurComp A11 A12 A22) ∧ IsSymPosDef (schurComp A11' A12' A22')) := sorry

/-- `BL.6`: Concrete `2 × 2` rational counterexample refuting `A_ii`-scaled (non-storage-scaled)
BLR/IC truncation at `τ = 1 / 10000` (`d1 = d2 = 1`, `w = 10^8` loses SPD immediately). -/
theorem counterexample_diagonal_scaled_drop_fails :
    ∃ (d1 d2 w τ : ℝ), 0 < d1 ∧ 0 < d2 ∧ 0 < w ∧ τ = (1 : ℝ) / 10000 ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := !![d1 + w, -w; -w, d2 + w]
      let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ * (d1 + w); τ * (d1 + w), 0]
      IsSymPosDef A ∧
      (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ τ * A i i) ∧
      (∃ x : Fin 2 → ℝ, quadForm (A - E) x < 0) := sorry

/-- `BL.6b`: Parametric counterexample proving that NO positive `A_ii`-scaled threshold `τ > 0`
protects SPD on stiff coupled cells (`w > 1 / τ` breaks positive definiteness). -/
theorem counterexample_diagonal_scaled_drop_all_tau :
    ∀ τ : ℝ, 0 < τ →
      ∃ (d1 d2 w : ℝ), 0 < d1 ∧ 0 < d2 ∧ 0 < w ∧
        let A : Matrix (Fin 2) (Fin 2) ℝ := !![d1 + w, -w; -w, d2 + w]
        let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ * (d1 + w); τ * (d1 + w), 0]
        IsSymPosDef A ∧
        (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ τ * A i i) ∧
        (∃ x : Fin 2 → ℝ, quadForm (A - E) x < 0) := sorry

/-- `BL.4-Program`: Soundness of the computable `Rat` `SS-CBLR` certificate checker
`verifyCompensatedBlrRat` transferring an accepted rational block-Frobenius & budget certificate
directly to the `BL.3`–`BL.4` spectral condition bound `1 + 2 δmax`. -/
theorem verifyCompensatedBlrRat_sound
    {n p : ℕ} (blk : Fin n → Fin p)
    (d : Fin n → ℚ) (dmin : Fin p → ℚ) (sqrtLo : Fin p → ℚ)
    (T : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin n → Fin n → ℚ) (ε : Fin p → Fin p → ℚ) (δmax : ℚ)
    (h : RatCompensatedBlrValid blk d dmin sqrtLo T E ε δmax) :
    CompensatedBlrValid blk (liftVec d) (liftVec dmin) T (liftMat E) (fun I J => (ε I J : ℝ)) (δmax : ℝ) ∧
    (∀ x : Fin n → ℝ,
      quadForm (diagMat (liftVec d) + T) x ≤
        quadForm (diagMat (liftVec d) + T + liftMat E) x +
          compensatedShiftQuad blk (liftVec dmin) (fun I J => (ε I J : ℝ)) x ∧
      quadForm (diagMat (liftVec d) + T + liftMat E) x +
          compensatedShiftQuad blk (liftVec dmin) (fun I J => (ε I J : ℝ)) x ≤
        (1 + 2 * (δmax : ℝ)) * quadForm (diagMat (liftVec d) + T) x) := sorry

/-- `BL.4-Derive`: Exact computable `Rat` verification on the derived 4-cell, 2-block
sliver-vs-floodplain instance (`100×` storage contrast, `w_sliver = 10^8`): accepts at
`δmax = 1 / 20`, rejects at `δmax = 1 / 25`, and certifies `A ⪯ A + E + Δ ⪯ (11 / 10) A`. -/
theorem sliver_floodplain_blr_rat_verified :
    verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 20) = true ∧
    verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 25) = false ∧
    ∀ x : Fin 4 → ℝ,
      quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian) x ≤
        quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian +
          liftMat sliverFloodplainE) x +
          compensatedShiftQuad sliverFloodplainBlk (liftVec sliverFloodplainDmin)
            (fun I J => (sliverFloodplainEps I J : ℝ)) x ∧
      quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian +
          liftMat sliverFloodplainE) x +
          compensatedShiftQuad sliverFloodplainBlk (liftVec sliverFloodplainDmin)
            (fun I J => (sliverFloodplainEps I J : ℝ)) x ≤
        ((11 : ℝ) / 10) *
          quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian) x := sorry

end

end FloodLeanCompensatedBlrCholesky
