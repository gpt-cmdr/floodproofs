module

public import FloodLeanCompensatedBlrCholesky.Proof.CompensatedBLR

/-!
# Witness `CompensatedBlrCholesky` — Non-Vacuity Witnesses (`spec/headline.txt`)

Explicit constructive witnesses inhabiting every hypothesis bundle referenced in
`spec/headline.txt`, audited by `gate/AxiomAudit.lean` (`0 sorry`, standard axioms only).
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-- Non-vacuity witness for `SddMMatrixValid` (`BL.1`): concrete `2 × 2` SDD M-matrix
`!![3, -1; -1, 3]`. -/
theorem sddMMatrixValid_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ), SddMMatrixValid A := by
  refine ⟨!![3, -1; -1, 3], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two]

/-- Non-vacuity witness for `StorageScaledIcValid` (`BL.2`): `2 × 2` system with `d = ![1, 4]`,
stiff Laplacian `w = 100`, symmetric off-diagonal drop `|E_01| = 1/5`, and `δ = 1/10`. -/
theorem storageScaledIcValid_witness :
    ∃ (d : Fin 2 → ℝ) (T E : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ),
      StorageScaledIcValid d T E δ := by
  let d : Fin 2 → ℝ := ![1, 4]
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![100, -100; -100, 100]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 5; 1 / 5, 0]
  refine ⟨d, T, E, 1 / 10, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro i; fin_cases i <;> simp [d]
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [T]
    · intro x
      have hexp : quadForm T x = 100 * (x 0 - x 1) ^ 2 := by
        unfold quadForm
        simp only [T, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
        ring
      rw [hexp]; positivity
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  · intro i; fin_cases i <;> simp [E]
  · intro i
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num [E, d]

/-- Non-vacuity witness for `RatCompensatedBlrValid` (`BL.4-Program`): the derived 4-cell,
2-block sliver-vs-floodplain instance at `δmax = 1 / 20`. -/
theorem ratCompensatedBlrValid_witness :
    ∃ (blk : Fin 4 → Fin 2) (d : Fin 4 → ℚ) (dmin sqrtLo : Fin 2 → ℚ)
      (T : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → ℚ)
      (ε : Fin 2 → Fin 2 → ℚ) (δmax : ℚ),
      RatCompensatedBlrValid blk d dmin sqrtLo T E ε δmax :=
  ⟨sliverFloodplainBlk, sliverFloodplainD, sliverFloodplainDmin, sliverFloodplainSqrtLo,
    sliverFloodplainLaplacian, sliverFloodplainE, sliverFloodplainEps, 1 / 20,
    sliver_floodplain_laplacian_spsd, sliver_floodplain_blr_rat_verified.1⟩

/-- Non-vacuity witness for `CompensatedBlrValid` (`BL.4`): lifted from
`ratCompensatedBlrValid_witness` via `verifyCompensatedBlrRat_sound`. -/
theorem compensatedBlrValid_witness :
    ∃ (blk : Fin 4 → Fin 2) (d : Fin 4 → ℝ) (dmin : Fin 2 → ℝ)
      (T E : Matrix (Fin 4) (Fin 4) ℝ) (ε : Fin 2 → Fin 2 → ℝ) (δmax : ℝ),
      CompensatedBlrValid blk d dmin T E ε δmax := by
  obtain ⟨blk, d, dmin, sqrtLo, T, E, ε, δmax, hrat⟩ := ratCompensatedBlrValid_witness
  exact ⟨blk, liftVec d, liftVec dmin, T, liftMat E, fun I J => (ε I J : ℝ), (δmax : ℝ),
    (verifyCompensatedBlrRat_sound blk d dmin sqrtLo T E ε δmax hrat).1⟩

/-- Non-vacuity witness for `CompensatedBlrShiftValid` (`BL.3`): extracted directly from
`compensatedBlrValid_witness`. -/
theorem compensatedBlrShiftValid_witness :
    ∃ (blk : Fin 4 → Fin 2) (dmin : Fin 2 → ℝ)
      (E : Matrix (Fin 4) (Fin 4) ℝ) (ε : Fin 2 → Fin 2 → ℝ),
      CompensatedBlrShiftValid blk dmin E ε := by
  obtain ⟨blk, _, dmin, _, E, ε, _, hvalid⟩ := compensatedBlrValid_witness
  exact ⟨blk, dmin, E, ε, hvalid.1, hvalid.2.2.2.1⟩

/-- Non-vacuity witness for `BlockLoewnerSchurValid` (`BL.5`): `1 × 1` / `1 × 1` block SPD
system with a strictly positive PSD compensation shift `Δ = diag(1, 1)`. -/
theorem blockLoewnerSchurValid_witness :
    ∃ (A11 : Matrix (Fin 1) (Fin 1) ℝ) (A12 : Matrix (Fin 1) (Fin 1) ℝ)
      (A22 : Matrix (Fin 1) (Fin 1) ℝ)
      (A11' : Matrix (Fin 1) (Fin 1) ℝ) (A12' : Matrix (Fin 1) (Fin 1) ℝ)
      (A22' : Matrix (Fin 1) (Fin 1) ℝ),
      BlockLoewnerSchurValid A11 A12 A22 A11' A12' A22' := by
  let A11 : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let A12 : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let A22 : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let A11' : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  let A12' : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let A22' : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  refine ⟨A11, A12, A22, A11', A12', A22', ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; rfl
    · intro x hx
      obtain ⟨i, hi⟩ := hx
      fin_cases i
      have hq : quadForm A11 x = 2 * (x 0) ^ 2 := by
        unfold quadForm A11; simp [sq]; ring
      rw [hq]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hi)
  · ext i j; fin_cases i; fin_cases j; rfl
  · ext i j; fin_cases i; fin_cases j; rfl
  · ext i j; fin_cases i; fin_cases j; rfl
  · intro z
    have hz : z = Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) := by
      ext x; cases x <;> rfl
    rw [hz, quadForm_blockMat_elim, quadForm_blockMat_elim]
    unfold quadForm dotProduct Matrix.mulVec A11 A12 A22 A11' A12' A22'
    simp only [Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.empty_val']
    nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr 0))]

end

end FloodLeanCompensatedBlrCholesky
