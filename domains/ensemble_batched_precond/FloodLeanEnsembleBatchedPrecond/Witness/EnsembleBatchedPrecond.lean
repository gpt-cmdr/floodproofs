module

public import FloodLeanEnsembleBatchedPrecond.Spec.EnsembleBatchedPrecond
public import FloodLeanEnsembleBatchedPrecond.Proof.Common
public import FloodLeanEnsembleBatchedPrecond.Proof.EnsembleBatchedPrecond

/-! Non-vacuity witnesses for every hypothesis bundle in `domains/ensemble_batched_precond`:
- `ensembleBoxValid_witness`: inhabits `EnsembleBoxValid` on the derived 4-cell, 4-storm coupled
  return-period watershed (`mkReturnPeriodEnsemble`, `R = 100`).
- `positiveRangeValid_witness`: inhabits `PositiveRangeValid` on `[1, 100]`.
- `monotoneEndpointsValid_witness`: inhabits `MonotoneEndpointsValid` on the 10-yr and 500-yr
  endpoints of `mkReturnPeriodEnsemble` (`R = 100`).
- `sharedHierarchyValid_witness`: inhabits `SharedHierarchyValid` with a surjective 4-to-2 Boolean
  aggregation pairing `{0, 1}` (channel-bench) and `{2, 3}` (floodplain) across all 4 storms.
- `logClusterValid_witness`: inhabits `LogClusterValid` with `G = 2` clusters and `R = 100`.
- `ratEnsembleCertValid_witness`: inhabits `RatEnsembleCertValid` via `norm_num` evaluation on
  `mkReturnPeriodEnsemble`. -/

@[expose] public section

open Finset

namespace FloodLeanEnsembleBatchedPrecond

noncomputable section

/-- W.EN1 Non-vacuity witness for `EnsembleBoxValid` derived directly from the 4-cell, 4-storm
coupled return-period watershed (`mkReturnPeriodEnsemble`, `R = 100`). -/
theorem ensembleBoxValid_witness :
    ∃ (d : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → Fin 4 → Fin 4 → ℝ)
      (dLo dHi : Fin 4 → ℝ) (wLo wHi : Fin 4 → Fin 4 → ℝ) (R : ℝ),
      EnsembleBoxValid d w dLo dHi wLo wHi R ∧ R = 100 := by
  let inst := mkReturnPeriodEnsemble
  have hSound := verifyEnsembleCert_sound inst 10 100 ⟨returnPeriod4_checker_verified⟩
  have h100 : ((100 : Rat) : ℝ) = (100 : ℝ) := by norm_num
  refine ⟨realD inst, realW inst, realDLo inst, realDHi inst, realWLo inst, realWHi inst,
    (100 : ℝ), ?_, rfl⟩
  have hBox := hSound.1
  rwa [h100] at hBox

/-- W.EN2a Non-vacuity witness for `PositiveRangeValid` on `[1, 100]`. -/
theorem positiveRangeValid_witness :
    ∃ (aLo aHi : ℝ), PositiveRangeValid aLo aHi ∧ aLo = 1 ∧ aHi = 100 :=
  ⟨1, 100, ⟨by norm_num, by norm_num⟩, rfl, rfl⟩

/-- W.EN2b Non-vacuity witness for `MonotoneEndpointsValid` on the 10-yr and 500-yr endpoints of
`mkReturnPeriodEnsemble` (`R = 100`). -/
theorem monotoneEndpointsValid_witness :
    ∃ (dLo dHi : Fin 4 → ℝ) (wLo wHi : Fin 4 → Fin 4 → ℝ) (R : ℝ),
      MonotoneEndpointsValid dLo dHi wLo wHi R ∧ R = 100 := by
  obtain ⟨_, _, dLo, dHi, wLo, wHi, R, hBox, hR⟩ := ensembleBoxValid_witness
  exact ⟨dLo, dHi, wLo, wHi, R,
    { hRGeOne := hBox.hRGeOne
      hDLoPos := hBox.hDLoPos
      hDLe := hBox.hDLoLeHi
      hDRatio := hBox.hDRatio
      hWLoNonneg := hBox.hWLoNonneg
      hWLoSymm := hBox.hWLoSymm
      hWHiSymm := hBox.hWHiSymm
      hWLe := hBox.hWLoLeHi
      hWRatio := hBox.hWRatio }, hR⟩

/-- W.EN4 Non-vacuity witness for `SharedHierarchyValid`: surjective 4-to-2 Boolean aggregation
grouping `{0, 1}` (channel + inner bench) and `{2, 3}` (mid + outer floodplain) across all 4
return-period storms of `mkReturnPeriodEnsemble`. -/
theorem sharedHierarchyValid_witness :
    ∃ (agg : Fin 4 → Fin 2) (d : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → Fin 4 → Fin 4 → ℝ),
      SharedHierarchyValid agg d w := by
  obtain ⟨d, w, dLo, _, wLo, _, _, hBox, _⟩ := ensembleBoxValid_witness
  let agg : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1
  refine ⟨agg, d, w, ?_⟩
  refine
    { hSurj := fun I => by
        fin_cases I
        · exact ⟨0, by simp [agg]⟩
        · exact ⟨2, by simp [agg]⟩
      hDPos := fun b i => lt_of_lt_of_le (hBox.hDLoPos i) (hBox.hDBnd b i).1
      hWNonneg := fun b i j => le_trans (hBox.hWLoNonneg i j) (hBox.hWBnd b i j).1
      hWSymm := hBox.hWSymm }

/-- W.EN6a Non-vacuity witness for `LogClusterValid` (`G = 2` clusters over dynamic range `R = 100`,
collapsing `√R = 10` down to `100^(1/4) ≈ 3.162`). -/
theorem logClusterValid_witness :
    ∃ (G : ℕ) (R : ℝ), LogClusterValid G R ∧ G = 2 ∧ R = 100 :=
  ⟨2, 100, ⟨by norm_num, by norm_num⟩, rfl, rfl⟩

/-- W.EN6b Non-vacuity witness for `RatEnsembleCertValid` via `returnPeriod4_checker_verified`. -/
theorem ratEnsembleCertValid_witness :
    ∃ (inst : RatEnsembleInstance 4 4) (sBound R : Rat),
      RatEnsembleCertValid inst sBound R ∧ sBound = 10 ∧ R = 100 :=
  ⟨mkReturnPeriodEnsemble, 10, 100, ⟨returnPeriod4_checker_verified⟩, rfl, rfl⟩

end

end FloodLeanEnsembleBatchedPrecond
