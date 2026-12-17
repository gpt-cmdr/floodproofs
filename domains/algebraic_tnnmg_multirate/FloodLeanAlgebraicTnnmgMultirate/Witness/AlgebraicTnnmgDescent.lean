module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.AlgebraicTnnmgDescent
public import FloodLeanAlgebraicTnnmgMultirate.Proof.AlgebraicTnnmgDescent

/-! Non-vacuity witnesses for `AlgebraicTnnmgDescent` (`TM.1`–`TM.2`).
Constructed cleanly by formula (no giant pasted tables). -/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent

private def wPsi : Fin 2 → ℝ → ℝ := fun i x =>
  if i = 0 then (1 / 2 : ℝ) * x ^ 2 else (5 : ℝ) * x ^ 2

private def wVol : Fin 2 → ℝ → ℝ := fun i x =>
  if i = 0 then x else (10 : ℝ) * x

private def wCond : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then 0 else 2

private lemma wStrictConvex : CasulliStrictConvex wPsi wVol wCond :=
  { hValid :=
      { hCSymm := fun i j => by
          unfold wCond
          by_cases h : i = j
          · subst h; rfl
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        hCNonneg := fun i j => by unfold wCond; split_ifs <;> norm_num
        hSubgrad := fun i x y => by
          unfold wPsi wVol
          split_ifs <;> nlinarith [sq_nonneg (y - x)] }
    hStrict := fun i x y hxy => by
      unfold wPsi wVol
      have hpos : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hxy))
      split_ifs <;> nlinarith }

/-- W.TM1 Non-vacuity witness for `CasulliEnergyValid` (2-cell channel/floodplain mesh with
`D = (1, 10)`, `C_01 = 2`, non-degenerate coupling `0 < C 0 1`). -/
theorem casulliEnergyValid_witness :
    ∃ (Ψ V : Fin 2 → ℝ → ℝ) (C : Fin 2 → Fin 2 → ℝ),
      CasulliEnergyValid Ψ V C ∧ 0 < C 0 1 := by
  refine ⟨wPsi, wVol, wCond, wStrictConvex.hValid, ?_⟩
  unfold wCond
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

/-- W.TM2a Non-vacuity witness for `CasulliStrictConvex` (strictly convex subgrid potentials
with positive conductance coupling `C 0 1 = 2`). -/
theorem casulliStrictConvex_witness :
    ∃ (Ψ V : Fin 2 → ℝ → ℝ) (C : Fin 2 → Fin 2 → ℝ),
      CasulliStrictConvex Ψ V C ∧ 0 < C 0 1 := by
  refine ⟨wPsi, wVol, wCond, wStrictConvex, ?_⟩
  unfold wCond
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

/-- W.TM2b Non-vacuity witness for `ProperColoring` (exact 2-coloring of the coupled 2-cell
mesh `C 0 1 = 2 > 0`). -/
theorem properColoring_witness :
    ∃ (C : Fin 2 → Fin 2 → ℝ) (col : Fin 2 → Fin 2),
      ProperColoring C 2 col ∧ 0 < C 0 1 ∧ col 0 ≠ col 1 := by
  refine ⟨wCond, id, ⟨fun i j hij _ => hij⟩, ?_, by decide⟩
  unfold wCond
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

end FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent
