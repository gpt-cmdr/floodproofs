module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.MultirateFluxRegister
public import FloodLeanAlgebraicTnnmgMultirate.Proof.MultirateFluxRegister

/-! Non-vacuity witnesses for `MultirateFluxRegister` (`TM.3`–`TM.4`), including a
computable `Rat` flux-register conservation check discharged via `decide`. -/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister

/-- W.TM3a Non-vacuity witness for `MultirateFluxValid`: 3-cell mesh (2 fine cells `0, 1` with
nonzero skew internal flux `qF = ±1/2`, 1 coarse cell `2`), `m = 4` sub-steps of `dt = 1/4`
(`dT = 1`), and nonzero time-varying interface flux register. -/
theorem multirateFluxValid_witness :
    ∃ (isFine : Fin 3 → Bool) (m : ℕ) (dt dT : ℝ)
      (qF : ℕ → Fin 3 → Fin 3 → ℝ) (qC : Fin 3 → Fin 3 → ℝ),
      MultirateFluxValid isFine m dt dT qF qC ∧
      m = 4 ∧ 0 < dt ∧ dT = 1 ∧ qF 0 0 1 = 1 / 2 := by
  let isFine : Fin 3 → Bool := fun i => decide (i.val < 2)
  let qF : ℕ → Fin 3 → Fin 3 → ℝ := fun _ i j =>
    if i = 0 ∧ j = 1 then 1 / 2 else if i = 1 ∧ j = 0 then -(1 / 2) else 0
  let qC : Fin 3 → Fin 3 → ℝ := fun _ _ => 0
  refine ⟨isFine, 4, 1 / 4, 1, qF, qC, ?_, rfl, by norm_num, rfl, ?_⟩
  · exact
      { hDtNonneg := by norm_num
        hDT := by norm_num
        hSkewF := fun _ _ i _ j _ => by
          dsimp only [qF]
          fin_cases i <;> fin_cases j <;> norm_num
        hSkewC := fun _ _ _ _ => by dsimp only [qC]; ring }
  · dsimp only [qF]; simp

/-- W.TM3b Computable `Rat` flux-register conservation check discharged by `decide` via
`checkMultirateBalanceRat_sound`: 4 fine sub-steps of `dt = 1/4` with time-varying interface
fluxes `[3/2, 5/4, 1, 3/4]` and sources `[1, 1/2, 1/4, 0]` conserve global volume to exact `0`. -/
theorem multirate_balance_rat_witness :
    multirateBalanceDefectRat 4 (1 / 4) 10 25 (1 / 2)
      [1, 1 / 2, 1 / 4, 0] [3 / 2, 5 / 4, 1, 3 / 4] = 0 :=
  checkMultirateBalanceRat_sound
    (by unfold checkMultirateBalanceRat multirateBalanceDefectRat; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num)

/-- W.TM4 Non-vacuity witness for `CoupledBufferValid`: 2-cell coupled 1-ring system
(`cell 0 ∈ Ω_F` area `4`, `cell 1 ∈ ∂Ω_C` area `1`, `C 0 1 = 2`, `m = 2`, `dt = 1`). -/
theorem coupledBufferValid_witness :
    ∃ (A : Finset (Fin 2)) (z : Fin 2 → ℝ) (V : Fin 2 → ℝ → ℝ)
      (m : ℕ) (dt : ℝ) (C : ℕ → Fin 2 → Fin 2 → ℝ) (b : ℕ → Fin 2 → ℝ),
      CoupledBufferValid A z V m dt C b ∧ m = 2 ∧ 0 < dt ∧ 0 < C 0 0 1 := by
  let V : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then 4 * x else x
  let C : ℕ → Fin 2 → Fin 2 → ℝ := fun _ i j => if i = j then 0 else 2
  refine ⟨Finset.univ, fun _ => 0, V, 2, 1, C, fun _ _ => 0, ?_, rfl, by norm_num, ?_⟩
  · exact
      { hDtNonneg := by norm_num
        hVZero := fun i _ => by fin_cases i <;> simp [V]
        hVStrictNeg := fun i _ η hη => by fin_cases i <;> simp [V] <;> linarith
        hVNonnegAbove := fun i _ η hη => by fin_cases i <;> simp [V] <;> linarith
        hCNonneg := fun _ _ i _ j _ => by dsimp only [C]; split_ifs <;> norm_num
        hBNonneg := fun _ _ _ _ => by norm_num }
  · dsimp only [C]
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    norm_num

end FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister
