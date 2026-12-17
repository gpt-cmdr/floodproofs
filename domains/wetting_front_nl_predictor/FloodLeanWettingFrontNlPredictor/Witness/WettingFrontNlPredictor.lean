module

public import FloodLeanWettingFrontNlPredictor.Spec.WettingFrontNlPredictor
public import FloodLeanWettingFrontNlPredictor.Proof.Common
public import FloodLeanWettingFrontNlPredictor.Proof.WettingFrontNlPredictor

/-! Non-vacuity witnesses for every hypothesis bundle in `domains/wetting_front_nl_predictor`:
- `zeroSupportValid_witness`: 2-cell system with a single interior basis mode vanishing on dry cell `0`.
- `pointImplicitValid_witness`: dry-plateau subgrid storage `V(z) = 50 * max 0 z` with `T_ii = 100000`.
- `ratPwlPhiValid_witness`: 2-bracket `10x` subgrid micro-notch `RatPwlTable` with `T_ii = 100000`.
- `nlJacobiSystemValid_witness`: embedded `Fo = 2,000` 2-cell breakline sliver network.
- `dryCellWettingValid_witness`: dry sliver cell `0` adjacent to wet channel cell `1` (`z = 2`).
- `risingLimbSubsolutionValid_witness`: coupled 2-cell rising-limb sub-solution `z0 = (0, 0) ≤ zStar = (2, 2)`.
- `frontAspinValid_witness`: 1-cell front cluster `S = {0}` coupled to fixed wet exterior `{1}`.
- `ratWfpValid_witness` & `ratWfpWettingValid_witness`: concrete `Fo = 2,000` multi-knot notch
  sliver network discharged via `sliver_fo2000_rat_verified`. -/

@[expose] public section

open Finset

namespace FloodLeanWettingFrontNlPredictor

noncomputable section

/-- W.WF1b Non-vacuity witness for `ZeroSupportValid`: 1-mode basis vanishing on dry cell `0`
while non-zero on wet cell `1`. -/
theorem zeroSupportValid_witness :
    ∃ (U : Fin 1 → Fin 2 → ℝ) (i₀ : Fin 2),
      ZeroSupportValid U i₀ ∧ U 0 1 ≠ 0 := by
  let U : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 0 else 1
  refine ⟨U, 0, ⟨fun _ => ?_⟩, ?_⟩
  · simp [U]
  · simp [U]

/-- W.WF2a Non-vacuity witness for `PointImplicitValid`: dry-plateau storage `50 * max 0 z`
paired with `T_ii = 100000 > 0`. -/
theorem pointImplicitValid_witness :
    ∃ (V : ℝ → ℝ) (Tii : ℝ),
      PointImplicitValid V Tii ∧ Tii = 100000 := by
  let V : ℝ → ℝ := fun z => 50 * max 0 z
  refine ⟨V, 100000, ?_, rfl⟩
  refine
    { hMono := fun x y hxy => mul_le_mul_of_nonneg_left (max_le_max le_rfl hxy) (by norm_num)
      hCont := continuous_const.mul (continuous_const.max continuous_id)
      hTNonneg := by norm_num
      hStrictOrPos := Or.inl (by norm_num) }

/-- W.WF2b Non-vacuity witness for `RatPwlPhiValid`: 2-bracket `10x` subgrid micro-notch
`RatPwlTable` (`[(1, 50)]`, `topArea = 500`) with `T_ii = 100000`. -/
theorem ratPwlPhiValid_witness :
    ∃ (tab : RatPwlTable) (Tii : Rat),
      RatPwlPhiValid tab Tii ∧ Tii = 100000 := by
  let tab : RatPwlTable := { z0 := 0, segments := [(1, 50)], topArea := 500 }
  refine ⟨tab, 100000, ⟨?_, by norm_num⟩, rfl⟩
  simp only [tab, ratPwlValid, ratPwlSegsValid_cons, ratPwlSegsValid_nil, Bool.and_eq_true,
    decide_eq_true_eq]
  norm_num

/-- W.WF2c / W.WF3a Non-vacuity witness for `NlJacobiSystemValid` from `mkSliverFront2 50 100000 2`. -/
theorem nlJacobiSystemValid_witness :
    ∃ (V : Fin 2 → ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ),
      NlJacobiSystemValid V w := by
  let inst := mkSliverFront2 50 100000 2
  have hPass : verifyRatWfpInstance inst = true := sliver_fo2000_rat_verified.1
  exact ⟨realTables inst, realWeights inst, (ratNlJacobiStep_sound inst ⟨hPass⟩).1⟩

/-- W.WF4 Non-vacuity witness for `DryCellWettingValid`: dry sliver cell `0` (`zmin = 0`)
adjacent to wet neighbor cell `1` (`z = 2`, `w = 100000`). -/
theorem dryCellWettingValid_witness :
    ∃ (V : Fin 2 → ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) (zmin z S : Fin 2 → ℝ) (i : Fin 2),
      DryCellWettingValid V w zmin z S i := by
  let inst := mkSliverFront2 50 100000 2
  have hSys := (ratNlJacobiStep_sound inst ⟨sliver_fo2000_rat_verified.1⟩).1
  refine ⟨realTables inst, realWeights inst, (fun _ => 0), realStage inst, realSource inst, 0, ?_⟩
  refine
    { hSys := hSys
      hDryAt := by unfold realStage inst mkSliverFront2; simp
      hSourceNonneg := by unfold realSource inst mkSliverFront2; norm_num
      hSillActive := fun j _ _ => by
        unfold realStage inst mkSliverFront2
        fin_cases j <;> norm_num
      hWetNbr := ⟨1, by decide, by unfold realWeights inst mkSliverFront2; norm_num,
        by unfold realStage inst mkSliverFront2; norm_num⟩ }

/-- W.WF5a Non-vacuity witness for `RisingLimbSubsolutionValid`: coupled 2-cell linear-storage
system (`V_i(z) = z`, `w = 1`, `b = (2, 2)`) with rising-limb sub-solution `z0 = (0, 0) ≤ zStar = (2, 2)`. -/
theorem risingLimbSubsolutionValid_witness :
    ∃ (V : Fin 2 → ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ) (b z0 zStar : Fin 2 → ℝ),
      RisingLimbSubsolutionValid V w b z0 zStar ∧ z0 0 < zStar 0 := by
  let V : Fin 2 → ℝ → ℝ := fun _ x => x
  let w : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  let b : Fin 2 → ℝ := fun _ => 2
  let z0 : Fin 2 → ℝ := fun _ => 0
  let zStar : Fin 2 → ℝ := fun _ => 2
  have hDiag : ∀ i : Fin 2, diagCond w i = 1 := by
    intro i
    unfold diagCond
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    fin_cases i <;> norm_num [w]
  have hSys : NlJacobiSystemValid V w := by
    refine ⟨fun i j => by dsimp only [w]; split_ifs <;> norm_num, fun i => ?_⟩
    rw [hDiag i]
    exact ⟨fun _ _ hxy => hxy, continuous_id, by norm_num, Or.inl (by norm_num)⟩
  refine ⟨V, w, b, z0, zStar, ?_, by norm_num [z0, zStar]⟩
  refine
    { hSys := hSys
      hRoot := fun i => by
        unfold casulliResidual pointImplicitPhi offDiagFlux
        rw [hDiag i, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
        fin_cases i <;> norm_num [V, w, b, zStar]
      hSub := fun _ => by norm_num [z0, zStar]
      hSubSol := fun i => by
        unfold casulliResidual pointImplicitPhi offDiagFlux
        rw [hDiag i, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
        fin_cases i <;> norm_num [V, w, b, z0] }

/-- W.WF5b Non-vacuity witness for `FrontAspinValid`: front cluster `S = {0}` coupled to fixed
exterior cell `1` (`w 0 1 = 1 > 0`) on a coupled 2-cell rising-limb system. -/
theorem frontAspinValid_witness :
    ∃ (S : Finset (Fin 2)) (V : Fin 2 → ℝ → ℝ) (w : Fin 2 → Fin 2 → ℝ)
      (b z0 zStar : Fin 2 → ℝ),
      FrontAspinValid S V w b z0 zStar ∧ (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∉ S := by
  let V' : Fin 2 → ℝ → ℝ := fun _ x => x
  let w' : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  let b' : Fin 2 → ℝ := fun _ => 2
  let z0' : Fin 2 → ℝ := fun _ => 0
  let zStar' : Fin 2 → ℝ := fun _ => 2
  have hDiag : ∀ i : Fin 2, diagCond w' i = 1 := by
    intro i
    unfold diagCond
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    fin_cases i <;> norm_num [w']
  have hSys : NlJacobiSystemValid V' w' := by
    refine ⟨fun i j => by dsimp only [w']; split_ifs <;> norm_num, fun i => ?_⟩
    rw [hDiag i]
    exact ⟨fun _ _ hxy => hxy, continuous_id, by norm_num, Or.inl (by norm_num)⟩
  have hRise' : RisingLimbSubsolutionValid V' w' b' z0' zStar' :=
    { hSys := hSys
      hRoot := fun i => by
        unfold casulliResidual pointImplicitPhi offDiagFlux
        rw [hDiag i, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
        fin_cases i <;> norm_num [V', w', b', zStar']
      hSub := fun _ => by norm_num [z0', zStar']
      hSubSol := fun i => by
        unfold casulliResidual pointImplicitPhi offDiagFlux
        rw [hDiag i, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
        fin_cases i <;> norm_num [V', w', b', z0'] }
  let S : Finset (Fin 2) := {0}
  refine ⟨S, V', w', b', z0', zStar', ⟨hRise', fun _ _ => Or.inl strictMono_id⟩, by simp [S],
    by simp [S]⟩

/-- W.WF6a Non-vacuity witness for `RatWfpValid` via `sliver_fo2000_rat_verified` on the 3-cell
multi-knot subgrid notch sliver network `mkNotchSliverFront3`. -/
theorem ratWfpValid_witness :
    ∃ inst : RatWfpInstance 3, RatWfpValid inst :=
  ⟨mkNotchSliverFront3, ⟨sliver_fo2000_rat_verified.2.2.2.2.2.1⟩⟩

/-- W.WF6b Non-vacuity witness for `RatWfpWettingValid` via `sliver_fo2000_rat_verified` on
dry sliver cell `0` of `mkNotchSliverFront3`. -/
theorem ratWfpWettingValid_witness :
    ∃ (inst : RatWfpInstance 3) (i : Fin 3), RatWfpWettingValid inst i :=
  ⟨mkNotchSliverFront3, 0, ⟨sliver_fo2000_rat_verified.2.2.2.2.2.2.1⟩⟩

end

end FloodLeanWettingFrontNlPredictor
