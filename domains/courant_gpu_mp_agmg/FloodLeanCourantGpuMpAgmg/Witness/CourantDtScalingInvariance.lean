module

public import FloodLeanCourantGpuMpAgmg.Spec.CourantDtScalingInvariance
public import FloodLeanCourantGpuMpAgmg.Proof.CourantDtScalingInvariance

/-! Non-vacuity witnesses and counterexamples for `CourantDtScalingInvariance`:
- `casulliValid_witness`: concrete 2-cell channel/overbank witness (`D = (1, 100)`, `C_01 = 5`).
- `notay_full_mu_not_dt_invariant`: machine-checked refutation showing that storage-coupled
  Notay `μ(dt)` strictly changes under Courant doubling (`dt = 15 → 30`).
- `unguarded_warmStart_c8_counterexample`: `C8` step-doubling counterexample where an unguarded
  scalar warm-start `x0 = 2 * Δη_prev` (`Δη_prev = 1`, `α = 2`) inflates `‖r‖₂²` from `1` to `9`,
  while `guardedWarmStart` resets to `0`.
- `euclidean_guard_does_not_bound_energy_norm`: counterexample (`A = diag(1, 100)`, `b = (0, 10)`,
  `x0 = (-5, 0.1)`) where Euclidean `‖r‖₂²` drops (`100 → 25`) while `A`-energy error² rises (`1 → 25`). -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance

private def wD : Fin 2 → ℝ := fun i => if i = 0 then 1 else 100

private def wC : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 5

private lemma wValid : CasulliValid wD wC 1 15 :=
  { hDPos := fun i => by unfold wD; split_ifs <;> norm_num
    hCSymm := fun i j => by
      unfold wC
      by_cases h : i = j
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    hCNonneg := fun i j => by unfold wC; split_ifs <;> norm_num
    hThetaPos := by norm_num
    hDtPos := by norm_num }

/-- W.DT1 Non-vacuity witness for `CasulliValid` (`D = (1, 100)`, `C_01 = 5`, `θ = 1`, `dt = 15`). -/
theorem casulliValid_witness :
    ∃ (D : Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ) (θ dt α : ℝ),
      CasulliValid D C θ dt ∧ 0 < α ∧ 0 < C 0 1 ∧
      storageFreeOffDiagRatio (casulliMat D C θ (α * dt)) 0 1 =
        storageFreeOffDiagRatio (casulliMat D C θ dt) 0 1 := by
  have hC01 : (0 : ℝ) < wC 0 1 := by
    unfold wC
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  refine ⟨wD, wC, 1, 15, 2, wValid, by norm_num, hC01, ?_⟩
  exact casulliMat_storage_free_ratio_dt_invariant wD wC 1 15 2 (by norm_num)
    (by decide : (0 : Fin 2) ≠ 1)

/-- W.DT2 Machine-checked refutation: storage-coupled Notay `notayFullMu` (matching the coarse-grid solver)
is NOT `dt`-invariant under Courant doubling (`dt = 15 → 30` on `D = (1, 100), C_01 = 5, θ = 1`). -/
theorem notay_full_mu_not_dt_invariant :
    ∃ (D : Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ) (θ dt α : ℝ),
      CasulliValid D C θ dt ∧ 0 < α ∧
      notayFullMu (casulliMat D C θ (α * dt)) 0 1 ≠
        notayFullMu (casulliMat D C θ dt) 0 1 := by
  refine ⟨wD, wC, 1, 15, 2, wValid, by norm_num, ?_⟩
  unfold notayFullMu offDiagSum casulliMat wD wC
  have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [h01, h10, Finset.sum_singleton, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- W.DT3 Control `C8` step-doubling counterexample: unguarded `dt`-scaled scalar warm-start
`x0 = α * Δη_prev = 2 * 1 = 2` on `A = [[1]]`, `b = [-1]` inflates `‖r‖₂²` from `1` to `9`,
whereas `guardedWarmStart` rejects `x0` and keeps `‖r‖₂² = 1 ≤ 1`. -/
theorem unguarded_warmStart_c8_counterexample :
    ∃ (A : Fin 1 → Fin 1 → ℝ) (b x0 : Fin 1 → ℝ),
      normSq b < normSq (residual A b x0) ∧
      normSq (residual A b (guardedWarmStart A b x0)) ≤ normSq b := by
  let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let b : Fin 1 → ℝ := fun _ => -1
  let x0 : Fin 1 → ℝ := fun _ => 2 * 1
  refine ⟨A, b, x0, ?_, guardedWarmStart_residual_nonworsening A b x0⟩
  unfold normSq dot residual matVec
  simp [A, b, x0]
  norm_num

/-- W.DT4 Counterexample (from cross-family referee `M4`): the Euclidean residual guard can accept
a warm-start `x0 = (-5, 1/10)` on `A = diag(1, 100)`, `b = (0, 10)` (`‖r‖₂²`: `100 → 25`) even
though the `A`-energy error² rises (`1 → 25`). -/
theorem euclidean_guard_does_not_bound_energy_norm :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (b x0 xStar : Fin 2 → ℝ),
      (∀ i, matVec A xStar i = b i) ∧
      normSq (residual A b x0) < normSq b ∧
      (∑ i, ∑ j, (0 - xStar i) * A i j * (0 - xStar j)) <
        (∑ i, ∑ j, (x0 i - xStar i) * A i j * (x0 j - xStar j)) := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (if i = 0 then 1 else 100) else 0
  let b : Fin 2 → ℝ := fun i => if i = 0 then 0 else 10
  let x0 : Fin 2 → ℝ := fun i => if i = 0 then -5 else 1 / 10
  let xStar : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1 / 10
  refine ⟨A, b, x0, xStar, ?_, ?_, ?_⟩
  · intro i
    unfold matVec
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [A, b, xStar]
    norm_num
  · unfold normSq dot residual matVec
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A, b, x0]
    norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A, x0, xStar]
    norm_num

end FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance
