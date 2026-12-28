module

public import FloodLeanKronLtsNepinGuarantees.Spec.Fork
import Mathlib.Tactic.NormNum

/-!
Strategy: Induct to the fork, then induct on the offset with the absolute clock.
Lemmas: prefix identity and restart identity (proved inline), history counterexample (proved).
first_unjustified_step: correspondence of a stored snapshot with the complete transition state.
Boundary cases in `falsify/controls.py` check exact model inputs only.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

theorem warmup_prefix_fork_equivalence_and_history_necessity :
    (∀ {S H F : Type} (step : S × H → F → S × H) (x y : S × H)
        (f g : ℕ → F) (t : ℕ), ForkData x y f g t →
      (∀ n ≤ t, runFrom step f 0 x n = runFrom step g 0 y n) ∧
      (∀ k, runFrom step g t (runFrom step f 0 x t) k = runFrom step g 0 y (t + k))) ∧
    (let z := runFrom memoryStep forcing 0 (0, 0) 1
     ForkData ((0, 0) : ℝ × ℝ) (0, 0) forcing branchForcing 1 ∧
     forcing 1 ≠ branchForcing 1 ∧ z = (2, 2) ∧ z.2 ≠ 0 ∧
     runFrom memoryStep branchForcing 1 z 1 = runFrom memoryStep branchForcing 0 (0, 0) 2 ∧
     (runFrom memoryStep branchForcing 1 (z.1, 0) 1).1 = 5 ∧
     (runFrom memoryStep branchForcing 0 (0, 0) 2).1 = 7 ∧
     (runFrom memoryStep branchForcing 1 (z.1, 0) 1).1 ≠
       (runFrom memoryStep branchForcing 0 (0, 0) 2).1) := by
  constructor
  · intro S H F step x y f g t h
    have same : ∀ n ≤ t, runFrom step f 0 x n = runFrom step g 0 y n := by
      intro n
      induction n with
      | zero => exact fun _ => h.1
      | succ n ih =>
        intro hn
        rw [runFrom, runFrom, ih (by omega), Nat.zero_add, h.2 n hn]
    refine ⟨same, ?_⟩
    intro k
    induction k with
    | zero => exact same t le_rfl
    | succ k ih =>
      change step (runFrom step g t (runFrom step f 0 x t) k) (g (t + k)) =
        step (runFrom step g 0 y (t + k)) (g (0 + (t + k)))
      rw [ih, Nat.zero_add]
  · dsimp only
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro n hn
      have : n = 0 := by omega
      simp [this, forcing, branchForcing]
    · norm_num [memoryStep, forcing, branchForcing, runFrom]

end FloodLeanKronLtsNepinGuarantees
