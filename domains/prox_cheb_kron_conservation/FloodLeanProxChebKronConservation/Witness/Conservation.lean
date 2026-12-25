module

public import FloodLeanProxChebKronConservation.Spec.Graph
public import FloodLeanProxChebKronConservation.Spec.Steps

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

/-- A nonzero coupling and a change of storage slope at zero. -/
theorem storage_witness :
    ∃ (V : Bool → ℝ → ℝ) (w : Bool → Bool → ℝ) (s : ℝ),
      Storage V w s ∧ w false true = 1 ∧ V true 1 + V true (-1) ≠ 2 * V true 0 := by
  refine ⟨fun _ x => x + max x 0, fun i j => if i = j then 0 else 1, 1,
    ⟨⟨?_, ?_⟩, zero_lt_one, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> norm_num
  · intro i j
    cases i <;> cases j <;> norm_num
  · intro i
    exact continuous_id.add (continuous_id.max continuous_const)
  · intro i a b hab
    linarith [max_le_max hab (le_refl (0 : ℝ))]
  · norm_num
  · norm_num

/-- Both row budgets are tight with unequal prices. -/
theorem prices_witness :
    ∃ (w : Bool → Bool → ℝ) (v S : Bool → ℝ) (ε : ℝ),
      Prices w v S ε ∧ w false true = 1 ∧ v false ≠ v true := by
  refine ⟨fun i j => if i = j then 0 else 1, fun i => if i then 2 else 1,
    fun i => if i then 1 / 2 else 1, 1 / 4,
    ⟨⟨?_, ?_⟩, ?_, ?_, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  · intro i j
    cases i <;> cases j <;> norm_num
  · intro i j
    cases i <;> cases j <;> norm_num
  all_goals intro i; cases i <;> norm_num [Fintype.sum_bool]

/-- A two-neighbor pivot closes a triangle. -/
theorem pivotdata_witness :
    ∃ (w : Bool → Bool → ℝ) (S a : Bool → ℝ) (s : ℝ),
      PivotData w S a s ∧ w true false = 1 ∧ a false = 2 ∧ a true = 3 := by
  refine ⟨fun i j => if i = j then 0 else 1, fun _ => 1,
    fun i => if i then 3 else 2, 4, ⟨⟨?_, ?_⟩, ?_, ?_, by norm_num⟩, ?_⟩
  · intro i j
    cases i <;> cases j <;> norm_num
  · intro i j
    cases i <;> cases j <;> norm_num
  · norm_num
  · intro i
    cases i <;> norm_num
  · norm_num

theorem mode_witness : ∃ γ σ, Mode γ σ ∧ 1 + γ < σ ∧ σ < 2 := by
  exact ⟨1 / 20, 3 / 2, by norm_num [Mode]⟩

/-- A strictly interior mode, in addition to the instability example. -/
theorem interior_mode_witness : ∃ γ σ, Mode γ σ ∧ 0 < σ ∧ σ < 1 + γ := by
  exact ⟨1 / 2, 1, by norm_num [Mode]⟩

/-- Unit transfer from a linear storage law, with a nonzero drag impulse. -/
theorem update_witness :
    ∃ e h a b q a' b' q', Update e h a b q a' b' q' ∧
      0 < e.ν ∧ a' < a ∧ 0 < a' ∧ q' ≠ q := by
  refine ⟨⟨1, 1, 1, fun x => x ^ 2 / 2, fun x => x ^ 2 / 2, id, id⟩,
    1, 5, 1, 0, 4, 2, 2, ?_⟩
  norm_num [Update, chord]

/-- A genuinely coupled partition with a nonzero interior holding weight. -/
theorem killed_witness :
    ∃ P : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ, Killed P ∧
      0 < P (.inl ()) (.inr ()) ∧ 0 < P (.inr ()) (.inl ()) ∧ 0 < P (.inr ()) (.inr ()) := by
  refine ⟨Matrix.of fun _ _ => 1 / 4, ?_⟩
  norm_num [Killed, Fintype.sum_sum_type]

end FloodLeanProxChebKronConservation
