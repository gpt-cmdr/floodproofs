module

public import FloodLeanSubgridFwaveConservation.Spec.Hydraulics
public import FloodLeanSubgridFwaveConservation.Spec.Dynamics

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

/-- A width drop to zero. The midpoint area exceeds the chord. -/
def shelf : Profile := ⟨fun t => min (max t 0) 1, 0⟩

private theorem shelf_ok : Admissible shelf := by
  refine ⟨fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl,
    fun _ => le_min (le_max_right _ _) zero_le_one, ?_⟩
  norm_num [shelf]

theorem admissible_witness :
    ∃ p, Admissible p ∧ p.area 0 + p.area 2 < 2 * p.area 1 := by
  exact ⟨shelf, shelf_ok, by norm_num [shelf]⟩

/-- One equal wet pair and one pair at unequal stages below the sill. -/
theorem rest_witness :
    ∃ (p : Bool → Profile) (a b : Bool → ℝ) (g : ℝ) (flux : Bool → StillFlux),
      Rest p a b g flux ∧ 0 < (p true).area (a true) ∧ a false ≠ b false := by
  refine ⟨fun _ => shelf, fun i => if i then 1 else -1, fun i => if i then 1 else -2,
    32, fun _ s t => (0, 32 * (s.2 + t.2) / 2), ?_, ?_, ?_⟩
  · intro f
    exact ⟨shelf_ok, by cases f <;> norm_num [shelf], fun _ => by dsimp; ring_nf⟩
  · norm_num [shelf]
  · norm_num

/-- The clipped right-going branch drains exactly to zero at the budget limit. -/
theorem budget_witness :
    ∃ (s : Unit → Face) (dt v : ℝ), Budget s dt v ∧ 0 < dt ∧ 0 < v ∧
      v - dt * (∑ f, hll (s f)) = 0 ∧ donorL (s ()) = 2 := by
  refine ⟨fun _ => ⟨1, 1, 2, 1, 1, 3⟩, 1, 2, ?_⟩
  norm_num [Budget, Speeds, donorL, gap, hll]

/-- Unit wet state, dry right, gravity one and right speed three.
The two-wave value includes the entire first wave at zero speed. -/
theorem straddles_witness :
    ∃ s, Straddles s ∧ s.l = 0 ∧ hll s = 1 ∧ fwave s (-3 / 2) = 1 / 2 := by
  refine ⟨⟨1, 0, 1, 0, 0, 3⟩, ?_⟩
  norm_num [Straddles, hll, fwave, jumpQ]

/-- Explicit left edge and implicit right edge, damping on the right.
The initial, current and final stages are (0,0,0), (5,0,5), (5,7,8). -/
theorem step_witness :
    ∃ (b : Backbone (Option Bool) Bool) (D : Option Bool → Option Bool → ℝ)
      (z x y : Option Bool → ℝ),
      Step b D z x y ∧ Coercive b ∧ 0 < form D (z - y) (z - y) := by
  let v : Option Bool → ℝ := fun i => i.elim (-1) (fun a => if a then 1 else 0)
  refine ⟨⟨fun _ => 1, fun _ => 1, fun f => if f then 1 else 0, fun _ => none, some⟩,
    fun i j => v i * v j, fun i => i.elim 7 (fun a => if a then 8 else 5),
    fun i => i.elim 0 (fun _ => 5), fun _ => 0,
    ⟨by norm_num, ?_, fun _ _ => mul_comm _ _, ?_, ?_⟩, ?_, ?_⟩
  · intro f
    cases f <;> norm_num
  · intro u
    norm_num [form, Fintype.sum_option, Fintype.sum_bool, v]
    nlinarith [sq_nonneg (u (some true) - u none)]
  · intro u
    norm_num [form, grad, Fintype.sum_option, Fintype.sum_bool, v]
    ring
  · intro u
    norm_num [grad, Fintype.sum_option, Fintype.sum_bool]
    nlinarith [sq_nonneg (u (some false) + u none), sq_nonneg (u (some true) - u none),
      sq_nonneg (u (some true)), sq_nonneg (u none), sq_nonneg (u (some false))]
  · norm_num [form, Fintype.sum_option, Fintype.sum_bool, v]

end FloodLeanSubgridFwaveConservation
