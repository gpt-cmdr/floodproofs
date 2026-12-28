module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
public import FloodLeanKronLtsNepinGuarantees.Spec.Face
public import FloodLeanKronLtsNepinGuarantees.Spec.Fork
public import FloodLeanKronLtsNepinGuarantees.Spec.Diffusion
public import FloodLeanKronLtsNepinGuarantees.Spec.Waves

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

open Face Wave Diffusion

/-- Parallel edges with different conductances and unequal endpoint storages. -/
theorem wave_witness :
    ∃ (a : Wave Bool Bool) (z : State Bool Bool) (r : ℝ),
      a.WaveData ∧ a.CFL r ∧ r < 1 ∧ a.s false ≠ a.s true ∧ a.g false ≠ a.g true ∧
      a.grad z.1 false ≠ 0 ∧ z.2 true ≠ 0 ∧ a.energy z = 2 ∧
      (a.next z).1 false = 0 ∧ (a.next z).1 true = 1 / 2 ∧
      (a.next z).2 false = 3 / 8 ∧ (a.next z).2 true = 9 / 8 := by
  refine ⟨⟨fun _ => false, fun _ => true, fun i => if i then 4 else 2,
      fun f => if f then 3 / 4 else 1 / 4, 1⟩,
    (fun i => if i then 0 else 1, fun f => if f then 3 / 2 else 1 / 2), 1 / 2, ?_⟩
  norm_num [WaveData, CFL, charge, grad, energy, physical, Wave.next, stage, adj,
    Bool.forall_bool, Fintype.sum_bool]

/-- The same kink that drives the cycle meets the abstract secant conditions. -/
theorem face_witness :
    ∃ (p : Law) (M x : ℝ), FaceData p M ∧ p = capped ∧ M = 3 ∧ band p x ∧
      p.lo < x ∧ x < p.hi ∧ p.A x = 3 / 4 ∧ residual p x = 5 / 8 ∧
      residual p (4 / 3) = 0 ∧ damp p M x = 11 / 8 ∧ rho p M = 4 / 5 := by
  refine ⟨capped, 3, 3 / 2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [capped]
  · norm_num [capped]
  · norm_num [capped]
  · norm_num [capped]
  · intro x hx
    change 1 ≤ x ∧ x ≤ 2 at hx
    change 0 ≤ min 1 (3 / 2 * (x - 1)) ∧ min 1 (3 / 2 * (x - 1)) ≤ 1
    exact ⟨le_min (by norm_num) (by linarith [hx.1]), min_le_left _ _⟩
  · intro x y _ _ hxy
    simp only [capped, area, min_def]
    split_ifs <;> constructor <;> linarith
  · norm_num [capped, residual, area]
  · norm_num [capped, residual, area]
  · norm_num [capped]
  · norm_num [capped, band, residual, area, damp, diagonal, rho]

theorem fork_witness :
    ∃ (x y : ℝ × ℝ) (f g : ℕ → ℝ) (t : ℕ),
      ForkData x y f g t ∧ 0 < t ∧ f t ≠ g t ∧
      runFrom memoryStep f 0 x t = (2, 2) ∧
      runFrom memoryStep g 0 y (t + 1) = (7, 3) := by
  refine ⟨(0, 0), (0, 0), forcing, branchForcing, 1,
    ⟨rfl, ?_⟩, ?_⟩
  · intro n hn
    have : n = 0 := by omega
    simp [this, forcing, branchForcing]
  · norm_num [runFrom, memoryStep, forcing, branchForcing]

theorem diffusion_witness :
    ∃ (d : Diffusion) (l r : ℝ), d.DiffData l r ∧ d.k = 4 ∧
      d.dt * d.w / d.sR = 1 / 4 ∧ d.duration * d.w / d.sL = 2 ∧
      d.book l r 1 = (1 / 2, 1 / 4) ∧ d.book l r 2 = (1, 1 / 2) := by
  refine ⟨exampleEdge, 1, 0, ?_⟩
  norm_num [DiffData, exampleEdge, duration, book]

end FloodLeanKronLtsNepinGuarantees
