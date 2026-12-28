module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

/-!
# One linear implicit step in cell volumes

This models a conservative volume corrector of the kind described by Stelling
(2022). Outflow from each cell is proportional to that cell's new volume.

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Nonnegative donor rates frozen during the step | abstract-input | VolumeData | Recompute rates from the new state and measure the change |
| Rates from geometry, friction and stage | skipped-branch | exchange | Compare a rate built from the engine's predictor velocity |
| Nonnegative inflow with no withdrawal | abstract-input | VolumeData | Add a pumped sink larger than the stored volume |
| Closed exterior boundary | skipped-branch | exchange | Add an outlet and account for its volume |
| Positive plan areas in the depth form, required for meaning only | abstract-input | third clause of the fifth theorem | Drive one area to zero and check the depth used in the rate |
| Exact linear solve | abstract-input | Step | Stop an iterative solve early and check sign and total volume |
| Explicit bed-step term in the symmetric forms | skipped-branch | exchange | Put stage differences on the right side and look for negative volume |
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

variable {C : Type}

/-- k i j is the fraction of cell i's volume sent to cell j per unit time. The
rates may differ in the two directions. -/
def VolumeData (k : C → C → ℝ) (dt : ℝ) (Vold qin : C → ℝ) : Prop :=
  (∀ i j, 0 ≤ k i j) ∧ 0 < dt ∧ (∀ i, 0 ≤ Vold i) ∧ ∀ i, 0 ≤ qin i

variable [Fintype C]

/-- Net outflow rate from cell i. -/
def exchange (k : C → C → ℝ) (V : C → ℝ) (i : C) : ℝ :=
  ∑ j, (k i j * V i - k j i * V j)

/-- V solves the implicit volume equation. -/
def Step (k : C → C → ℝ) (dt : ℝ) (Vold qin V : C → ℝ) : Prop :=
  ∀ i, V i + dt * exchange k V i = Vold i + dt * qin i

/-- The same rates applied to the old volumes. -/
def explicitStep (k : C → C → ℝ) (dt : ℝ) (Vold qin : C → ℝ) (i : C) : ℝ :=
  Vold i + dt * qin i - dt * exchange k Vold i

end FloodLeanChebEftDelestreBarriers
