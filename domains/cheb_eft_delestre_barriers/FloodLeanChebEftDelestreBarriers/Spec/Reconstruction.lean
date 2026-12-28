module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Hydrostatic reconstruction at one bed step

The reconstructed depths and the limitation for thin flow over a large bed step
follow Delestre et al. (2012).

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| One face, two wet cells and a first-order piecewise-constant state | abstract-input | SteepSheet | Repeat with linear reconstruction of depth and bed |
| Pressure and bed-source sum at rest velocity | skipped-branch | hydroSource | Add momentum flux and compare the full cell update |
| Dry cells and wetting fronts | skipped-branch | tiltedSource | Set the higher cell dry above a still lower pool |
| Quadratic drag at local equilibrium | abstract-input | c in the third theorem | Use the engine's friction law and an accelerating start |
| Face depth chosen outside the model | abstract-input | hf in tiltedSource | Compare upwind, mean and subgrid face depths |
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

/-- Depth left above the reconstructed face bed zs. -/
def recon (z h zs : ℝ) : ℝ := max 0 (z + h - zs)

/-- Hydrostatic momentum source per unit plan area over a cell spacing dx. The
two reconstructed depths share the face bed max zL zR. -/
def hydroSource (g dx zL hL zR hR : ℝ) : ℝ :=
  g * ((recon zL hL (max zL zR)) ^ 2 - (recon zR hR (max zL zR)) ^ 2) / (2 * dx)

/-- Gravity source for uniform depth h on a plane that falls dz over dx. -/
def slopeSource (g dx h dz : ℝ) : ℝ := g * h * dz / dx

/-- The full stage difference acting on a face depth hf. -/
def tiltedSource (g dx hf zL hL zR hR : ℝ) : ℝ :=
  g * hf * ((zL + hL) - (zR + hR)) / dx

/-- Two wet cells whose bed step is at least the lower cell's depth. -/
def SteepSheet (g dx zL hL zR hR : ℝ) : Prop :=
  0 < g ∧ 0 < dx ∧ 0 < hL ∧ 0 < hR ∧ hR ≤ zL - zR

end FloodLeanChebEftDelestreBarriers
