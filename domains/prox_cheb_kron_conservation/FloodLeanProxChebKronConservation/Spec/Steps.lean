module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two-step modes and a volume transfer

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| One mode with fixed drag and half-eigenvalue | abstract-input | Mode, root | Check high drag, both endpoints and a mode outside the disk |
| Initial history and repeated unit roots | startup-override | root | Perturb the second initial value at zero and maximal frequency |
| Fixed gravity, inertance, drag and potential laws | abstract-input | Edge, H | Cross a storage kink and vary the local interval |
| Coincident volumes and shared discharge | abstract-input | chord, Update | Compare zero transfer and opposite signed transfers |
| Dry rejection, clipping and metric changes | skipped-branch | Update | Reject an overdraw and measure work when inertance changes |

The spectral criterion is for the recurrence u[n+2] = (1+γ-2σ)u[n+1] - γ u[n].
Only accepted, unclipped transfers enter the local Hamiltonian identity.
-/

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

def Mode (γ σ : ℝ) : Prop := 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ σ

def root (γ σ : ℝ) (z : ℂ) : Prop :=
  z ^ 2 - ((1 + γ - 2 * σ : ℝ) : ℂ) * z + (γ : ℂ) = 0

structure Edge where
  g : ℝ
  m : ℝ
  ν : ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  stageL : ℝ → ℝ
  stageR : ℝ → ℝ

/-- At zero displacement the supplied coincident stage does no work.
Off the diagonal the stage is fixed by the potential. -/
def chord (U η : ℝ → ℝ) (a b : ℝ) :=
  if a = b then η a else (U b - U a) / (b - a)

def H (e : Edge) (a b q : ℝ) := e.g * (e.left a + e.right b) + e.m * q ^ 2 / 2

def Update (e : Edge) (h a b q a' b' q' : ℝ) : Prop :=
  0 < e.g ∧ 0 < e.m ∧ 0 ≤ e.ν ∧ 0 ≤ h ∧
  a' = a - h * ((q + q') / 2) ∧ b' = b + h * ((q + q') / 2) ∧
  e.m * (q' - q) = h * (e.g * (chord e.left e.stageL a a' -
    chord e.right e.stageR b b') - e.ν * ((q + q') / 2))

end FloodLeanProxChebKronConservation
