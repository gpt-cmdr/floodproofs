module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Forward stage update followed by a backward flux update

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Oriented graph, positive cell storage and diagonal active edge weights | abstract-input | WaveData, charge | Compare one edge, parallel edges and a deleted zero-weight edge |
| Staggered stage and discharge values | abstract-input | next, energy | Evaluate the expanding mode and a constant stage at rest |
| Fixed step from the first update | startup-override | orbit | Compare a first step below, at and above the energy threshold |
| Friction, variable steps, inactive edges and wetting guards | skipped-branch | next | Repeat across a weight cutoff and with a time step increase |

Only the exact discrete model is specified. Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

structure Wave (C F : Type) where
  left : F → C
  right : F → C
  s : C → ℝ
  g : F → ℝ
  dt : ℝ

abbrev State (C F : Type) := (C → ℝ) × (F → ℝ)

def scaleState {C F : Type} (a : ℝ) (z : State C F) : State C F :=
  (fun i => a * z.1 i, fun f => a * z.2 f)

namespace Wave

variable {C F : Type} (a : Wave C F)

def WaveData : Prop :=
  0 < a.dt ∧ (∀ i, 0 < a.s i) ∧ (∀ f, 0 < a.g f ∧ a.left f ≠ a.right f)

def grad (x : C → ℝ) (f : F) : ℝ := x (a.left f) - x (a.right f)

variable [Fintype F] [DecidableEq C]

def adj (q : F → ℝ) (i : C) : ℝ :=
  ∑ f, ((if a.left f = i then q f else 0) - (if a.right f = i then q f else 0))

def stage (z : State C F) (i : C) : ℝ := z.1 i - a.dt * a.adj z.2 i / a.s i

/-- The two couplings have opposite signs for this transpose convention. -/
def next (z : State C F) : State C F :=
  (a.stage z, fun f => z.2 f + a.dt * a.g f * a.grad (a.stage z) f)

def orbit (z : State C F) : ℕ → State C F
  | 0 => z
  | n + 1 => a.next (orbit z n)

def charge (i : C) : ℝ :=
  ∑ f, ((if a.left f = i then a.g f else 0) + (if a.right f = i then a.g f else 0))

/-- Twice the weighted degree bounds the squared difference form. -/
def CFL (r : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ ∀ i, 2 * a.dt ^ 2 * a.charge i ≤ 4 * r ^ 2 * a.s i

variable [Fintype C]

def physical (z : State C F) : ℝ :=
  ((∑ i, a.s i * z.1 i ^ 2) + ∑ f, z.2 f ^ 2 / a.g f) / 2

def energy (z : State C F) : ℝ :=
  a.physical z - a.dt / 2 * ∑ f, z.2 f * a.grad z.1 f

def edge (w : ℝ) : Wave Bool Unit :=
  ⟨fun _ => false, fun _ => true, fun _ => 1, fun _ => w, 1⟩

def expanding : State Bool Unit := (fun i => if i then -1 else 1, fun _ => 3)

end Wave

end FloodLeanKronLtsNepinGuarantees
