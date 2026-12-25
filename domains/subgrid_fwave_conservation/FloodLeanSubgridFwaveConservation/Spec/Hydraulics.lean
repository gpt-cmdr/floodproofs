module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shared face geometry, signed incidences and Riemann fluxes

## Abstraction & Placeholder Ledger

| Input or branch | Kind | Model source | Paired engine probe to run before L2 |
|---|---|---|---|
| Shared area and dry datum | abstract-input | Profile, thrust | Compare knot, width-drop and dry evaluations to table lookup |
| Identical zero-velocity states including dry (0,0) | abstract-input | Rest | Compare identical states and two dry stages on a sill |
| Exterior forcing | startup-override | net, boundary | Reconcile two parallel edges and a boundary withdrawal |
| Speeds and momentum flux | abstract-input | Face, sonic | Sweep the two zero-speed boundaries and a wet-to-dry crest |
| Dry clamps and step growth | skipped-branch | Budget | Drain at the limit and one increment above it on startup |

This is an exact model. No specific engine or tolerance is assumed. The integral
uses the actual area function, so there is no assumption of increasing width.
-/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

structure Profile where
  area : ℝ → ℝ
  sill : ℝ

def Admissible (p : Profile) : Prop :=
  Monotone p.area ∧ (∀ t, 0 ≤ p.area t) ∧ p.area p.sill = 0

def thrust (p : Profile) (t : ℝ) : ℝ :=
  ∫ s in p.sill..t, p.area s

/-- Use the integral over the two stages, with an explicit diagonal value. -/
def meanArea (p : Profile) (a b : ℝ) : ℝ :=
  if a = b then p.area a else (∫ s in a..b, p.area s) / (b - a)

/-- At zero velocity the full input state reduces to area and thrust per gravity. -/
def still (p : Profile) (t : ℝ) : ℝ × ℝ := (p.area t, thrust p t)

abbrev StillFlux := (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ)

variable {F C : Type*}

def Rest (p : F → Profile) (a b : F → ℝ) (g : ℝ) (flux : F → StillFlux) : Prop :=
  ∀ f, Admissible (p f) ∧
    (a f = b f ∨ ((p f).area (a f) = 0 ∧ (p f).area (b f) = 0)) ∧
    ∀ s, flux f s s = (0, g * s.2)

def interfaceFlux (p : F → Profile) (a b : F → ℝ) (flux : F → StillFlux) (f : F) :=
  flux f (still (p f) (a f)) (still (p f) (b f))

/-- Orientation points from left to right. Distinct face indices may share endpoints. -/
structure Mesh (C F : Type*) where
  left : F → C
  right : F → C

def net [Fintype F] [DecidableEq C] (m : Mesh C F) (q : F → ℝ) (i : C) : ℝ :=
  ∑ f, ((if m.left f = i then q f else 0) - (if m.right f = i then q f else 0))

structure Face where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  l : ℝ
  r : ℝ

def hll (s : Face) : ℝ :=
  if 0 ≤ s.l then s.a * s.u
  else if s.r ≤ 0 then s.b * s.v
  else (s.r * (s.a * s.u) - s.l * (s.b * s.v) + s.l * s.r * (s.b - s.a)) / (s.r - s.l)

def gap (s : Face) : ℝ := max s.r 0 - min s.l 0

def donorL (s : Face) : ℝ := s.a * max s.r 0 * (s.u - min s.l 0) / gap s

def donorR (s : Face) : ℝ := s.b * (-min s.l 0) * (max s.r 0 - s.v) / gap s

def Speeds (s : Face) : Prop :=
  0 ≤ s.a ∧ 0 ≤ s.b ∧ s.l ≤ s.u ∧ s.v ≤ s.r ∧ s.l < s.r

/-- The cell is on the left of every outward oriented incidence.
Reverse face orientation by swapping areas, swapping and negating velocities, and
replacing (l,r) by (-r,-l). Omit zero-flux dry faces with coincident speeds. -/
def Budget [Fintype F] (s : F → Face) (dt volume : ℝ) : Prop :=
  (∀ f, Speeds (s f)) ∧ 0 ≤ dt ∧ dt * ∑ f, donorL (s f) ≤ volume

def Split (s : Face) : Prop :=
  0 < gap s ∧ hll s = donorL s - donorR s ∧
  0 ≤ donorL s ∧ 0 ≤ donorR s ∧ -donorR s ≤ hll s ∧ hll s ≤ donorL s ∧
  donorL s ≤ s.a * (s.u - min s.l 0) ∧ donorR s ≤ s.b * (max s.r 0 - s.v)

def Straddles (s : Face) : Prop := s.l ≤ 0 ∧ 0 ≤ s.r ∧ s.l < s.r

def jumpQ (s : Face) := s.b * s.v - s.a * s.u

/-- Incoming two-wave trace, including the full first wave at the left sonic endpoint.
At the right sonic endpoint the second wave is excluded.
The parameter m is the right minus left momentum flux. -/
def fwave (s : Face) (m : ℝ) :=
  s.a * s.u + (s.r * jumpQ s - m) / (s.r - s.l)

def psi (s : Face) (m : ℝ) :=
  m - (s.l + s.r) * jumpQ s + s.l * s.r * (s.b - s.a)

end FloodLeanSubgridFwaveConservation
