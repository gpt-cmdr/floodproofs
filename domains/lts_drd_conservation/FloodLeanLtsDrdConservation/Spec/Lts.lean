module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Interior volume transfers on a dyadic clock

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Oriented interior faces, parallel faces and isolated cells | abstract-input | Mesh | Reverse an edge and leave a disconnected cell untouched |
| Fixed levels, positive base duration and signed flux by block | abstract-input | Admissible, held | Reverse flux at the block boundary between two unequal clocks |
| Clock starts at zero, levels fixed through synchronization | startup-override | pulse, macroChange | Check the first tick, last tick and restart after a step change |
| Inflow, sources, clipping and retries | skipped-branch | stepChange | Compare a closed pair with one prescribed boundary pulse or a rejected step |
| Two passes from bounded raw levels | abstract-input | haloFace, haloCell | Compare an isolated cell and a chain across a sharp level jump |
| Face refresh cost, extra smoothing passes and scheduling overhead | skipped-branch | work | Count cell updates and face evaluations separately on a uniform mesh |

These are exact finite sums. The schedule specifies the shared flux directly.
It does not predict fluxes, compute stability limits or model runtime.
-/

@[expose] public section
noncomputable section

namespace FloodLeanLtsDrdConservation

structure Mesh (C F : Type) where
  left : F → C
  right : F → C

variable {C F : Type}

def period (level : ℕ) : ℕ := 2 ^ level

def BoundedLevels (raw : C → ℕ) (top : ℕ) : Prop := ∀ c, raw c ≤ top

/-- Every cell clock fits the macro-step, including clocks on isolated cells. -/
def Admissible (g : Mesh C F) (cell : C → ℕ) (face : F → ℕ) (top : ℕ) : Prop :=
  BoundedLevels cell top ∧
  ∀ f, cell (g.left f) ≤ face f ∧ cell (g.right f) ≤ face f ∧ face f ≤ top

/-- The input sequence is indexed by face block, starting at block zero. -/
def held (r : ℕ) (q : ℕ → ℝ) (m : ℕ) : ℝ := q (m / period r)

/-- At the start of each cell interval, book its full duration at the current flux. -/
def pulse (dt : ℝ) (l r : ℕ) (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m % period l = 0 then (period l : ℝ) * dt * held r q m else 0

def booked (top : ℕ) (dt : ℝ) (l r : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (period top), pulse dt l r q m

/-- Independent reference integral at base resolution. -/
def integral (top : ℕ) (dt : ℝ) (r : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (period top), dt * held r q m

variable [Fintype F] [DecidableEq C]

/-- A positive flux leaves the left cell and enters the right cell.
Both terms are retained even if the endpoints coincide. -/
def stepChange (g : Mesh C F) (cell : C → ℕ) (face : F → ℕ)
    (dt : ℝ) (q : F → ℕ → ℝ) (m : ℕ) (c : C) : ℝ :=
  ∑ f, ((if g.right f = c then (1 : ℝ) else 0) - (if g.left f = c then 1 else 0)) *
    pulse dt (cell c) (face f) (q f) m

def macroChange (g : Mesh C F) (cell : C → ℕ) (face : F → ℕ)
    (top : ℕ) (dt : ℝ) (q : F → ℕ → ℝ) (c : C) : ℝ :=
  ∑ m ∈ Finset.range (period top), stepChange g cell face dt q m c

def haloFace (g : Mesh C F) (raw : C → ℕ) (f : F) : ℕ :=
  min (raw (g.left f)) (raw (g.right f))

def incident (g : Mesh C F) (c : C) : Finset F :=
  Finset.univ.filter fun f => g.left f = c ∨ g.right f = c

def haloCell (g : Mesh C F) (raw : C → ℕ) (c : C) : ℕ :=
  if h : (incident g c).Nonempty then (incident g c).inf' h (haloFace g raw)
  else raw c

/-- Count the very same modulo-zero events used by pulse, including tick zero. -/
def updates (top l : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (period top), if m % period l = 0 then 1 else 0

def work [Fintype C] (top : ℕ) (cell : C → ℕ) : ℕ := ∑ c, updates top (cell c)

end FloodLeanLtsDrdConservation
