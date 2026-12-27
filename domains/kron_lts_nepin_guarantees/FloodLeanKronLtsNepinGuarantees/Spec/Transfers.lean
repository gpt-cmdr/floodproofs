module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Shared donor limiting on staggered dyadic clocks

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Closed oriented interior graph and levels | abstract-input | Clocks | Reverse a face and give one endpoint a longer period than the face |
| Signed block rates, initial stocks and positive tick duration | abstract-input | held, demand, Inputs | Compare a dry receiver, saturated budget and flow reversal |
| Start with empty registers and settle at each cell interval end | startup-override | ledger, released | Compare the first event and the last common synchronization |
| Boundary sources, rejected steps and changes of levels | skipped-branch | advance | Compare a rate change at a block boundary with a rejected transfer |

Only the exact discrete model is specified. Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

structure Schedule (C F : Type) where
  left : F → C
  right : F → C
  cell : C → ℕ
  face : F → ℕ
  top : ℕ
  dt : ℝ
  q : F → ℕ → ℝ
  initial : C → ℝ

/-- Nonnegative accepted incoming volumes await the receiving cell's update. -/
structure Ledger (C F : Type) where
  stock : C → ℝ
  pending : C → F → ℝ

def period (l : ℕ) : ℕ := 2 ^ l

namespace Schedule

variable {C F : Type} (g : Schedule C F)

def Clocks : Prop :=
  (∀ c, g.cell c ≤ g.top) ∧
  ∀ f, g.cell (g.left f) ≤ g.face f ∧ g.cell (g.right f) ≤ g.face f ∧ g.face f ≤ g.top

def Inputs : Prop :=
  0 < g.dt ∧ (∀ c, 0 ≤ g.initial c) ∧ ∀ f, g.left f ≠ g.right f

def LtsData : Prop := g.Clocks ∧ g.Inputs

def held (f : F) (m : ℕ) : ℝ := g.q f (m / period (g.face f))

/-- Tick m closes the interval at time (m+1) dt. -/
abbrev due (c : C) (m : ℕ) : Prop := (m + 1) % period (g.cell c) = 0

/-- Signed raw cell quadrature before limiting. Each pulse covers one cell step. -/
def pulse (c : C) (f : F) (m : ℕ) : ℝ :=
  if g.due c m then (period (g.cell c) : ℝ) * g.dt * g.held f m else 0

def donor (f : F) (m : ℕ) : C := if 0 ≤ g.held f m then g.left f else g.right f

def receiver (f : F) (m : ℕ) : C := if 0 ≤ g.held f m then g.right f else g.left f

def request (f : F) (m : ℕ) : ℝ := |g.pulse (g.donor f m) f m|

/-- No division for a dry, inactive or zero-demand branch with D = 0. -/
def factor (V D : ℝ) : ℝ := if 0 < D then min 1 (max 0 (V / D)) else 1

variable [DecidableEq C] [Fintype F]

def demand (c : C) (m : ℕ) : ℝ :=
  ∑ f, if g.donor f m = c then g.request f m else 0

def alpha (v : Ledger C F) (f : F) (m : ℕ) : ℝ :=
  let c := g.donor f m
  factor (v.stock c) (g.demand c m)

def transfer (v : Ledger C F) (f : F) (m : ℕ) : ℝ :=
  g.alpha v f m * g.request f m

def debit (v : Ledger C F) (c : C) (f : F) (m : ℕ) : ℝ :=
  if g.donor f m = c then g.transfer v f m else 0

def incoming (v : Ledger C F) (c : C) (f : F) (m : ℕ) : ℝ :=
  if g.receiver f m = c then g.transfer v f m else 0

/-- A donor spends only previously settled stock. Fresh receipts become
available after the update. Credits wait if the receiving clock is slower. -/
def released (v : Ledger C F) (c : C) (f : F) (m : ℕ) : ℝ :=
  if g.due c m then v.pending c f + g.incoming v c f m else 0

def net (v : Ledger C F) (c : C) (f : F) (m : ℕ) : ℝ :=
  g.released v c f m - g.debit v c f m

def advance (v : Ledger C F) (m : ℕ) : Ledger C F where
  stock c := v.stock c + ∑ f, g.net v c f m
  pending c f := if g.due c m then 0 else v.pending c f + g.incoming v c f m

def ledger : ℕ → Ledger C F
  | 0 => ⟨g.initial, fun _ _ => 0⟩
  | m + 1 => g.advance (ledger m) m

def volume (c : C) (m : ℕ) : ℝ := (g.ledger m).stock c

def macroChange (c : C) : ℝ := g.volume c (period g.top) - g.initial c

/-- Deliberately naive control with independent endpoint sampling and no register.
The counterexample has unit limiter throughout. -/
def naiveChange (c : C) : ℝ :=
  ∑ m ∈ Finset.range (period g.top), ∑ f,
    ((if g.right f = c then (1 : ℝ) else 0) - (if g.left f = c then 1 else 0)) *
      g.pulse c f m

/-- Only the right-cell level inequality fails. The coarse receiver sees the last rate. -/
def mismatch : Schedule Bool Unit where
  left _ := false
  right _ := true
  cell i := if i then 1 else 0
  face _ := 0
  top := 1
  dt := 1
  q _ k := if k = 0 then 3 else 1
  initial i := if i then 0 else 4

end Schedule

end FloodLeanKronLtsNepinGuarantees
