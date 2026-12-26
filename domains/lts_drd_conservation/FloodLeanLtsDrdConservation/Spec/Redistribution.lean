module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Piecewise-constant state and delta redistribution

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Frozen positive storage coefficients and self-containing neighborhoods | abstract-input | Cover | Sweep a small positive area toward zero and test asymmetric membership |
| Old state, integrated increments and fixed geometry | abstract-input | provisional, drd | Replay a signed impulse, a dry start and a large change of step |
| No slopes, nonlinear table inversion or donor cap | skipped-branch | srd, drd | Compare raw updates with reconstructed states, dry plateaus and limited withdrawals |
| Externally assigned symmetric pair factors | abstract-input | PairData | Cross a switch threshold on one edge and swap endpoint order |
| Higher dry bed represented by a stage floor | startup-override | shoreStage | Initialize a partly wet pair at zero flux and inspect the first stage change |
| Constant plan areas and depth for the sign test | abstract-input | MergedNonneg | Compare an exactly empty merge and a sliver with a large negative provisional depth |

All data describe one exact linear storage step. In the stage example the positive
coefficients are prescribed weights, including on the dry side. They do not
represent a zero derivative of a dry storage curve. Depth positivity is a
separate model with fixed positive plan areas.
-/

@[expose] public section
noncomputable section

namespace FloodLeanLtsDrdConservation

variable {C : Type}

/-- M i j means that cell i belongs to the neighborhood centered at j. -/
def Cover (S : C → ℝ) (M : C → C → Bool) : Prop :=
  (∀ i, 0 < S i) ∧ ∀ i, M i i = true

/-- Conservation requires symmetry alone for the pair weights. They may be
arbitrary reals. Restricting them to [0, 1] is a separate interpolation choice. -/
def PairData (S : C → ℝ) (M : C → C → Bool) (s : C → C → ℝ) : Prop :=
  Cover S M ∧ ∀ i k, s i k = s k i

def AtRest (S : C → ℝ) (M : C → C → Bool) (dV : C → ℝ) : Prop :=
  Cover S M ∧ ∀ i, dV i = 0

def provisional (S U dV : C → ℝ) (i : C) : ℝ := U i + dV i / S i

variable [Fintype C]

def overlap (M : C → C → Bool) (i : C) : ℕ := ∑ j, if M i j then 1 else 0

def P (M : C → C → Bool) (i j : C) : ℝ :=
  if M i j then (overlap M i : ℝ)⁻¹ else 0

/-- Direct neighborhood sum, independent of the matrix formula for P. -/
def mergedStorage (S : C → ℝ) (M : C → C → Bool) (j : C) : ℝ :=
  ∑ i, if M i j then S i / (overlap M i : ℝ) else 0

def A (S : C → ℝ) (M : C → C → Bool) (i k : C) : ℝ :=
  ∑ j, P M i j * (mergedStorage S M j)⁻¹ * P M k j

def applyA (S : C → ℝ) (M : C → C → Bool) (v : C → ℝ) (i : C) : ℝ :=
  ∑ k, A S M i k * v k

def transposeP (M : C → C → Bool) (v : C → ℝ) (j : C) : ℝ :=
  ∑ i, P M i j * v i

def mergedVolume (S : C → ℝ) (M : C → C → Bool) (uHat : C → ℝ) (j : C) : ℝ :=
  ∑ i, P M i j * (S i * uHat i)

def MergedNonneg (S : C → ℝ) (M : C → C → Bool) (uHat : C → ℝ) : Prop :=
  Cover S M ∧ ∀ j, 0 ≤ mergedVolume S M uHat j

/-- Average the provisional states in each merge, then return the weighted averages. -/
def srd (S : C → ℝ) (M : C → C → Bool) (uHat : C → ℝ) (i : C) : ℝ :=
  ∑ j, P M i j * (mergedVolume S M uHat j / mergedStorage S M j)

def drd (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ) (i : C) : ℝ :=
  U i + applyA S M dV i

def exchange (S : C → ℝ) (M : C → C → Bool) (U : C → ℝ) (i k : C) : ℝ :=
  S i * S k * A S M i k * (U k - U i)

def pairBlend (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ)
    (s : C → C → ℝ) (i : C) : ℝ :=
  drd S M U dV i + (S i)⁻¹ * ∑ k, s i k * exchange S M U i k

def cellBlend (S : C → ℝ) (M : C → C → Bool) (U dV α : C → ℝ) (i : C) : ℝ :=
  (1 - α i) * drd S M U dV i + α i * srd S M (provisional S U dV) i

def massChange (S U V : C → ℝ) : ℝ := ∑ i, S i * (V i - U i)

/- Concrete inputs shared by the two-cell tests. False indexes cell 0, true cell 1. -/
def pair (x y : ℝ) (i : Bool) : ℝ := if i then y else x

def together (_ _ : Bool) : Bool := true

def bed : Bool → ℝ := pair 0 3

/-- Level one above the low bed, with the high cell dry at its bed. -/
def shoreStage (i : Bool) : ℝ := max 1 (bed i)

end FloodLeanLtsDrdConservation
