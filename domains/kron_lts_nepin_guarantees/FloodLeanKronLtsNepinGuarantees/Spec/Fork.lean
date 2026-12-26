module

public import Mathlib.Basic.Real.Basic

/-!
# Restarting a deterministic state and history pair

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Transition, physical state, history, forcing | abstract-input | runFrom | Compare suffixes after a change of forcing at the first resumed step |
| Absolute index of the next forcing sample | startup-override | ForkData | Restart at zero, one and two steps and compare forcing indices |
| Random state, clocks and external effects outside the pair | skipped-branch | memoryStep | Drop a warm start, replay the full pair and compare the first correction |

Only the exact discrete model is specified. Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

variable {S H F : Type}

/-- State after n transitions starting at absolute forcing index t. -/
def runFrom (step : S × H → F → S × H) (f : ℕ → F) (t : ℕ) (z : S × H) :
    ℕ → S × H
  | 0 => z
  | n + 1 => step (runFrom step f t z n) (f (t + n))

def ForkData (x y : S × H) (f g : ℕ → F) (t : ℕ) : Prop :=
  x = y ∧ ∀ n < t, f n = g n

def memoryStep (z : ℝ × ℝ) (f : ℝ) : ℝ × ℝ := (z.1 + z.2 + f, f)

def forcing (n : ℕ) : ℝ := if n = 0 then 2 else 1

/-- Same first sample, different forcing from the fork onward. -/
def branchForcing (n : ℕ) : ℝ := if n = 0 then 2 else 3

end FloodLeanKronLtsNepinGuarantees
