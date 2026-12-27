module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

/-!
# Importance sampling and a unit-coefficient control variate for indicators

The setting is the bifidelity rare-event problem of Chakroborty, Dhulipala and
Shields (2025). These are identities for one sample of a finite model. They do
not reproduce that paper's complete sampling algorithm.

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Finite sample space with known positive probabilities | abstract-input | Law | Compare with a sampled continuous input |
| Exact normalization of the proposal | abstract-input | Law, mixture | Estimate the normalizing constant from low-fidelity samples |
| Low-fidelity mean known exactly | abstract-input | mean p X | Add its sampling variance to the total |
| One sample at equal cost for every estimator | skipped-branch | variance | Compare variances at equal computing cost |
| Control coefficient fixed at one in the comparison | abstract-input | fourth theorem | Repeat with an estimated optimal coefficient |
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

variable {Ω : Type}

def Binary (Y : Ω → ℝ) : Prop := ∀ ω, Y ω = 0 ∨ Y ω = 1

/-- One where the depth reaches the threshold, zero elsewhere. -/
def exceed (depth : Ω → ℝ) (threshold : ℝ) (ω : Ω) : ℝ :=
  if threshold ≤ depth ω then 1 else 0

/-- One sample from q carries the likelihood ratio p / q. -/
def weighted (p q f : Ω → ℝ) (ω : Ω) : ℝ := p ω / q ω * f ω

variable [Fintype Ω]

def Law (p : Ω → ℝ) : Prop := (∀ ω, 0 < p ω) ∧ ∑ ω, p ω = 1

/-- Target law p, proposal q and two event indicators on the same space. -/
def RareEvent (p q Y X : Ω → ℝ) : Prop := Law p ∧ Law q ∧ Binary Y ∧ Binary X

def mean (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * f ω

def variance (p f : Ω → ℝ) : ℝ := ∑ ω, p ω * (f ω - mean p f) ^ 2

/-- Defensive mixture of the law conditioned on X = 1 and the full law p. -/
def mixture (p X : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  (1 - ε) * (p ω * X ω / mean p X) + ε * p ω

end FloodLeanChebEftDelestreBarriers
