module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Frozen pressure graph and a partitioned walk

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Continuous storage on all real stages with a uniform secant floor | abstract-input | Storage | Invert on either side of a kink and reject a dry plateau |
| Fixed conductances and loads | abstract-input | jacobi | Compare isolated rows and a large initial stage jump |
| Extrapolation, dry clamps and aperture changes | skipped-branch | jacobi | Change a single face at the first extrapolated step |
| Positive prices and row charges | abstract-input | Prices | Tight star budget and one overweight spoke |
| Exact positive pivot, one eliminated cell | abstract-input | PivotData | Back-substitute a leaf and a chain with a parallel edge |
| Fixed partition and strictly deficient rows | abstract-input | Killed | Compare one return with a long excursion and an empty interior |
| Power zero and a changed step size | startup-override | returnWalk | Start at ones and recompute weights after a step jump |

All inputs belong to mathematical models. No particular assembled engine matrix is assumed.
-/

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

variable {C : Type} [Fintype C]

def Network (w : C → C → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ ∀ i j, w i j = w j i

def degree (w : C → C → ℝ) (i : C) := ∑ j, w i j

def lap (w : C → C → ℝ) (x : C → ℝ) (i : C) :=
  ∑ j, w i j * (x i - x j)

def Storage (V : C → ℝ → ℝ) (w : C → C → ℝ) (s : ℝ) : Prop :=
  Network w ∧ 0 < s ∧ (∀ i, Continuous (V i)) ∧
  ∀ i a b, a ≤ b → s * (b - a) ≤ V i b - V i a

def cell (V : C → ℝ → ℝ) (w : C → C → ℝ) (i : C) (z : ℝ) :=
  V i z + degree w i * z

def load (w : C → C → ℝ) (b x : C → ℝ) (i : C) :=
  b i + ∑ j, w i j * x j

def jacobi (V : C → ℝ → ℝ) (w : C → C → ℝ) (b x : C → ℝ) (i : C) :=
  Function.invFun (cell V w i) (load w b x i)

def factor [Nonempty C] (w : C → C → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => degree w i / (s + degree w i)

def Casulli (V : C → ℝ → ℝ) (w : C → C → ℝ) (b x : C → ℝ) : Prop :=
  ∀ i, V i (x i) + lap w x i = b i

def Prices (w : C → C → ℝ) (v S : C → ℝ) (ε : ℝ) : Prop :=
  Network w ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < S i) ∧ 0 ≤ ε ∧ ε < 1 ∧
  ∀ i, (∑ j, w i j * (1 + v j / v i)) ≤ 4 * (1 - ε) * S i

/-- Separate conductances a from the pivot to the retained cells.
The retained network may already contain edges between the neighbors. -/
def PivotData (w : C → C → ℝ) (S a : C → ℝ) (s : ℝ) : Prop :=
  Network w ∧ (∀ i, 0 < S i) ∧ (∀ i, 0 ≤ a i) ∧ 0 < s

def pivot (a : C → ℝ) (s : ℝ) := s + ∑ i, a i

/-- Keeping the induced self-loops avoids a special diagonal case.
They multiply a zero difference in lap but count towards degree, factor and Prices.
Drop them before reuse if the intended splitting is loop-free. -/
def fill (w : C → C → ℝ) (a : C → ℝ) (s : ℝ) (i j : C) :=
  w i j + a i * a j / pivot a s

def transfer (a : C → ℝ) (s : ℝ) (b : C → ℝ) (t : ℝ) (i : C) :=
  b i + a i * t / pivot a s

def back (a : C → ℝ) (s t : ℝ) (x : C → ℝ) :=
  (t + ∑ i, a i * x i) / pivot a s

def Full (w : C → C → ℝ) (S a : C → ℝ) (s : ℝ) (b : C → ℝ) (t : ℝ)
    (x : C → ℝ) (z : ℝ) : Prop :=
  (s * z + ∑ j, a j * (z - x j)) = t ∧
  ∀ i, S i * x i + lap w x i + a i * (x i - z) = b i

open Matrix

variable {R K : Type} [Fintype R] [Fintype K] [DecidableEq K]

def Killed {I : Type} [Fintype I] (P : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, (∑ j, P i j) < 1

def interior (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) : Matrix K K ℝ :=
  1 - P.submatrix Sum.inr Sum.inr

def returnWalk (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) : Matrix R R ℝ :=
  P.submatrix Sum.inl Sum.inl +
    P.submatrix Sum.inl Sum.inr * (interior P)⁻¹ * P.submatrix Sum.inr Sum.inl

end FloodLeanProxChebKronConservation
