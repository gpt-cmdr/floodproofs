module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Fixed IMEX weights with a separate, centered damping term

## Abstraction & Placeholder Ledger

| Input or branch | Kind | Model source | Paired engine probe to run before L2 |
|---|---|---|---|
| Frozen storage and face weights including squared timestep | abstract-input | Backbone | Compare the assembled step on a mixed two-edge chain |
| Damping held during each solve | abstract-input | form | Switch a damped edge while keeping the split fixed |
| Solve residual and startup history | startup-override | Step | Replay initial history and inject one residual component |
| Changing storage, timestep or split | skipped-branch | energy | Measure metric jump on a moving wet front |
-/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

structure Backbone (C F : Type*) where
  storage : C → ℝ
  weight : F → ℝ
  theta : F → ℝ
  left : F → C
  right : F → C

variable {C F : Type*}

def grad (b : Backbone C F) (u : C → ℝ) (f : F) := u (b.right f) - u (b.left f)

variable [Fintype C] [Fintype F]

def form (D : C → C → ℝ) (u v : C → ℝ) : ℝ :=
  ∑ i, u i * ∑ j, D i j * v j

/-- Test the linear recurrence against an arbitrary vector. D can change each step.
Positive storage, a unit-interval split and symmetry are physical constraints.
The loss calculation itself needs only nonnegative implicit weights and the PSD bound. -/
def Step (b : Backbone C F) (D : C → C → ℝ) (z x y : C → ℝ) : Prop :=
  (∀ i, 0 < b.storage i) ∧
  (∀ f, 0 ≤ b.weight f ∧ 0 ≤ b.theta f ∧ b.theta f ≤ 1) ∧
  (∀ i j, D i j = D j i) ∧ (∀ v, 0 ≤ form D v v) ∧
  ∀ v : C → ℝ,
    (∑ i, b.storage i * v i * (z i - 2 * x i + y i)) +
    (∑ f, b.weight f * grad b v f *
      (b.theta f * grad b z f + (1 - b.theta f) * grad b x f)) +
    form D v (z - y) = 0

/-- Nonnegativity of S + (I - E)/4. This permits a null space. -/
def Coercive (b : Backbone C F) : Prop :=
  ∀ u : C → ℝ, 0 ≤ (∑ i, b.storage i * (u i)^2) +
    ∑ f, b.weight f / 4 * (2 * b.theta f - 1) * (grad b u f)^2

/-- The difference form can be indefinite without Coercive.
The midpoint form vanishes on constants on unanchored components. -/
def energy (b : Backbone C F) (z x : C → ℝ) : ℝ :=
  (∑ i, b.storage i * (z i - x i)^2) +
  ∑ f, b.weight f / 4 * ((2 * b.theta f - 1) * (grad b z f - grad b x f)^2 +
    (grad b z f + grad b x f)^2)

def implicitHalf (b : Backbone C F) (v : C → ℝ) : ℝ :=
  ∑ f, b.weight f * b.theta f * (grad b v f)^2 / 2

end FloodLeanSubgridFwaveConservation
