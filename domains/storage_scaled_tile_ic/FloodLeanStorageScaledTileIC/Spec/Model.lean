module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Storage-scaled tile dropping (L1, exact arithmetic)

## Abstraction & Placeholder Ledger
| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Component ordering and exact factors | abstract-input | IC.1 block model | PENDING-L2: disconnected solve |
| Symmetric entry changes and exact pivots | abstract-input | IC.2–4 elimination model | PENDING-L2: near-zero row margins |
| Historical support and newly wet set | abstract-input | IC.5 stage error | PENDING-L2: moving front |
| Rational row budgets | abstract-input | IC.6 certificate | PENDING-L2: rounded threshold sweep |
-/

@[expose] public section

namespace FloodLeanStorageScaledTileIC

open Finset

variable {ι : Type} [Fintype ι]

abbrev Mat (ι : Type) := ι → ι → ℝ

noncomputable section

def mv (A : Mat ι) (x : ι → ℝ) (i : ι) := ∑ j, A i j * x j

def energy (A : Mat ι) (x : ι → ℝ) := ∑ i, ∑ j, A i j * x i * x j

def Sym (A : Mat ι) := ∀ i j, A i j = A j i

def PD (A : Mat ι) := ∀ x : ι → ℝ, (∃ i, x i ≠ 0) → 0 < energy A x

def block {α β : Type} (A : Mat α) (B : Mat β) : Mat (α ⊕ β)
  | .inl i, .inl j => A i j
  | .inr i, .inr j => B i j
  | _, _ => 0

def Chol (rank : ι → ℕ) (A L : Mat ι) : Prop :=
  (∀ i, 0 < L i i) ∧ (∀ i j, rank i < rank j → L i j = 0) ∧
  ∀ i j, A i j = ∑ k, L i k * L j k

def Components {a b : ℕ} (A L : Mat (Fin a)) (B R : Mat (Fin b)) :=
  Chol Fin.val A L ∧ Chol Fin.val B R

/-- Dense scalar Cholesky, counting square roots and divisions as one operation.
Six times the count avoids truncated division. -/
def work6 (n : ℕ) := n * (n + 1) * (2 * n + 1)

def margin (A : Mat ι) (i : ι) := ∑ j, A i j

def Z (A : Mat ι) := Sym A ∧ ∀ i j, i ≠ j → A i j ≤ 0

def Strict (A : Mat ι) := ∀ i, 0 < margin A i

/-- On a symmetric Z-matrix the row sum is exactly the dominance margin. -/
def Drop (A B : Mat ι) :=
  Z A ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 ≤ margin A i) ∧ Sym B ∧
  (∀ i, B i i = A i i) ∧ (∀ i j, A i j ≤ B i j) ∧
  ∀ i j, i ≠ j → B i j ≤ 0

/-- Isolate a pivot, retaining its scalar diagonal alongside the trailing Schur block. -/
def pivot [DecidableEq ι] (A : Mat ι) (p i j : ι) : ℝ :=
  if i = p then (if j = p then A p p else 0)
  else A i j - A i p / A p p * A p j

/-- A step can delete or attenuate any symmetric set of off-diagonals, or
eliminate any pivot. No positivity test is built into this relation. -/
def Step [DecidableEq ι] (A B : Mat ι) : Prop :=
  (Sym B ∧ (∀ i, B i i = A i i) ∧ (∀ i j, A i j ≤ B i j) ∧
    ∀ i j, i ≠ j → B i j ≤ 0) ∨ ∃ p, B = pivot A p

def system [DecidableEq ι] (d : ι → ℝ) (T : Mat ι) : Mat ι :=
  fun i j => (if i = j then d i else 0) + T i j

def perturbed (A E : Mat ι) : Mat ι := fun i j => A i j - E i j

def Budget (d : ι → ℝ) (E : Mat ι) (δ : ℝ) :=
  0 ≤ δ ∧ δ < 1 ∧ Sym E ∧ ∀ i, 0 < d i ∧ ∑ j, |E i j| ≤ δ * d i

def Storage (d : ι → ℝ) (T E : Mat ι) (δ : ℝ) :=
  Sym T ∧ (∀ x, 0 ≤ energy T x) ∧ Budget d E δ

def rq (A B : Mat ι) (x : ι → ℝ) := energy A x / energy B x

/-- Bound every pair of generalized Rayleigh quotients, including the extrema. -/
def Spectral (A B : Mat ι) (δ : ℝ) :=
  PD A ∧ PD B ∧
  (∀ x, (1 - δ) * energy A x ≤ energy B x ∧ energy B x ≤ (1 + δ) * energy A x) ∧
  ∀ x y : ι → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
    rq A B x / rq A B y ≤ (1 + δ) / (1 - δ)

/-- Four cells with unit storage, two stiff edges and one central bridge.
The flag cuts only the two off-diagonal bridge entries. -/
def chain (g t : ℝ) (cut : Bool) : Mat (Fin 4) :=
  let e := if cut then 0 else -t
  ![![1+g, -g, 0, 0], ![-g, 1+g+t, e, 0],
    ![0, e, 1+g+t, -g], ![0, 0, -g, 1+g]]

def History {k : ℕ} (W : Set ι) (u : Fin k → ι → ℝ) :=
  ∀ j i, i ∉ W → u j i = 0

def predict {k : ℕ} (u : Fin k → ι → ℝ) (c : Fin k → ℝ) (i : ι) :=
  ∑ j, c j * u j i

def peak (F : Finset ι) (h : F.Nonempty) (f : ι → ℝ) := F.sup' h (fun i => |f i|)

end

/-- Executable certificate over rationals. The PSD hypothesis belongs to the operator. -/
def check {n : ℕ} (d : Fin n → ℚ) (E : Fin n → Fin n → ℚ) (δ : ℚ) : Bool :=
  decide (0 ≤ δ ∧ δ < 1 ∧ (∀ i j, E i j = E j i) ∧
    ∀ i, 0 < d i ∧ ∑ j, |E i j| ≤ δ * d i)

def cascade : Fin 3 → Fin 3 → ℚ :=
  ![![1000000, -1000000, 0], ![-1000000, 1000001, -1], ![0, -1, 1]]

def bridge : Fin 3 → Fin 3 → ℚ := ![![0, 0, 0], ![0, 0, -1], ![0, -1, 0]]

noncomputable def liftMat {n : ℕ} (M : Fin n → Fin n → ℚ) : Mat (Fin n) :=
  fun i j => M i j

end FloodLeanStorageScaledTileIC
