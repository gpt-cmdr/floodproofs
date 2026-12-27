module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod

/-!
# Sequential Kron elimination with storage

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Finite active labels, storage, edge weights, forcing | abstract-input | Network, SDDM | Compare an isolated row, a chain and a weak storage diagonal |
| Ordered pivots and a prescribed core vector | abstract-input | Legal, recover | Check two adjacent pivots, reverse their order and perturb the core |
| First pivot uses the original coefficients | startup-override | reduceNet | Compare first and second fill edges after changing storage |
| Pivot tolerances, parallel scheduling, dropped fill | skipped-branch | eliminate | Sweep near the acceptance threshold and check all retained entries |

Only the exact discrete model is specified. Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

structure Network where
  nodes : Finset ℕ
  s : ℕ → ℝ
  w : ℕ → ℕ → ℝ
  b : ℕ → ℝ

namespace Network

def SDDM (a : Network) : Prop :=
  (∀ i ∈ a.nodes, 0 < a.s i ∧ a.w i i = 0) ∧
  ∀ i ∈ a.nodes, ∀ j ∈ a.nodes, 0 ≤ a.w i j ∧ a.w i j = a.w j i

def flux (a : Network) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ a.nodes, a.w i j * (x i - x j)

def Solves (a : Network) (x : ℕ → ℝ) : Prop :=
  ∀ i ∈ a.nodes, a.s i * x i + a.flux x i = a.b i

def balance (a : Network) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ a.nodes, (a.s i * x i - a.b i)

def total (a : Network) : ℝ := ∑ i ∈ a.nodes, a.s i

def coupling (a : Network) (p : ℕ) : ℝ := ∑ j ∈ a.nodes.erase p, a.w p j

def diag (a : Network) (p : ℕ) : ℝ := a.s p + a.coupling p

def eliminate (a : Network) (p : ℕ) : Network where
  nodes := a.nodes.erase p
  s i := a.s i + a.w i p * a.s p / a.diag p
  w i j := if i = j then 0 else a.w i j + a.w i p * a.w p j / a.diag p
  b i := a.b i + a.w i p * a.b p / a.diag p

def liftRow (a : Network) (p : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = p then (a.b p + ∑ j ∈ a.nodes.erase p, a.w p j * x j) / a.diag p
  else x i

/-- One copy of each undirected edge, ordered by its endpoint labels. -/
def edges (a : Network) : Finset (ℕ × ℕ) :=
  (a.nodes ×ˢ a.nodes).filter fun e => e.1 < e.2 ∧ a.w e.1 e.2 ≠ 0

/-- New edges, including those produced by fill, are counted at each individual step. -/
def SparseSteps (a : Network) : List ℕ → Prop
  | [] => True
  | p :: ps =>
    let b := a.eliminate p
    (b.edges \ a.edges).card ≤ 1 ∧ b.edges.card ≤ a.edges.card ∧
    SparseSteps b ps

/-- At most two distinct nonzero neighbors in the current graph, including fill. -/
def Legal (a : Network) : List ℕ → Prop
  | [] => True
  | p :: ps => p ∈ a.nodes ∧
      (∃ u v : ℕ, ∀ j ∈ a.nodes.erase p, j = u ∨ j = v ∨ a.w p j = 0) ∧
      Legal (a.eliminate p) ps

def reduceNet (a : Network) : List ℕ → Network
  | [] => a
  | p :: ps => reduceNet (a.eliminate p) ps

def recover (a : Network) : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], x => x
  | p :: ps, x => a.liftRow p (recover (a.eliminate p) ps x)

def loss (a : Network) : List ℕ → ℝ
  | [] => 0
  | p :: ps => a.s p ^ 2 / a.diag p + loss (a.eliminate p) ps

def SafePivots (a : Network) : List ℕ → Prop
  | [] => True
  | p :: ps => 0 < a.diag p ∧ 0 ≤ a.coupling p / a.diag p ∧
      a.coupling p / a.diag p < 1 ∧ SafePivots (a.eliminate p) ps

def KronData (a : Network) (ps : List ℕ) : Prop :=
  a.SDDM ∧ ps ≠ [] ∧ a.Legal ps

def Close (a : Network) (x y : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ a.nodes, |x i - y i| ≤ ε

end Network

end FloodLeanKronLtsNepinGuarantees
