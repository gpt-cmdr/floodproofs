module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Diagonally dominant operators and the fourth-kind Chebyshev smoother

The scalar recurrence follows Lottes (2023). With s = sin² φ it gives
(2k+1) sin φ · cheb s k = sin((2k+1)φ). The smoother is the matching vector
iteration from a zero guess for the operator scaled by its diagonal and by the
spectral bound 2.

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Strictly positive reaction or storage term in every row | abstract-input | Sddm | Drive one row toward zero and test a pure Neumann block |
| Exact symmetric nonnegative couplings with zero diagonal | abstract-input | Sddm | Perturb one coupling and check symmetry of the assembled matrix |
| Fixed spectral bound 2 with no safety factor or power iteration | abstract-input | smoother | Compare with an estimated upper bound that is too small |
| Exact diagonal division and exact matrix products | abstract-input | smoother | Repeat in single precision at high degree |
| Zero starting guess and fixed degree | startup-override | smoother | Start from a nonzero guess and vary the degree |
| Optimized coefficients of the fourth-kind family | skipped-branch | cheb | Compare the two coefficient sets at equal degree |
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

/-- Normalized fourth-kind residual polynomial. Every denominator is positive. -/
def cheb (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - 4 / 3 * s
  | k + 2 => (2 * (2 * (k : ℝ) + 3) * (1 - 2 * s) * cheb s (k + 1)
      - (2 * (k : ℝ) + 1) * cheb s k) / (2 * (k : ℝ) + 5)

variable {ι : Type}

/-- S is the positive row excess. W holds the off-diagonal couplings, whose
signs are reversed in the assembled matrix. -/
def Sddm (S : ι → ℝ) (W : ι → ι → ℝ) : Prop :=
  (∀ i, 0 < S i) ∧ (∀ i j, W i j = W j i) ∧ (∀ i j, 0 ≤ W i j) ∧ ∀ i, W i i = 0

variable [Fintype ι]

/-- The action of diag(S) + L(W), where L(W) is the weighted graph Laplacian. -/
def applyA (S : ι → ℝ) (W : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  S i * v i + ∑ j, W i j * (v i - v j)

/-- The diagonal entry. The first theorem checks this against applyA. -/
def diagA (S : ι → ℝ) (W : ι → ι → ℝ) (i : ι) : ℝ := S i + ∑ j, W i j

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

/-- k steps on the right side r from a zero guess, using only products with the
operator and division by its diagonal. -/
def smoother (S : ι → ℝ) (W : ι → ι → ℝ) (r : ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | 1 => fun i => 2 / 3 * (r i / diagA S W i)
  | k + 2 => fun i =>
      (2 * (2 * (k : ℝ) + 3) * (smoother S W r (k + 1) i
          + (r i - applyA S W (smoother S W r (k + 1)) i) / diagA S W i)
        - (2 * (k : ℝ) + 1) * smoother S W r k i) / (2 * (k : ℝ) + 5)

end FloodLeanChebEftDelestreBarriers
