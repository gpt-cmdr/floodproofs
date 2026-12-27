module

public import Mathlib.Basic.Real.Basic

/-!
# An exact cycle and a diagonal majorant for one stage

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Nonnegative band, storage, load and monotone conductance with slope and value bounds | abstract-input | Law, FaceData | Test a constant area and a kink near a band endpoint |
| Majorant of the dropped slope contribution | abstract-input | diagonal, damp | Test the threshold and a very large diagonal |
| Initial point in the band | startup-override | iterate | Try both endpoints and a root at the lower bound |
| Dry cells, outer stopping rules and multidimensional fluxes | skipped-branch | picard, damp | Compare residual and iterate error when the iteration cap is reached |

The cycle uses the fixed capped law on [1,2] with unit storage and load two.
The contraction model allows any law satisfying the stated band conditions.
Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

namespace Face

def InBand (x : ℝ) : Prop := 1 ≤ x ∧ x ≤ 2

def area (x : ℝ) : ℝ := min 1 (3 / 2 * (x - 1))

def picard (x : ℝ) : ℝ := 2 / (1 + area x)

structure Law where
  lo : ℝ
  hi : ℝ
  s : ℝ
  q : ℝ
  A : ℝ → ℝ
  cap : ℝ
  lip : ℝ

def capped : Law := ⟨1, 2, 1, 2, area, 1, 3 / 2⟩

def band (p : Law) (x : ℝ) : Prop := p.lo ≤ x ∧ x ≤ p.hi

def residual (p : Law) (x : ℝ) : ℝ := (p.s + p.A x) * x - p.q

/-- Endpoint residuals bracket a root. The ordered secant inequalities express
monotonicity and Lipschitz continuity without division at coincident stages. -/
def FaceData (p : Law) (M : ℝ) : Prop :=
  0 ≤ p.lo ∧ p.lo < p.hi ∧ 0 < p.s ∧ 0 ≤ p.lip ∧
  (∀ x, band p x → 0 ≤ p.A x ∧ p.A x ≤ p.cap) ∧
  (∀ x y, band p x → band p y → x ≤ y →
    p.A x ≤ p.A y ∧ p.A y - p.A x ≤ p.lip * (y - x)) ∧
  residual p p.lo ≤ 0 ∧ 0 ≤ residual p p.hi ∧ p.hi * p.lip ≤ M

def diagonal (p : Law) (M : ℝ) : ℝ := p.s + p.cap + M

def damp (p : Law) (M x : ℝ) : ℝ := x - residual p x / diagonal p M

def rho (p : Law) (M : ℝ) : ℝ := 1 - p.s / diagonal p M

def iterate (f : ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => f (iterate f x n)

def Converges (u : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |u n - x| < ε

end Face

end FloodLeanKronLtsNepinGuarantees
