module

public import Mathlib.Basic.Real.Basic

/-!
# Two storage cells with a frozen diffusive transfer

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Boundary probe required for L2 |
|---|---|---|---|
| Positive storages, conductance, base duration and substep count | abstract-input | DiffData | Compare equal storage and a much smaller coarse capacity |
| Hold the initial rate, accumulate a coarse debit and update the fine cell | startup-override | frozen, book | Compare one and four substeps after a jump in conductance |
| Rate refresh, pressure floors and rejected steps | skipped-branch | settle, implicitPair | Compare negative stage before clipping and a recomputed fine rate |

The two-cell comparison allows signed stages. Holding the initial rate for all
substeps reproduces one explicit update over the full duration. The example
uses nonnegative initial depths. Engine probes are prospective.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

structure Diffusion where
  sL : ℝ
  sR : ℝ
  w : ℝ
  dt : ℝ
  k : ℕ

namespace Diffusion

variable (d : Diffusion)

def duration : ℝ := (d.k : ℝ) * d.dt

def DiffData (l r : ℝ) : Prop :=
  0 < d.sL ∧ 0 < d.sR ∧ 0 < d.w ∧ 0 < d.dt ∧ 2 ≤ d.k ∧
  r < l ∧ d.sL < d.duration * d.w ∧ d.dt * d.w ≤ d.sR

/-- The first component is an accumulated volume. The second is the fine stage. -/
def book (l r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, r)
  | n + 1 =>
    let prev := book l r n
    let v := d.dt * d.w * (l - r)
    (prev.1 + v, prev.2 + v / d.sR)

def settle (l : ℝ) (ledger : ℝ × ℝ) : ℝ × ℝ :=
  (l - ledger.1 / d.sL, ledger.2)

def frozen (l r : ℝ) : ℝ × ℝ := d.settle l (d.book l r d.k)

def implicitPair (l r : ℝ) (z : ℝ × ℝ) : Prop :=
  d.sL * (z.1 - l) + d.duration * d.w * (z.1 - z.2) = 0 ∧
  d.sR * (z.2 - r) + d.duration * d.w * (z.2 - z.1) = 0

def exampleEdge : Diffusion := ⟨1, 2, 4, 1 / 8, 4⟩

end Diffusion

end FloodLeanKronLtsNepinGuarantees
