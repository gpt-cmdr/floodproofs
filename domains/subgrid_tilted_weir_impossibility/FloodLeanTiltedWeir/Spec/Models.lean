module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scalar modes, a wet affine strip and a rectangular dry crest

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Stage count and imaginary frequency | abstract-input | rkl2 | Compare stages 2, 3, 4 and 32 at shrinking steps |
| Scalar decay rate times step | abstract-input | ros2 | Sweep zero, the minimum and the stiff tail |
| External mask and two-step initial history | startup-override | step | Replay two explicit steps then one implicit step on a difference mode |
| Clipping, drag and adaptive selection | skipped-branch | step | Compare fixed masks against a forced mask sequence with and without drag |
| Affine bed, stage and positive length | abstract-input | Wet | Vary tilt from a lake to a uniform sheet and check a zero endpoint |
| Partially flooded strips | skipped-branch | volume | Cut a strip at its shoreline before integrating |
| Unit width, positive area and celerity | abstract-input | Crest | Approach zero depth at fixed Froude number and compare both fluxes |
| Stationary wave assigned outside the incoming branch | skipped-branch | fwave | Compare one-sided traces and the exact sonic branch |

These are closed mathematical models. No compiled solver is bound to these definitions.
-/

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

def Stages (s : ℕ) : Prop := 2 ≤ s

def orderFactor (s : ℕ) : ℝ := (s : ℝ) ^ 2 + s

/-- Ordinary Legendre polynomials, with degree n + 2 computed from the previous two. -/
def legendreP : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x =>
    ((2 * (n : ℂ) + 3) * x * legendreP (n + 1) x - ((n : ℂ) + 1) * legendreP n x) /
      ((n : ℂ) + 2)

/-- Second-order RKL stability polynomial with the standard affine argument. -/
def rkl2 (s : ℕ) (z : ℂ) : ℂ :=
  let N : ℂ := (orderFactor s : ℂ)
  let b : ℂ := (N - 2) / (2 * N)
  let w : ℂ := 4 / (N - 2)
  (1 - b) + b * legendreP s (1 + w * z)

def quartic (s : ℕ) : ℝ :=
  let N := orderFactor s
  1 / 4 - 2 * (N - 6) / (9 * (N - 2)) + (N - 6) * (N - 12) / (36 * (N - 2) ^ 2)

def Stiff (z : ℝ) : Prop := z ≤ 0

def gamma : ℝ := 1 - 1 / Real.sqrt 2

def ros2 (z : ℝ) : ℝ := (1 + (1 - 2 * gamma) * z) / (1 - gamma * z) ^ 2

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def Mode (d : ℝ) : Prop := d = 6 / 5

def step (θ d : ℝ) : Mat :=
  !![(2 - (1 - θ) * d) / (1 + θ * d), -1 / (1 + θ * d); 1, 0]

/-- Characteristic equation over the complex numbers for a real 2 × 2 matrix. -/
def Root (A : Mat) (z : ℂ) : Prop :=
  z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0

/-- Coordinates are relative to the cell center. The bed derivative is -b. -/
def bed (z b x : ℝ) : ℝ := z - b * x

/-- Here g is the surface slope. Gravity is factored out of the strip balance. -/
def depth (z b c g x : ℝ) : ℝ := c + g * x - bed z b x

def Wet (L z b c g : ℝ) : Prop :=
  0 < L ∧ 0 ≤ depth z b c g (-L / 2) ∧ 0 ≤ depth z b c g (L / 2)

def volume (L left right : ℝ) : ℝ := L * (left + right) / 2

/-- Hydrostatic thrust per unit width, with gravitational acceleration normalized to one. -/
def thrust (h : ℝ) : ℝ := h ^ 2 / 2

def Crest (a u c : ℝ) : Prop := 0 < a ∧ 0 < c ∧ 0 ≤ u ∧ u ≤ c

def capacity (f : ℝ) : ℝ := f / Real.sqrt ((1 + f ^ 2 / 2) ^ 3)

/-- Wet left, dry right. Use the left fluctuation continued from u < c. -/
def fwave (a u c : ℝ) : ℝ :=
  let l := u - c
  let r := u + 2 * c
  a * u + (r * (-a * u) - (-a * u ^ 2 - a * c ^ 2 / 2)) / (r - l)

/-- HLL intermediate flux with the same speeds and zero right state. -/
def hll (a u c : ℝ) : ℝ :=
  let l := u - c
  let r := u + 2 * c
  (r * (a * u) + l * r * (-a)) / (r - l)

end FloodLeanTiltedWeir
