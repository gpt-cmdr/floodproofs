module

public import Mathlib.Tactic

/-!
# Spec `Common` (shared exact linear-algebra definitions for `differential_direct_pod`)

One compact home for every quadratic-form, Rayleigh-quotient, triangular-factor, and
piecewise-linear definition reused by theorems `DD.1`--`DD.6`. Matrices are exact real
functions `A : n → n → ℝ`; vectors are functions `x : n → ℝ`. Computable rational
checkers (`ratRayleighCheck`, `ratEnergyLeCheck`) live here so each soundness lemma is
proved once in `Proof/Common.lean` and concrete instances close by `decide`.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Exact real matrices/vectors (no IEEE-754 rounding, no pivot breakdown) | abstract-input | semi-implicit stage linear systems | `PENDING-L2: float residual and factor-reuse sweep` |
| Rational checkers over `Fin n → ℚ` (finite lists only) | abstract-input | concrete witness data | `PENDING-L2: rational-vs-float witness replay` |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanDifferentialDirectPod.Common

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Euclidean inner product `∑ i, u i * v i`. -/
def dot {n : Type*} [Fintype n] (u v : n → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Bilinear form `uᵀ A v`. -/
def bilin {n : Type*} [Fintype n] (A : n → n → ℝ) (u v : n → ℝ) : ℝ :=
  dot u (matVec A v)

/-- Quadratic form `xᵀ A x`. -/
def quadForm {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  bilin A x x

/-- Squared `A`-energy `‖x‖_A² = xᵀ A x`. -/
def energySq {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  quadForm A x

/-- Pointwise vector addition. -/
def vadd {n : Type*} (x y : n → ℝ) : n → ℝ := fun i => x i + y i

/-- Pointwise vector subtraction. -/
def vsub {n : Type*} (x y : n → ℝ) : n → ℝ := fun i => x i - y i

/-- Pointwise scalar multiplication of a vector. -/
def vsmul {n : Type*} (s : ℝ) (x : n → ℝ) : n → ℝ := fun i => s * x i

/-- Diagonal matrix with diagonal `d`. -/
def diagMat {n : Type*} [DecidableEq n] (d : n → ℝ) : n → n → ℝ :=
  fun i j => if i = j then d i else 0

/-- Diagonal quadratic form `∑ i, d i * (x i * x i)`. -/
def diagQuad {n : Type*} [Fintype n] (d x : n → ℝ) : ℝ :=
  ∑ i, d i * (x i * x i)

/-- Pointwise matrix addition. -/
def addMat {n : Type*} (A B : n → n → ℝ) : n → n → ℝ :=
  fun i j => A i j + B i j

/-- Pointwise scalar multiplication of a matrix. -/
def smulMat {n : Type*} (s : ℝ) (A : n → n → ℝ) : n → n → ℝ :=
  fun i j => s * A i j

/-- Matrix product `(A B) i j = ∑ k, A i k * B k j`. -/
def matMul {n : Type*} [Fintype n] (A B : n → n → ℝ) : n → n → ℝ :=
  fun i j => ∑ k, A i k * B k j

/-- Matrix transpose. -/
def transposeMat {n : Type*} (A : n → n → ℝ) : n → n → ℝ :=
  fun i j => A j i

/-- Symmetry predicate `A i j = A j i`. -/
def IsSymmetric {n : Type*} (A : n → n → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Positive-semidefiniteness: `0 ≤ xᵀ A x` for every `x`. -/
def IsPosSemidef {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  ∀ x : n → ℝ, 0 ≤ quadForm A x

/-- Strict positive-definiteness: `0 < xᵀ A x` for every nonzero `x`. -/
def IsStrictPosDef {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  ∀ x : n → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Lower triangularity on `Fin n`: entries strictly above the diagonal vanish. -/
def IsLowerTri {n : ℕ} (L : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, i < j → L i j = 0

/-- Subspace correction `U c = ∑ p, c p • U p` (pointwise). -/
def corrVec {n r : Type*} [Fintype r] (U : r → n → ℝ) (c : r → ℝ) : n → ℝ :=
  fun i => ∑ p, c p * U p i

/-- Projected (Ritz--Gram) matrix `(Uᵀ A U) p q = (U p)ᵀ A (U q)`. -/
def projMat {n r : Type*} [Fintype n] (U : r → n → ℝ) (A : n → n → ℝ) : r → r → ℝ :=
  fun p q => dot (U p) (matVec A (U q))

/-- Linear residual `r = b - A x`. -/
def residualVec {n : Type*} [Fintype n] (A : n → n → ℝ) (b x : n → ℝ) : n → ℝ :=
  fun i => b i - matVec A x i

end FloodLeanDifferentialDirectPod.Common

end

-- Computable rational checkers (soundness is proved once in `Proof/Common.lean`).
-- These live outside the noncomputable section so they compile to executable code.

namespace FloodLeanDifferentialDirectPod.Common

/-- Rational diagonal quadratic form `∑ i, d i * (x i * x i)` over `ℚ`. -/
def ratDiagQuad {n : ℕ} (d x : Fin n → ℚ) : ℚ :=
  ∑ i, d i * (x i * x i)

/-- Decidable Rayleigh-ratio bound check: every `d_k i / d_0 i` lies in `[lo, hi]`. -/
def ratRayleighCheck {n : ℕ} (d0 dk : Fin n → ℚ) (lo hi : ℚ) : Bool :=
  decide (∀ i, lo ≤ dk i / d0 i ∧ dk i / d0 i ≤ hi)

/-- Decidable diagonal-energy comparison `‖x‖²_D ≤ ‖y‖²_D` over `ℚ`. -/
def ratEnergyLeCheck {n : ℕ} (d x y : Fin n → ℚ) : Bool :=
  decide (ratDiagQuad d x ≤ ratDiagQuad d y)

end FloodLeanDifferentialDirectPod.Common
