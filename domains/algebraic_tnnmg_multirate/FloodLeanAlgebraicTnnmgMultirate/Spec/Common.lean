module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spec `Common` — Shared Exact-Arithmetic Primitives for `algebraic_tnnmg_multirate`

Centralized, reusable definitions shared across all three modules of
`FloodLeanAlgebraicTnnmgMultirate`:
1. Inner products, matrix-vector products, symmetric graph Laplacians, and Casulli's
   convex subgrid energy functional `Φ(η) = ∑_i Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η`.
2. Skew-symmetric face-flux predicates on arbitrary finite cell subsets.
3. Exact real and computable rational `θ`-method amplification factors `R_θ(z)`,
   Parareal error amplification factors `ρ(θ_F, θ_G, m, z)`, stiff-limit factors,
   and computable `Rat` witness checkers (proved sound once in `Proof/Common.lean`).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Common`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Exact real (`ℝ`) linear algebra and energy sums (omits IEEE-754 rounding and summation order) | abstract-input | Generic Casulli subgrid 2D diffusion-wave / TNNMG assembly (analytical L1 model) | `PENDING-L2: fp64/fp32 energy-monotone line-search parity sweep` |
| Exact rational `θ`-method stability factor `R_θ(z)` (scalar linear Dahlquist test problem; omits nonlinear stage-dependent conductance `C(η)` and non-normal advection) | abstract-input | Linearized stiff diffusion-wave modal analysis (analytical L1 model) | `PENDING-L2: nonlinear multirate & Parareal modal-spectrum sweep` |
-/

@[expose] public section

namespace FloodLeanAlgebraicTnnmgMultirate.Common

/-! ### Computable rational (`ℚ`) primitives & witness checkers -/

/-- Computable rational `θ`-method amplification factor `R_θ(z) = (1 - (1 - θ) z) / (1 + θ z)`. -/
def thetaAmpRat (θ z : ℚ) : ℚ :=
  (1 - (1 - θ) * z) / (1 + θ * z)

/-- Computable rational stiff-limit same-`θ` Parareal factor `(a + a^m) / (1 - a)`
with `a = (1 - θ) / θ` (valid for even `m ≥ 2` and `1/2 < θ < 1`). -/
def stiffLimitAmpRat (θ : ℚ) (m : ℕ) : ℚ :=
  let a := (1 - θ) / θ
  (a + a ^ m) / (1 - a)

/-- Computable rational Gander–Vandewalle Parareal amplification factor
`|R_{θF}(z)^m - R_{θG}(m z)| / (1 - |R_{θG}(m z)|)`. -/
def pararealRhoRat (θF θG : ℚ) (m : ℕ) (z : ℚ) : ℚ :=
  |thetaAmpRat θF z ^ m - thetaAmpRat θG ((m : ℚ) * z)| /
    (1 - |thetaAmpRat θG ((m : ℚ) * z)|)

/-- Computable `Rat` checker witnessing stiff-limit divergence `1 < stiffLimitAmpRat θ m`
for `1/2 < θ < 1`. Proved sound once in `Proof/Common.lean`. -/
def checkStiffDivergenceRat (θ : ℚ) (m : ℕ) : Bool :=
  decide ((1 / 2 : ℚ) < θ) && decide (θ < 1) && decide (1 < stiffLimitAmpRat θ m)

/-- Computable `Rat` checker witnessing finite-`z` same-`θ` Parareal divergence
`1 < pararealRhoRat θ θ m z`. Proved sound once in `Proof/Common.lean`. -/
def checkFinitePararealDivergenceRat (θ : ℚ) (m : ℕ) (z : ℚ) : Bool :=
  decide (0 < θ) && decide (0 < z) &&
    decide (|thetaAmpRat θ ((m : ℚ) * z)| < 1) &&
    decide (1 < pararealRhoRat θ θ m z)

/-- Computable `Rat` multirate flux-register global balance residual across `m` fine sub-steps. -/
def multirateBalanceDefectRat (m : ℕ) (dt vInitF vInitC srcC : ℚ)
    (srcF qIf : List ℚ) : ℚ :=
  let reg := (qIf.map (fun q => dt * q)).sum
  let fineSrc := (srcF.map (fun b => dt * b)).sum
  let vFinalF := vInitF + fineSrc - reg
  let vFinalC := vInitC + (m : ℚ) * dt * srcC + reg
  (vFinalF + vFinalC) - (vInitF + vInitC + fineSrc + (m : ℚ) * dt * srcC)

/-- Computable `Rat` checker for zero multirate flux-register conservation defect. -/
def checkMultirateBalanceRat (m : ℕ) (dt vInitF vInitC srcC : ℚ)
    (srcF qIf : List ℚ) : Bool :=
  decide (multirateBalanceDefectRat m dt vInitF vInitC srcC srcF qIf = 0)

/-! ### Exact real (`ℝ`) primitives -/

noncomputable section

open Finset

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def dot {n : Type*} [Fintype n] (u v : n → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Matrix-vector product `(A x)_i = ∑ j, A i j * x j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Weighted graph Laplacian `L_C` induced by face conductances `C : n → n → ℝ`:
diagonal `∑_{k ≠ i} C i k`, off-diagonal `-C i j`. -/
def graphLaplacian {n : Type*} [Fintype n] [DecidableEq n] (C : n → n → ℝ) : n → n → ℝ :=
  fun i j =>
    if i = j then ∑ k ∈ Finset.univ.erase i, C i k else -C i j

/-- Casulli's convex energy functional
`Φ(η) = ∑_i Ψ_i(η_i) + (1/2) ηᵀ L_C η - bᵀ η`,
where `Ψ_i` is the convex antiderivative of cell `i`'s monotone subgrid volume `V_i`. -/
def casulliEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) : ℝ :=
  (∑ i, Ψ i (η i)) + (1 / 2) * quadForm (graphLaplacian C) η - dot b η

/-- Nonlinear residual (subgradient) of Casulli's energy:
`(∇Φ(η))_i = V_i(η_i) + (L_C η)_i - b_i`. -/
def casulliGrad {n : Type*} [Fintype n] [DecidableEq n]
    (V : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) (i : n) : ℝ :=
  V i (η i) + matVec (graphLaplacian C) η i - b i

/-- Stationarity predicate: `η` solves the nonlinear Casulli balance `∇Φ(η) = 0`. -/
def IsStationary {n : Type*} [Fintype n] [DecidableEq n]
    (V : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) : Prop :=
  ∀ i, casulliGrad V C b η i = 0

/-- Skew-symmetry of pairwise face fluxes `q` restricted to a finite cell subset `S`. -/
def IsSkewOn {n : Type*} (S : Finset n) (q : n → n → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, q i j = -q j i

/-- Real `θ`-method stability function `R_θ(z) = (1 - (1 - θ) z) / (1 + θ z)`. -/
def thetaAmp (θ z : ℝ) : ℝ :=
  (1 - (1 - θ) * z) / (1 + θ * z)

/-- Real stiff-limit same-`θ` Parareal amplification factor `(a + a^m) / (1 - a)`
where `a = (1 - θ) / θ`. -/
def stiffLimitAmp (θ : ℝ) (m : ℕ) : ℝ :=
  let a := (1 - θ) / θ
  (a + a ^ m) / (1 - a)

/-- Real Gander–Vandewalle Parareal error amplification factor
`|R_{θF}(z)^m - R_{θG}(m z)| / (1 - |R_{θG}(m z)|)`. -/
def pararealRho (θF θG : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  |thetaAmp θF z ^ m - thetaAmp θG ((m : ℝ) * z)| /
    (1 - |thetaAmp θG ((m : ℝ) * z)|)

end

end FloodLeanAlgebraicTnnmgMultirate.Common
