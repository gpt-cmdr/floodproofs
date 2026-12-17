module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.AlgebraicTnnmgDescent

/-! Frozen challenge statements for `AlgebraicTnnmgDescent` (`TM.1`–`TM.2`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent

/-- TM.1a Global optimality of stationary points for Casulli's convex energy:
every stationary state `∇Φ(ηStar) = 0` is a global minimizer of `Φ`. -/
theorem casulli_stationary_is_global_min {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b ηStar η : n → ℝ)
    (h : CasulliEnergyValid Ψ V C)
    (hStat : IsStationary V C b ηStar) :
    casulliEnergy Ψ C b ηStar ≤ casulliEnergy Ψ C b η := sorry

/-- TM.1b Energy-monotone line-search admissibility for any algebraic coarse correction `P c`
(e.g., frozen-`P` AMG V-cycle): `guardedAlpha` always produces an admissible step `α` with
`Φ(ηTilde + α P c) ≤ Φ(ηTilde)`. -/
theorem tnnmg_guarded_coarse_monotone {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b ηTilde : n → ℝ)
    (P : n → m → ℝ) (c : m → ℝ) (α₀ : ℝ) :
    IsMonotoneLineSearch Ψ C b ηTilde P c (guardedAlpha Ψ C b ηTilde P c α₀) := sorry

/-- TM.1 Algebraic TNNMG composite descent step: composing (a) a monotone nonlinear smoother `S`
with (b) ANY algebraic coarse correction `η' = S η + α P c` satisfying an energy-monotone
line search yields global energy non-increase everywhere and STRICT global energy descent
`Φ(η') < Φ(η)` at every non-stationary point `¬ IsStationary V C b η`. -/
theorem tnnmg_composite_strict_descent {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ)
    (_h : CasulliEnergyValid Ψ V C)
    (S : (n → ℝ) → (n → ℝ)) (hS : IsMonotoneSmoother Ψ V C b S)
    (P : n → m → ℝ) (c : m → ℝ) (α : ℝ) (η : n → ℝ)
    (hLS : IsMonotoneLineSearch Ψ C b (S η) P c α) :
    casulliEnergy Ψ C b (coarseCorrected (S η) P c α) ≤ casulliEnergy Ψ C b η ∧
    (¬ IsStationary V C b η →
      casulliEnergy Ψ C b (coarseCorrected (S η) P c α) < casulliEnergy Ψ C b η) := sorry

/-- TM.2a Exact decoupling identity on any independent color set `S`:
updating all `i ∈ S` simultaneously changes global energy `Φ` by the exact sum of the
independent 1D scalar energy changes `φ_i(η; t_i) - φ_i(η; η_i)`. -/
theorem multicolor_decoupling_identity {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b η t : n → ℝ) (S : Finset n)
    (h : CasulliEnergyValid Ψ V C)
    (hIndep : IsIndependentColorSet C S) :
    casulliEnergy Ψ C b (colorUpdate S η t) - casulliEnergy Ψ C b η =
      ∑ i ∈ S, (scalarEnergy1D Ψ C b η i (t i) - scalarEnergy1D Ψ C b η i (η i)) := sorry

/-- TM.2b Simultaneous minimization equivalence on an independent color set `S`:
`t` minimizes `Φ(colorUpdate S η ·)` over all simultaneous updates iff each `t i` (`i ∈ S`)
minimizes its independent 1D scalar subproblem `scalarEnergy1D Ψ C b η i`. -/
theorem multicolor_simultaneous_min_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b η t : n → ℝ) (S : Finset n)
    (h : CasulliEnergyValid Ψ V C)
    (hIndep : IsIndependentColorSet C S) :
    (∀ t' : n → ℝ,
      casulliEnergy Ψ C b (colorUpdate S η t) ≤ casulliEnergy Ψ C b (colorUpdate S η t')) ↔
    (∀ i ∈ S, ∀ x : ℝ,
      scalarEnergy1D Ψ C b η i (t i) ≤ scalarEnergy1D Ψ C b η i x) := sorry

/-- TM.2 Multicolor nonlinear coordinate descent soundness: on any independent color set `S`
under strict convexity `CasulliStrictConvex`, solving each vertex's independent 1D stationary
equation `Is1DStationary` simultaneously never increases `Φ`, attains equality iff `t = η` on `S`,
and strictly decreases `Φ` whenever any `i₀ ∈ S` is non-stationary. -/
theorem multicolor_coordinate_descent_strict {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b η t : n → ℝ) (S : Finset n)
    (h : CasulliStrictConvex Ψ V C)
    (hIndep : IsIndependentColorSet C S)
    (h1D : ∀ i ∈ S, Is1DStationary V C b η i (t i)) :
    casulliEnergy Ψ C b (colorUpdate S η t) ≤ casulliEnergy Ψ C b η ∧
    (casulliEnergy Ψ C b (colorUpdate S η t) = casulliEnergy Ψ C b η → ∀ i ∈ S, t i = η i) ∧
    ((∃ i₀ ∈ S, casulliGrad V C b η i₀ ≠ 0) →
      casulliEnergy Ψ C b (colorUpdate S η t) < casulliEnergy Ψ C b η) := sorry

/-- TM.2c Full multicolor sweep soundness (bridging `TM.2` directly into `TM.1`):
composing parallel independent-set 1D solves over all classes of a proper `k`-coloring
produces an `IsMonotoneSmoother`, licensing massively parallel GPU smoothing inside TNNMG. -/
theorem multicolor_sweep_is_monotone_smoother {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ) (k : ℕ) (col : n → Fin k)
    (h : CasulliStrictConvex Ψ V C)
    (hCol : ProperColoring C k col)
    (step1D : (n → ℝ) → n → ℝ)
    (hStep : ∀ η i, Is1DStationary V C b η i (step1D η i)) :
    IsMonotoneSmoother Ψ V C b (fullColorSweep k col step1D) := sorry

/-- TM.2d Counterexample without graph coloring (non-independent simultaneous update):
on a coupled 2-cell mesh (`C 0 1 = 1 > 0`), simultaneous updates that strictly decrease
BOTH independent 1D scalar energies (`1.55 → 0.2`) strictly increase global Casulli energy
(`2.1 → 8.4`). -/
theorem coupled_uncolored_update_increases_energy :
    ∃ (Ψ V : Fin 2 → ℝ → ℝ) (C : Fin 2 → Fin 2 → ℝ) (b η t : Fin 2 → ℝ),
      CasulliStrictConvex Ψ V C ∧
      ¬ IsIndependentColorSet C Finset.univ ∧
      (∀ i : Fin 2, scalarEnergy1D Ψ C b η i (t i) < scalarEnergy1D Ψ C b η i (η i)) ∧
      casulliEnergy Ψ C b η < casulliEnergy Ψ C b (colorUpdate Finset.univ η t) := sorry

end FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent
