module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.AlgebraicTnnmgDescent
public import FloodLeanAlgebraicTnnmgMultirate.Proof.Common

/-!
# Proof `AlgebraicTnnmgDescent` (`TM.1`–`TM.2`)

Proof plan — `AlgebraicTnnmgDescent` (`TM.1`–`TM.2`)
Strategy: Reuse `casulliEnergy_diff`, `matVec_graphLaplacian`, and `quadForm_graphLaplacian_nonneg`
from `Proof/Common.lean`. Global optimality of stationary points follows immediately from first-order
subgradient convexity plus graph-Laplacian PSD. Composite TNNMG strict descent composes any monotone
nonlinear smoother with any energy-monotone coarse line search. Multicolor decoupling uses
`IsIndependentColorSet` to annihilate all cross terms in `quadForm (graphLaplacian C) d`, reducing
`Φ(colorUpdate S η t) - Φ(η)` identically to `∑_{i ∈ S} (φ_i(η; t_i) - φ_i(η; η_i))`; strict convexity
then yields strict decrease whenever any `i₀ ∈ S` is non-stationary, and `List` induction lifts this
to a full `k`-color sweep (`IsMonotoneSmoother`).
Lemmas: `casulli_stationary_is_global_min` (proved) · `tnnmg_guarded_coarse_monotone` (proved) ·
  `tnnmg_composite_strict_descent` (proved) · `multicolor_decoupling_identity` (proved) ·
  `multicolor_simultaneous_min_iff` (proved) · `multicolor_coordinate_descent_strict` (proved) ·
  `multicolor_sweep_is_monotone_smoother` (proved) · `coupled_uncolored_update_increases_energy` (proved)
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Exact subgrid convexity with strict cell potential curvature and exact 1D
scalar subproblem solves are assumed; dry flat plateaus (`dV/dη = 0`), inexact 1D Newton tolerances,
and floating-point line-search cancellation remain PENDING-L2.
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent

/-- TM.1a Global optimality of stationary points for Casulli's convex energy:
every stationary state `∇Φ(ηStar) = 0` is a global minimizer of `Φ`. -/
theorem casulli_stationary_is_global_min {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b ηStar η : n → ℝ)
    (h : CasulliEnergyValid Ψ V C)
    (hStat : IsStationary V C b ηStar) :
    casulliEnergy Ψ C b ηStar ≤ casulliEnergy Ψ C b η := by
  let d : n → ℝ := fun i => η i - ηStar i
  have hη : (fun i => ηStar i + d i) = η := by
    funext i; dsimp only [d]; ring
  have hdiff := casulliEnergy_diff Ψ C h.hCSymm b ηStar d
  rw [hη] at hdiff
  have hsub : ∑ i : n, V i (ηStar i) * d i ≤ ∑ i : n, (Ψ i (η i) - Ψ i (ηStar i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := h.hSubgrad i (ηStar i) (η i)
    dsimp only [d]
    linarith
  have hgrad0 :
      (∑ i : n, V i (ηStar i) * d i) +
        dot d (fun i => matVec (graphLaplacian C) ηStar i - b i) = 0 := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : V i (ηStar i) + matVec (graphLaplacian C) ηStar i - b i = 0 := hStat i
    have : V i (ηStar i) * d i + d i * (matVec (graphLaplacian C) ηStar i - b i) =
        d i * (V i (ηStar i) + matVec (graphLaplacian C) ηStar i - b i) := by ring
    rw [this, hs, mul_zero]
  have hquad : 0 ≤ quadForm (graphLaplacian C) d :=
    quadForm_graphLaplacian_nonneg C h.hCSymm h.hCNonneg d
  have hpsi_eq : ∑ i : n, (Ψ i (ηStar i + d i) - Ψ i (ηStar i)) =
      ∑ i : n, (Ψ i (η i) - Ψ i (ηStar i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; congr 1; dsimp only [d]; ring
  rw [hpsi_eq] at hdiff
  linarith

/-- TM.1b Energy-monotone line-search admissibility for any algebraic coarse correction `P c`
(e.g., frozen-`P` AMG V-cycle): `guardedAlpha` always produces an admissible step `α` with
`Φ(ηTilde + α P c) ≤ Φ(ηTilde)`. -/
theorem tnnmg_guarded_coarse_monotone {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (b ηTilde : n → ℝ)
    (P : n → m → ℝ) (c : m → ℝ) (α₀ : ℝ) :
    IsMonotoneLineSearch Ψ C b ηTilde P c (guardedAlpha Ψ C b ηTilde P c α₀) := by
  unfold IsMonotoneLineSearch guardedAlpha
  split_ifs with hle
  · exact hle
  · have h0 : coarseCorrected ηTilde P c 0 = ηTilde := by
      funext i; unfold coarseCorrected; ring
    rw [h0]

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
      casulliEnergy Ψ C b (coarseCorrected (S η) P c α) < casulliEnergy Ψ C b η) :=
  ⟨le_trans hLS (hS.1 η), fun hns => lt_of_le_of_lt hLS (hS.2 η hns)⟩

/-- TM.2a Exact decoupling identity on any independent color set `S`:
updating all `i ∈ S` simultaneously changes global energy `Φ` by the exact sum of the
independent 1D scalar energy changes `φ_i(η; t_i) - φ_i(η; η_i)`. -/
theorem multicolor_decoupling_identity {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b η t : n → ℝ) (S : Finset n)
    (h : CasulliEnergyValid Ψ V C)
    (hIndep : IsIndependentColorSet C S) :
    casulliEnergy Ψ C b (colorUpdate S η t) - casulliEnergy Ψ C b η =
      ∑ i ∈ S, (scalarEnergy1D Ψ C b η i (t i) - scalarEnergy1D Ψ C b η i (η i)) := by
  let d : n → ℝ := fun i => if i ∈ S then t i - η i else 0
  have hupd : colorUpdate S η t = fun i => η i + d i := by
    funext i
    unfold colorUpdate
    dsimp only [d]
    split_ifs <;> ring
  rw [hupd, casulliEnergy_diff Ψ C h.hCSymm b η d]
  have hpsi : ∑ i : n, (Ψ i (η i + d i) - Ψ i (η i)) = ∑ i ∈ S, (Ψ i (t i) - Ψ i (η i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [d]; rw [ite_eq_left hi]; congr 1; congr 1; ring
    · intro i _ hiS
      dsimp only [d]; rw [ite_eq_right hiS, add_zero, sub_self]
  have hdot : dot d (fun i => matVec (graphLaplacian C) η i - b i) =
      ∑ i ∈ S, (t i - η i) * (matVec (graphLaplacian C) η i - b i) := by
    unfold dot
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [d]; rw [ite_eq_left hi]
    · intro i _ hiS
      dsimp only [d]; rw [ite_eq_right hiS, zero_mul]
  have hquad : quadForm (graphLaplacian C) d =
      ∑ i ∈ S, graphLaplacian C i i * (t i - η i) ^ 2 := by
    unfold quadForm
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · dsimp only [d]; rw [ite_eq_left hi]; ring
      · intro j _ hji
        by_cases hjS : j ∈ S
        · have hC0 : C i j = 0 := hIndep i hi j hjS (Ne.symm hji)
          unfold graphLaplacian
          rw [ite_eq_right (Ne.symm hji), hC0]
          ring
        · dsimp only [d]; rw [ite_eq_right hjS]; ring
      · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
    · intro i _ hiS
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [d]; rw [ite_eq_right hiS]; ring
  rw [hpsi, hdot, hquad, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matVec_graphLaplacian]
  unfold scalarEnergy1D
  ring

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
      scalarEnergy1D Ψ C b η i (t i) ≤ scalarEnergy1D Ψ C b η i x) := by
  constructor
  · intro hmin i hi x
    let t' : n → ℝ := Function.update t i x
    have hle := hmin t'
    have hd1 := multicolor_decoupling_identity Ψ V C b η t S h hIndep
    have hd2 := multicolor_decoupling_identity Ψ V C b η t' S h hIndep
    have hsum :
        ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) ≤
          ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t' j) - scalarEnergy1D Ψ C b η j (η j)) := by
      linarith
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi] at hsum
    have herase :
        ∑ j ∈ S.erase i, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) =
          ∑ j ∈ S.erase i, (scalarEnergy1D Ψ C b η j (t' j) - scalarEnergy1D Ψ C b η j (η j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      dsimp only [t']
      rw [Function.update_of_ne hji]
    have hti : t' i = x := Function.update_self i x t
    rw [herase, hti] at hsum
    linarith
  · intro h1D t'
    have hd1 := multicolor_decoupling_identity Ψ V C b η t S h hIndep
    have hd2 := multicolor_decoupling_identity Ψ V C b η t' S h hIndep
    have hsum :
        ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) ≤
          ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t' j) - scalarEnergy1D Ψ C b η j (η j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      linarith [h1D j hj (t' j)]
    linarith

private lemma scalarEnergy1D_sub_at_stationary {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b η : n → ℝ) (i : n) (t : ℝ)
    (h1D : Is1DStationary V C b η i t) :
    scalarEnergy1D Ψ C b η i (η i) - scalarEnergy1D Ψ C b η i t =
      (Ψ i (η i) - (Ψ i t + V i t * (η i - t))) +
        (1 / 2) * graphLaplacian C i i * (η i - t) ^ 2 := by
  unfold scalarEnergy1D
  unfold Is1DStationary at h1D
  rw [← h1D]
  ring

private lemma graphLaplacian_diag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → n → ℝ) (hCNonneg : ∀ i j, 0 ≤ C i j) (i : n) :
    0 ≤ graphLaplacian C i i := by
  unfold graphLaplacian
  rw [ite_eq_left rfl]
  exact Finset.sum_nonneg fun k _ => hCNonneg i k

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
      casulliEnergy Ψ C b (colorUpdate S η t) < casulliEnergy Ψ C b η) := by
  have hdec := multicolor_decoupling_identity Ψ V C b η t S h.hValid hIndep
  have hterm_le : ∀ i ∈ S, scalarEnergy1D Ψ C b η i (t i) - scalarEnergy1D Ψ C b η i (η i) ≤ 0 := by
    intro i hi
    have hdiff := scalarEnergy1D_sub_at_stationary Ψ V C b η i (t i) (h1D i hi)
    have hsg := h.hValid.hSubgrad i (t i) (η i)
    have hdiag := graphLaplacian_diag_nonneg C h.hValid.hCNonneg i
    have hsq : 0 ≤ (1 / 2) * graphLaplacian C i i * (η i - t i) ^ 2 := by positivity
    linarith
  have hterm_lt : ∀ i ∈ S, t i ≠ η i →
      scalarEnergy1D Ψ C b η i (t i) - scalarEnergy1D Ψ C b η i (η i) < 0 := by
    intro i hi hne
    have hdiff := scalarEnergy1D_sub_at_stationary Ψ V C b η i (t i) (h1D i hi)
    have hsg := h.hStrict i (t i) (η i) hne
    have hdiag := graphLaplacian_diag_nonneg C h.hValid.hCNonneg i
    have hsq : 0 ≤ (1 / 2) * graphLaplacian C i i * (η i - t i) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ∑ i ∈ S, (scalarEnergy1D Ψ C b η i (t i) - scalarEnergy1D Ψ C b η i (η i)) ≤ 0 :=
      Finset.sum_nonpos hterm_le
    linarith
  · intro heq i hi
    by_contra hne
    have hlt_i := hterm_lt i hi hne
    have hsum_lt :
        ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) < 0 := by
      rw [← Finset.add_sum_erase _ _ hi]
      have hrest :
          ∑ j ∈ S.erase i, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) ≤ 0 :=
        Finset.sum_nonpos fun j hj => hterm_le j (Finset.mem_of_mem_erase hj)
      linarith
    linarith
  · rintro ⟨i₀, hi₀S, hgrad⟩
    have hne : t i₀ ≠ η i₀ := by
      intro heq
      have h1 := h1D i₀ hi₀S
      unfold Is1DStationary at h1
      rw [heq] at h1
      apply hgrad
      unfold casulliGrad
      rw [matVec_graphLaplacian]
      linarith
    have hlt_i := hterm_lt i₀ hi₀S hne
    have hsum_lt :
        ∑ j ∈ S, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) < 0 := by
      rw [← Finset.add_sum_erase _ _ hi₀S]
      have hrest :
          ∑ j ∈ S.erase i₀, (scalarEnergy1D Ψ C b η j (t j) - scalarEnergy1D Ψ C b η j (η j)) ≤ 0 :=
        Finset.sum_nonpos fun j hj => hterm_le j (Finset.mem_of_mem_erase hj)
      linarith
    linarith

private lemma multicolorSweep_nonincreasing {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ)
    (h : CasulliStrictConvex Ψ V C)
    (step1D : (n → ℝ) → n → ℝ)
    (hStep : ∀ η i, Is1DStationary V C b η i (step1D η i))
    (colors : List (Finset n))
    (hIndep : ∀ S ∈ colors, IsIndependentColorSet C S) :
    ∀ η, casulliEnergy Ψ C b (multicolorSweep step1D colors η) ≤ casulliEnergy Ψ C b η := by
  induction colors with
  | nil => intro η; exact le_rfl
  | cons S rest ih =>
    intro η
    unfold multicolorSweep colorSweepStep
    have hS_le : casulliEnergy Ψ C b (colorUpdate S η (step1D η)) ≤ casulliEnergy Ψ C b η :=
      (multicolor_coordinate_descent_strict Ψ V C b η (step1D η) S h
        (hIndep S (by simp)) (fun i _ => hStep η i)).1
    have hrest_le := ih (fun T hT => hIndep T (List.mem_cons_of_mem S hT))
      (colorUpdate S η (step1D η))
    exact le_trans hrest_le hS_le

private lemma multicolorSweep_strict_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ)
    (h : CasulliStrictConvex Ψ V C)
    (step1D : (n → ℝ) → n → ℝ)
    (hStep : ∀ η i, Is1DStationary V C b η i (step1D η i))
    (colors : List (Finset n))
    (hIndep : ∀ S ∈ colors, IsIndependentColorSet C S) :
    ∀ η, (∃ S ∈ colors, ∃ i ∈ S, casulliGrad V C b η i ≠ 0) →
      casulliEnergy Ψ C b (multicolorSweep step1D colors η) < casulliEnergy Ψ C b η := by
  induction colors with
  | nil =>
    intro η hEx
    rcases hEx with ⟨S, hS, _⟩
    simp at hS
  | cons S rest ih =>
    intro η hEx
    unfold multicolorSweep colorSweepStep
    have hS_indep : IsIndependentColorSet C S := hIndep S (by simp)
    have hrest_indep : ∀ T ∈ rest, IsIndependentColorSet C T :=
      fun T hT => hIndep T (List.mem_cons_of_mem S hT)
    have hS_res := multicolor_coordinate_descent_strict Ψ V C b η (step1D η) S h
      hS_indep (fun i _ => hStep η i)
    by_cases hlt : casulliEnergy Ψ C b (colorUpdate S η (step1D η)) < casulliEnergy Ψ C b η
    · have hrest_le := multicolorSweep_nonincreasing Ψ V C b h step1D hStep rest hrest_indep
        (colorUpdate S η (step1D η))
      exact lt_of_le_of_lt hrest_le hlt
    · have heq : casulliEnergy Ψ C b (colorUpdate S η (step1D η)) = casulliEnergy Ψ C b η :=
        le_antisymm hS_res.1 (le_of_not_gt hlt)
      have hfix : colorUpdate S η (step1D η) = η := by
        funext j
        unfold colorUpdate
        split_ifs with hj
        · exact hS_res.2.1 heq j hj
        · rfl
      rw [hfix]
      rcases hEx with ⟨T, hT, i₀, hi₀T, hgrad⟩
      rcases List.mem_cons.mp hT with rfl | hTrest
      · exact absurd (hS_res.2.2 ⟨i₀, hi₀T, hgrad⟩) hlt
      · exact ih hrest_indep η ⟨T, hTrest, i₀, hi₀T, hgrad⟩

/-- TM.2c Full multicolor sweep soundness (bridging `TM.2` directly into `TM.1`):
composing parallel independent-set 1D solves over all classes of a proper `k`-coloring
produces an `IsMonotoneSmoother`, licensing massively parallel GPU smoothing inside TNNMG. -/
theorem multicolor_sweep_is_monotone_smoother {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ V : n → ℝ → ℝ) (C : n → n → ℝ) (b : n → ℝ) (k : ℕ) (col : n → Fin k)
    (h : CasulliStrictConvex Ψ V C)
    (hCol : ProperColoring C k col)
    (step1D : (n → ℝ) → n → ℝ)
    (hStep : ∀ η i, Is1DStationary V C b η i (step1D η i)) :
    IsMonotoneSmoother Ψ V C b (fullColorSweep k col step1D) := by
  let colors : List (Finset n) := (List.finRange k).map (colorClass k col)
  have hIndep : ∀ S ∈ colors, IsIndependentColorSet C S := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨c, _, rfl⟩
    intro i hi j hj hij
    unfold colorClass at hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hCne
    exact hCol.hProper i j hij hCne (hi.trans hj.symm)
  constructor
  · intro η
    unfold fullColorSweep
    exact multicolorSweep_nonincreasing Ψ V C b h step1D hStep colors hIndep η
  · intro η hns
    unfold fullColorSweep
    have hEx : ∃ i, casulliGrad V C b η i ≠ 0 := by
      unfold IsStationary at hns
      exact not_forall.mp hns
    rcases hEx with ⟨i₀, hi₀⟩
    refine multicolorSweep_strict_of_mem Ψ V C b h step1D hStep colors hIndep η ?_
    refine ⟨colorClass k col (col i₀), ?_, i₀, ?_, hi₀⟩
    · exact List.mem_map.mpr ⟨col i₀, List.mem_finRange (col i₀), rfl⟩
    · unfold colorClass; simp

/-- TM.2d Counterexample without graph coloring (non-independent simultaneous update):
on a coupled 2-cell mesh (`C 0 1 = 1 > 0`), simultaneous updates that strictly decrease
BOTH independent 1D scalar energies (`1.55 → 0.2`) strictly increase global Casulli energy
(`2.1 → 8.4`). -/
theorem coupled_uncolored_update_increases_energy :
    ∃ (Ψ V : Fin 2 → ℝ → ℝ) (C : Fin 2 → Fin 2 → ℝ) (b η t : Fin 2 → ℝ),
      CasulliStrictConvex Ψ V C ∧
      ¬ IsIndependentColorSet C Finset.univ ∧
      (∀ i : Fin 2, scalarEnergy1D Ψ C b η i (t i) < scalarEnergy1D Ψ C b η i (η i)) ∧
      casulliEnergy Ψ C b η < casulliEnergy Ψ C b (colorUpdate Finset.univ η t) := by
  let Ψ : Fin 2 → ℝ → ℝ := fun _ x => (1 / 20 : ℝ) * x ^ 2
  let V : Fin 2 → ℝ → ℝ := fun _ x => (1 / 10 : ℝ) * x
  let C : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  let b : Fin 2 → ℝ := fun _ => 0
  let η : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  let t : Fin 2 → ℝ := fun i => if i = 0 then -2 else 2
  have hSC : CasulliStrictConvex Ψ V C :=
    { hValid :=
        { hCSymm := fun i j => by
            dsimp only [C]
            by_cases h : i = j
            · subst h; rfl
            · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
          hCNonneg := fun i j => by dsimp only [C]; split_ifs <;> norm_num
          hSubgrad := fun _ x y => by
            dsimp only [Ψ, V]
            nlinarith [sq_nonneg (y - x)] }
      hStrict := fun _ x y hxy => by
        dsimp only [Ψ, V]
        have hpos : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hxy))
        nlinarith }
  refine ⟨Ψ, V, C, b, η, t, hSC, ?_, ?_, ?_⟩
  · intro hInd
    have h0 := hInd 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) (by decide)
    dsimp only [C] at h0
    simp at h0
  · intro i
    fin_cases i <;> simp [scalarEnergy1D, graphLaplacian, Ψ, C, b, η, t] <;> norm_num
  · unfold casulliEnergy quadForm dot graphLaplacian colorUpdate
    dsimp only [Ψ, C, b, η, t]
    simp [Fin.sum_univ_two]
    norm_num

end FloodLeanAlgebraicTnnmgMultirate.AlgebraicTnnmgDescent
