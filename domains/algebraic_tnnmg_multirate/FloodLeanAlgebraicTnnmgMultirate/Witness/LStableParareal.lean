module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.LStableParareal
public import FloodLeanAlgebraicTnnmgMultirate.Proof.LStableParareal

/-! Non-vacuity witnesses for `LStableParareal` (`TM.5`–`TM.6`). -/

@[expose] public section

noncomputable section

open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.LStableParareal

/-- W.TM5 Non-vacuity witness for `SameThetaStiffValid`: `θ = 3/5`, `m = 2`, where
`stiffLimitAmp (3/5) 2 = 10/3 > 1`. -/
theorem sameThetaStiffValid_witness :
    ∃ (θ : ℝ) (m : ℕ), SameThetaStiffValid θ m ∧
      θ = 3 / 5 ∧ m = 2 ∧ 1 < stiffLimitAmp θ m := by
  refine ⟨3 / 5, 2, ⟨by norm_num, by norm_num, le_rfl, ⟨1, rfl⟩⟩, rfl, rfl, ?_⟩
  exact theta_parareal_witness_three_fifths.2.1

/-- W.TM6a Non-vacuity witness for `BackwardEulerPararealValid`: `m = 2`, `z = 1`, where
`|R_1(1)^2 - R_1(2)| = 1/12 ≤ 3/10`. -/
theorem backwardEulerPararealValid_witness :
    ∃ (m : ℕ) (z : ℝ), BackwardEulerPararealValid m z ∧
      m = 2 ∧ z = 1 ∧ |thetaAmp 1 z ^ m - thetaAmp 1 ((m : ℝ) * z)| = 1 / 12 := by
  refine ⟨2, 1, ⟨le_rfl, by norm_num⟩, rfl, rfl, ?_⟩
  unfold thetaAmp
  norm_num

/-- W.TM6b Non-vacuity witness for `LStableFineValid`: `θ_F = 3/5`, `m = 2`, `z = 100`
(stiff mode where same-`θ` Parareal diverges with `ρ > 1`, whereas L-stable coarse `θ_G = 1`
contracts with `ρ ≤ 8/15 < 1`). -/
theorem lStableFineValid_witness :
    ∃ (θF : ℝ) (m : ℕ) (z : ℝ), LStableFineValid θF m z ∧
      θF = 3 / 5 ∧ m = 2 ∧ z = 100 ∧ pararealRho θF 1 m z ≤ 8 / 15 := by
  have hv : LStableFineValid (3 / 5 : ℝ) 2 100 :=
    ⟨le_rfl, by norm_num, le_rfl, ⟨1, rfl⟩, by norm_num⟩
  refine ⟨3 / 5, 2, 100, hv, rfl, rfl, rfl,
    (lstable_coarse_parareal_uniform_contraction (3 / 5) 2 100 hv).2⟩

/-- W.TM6c Non-vacuity witness for `DyadicSlabSchedule`: adaptive Courant schedule at `K = 2`
that genuinely doubles twice on aligned multiples (`0 → 1 → 2 → 4 → 8 → ...`, exponents
`0, 0, 1, 2, 2, ...`) and hits `1 * 2^2 = 4` at step `3`. -/
theorem dyadicSlabSchedule_witness :
    ∃ (K : ℕ) (nSeq eSeq : ℕ → ℕ), DyadicSlabSchedule K nSeq eSeq ∧
      K = 2 ∧ eSeq 0 = 0 ∧ eSeq 2 = 1 ∧ eSeq 3 = 2 ∧ nSeq 3 = 4 := by
  let eSeq : ℕ → ℕ := fun k =>
    match k with
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | _ => 2
  let nSeq : ℕ → ℕ := fun k =>
    match k with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | r + 3 => 4 * (r + 1)
  refine ⟨2, nSeq, eSeq, ?_, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { hStart := rfl
      hExpBound := fun k => by
        match k with
        | 0 | 1 | 2 | _ + 3 => simp [eSeq]
      hStep := fun k => by
        match k with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | r + 3 => simp [nSeq, eSeq]; omega
      hAdapt := fun k => by
        match k with
        | 0 => left; simp [eSeq]
        | 1 => right; exact ⟨rfl, ⟨1, rfl⟩⟩
        | 2 => right; exact ⟨rfl, ⟨1, rfl⟩⟩
        | r + 3 => left; simp [eSeq] }

end FloodLeanAlgebraicTnnmgMultirate.LStableParareal
