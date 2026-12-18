module

public import FloodLeanCompensatedBlrCholesky.Proof.Common

/-!
Proof plan — `Proof/Counterexample` (`BL.6`, `BL.6b`)
Strategy:
- On the symmetric `2 × 2` system `A = !![d1 + w, -w; -w, d2 + w]` with `d1 = d2 = 1`, `w > 0`,
  and diagonal-scaled perturbation `E = !![0, τ * (1 + w); τ * (1 + w), 0]`, show directly:
  (1) `quadForm A x = (x 0)^2 + (x 1)^2 + w * (x 0 - x 1)^2 > 0` for all `x ≠ 0` (`IsSymPosDef A`),
  (2) `∑_{j ≠ i} |E i j| = τ * (1 + w) = τ * A i i` (passes `A_ii`-relative threshold `τ`),
  (3) at `x = ![1, 1]`, `quadForm (A - E) ![1, 1] = 2 - 2 * τ * (1 + w) < 0` whenever `w > 1 / τ`.
- Instantiate at `τ = 1 / 10000`, `w = 10^8` for `BL.6` (`quadForm = -19998.0002 < 0`), and at
  `w = 1 / τ` for arbitrary `τ > 0` for `BL.6b` (`quadForm = -2 * τ < 0`).
Lemmas: `two_cell_spd`, `counterexample_diagonal_scaled_drop_fails`,
  `counterexample_diagonal_scaled_drop_all_tau` (all proved).
first_unjustified_step: Exact `2 × 2` rational/real counterexamples; mapping to multi-cell
breakline slivers inside a compiled sparse solver is `PENDING-L2`.
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

private lemma two_cell_spd {d1 d2 w : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hw : 0 < w) :
    IsSymPosDef (!![d1 + w, -w; -w, d2 + w] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hexp : quadForm (!![d1 + w, -w; -w, d2 + w] : Matrix (Fin 2) (Fin 2) ℝ) x =
        d1 * (x 0) ^ 2 + d2 * (x 1) ^ 2 + w * (x 0 - x 1) ^ 2 := by
      unfold quadForm
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
      ring
    rw [hexp]
    have hnn : 0 ≤ w * (x 0 - x 1) ^ 2 := mul_nonneg hw.le (sq_nonneg _)
    obtain ⟨i, hi⟩ := hx
    fin_cases i
    · have h0 : 0 < d1 * (x 0) ^ 2 := mul_pos hd1 (sq_pos_of_ne_zero hi)
      have h1 : 0 ≤ d2 * (x 1) ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
      linarith
    · have h0 : 0 ≤ d1 * (x 0) ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
      have h1 : 0 < d2 * (x 1) ^ 2 := mul_pos hd2 (sq_pos_of_ne_zero hi)
      linarith

/-- `BL.6`: Concrete `2 × 2` rational counterexample refuting `A_ii`-scaled (non-storage-scaled)
BLR/IC truncation at `τ = 1 / 10000` (`d1 = d2 = 1`, `w = 10^8` loses SPD immediately). -/
theorem counterexample_diagonal_scaled_drop_fails :
    ∃ (d1 d2 w τ : ℝ), 0 < d1 ∧ 0 < d2 ∧ 0 < w ∧ τ = (1 : ℝ) / 10000 ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := !![d1 + w, -w; -w, d2 + w]
      let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ * (d1 + w); τ * (d1 + w), 0]
      IsSymPosDef A ∧
      (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ τ * A i i) ∧
      (∃ x : Fin 2 → ℝ, quadForm (A - E) x < 0) := by
  refine ⟨1, 1, 100000000, 1 / 10000, by norm_num, by norm_num, by norm_num, rfl, ?_, ?_, ?_⟩
  · exact two_cell_spd (by norm_num) (by norm_num) (by norm_num)
  · intro i
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num
  · refine ⟨![1, 1], ?_⟩
    unfold quadForm
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
    norm_num

/-- `BL.6b`: Parametric counterexample proving that NO positive `A_ii`-scaled threshold `τ > 0`
protects SPD on stiff coupled cells (`w = 1 / τ` breaks positive definiteness). -/
theorem counterexample_diagonal_scaled_drop_all_tau :
    ∀ τ : ℝ, 0 < τ →
      ∃ (d1 d2 w : ℝ), 0 < d1 ∧ 0 < d2 ∧ 0 < w ∧
        let A : Matrix (Fin 2) (Fin 2) ℝ := !![d1 + w, -w; -w, d2 + w]
        let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, τ * (d1 + w); τ * (d1 + w), 0]
        IsSymPosDef A ∧
        (∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ τ * A i i) ∧
        (∃ x : Fin 2 → ℝ, quadForm (A - E) x < 0) := by
  intro τ hτ
  have hw : 0 < 1 / τ := div_pos one_pos hτ
  refine ⟨1, 1, 1 / τ, by norm_num, by norm_num, hw, ?_, ?_, ?_⟩
  · exact two_cell_spd (by norm_num) (by norm_num) hw
  · intro i
    have hpos2 : 0 < 1 + τ⁻¹ := by positivity
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num [abs_of_pos hτ, abs_of_pos hpos2]
  · refine ⟨![1, 1], ?_⟩
    unfold quadForm
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
    have hval : τ * (1 + 1 / τ) = τ + 1 := by field_simp [hτ.ne']
    linarith

end

end FloodLeanCompensatedBlrCholesky
