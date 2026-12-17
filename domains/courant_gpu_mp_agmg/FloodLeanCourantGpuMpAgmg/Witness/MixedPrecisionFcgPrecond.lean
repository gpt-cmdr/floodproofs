module

public import FloodLeanCourantGpuMpAgmg.Spec.MixedPrecisionFcgPrecond
public import FloodLeanCourantGpuMpAgmg.Proof.MixedPrecisionFcgPrecond

/-! Non-vacuity witnesses covering every hypothesis bundle (`Coercive`, `FullColRank`,
`SddMMatrix`, `Function.Surjective`, `IsStrictPosDef`) in `MixedPrecisionFcgPrecond`. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private def wA : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then (if i = 0 then 4 else 9) else -1

private def wD : Fin 2 → ℝ := fun i => if i = 0 then 3 else 8

private lemma wA_symm : IsSymmetric wA := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · unfold wA
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma wA_quadForm (x : Fin 2 → ℝ) :
    quadForm wA x = 3 * x 0 ^ 2 + (x 0 - x 1) ^ 2 + 8 * x 1 ^ 2 := by
  unfold quadForm wA
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma wA_spd : IsStrictPosDef wA := by
  intro x ⟨i, hxi⟩
  rw [wA_quadForm]
  have hdiff : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg (x 0 - x 1)
  rcases fin2_cases i with rfl | rfl
  · have hx0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hxi
    have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
    linarith
  · have hx1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hxi
    have hx0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
    linarith

private lemma wA_sdd : SddMMatrix wA wD :=
  { hSymm := wA_symm
    hDPos := fun i => by unfold wD; split_ifs <;> norm_num
    hOffNonpos := fun i j hij => by unfold wA; rw [ite_eq_right hij]; norm_num
    hDiagEq := fun i => by
      have h01 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have h10 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      rcases fin2_cases i with rfl | rfl
      · simp [wA, wD, h01]; norm_num
      · simp [wA, wD, h10]; norm_num }

/-- W.MP1 Non-vacuity witness for `Coercive` (`wA = [[4, -1], [-1, 9]]` with `lam = 3`). -/
theorem coercive_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (lam : ℝ), Coercive A lam := by
  refine ⟨wA, 3, ⟨by norm_num, ?_⟩⟩
  intro e
  rw [wA_quadForm]
  unfold normSq dot
  rw [Fin.sum_univ_two]
  have hdiff : 0 ≤ (e 0 - e 1) ^ 2 := sq_nonneg (e 0 - e 1)
  have he1 : 0 ≤ e 1 ^ 2 := sq_nonneg (e 1)
  nlinarith

/-- W.MP2 Non-vacuity witness for `FullColRank` + `IsStrictPosDef` (2×2 identity prolongator). -/
theorem fullColRank_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ),
      IsSymmetric A ∧ IsStrictPosDef A ∧ FullColRank P := by
  let P : Fin 2 → Fin 2 → ℝ := fun i I => if i = I then 1 else 0
  refine ⟨wA, P, wA_symm, wA_spd, ?_⟩
  intro y ⟨I, hI⟩
  refine ⟨I, ?_⟩
  have hsum : ∑ J : Fin 2, P I J * y J = y I := by
    rw [Fin.sum_univ_two]
    rcases fin2_cases I with rfl | rfl <;> simp [P]
  rw [hsum]
  exact hI

/-- W.MP3 Non-vacuity witness for `SddMMatrix` + surjective Boolean aggregation
(`agg : Fin 2 → Fin 1 := fun _ => 0`) proving coarse `SddMMatrix` and row-norm `< 1`. -/
theorem sdd_bool_galerkin_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (D : Fin 2 → ℝ) (agg : Fin 2 → Fin 1),
      SddMMatrix A D ∧ Function.Surjective agg ∧
      SddMMatrix (boolGalerkin A agg) (coarseMargin D agg) ∧
      (∀ I, ∑ J ∈ Finset.univ.erase I, |boolGalerkin A agg I J / boolGalerkin A agg I I| < 1) := by
  let agg : Fin 2 → Fin 1 := fun _ => 0
  have hSurj : Function.Surjective agg := fun I => ⟨0, Subsingleton.elim _ I⟩
  have hCoarse := bool_galerkin_preserves_sdd_m_matrix wA wD agg wA_sdd hSurj
  have hRow := sdd_m_matrix_row_norm_bounded (boolGalerkin wA agg) (coarseMargin wD agg) hCoarse
  exact ⟨wA, wD, agg, wA_sdd, hSurj, hCoarse, hRow.2.2⟩

/-- W.MP4 Non-vacuity witness for single-step `A`-energy line-search descent under a perturbed
direction `d = (1, 0)` on `wA = [[4, -1], [-1, 9]]`. -/
theorem fcg_descent_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (b x xStar d : Fin 2 → ℝ),
      IsSymmetric A ∧ IsStrictPosDef A ∧
      (∀ i, matVec A xStar i = b i) ∧
      quadForm A (fun i => fcgNext A x (fun k => b k - matVec A x k) d i - xStar i) <
        quadForm A (fun i => x i - xStar i) := by
  let xStar : Fin 2 → ℝ := fun _ => 1
  let b : Fin 2 → ℝ := fun i => matVec wA xStar i
  let x : Fin 2 → ℝ := fun _ => 0
  let d : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hDotNe : dot (fun k => b k - matVec wA x k) d ≠ 0 := by
    unfold dot b x d xStar matVec wA
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num
  refine ⟨wA, b, x, xStar, d, wA_symm, wA_spd, fun _ => rfl, ?_⟩
  exact fcg_line_search_strict_descent wA b x xStar d wA_symm wA_spd (fun _ => rfl)
    ⟨0, by simp [d]⟩ hDotNe

end FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond
