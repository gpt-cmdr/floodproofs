module

public import FloodLeanRtzQuantizedSddKron.Spec.KronCondensation
public import FloodLeanRtzQuantizedSddKron.Proof.KronCondensation
public import FloodLeanRtzQuantizedSddKron.Proof.RtzQuantization

/-! Non-vacuity witnesses covering every hypothesis bundle (`SddMMatrixOn`, `SliverInverse`,
`IsSymmetric`, `IsStrictPosDef`, `SddMMatrix`, `DryDecoupled`) in `KronCondensation`.
Witness matrices are DERIVED (not tabulated): the 3-cell storage-plus-Laplacian operator
`D + L_C` with `D = 1` and unit conductances is proved SDD / SPD once by the generic
constructors `parabolicMat_sddMMatrix` and `parabolic_strictPosDef`. -/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.KronCondensation

/-- Derived 3-cell witness operator `D + L_C` (`D = 1`, all conductances `1`). -/
def triCell : Fin 3 → Fin 3 → ℝ :=
  RtzQuantization.parabolicMat (fun _ => 1) (fun _ _ => 1)

theorem triCell_sdd : SddMMatrix triCell :=
  RtzQuantization.parabolicMat_sddMMatrix _ _ (fun _ => one_pos) (by intro i j; rfl)
    (fun _ _ => zero_le_one)

theorem triCell_spd : IsStrictPosDef triCell :=
  RtzQuantization.parabolic_strictPosDef _ _ (fun _ => one_pos) (by intro i j; rfl)
    (fun _ _ => zero_le_one)

theorem triCell_sddOn : SddMMatrixOn Finset.univ triCell := triCell_sdd

theorem triCell_symm : IsSymmetric triCell := by
  intro i j
  exact triCell_sddOn.hSymm i (Finset.mem_univ i) j (Finset.mem_univ j)

/-- W.RQ3 Non-vacuity witness for `SddMMatrixOn`: the derived 3-cell operator, whose middle
(sliver) cell `1` is Kron-eliminated, staying an SDD M-matrix on the two kept cells. -/
theorem sddMMatrixOn_witness :
    ∃ (F : Finset (Fin 3)) (A : Fin 3 → Fin 3 → ℝ),
      SddMMatrixOn F A ∧ SddMMatrixOn (F.erase 1) (kronElim A 1) :=
  ⟨Finset.univ, triCell, triCell_sdd,
    (kron_step_preserves_sdd_m_matrix Finset.univ triCell 1 triCell_sdd (Finset.mem_univ 1)).1⟩

/-- W.RQ4 Non-vacuity witness for `SliverInverse`: a `1 × 1` sliver `A_SS = 2`, `Sinv = 1/2`. -/
theorem sliverInverse_witness :
    ∃ (ASS Sinv : Fin 1 → Fin 1 → ℝ), SliverInverse ASS Sinv ∧ ASS 0 0 = 2 := by
  refine ⟨fun _ _ => 2, fun _ _ => 1 / 2, ⟨fun i j => ?_⟩, rfl⟩
  unfold matMul
  rw [Fin.sum_univ_one, ite_eq_left (Subsingleton.elim i j)]
  norm_num

/-- W.RQ6a Non-vacuity witness for `IsSymmetric`. -/
theorem isSymmetric_witness :
    ∃ A : Fin 3 → Fin 3 → ℝ, IsSymmetric A ∧ IsStrictPosDef A :=
  ⟨triCell, triCell_symm, triCell_spd⟩

/-- W.RQ6b Non-vacuity witness for `IsStrictPosDef`. -/
theorem isStrictPosDef_witness :
    ∃ A : Fin 3 → Fin 3 → ℝ, IsStrictPosDef A ∧ SddMMatrix A :=
  ⟨triCell, triCell_spd, triCell_sdd⟩

/-- W.RQ6c Non-vacuity witness for `SddMMatrix`, also showing a nontrivial reordering
(`Equiv.swap 0 2`) keeps it. -/
theorem sddMMatrix_witness :
    ∃ A : Fin 3 → Fin 3 → ℝ, SddMMatrix A ∧ SddMMatrix (permCong (Equiv.swap 0 2) A) :=
  ⟨triCell, triCell_sdd, (perm_congruence_preserves_sdd_m_matrix _ _ triCell_sdd).1⟩

/-- W.RQ6d Non-vacuity witness for `DryDecoupled`: identity block, all cells dry, zero RHS. -/
theorem dryDecoupled_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (dry : Finset (Fin 2)),
      DryDecoupled A b dry ∧ dry.Nonempty := by
  refine ⟨fun i j => if i = j then 1 else 0, fun _ => 0, Finset.univ,
    ⟨fun i _ => ?_, fun i _ j hji => ?_, fun _ _ => rfl⟩, Finset.univ_nonempty⟩
  · show (if i = i then (1 : ℝ) else 0) ≠ 0
    rw [ite_eq_left rfl]
    exact one_ne_zero
  · show (if i = j then (1 : ℝ) else 0) = 0
    exact ite_eq_right (Ne.symm hji)

end FloodLeanRtzQuantizedSddKron.KronCondensation
