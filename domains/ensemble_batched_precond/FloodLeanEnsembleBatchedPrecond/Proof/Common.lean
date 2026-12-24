module

public import FloodLeanEnsembleBatchedPrecond.Spec.Common

/-!
Proof plan — `Common` (shared quadratic-form, hydraulic M-matrix, geometric-mean, Boolean Galerkin,
and rational-fold lemmas)
Strategy: Prove each shared primitive once. Expand the Laplacian quadratic form as Dirichlet energy,
then derive the SDD M-matrix, SPD, and Loewner-monotonicity lemmas for `casulliMat` (SPD needs
positive storage and symmetric nonnegative conductances). Bound the scalar geometric mean on a box, extract
Rayleigh-ratio bounds, and reduce Boolean Galerkin products to sums over aggregates.
Lemmas: `finAll_eq_true_iff` (proved) · `quadForm_lapMat_eq_edgeEnergy` (proved) ·
  `quadForm_casulliMat_eq` (proved) · `casulliMat_sddMMatrix` (proved) ·
  `casulliMat_isStrictPosDef` (proved) · `quadForm_casulliMat_monotone` (proved) ·
  `geom_mean_bounds_of_box` (proved) · `rayleighRatio_div_le_of_spectral_bounds` (proved) ·
  `sum_lapMat_row_zero` (proved) · `sum_lapMat_col_zero` (proved) ·
  `boolGalerkin_lapMat_eq` (proved) · `boolGalerkin_casulliMat_eq` (proved) ·
  `boolGalerkin_quadForm_eq` (proved) · `sum_coarseStorage_eq` (proved) ·
  `coarseStorage_pos_of_surj` (proved) · `coarseConductance_symm_nonneg` (proved)
Paired L2 probes: PENDING-L2, none run (see `Spec/Common.lean` Abstraction & Placeholder Ledger).
Magnitude probe for the sign and monotonicity lemmas (control C8): the ledger's "FP64 geometric-mean
assembly vs dry-floor threshold sweep", run with storage and conductance near the dry floor. The
lemmas give ordering only, not step size there.
first_unjustified_step: Whether real 2D solver face conductances stay symmetric and fixed within an
outer Newton step and whether IEEE-754 FP64/FP32 batched TRSM and Galerkin coarsening match exact
real arithmetic within tolerance (both abstract inputs in `Spec/Common.lean`, PENDING-L2).
-/

@[expose] public section

open Finset

namespace FloodLeanEnsembleBatchedPrecond

/-! ### Rational fold bridges -/

lemma finAll_eq_true_iff : ∀ {n : Nat} (p : Fin n → Bool),
    finAll p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => by simp [finAll]
  | n + 1, p => by
      simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff]
      constructor
      · rintro ⟨hinit, hlast⟩ i
        exact Fin.lastCases hlast (fun j => hinit j) i
      · intro h
        exact ⟨fun j => h j.castSucc, h (Fin.last n)⟩

noncomputable section

/-! ### Quadratic-form and Dirichlet-energy identities -/

/-- Exact Dirichlet-energy representation of the symmetric graph Laplacian quadratic form:
`xᵀ T_w x = (1/2) ∑_i ∑_j w_{ij} (x_i - x_j)²`. -/
lemma quadForm_lapMat_eq_edgeEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (hSymm : IsSymmetric w) (x : ι → ℝ) :
    quadForm (lapMat w) x = edgeEnergy w x := by
  have hQuadRewrite :
      quadForm (lapMat w) x =
        (∑ i : ι, ∑ j : ι, w i j * (x i) ^ 2) - ∑ i : ι, ∑ j : ι, x i * w i j * x j := by
    unfold quadForm lapMat
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true]
    have hOff :
        ∑ j ∈ Finset.univ.erase i, x i * (if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j) * x j =
          ∑ j ∈ Finset.univ.erase i, -(x i * w i j * x j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      rw [ite_eq_right hij]
      ring
    rw [hOff]
    have hDiag :
        x i * (∑ k ∈ Finset.univ.erase i, w i k) * x i =
          ∑ j ∈ Finset.univ.erase i, w i j * (x i) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hDiag, ← Finset.sum_add_distrib]
    have hAddZero :
        (∑ j ∈ Finset.univ.erase i, (w i j * (x i) ^ 2 + -(x i * w i j * x j))) =
          ∑ j : ι, (w i j * (x i) ^ 2 - x i * w i j * x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hSelf : w i i * (x i) ^ 2 - x i * w i i * x i = 0 := by ring
      rw [hSelf, zero_add]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hAddZero, Finset.sum_sub_distrib]
  have hSwap :
      ∑ i : ι, ∑ j : ι, w i j * (x j) ^ 2 = ∑ i : ι, ∑ j : ι, w i j * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hSymm i j]
  have hEdgeExpand :
      ∑ i : ι, ∑ j : ι, w i j * (x i - x j) ^ 2 =
        (∑ i : ι, ∑ j : ι, w i j * (x i) ^ 2) +
          (∑ i : ι, ∑ j : ι, w i j * (x j) ^ 2) -
          2 * ∑ i : ι, ∑ j : ι, x i * w i j * x j := by
    have hTerm : ∀ i j : ι,
        w i j * (x i - x j) ^ 2 =
          w i j * (x i) ^ 2 + w i j * (x j) ^ 2 - 2 * (x i * w i j * x j) := fun i j => by ring
    calc
      ∑ i : ι, ∑ j : ι, w i j * (x i - x j) ^ 2
          = ∑ i : ι, ∑ j : ι,
              (w i j * (x i) ^ 2 + w i j * (x j) ^ 2 - 2 * (x i * w i j * x j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j
      _ = (∑ i : ι, ∑ j : ι, w i j * (x i) ^ 2) +
            (∑ i : ι, ∑ j : ι, w i j * (x j) ^ 2) -
            ∑ i : ι, ∑ j : ι, 2 * (x i * w i j * x j) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i : ι, ∑ j : ι, w i j * (x i) ^ 2) +
            (∑ i : ι, ∑ j : ι, w i j * (x j) ^ 2) -
            2 * ∑ i : ι, ∑ j : ι, x i * w i j * x j := by
          simp only [← Finset.mul_sum]
  unfold edgeEnergy
  rw [hEdgeExpand, hSwap, hQuadRewrite]
  ring

/-- Exact energy decomposition of the Casulli hydraulic matrix:
`xᵀ (D + T_w) x = ∑_i d_i x_i² + (1/2) ∑_i ∑_j w_{ij} (x_i - x_j)²`. -/
lemma quadForm_casulliMat_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (w : ι → ι → ℝ) (hSymm : IsSymmetric w) (x : ι → ℝ) :
    quadForm (casulliMat d w) x = diagQuad d x + edgeEnergy w x := by
  have hSplit :
      quadForm (casulliMat d w) x = diagQuad d x + quadForm (lapMat w) x := by
    unfold quadForm casulliMat diagQuad
    have hTerm : ∀ i j : ι,
        x i * ((if i = j then d i else 0) + lapMat w i j) * x j =
          (if j = i then d i * (x i) ^ 2 else 0) + x i * lapMat w i j * x j := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [ite_true]; ring
      · have h' : j ≠ i := Ne.symm h
        simp only [ite_eq_right h, ite_eq_right h']; ring
    calc
      ∑ i : ι, ∑ j : ι, x i * ((if i = j then d i else 0) + lapMat w i j) * x j
          = ∑ i : ι, ∑ j : ι,
              ((if j = i then d i * (x i) ^ 2 else 0) + x i * lapMat w i j * x j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j
      _ = (∑ i : ι, ∑ j : ι, if j = i then d i * (x i) ^ 2 else 0) +
            ∑ i : ι, ∑ j : ι, x i * lapMat w i j * x j := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i : ι, d i * (x i) ^ 2) + ∑ i : ι, ∑ j : ι, x i * lapMat w i j * x j := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
  rw [hSplit, quadForm_lapMat_eq_edgeEnergy w hSymm x]

/-- Every Casulli operator `D + T_w` with positive storage `d` and symmetric nonnegative
conductances `w` is a symmetric strictly diagonally dominant M-matrix with margin `d`. -/
lemma casulliMat_sddMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (w : ι → ι → ℝ)
    (hDPos : ∀ i, 0 < d i) (hWNonneg : ∀ i j, 0 ≤ w i j) (hWSymm : IsSymmetric w) :
    SddMMatrix (casulliMat d w) d := by
  refine
    { hSymm := ?_
      hDPos := hDPos
      hOffNonpos := ?_
      hDiagEq := ?_ }
  · intro i j
    unfold casulliMat lapMat
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [ite_eq_right hij, ite_eq_right hji, zero_add, hWSymm i j]
  · intro i j hij
    unfold casulliMat lapMat
    simp only [ite_eq_right hij, zero_add]
    linarith [hWNonneg i j]
  · intro i
    unfold casulliMat lapMat
    simp only [ite_true]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp only [ite_eq_right hij, zero_add, neg_neg]

/-- Every Casulli operator `D + T_w` with positive storage `d` and symmetric nonnegative
conductances `w` is strictly positive definite. -/
lemma casulliMat_isStrictPosDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (w : ι → ι → ℝ)
    (hDPos : ∀ i, 0 < d i) (hWNonneg : ∀ i j, 0 ≤ w i j) (hWSymm : IsSymmetric w) :
    IsStrictPosDef (casulliMat d w) := by
  intro x ⟨i0, hi0⟩
  rw [quadForm_casulliMat_eq d w hWSymm x]
  have hEdgeNN : 0 ≤ edgeEnergy w x := by
    unfold edgeEnergy
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hWNonneg i j) (sq_nonneg _))
  have hTermPos : 0 < d i0 * (x i0) ^ 2 := mul_pos (hDPos i0) (sq_pos_of_ne_zero hi0)
  have hDiagGe : d i0 * (x i0) ^ 2 ≤ diagQuad d x :=
    Finset.single_le_sum (f := fun i => d i * (x i) ^ 2)
      (fun i _ => mul_nonneg (le_of_lt (hDPos i)) (sq_nonneg _)) (Finset.mem_univ i0)
  linarith

/-- Entrywise Loewner monotonicity of `casulliMat`: if `c * d₁ i ≤ d₂ i` and `c * w₁ i j ≤ w₂ i j`
entrywise, then `c * quadForm (casulliMat d₁ w₁) x ≤ quadForm (casulliMat d₂ w₂) x`. -/
lemma quadForm_casulliMat_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (d₁ d₂ : ι → ℝ) (w₁ w₂ : ι → ι → ℝ)
    (hSymm₁ : IsSymmetric w₁) (hSymm₂ : IsSymmetric w₂)
    (hd : ∀ i, c * d₁ i ≤ d₂ i) (hw : ∀ i j, c * w₁ i j ≤ w₂ i j) (x : ι → ℝ) :
    c * quadForm (casulliMat d₁ w₁) x ≤ quadForm (casulliMat d₂ w₂) x := by
  rw [quadForm_casulliMat_eq d₁ w₁ hSymm₁ x, quadForm_casulliMat_eq d₂ w₂ hSymm₂ x, mul_add]
  refine add_le_add ?_ ?_
  · unfold diagQuad
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul : (c * d₁ i) * (x i) ^ 2 ≤ d₂ i * (x i) ^ 2 :=
      mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
    linarith
  · unfold edgeEnergy
    have hmul :
        c * ((1 / 2) * ∑ i : ι, ∑ j : ι, w₁ i j * (x i - x j) ^ 2) =
          (1 / 2) * ∑ i : ι, ∑ j : ι, (c * w₁ i j) * (x i - x j) ^ 2 := by
      rw [← mul_assoc, mul_comm c (1 / 2), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg _))
      (by norm_num)

/-! ### Scalar geometric-mean box bounds and generalized Rayleigh ratio extraction -/

/-- For any scalar box `0 ≤ aLo ≤ aHi ≤ R * aLo` with `1 ≤ R`, the geometric mean
`aBar = √(aLo * aHi)` satisfies `(1 / √R) * aBar ≤ aLo ≤ aBar ≤ aHi ≤ √R * aBar` (including at
`aLo = 0`, where every quantity vanishes). -/
lemma geom_mean_bounds_of_box {aLo aHi R : ℝ}
    (hR : 1 ≤ R) (hLoNN : 0 ≤ aLo) (hLe : aLo ≤ aHi) (hRatio : aHi ≤ R * aLo) :
    let aBar := Real.sqrt (aLo * aHi)
    (1 / Real.sqrt R) * aBar ≤ aLo ∧ aLo ≤ aBar ∧ aBar ≤ aHi ∧ aHi ≤ Real.sqrt R * aBar := by
  intro aBar
  have hRPos : 0 < R := by linarith
  have hSqrtRPos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  have hHiNN : 0 ≤ aHi := le_trans hLoNN hLe
  have hLoLeBar : aLo ≤ aBar := by
    have h1 : aLo * aLo ≤ aLo * aHi := mul_le_mul_of_nonneg_left hLe hLoNN
    have h2 : Real.sqrt (aLo * aLo) ≤ Real.sqrt (aLo * aHi) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul_self hLoNN] at h2
  have hBarLeHi : aBar ≤ aHi := by
    have h1 : aLo * aHi ≤ aHi * aHi := mul_le_mul_of_nonneg_right hLe hHiNN
    have h2 : Real.sqrt (aLo * aHi) ≤ Real.sqrt (aHi * aHi) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul_self hHiNN] at h2
  have hBarLeMulLo : aBar ≤ Real.sqrt R * aLo := by
    have h1 : aLo * aHi ≤ R * (aLo * aLo) := by nlinarith
    have h2 : Real.sqrt (aLo * aHi) ≤ Real.sqrt (R * (aLo * aLo)) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (le_of_lt hRPos), Real.sqrt_mul_self hLoNN] at h2
    exact h2
  have hDivLeLo : (1 / Real.sqrt R) * aBar ≤ aLo := by
    rw [one_div, inv_mul_le_iff₀ hSqrtRPos]
    exact hBarLeMulLo
  have hHiLeMulBar : aHi ≤ Real.sqrt R * aBar := by
    have h1 : aHi * aHi ≤ R * (aLo * aHi) := by nlinarith
    have h2 : Real.sqrt (aHi * aHi) ≤ Real.sqrt (R * (aLo * aHi)) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul_self hHiNN, Real.sqrt_mul (le_of_lt hRPos)] at h2
    exact h2
  exact ⟨hDivLeLo, hLoLeBar, hBarLeHi, hHiLeMulBar⟩

/-- Two-sided Loewner bounds `lo * M ⪯ A ⪯ hi * M` with `0 < lo` and `M` SPD imply that the
generalized Rayleigh quotient ratio is bounded uniformly by `hi / lo`. -/
lemma rayleighRatio_div_le_of_spectral_bounds {ι : Type*} [Fintype ι]
    (A M : ι → ι → ℝ) (lo hi : ℝ)
    (hLoPos : 0 < lo) (hMSpd : IsStrictPosDef M)
    (hSpec : ∀ z : ι → ℝ, lo * quadForm M z ≤ quadForm A z ∧ quadForm A z ≤ hi * quadForm M z)
    {x y : ι → ℝ} (hx : ∃ i, x i ≠ 0) (hy : ∃ i, y i ≠ 0) :
    rayleighRatio A M x / rayleighRatio A M y ≤ hi / lo := by
  have hMx : 0 < quadForm M x := hMSpd x hx
  have hMy : 0 < quadForm M y := hMSpd y hy
  have hRxLe : rayleighRatio A M x ≤ hi := by
    unfold rayleighRatio
    exact (div_le_iff₀ hMx).mpr (hSpec x).2
  have hLoLeRy : lo ≤ rayleighRatio A M y := by
    unfold rayleighRatio
    exact (le_div_iff₀ hMy).mpr (hSpec y).1
  have hRyPos : 0 < rayleighRatio A M y := lt_of_lt_of_le hLoPos hLoLeRy
  have hHiNN : 0 ≤ hi := le_trans (le_of_lt hLoPos) (le_trans (le_div_iff₀ hMx |>.mpr (hSpec x).1) hRxLe)
  have h1 : rayleighRatio A M x / rayleighRatio A M y ≤ hi / rayleighRatio A M y :=
    div_le_div_of_nonneg_right hRxLe (le_of_lt hRyPos)
  have h2 : hi / rayleighRatio A M y ≤ hi / lo :=
    div_le_div_of_nonneg_left hHiNN hLoPos hLoLeRy
  exact le_trans h1 h2

/-! ### Row/column conservation of `lapMat` and Boolean Galerkin coarsening identities -/

/-- Every row of `lapMat w` sums to `0`. -/
lemma sum_lapMat_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (i : ι) :
    ∑ j : ι, lapMat w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  unfold lapMat
  simp only [ite_true]
  have hOff :
      ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j) =
        -(∑ j ∈ Finset.univ.erase i, w i j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [hOff]
  ring

/-- Every column of symmetric `lapMat w` sums to `0` (`1ᵀ T_w = 0ᵀ`). -/
lemma sum_lapMat_col_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (hSymm : IsSymmetric w) (j : ι) :
    ∑ i : ι, lapMat w i j = 0 := by
  have hEq : ∀ i : ι, lapMat w i j = lapMat w j i := by
    intro i
    unfold lapMat
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hSymm i j]
  calc
    ∑ i : ι, lapMat w i j = ∑ i : ι, lapMat w j i := Finset.sum_congr rfl fun i _ => hEq i
    _ = 0 := sum_lapMat_row_zero w j

/-- Exact Galerkin quadratic-form pullback identity: `yᵀ (Pᵀ A P) y = (P y)ᵀ A (P y)`. -/
lemma boolGalerkin_quadForm_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → ι → ℝ) (agg : ι → κ) (y : κ → ℝ) :
    quadForm (boolGalerkin A agg) y = quadForm A (boolProlong agg y) := by
  unfold quadForm boolGalerkin boolProlong
  have hL :
      ∑ I : κ, ∑ J : κ, y I * (∑ i : ι, ∑ j : ι, if agg i = I ∧ agg j = J then A i j else 0) * y J =
        ∑ I : κ, ∑ J : κ, ∑ i : ι, ∑ j : ι,
          if agg i = I ∧ agg j = J then y I * A i j * y J else 0 := by
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hL]
  calc
    ∑ I : κ, ∑ J : κ, ∑ i : ι, ∑ j : ι,
        (if agg i = I ∧ agg j = J then y I * A i j * y J else 0)
        = ∑ I : κ, ∑ i : ι, ∑ J : κ, ∑ j : ι,
            (if agg i = I ∧ agg j = J then y I * A i j * y J else 0) :=
        Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ I : κ, ∑ J : κ, ∑ j : ι,
            (if agg i = I ∧ agg j = J then y I * A i j * y J else 0) :=
        Finset.sum_comm
    _ = ∑ i : ι, ∑ I : κ, ∑ j : ι, ∑ J : κ,
            (if agg i = I ∧ agg j = J then y I * A i j * y J else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ I : κ, ∑ J : κ,
            (if agg i = I ∧ agg j = J then y I * A i j * y J else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, y (agg i) * A i j * y (agg j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hInner : ∀ I : κ,
            ∑ J : κ, (if agg i = I ∧ agg j = J then y I * A i j * y J else 0) =
              if I = agg i then y I * A i j * y (agg j) else 0 := by
          intro I
          by_cases hI : I = agg i
          · subst hI
            have hJ :
                ∑ J : κ, (if agg i = agg i ∧ agg j = J then y (agg i) * A i j * y J else 0) =
                  ∑ J : κ, (if J = agg j then y (agg i) * A i j * y J else 0) := by
              refine Finset.sum_congr rfl fun J _ => ?_
              by_cases hEq : J = agg j
              · subst hEq; simp
              · have hNe : agg j ≠ J := Ne.symm hEq
                simp [hEq, hNe]
            rw [hJ]
            simp
          · rw [ite_eq_right hI]
            refine Finset.sum_eq_zero fun J _ => ?_
            have hNe : ¬(agg i = I ∧ agg j = J) := fun h => hI h.1.symm
            rw [ite_eq_right hNe]
        calc
          ∑ I : κ, ∑ J : κ, (if agg i = I ∧ agg j = J then y I * A i j * y J else 0)
              = ∑ I : κ, (if I = agg i then y I * A i j * y (agg j) else 0) :=
              Finset.sum_congr rfl fun I _ => hInner I
          _ = y (agg i) * A i j * y (agg j) := by simp

/-- Exact Boolean Galerkin coarsening of a graph Laplacian equals the graph Laplacian of the
aggregated inter-aggregate conductances: `Pᵀ T_w P = T_{w_c}`. -/
lemma boolGalerkin_lapMat_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w : ι → ι → ℝ) (agg : ι → κ) :
    boolGalerkin (lapMat w) agg = lapMat (coarseConductance w agg) := by
  funext I J
  have hRowZero : ∑ K : κ, boolGalerkin (lapMat w) agg I K = 0 := by
    unfold boolGalerkin
    calc
      ∑ K : κ, ∑ i : ι, ∑ j : ι, (if agg i = I ∧ agg j = K then lapMat w i j else 0)
          = ∑ i : ι, ∑ K : κ, ∑ j : ι, (if agg i = I ∧ agg j = K then lapMat w i j else 0) :=
          Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∑ K : κ, (if agg i = I ∧ agg j = K then lapMat w i j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, (if agg i = I then lapMat w i j else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hi : agg i = I
          · simp only [hi, true_and, ite_true]
            have hK :
                ∑ K : κ, (if agg j = K then lapMat w i j else 0) =
                  ∑ K : κ, (if K = agg j then lapMat w i j else 0) := by
              refine Finset.sum_congr rfl fun K _ => ?_
              by_cases hEq : K = agg j
              · subst hEq; simp
              · simp [hEq, Ne.symm hEq]
            rw [hK]
            simp
          · simp [hi]
      _ = ∑ i : ι, (if agg i = I then ∑ j : ι, lapMat w i j else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs
          · exact sum_lapMat_row_zero w i
          · rfl
  have hOff : ∀ K : κ, I ≠ K →
      boolGalerkin (lapMat w) agg I K = -coarseConductance w agg I K := by
    intro K hIK
    unfold boolGalerkin coarseConductance
    rw [ite_eq_right hIK, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have hij : i ≠ j := by
        intro heq; subst heq; exact hIK (h.1.symm.trans h.2)
      unfold lapMat
      rw [ite_eq_right hij]
    · ring
  by_cases hIJ : I = J
  · subst hIJ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)] at hRowZero
    have hErase :
        ∑ K ∈ Finset.univ.erase I, boolGalerkin (lapMat w) agg I K =
          -(∑ K ∈ Finset.univ.erase I, coarseConductance w agg I K) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun K hK => hOff K (Ne.symm (Finset.ne_of_mem_erase hK))
    have hGoal : lapMat (coarseConductance w agg) I I =
        ∑ K ∈ Finset.univ.erase I, coarseConductance w agg I K := by
      unfold lapMat; simp
    rw [hGoal]
    linarith
  · rw [hOff J hIJ]
    have hGoal : lapMat (coarseConductance w agg) I J = -coarseConductance w agg I J := by
      unfold lapMat; rw [ite_eq_right hIJ]
    rw [hGoal]

/-- Exact Boolean Galerkin coarsening of a Casulli operator preserves the `D_c + T_{w_c}` form. -/
lemma boolGalerkin_casulliMat_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℝ) (w : ι → ι → ℝ) (agg : ι → κ) :
    boolGalerkin (casulliMat d w) agg =
      casulliMat (coarseStorage d agg) (coarseConductance w agg) := by
  funext I J
  have hDiagPart :
      boolGalerkin (fun i j => if i = j then d i else 0) agg I J =
        if I = J then coarseStorage d agg I else 0 := by
    unfold boolGalerkin coarseStorage
    by_cases hIJ : I = J
    · subst hIJ
      simp only [ite_true]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hInner :
          ∑ j : ι, (if agg i = I ∧ agg j = I then if i = j then d i else 0 else 0) =
            ∑ j : ι, (if j = i then if agg i = I then d i else 0 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : j = i
        · subst hij; simp
        · have hne : i ≠ j := Ne.symm hij
          simp [hij, hne]
      rw [hInner]
      simp
    · rw [ite_eq_right hIJ]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : agg i = I ∧ agg j = J
      · rw [ite_eq_left h1]
        have hij : i ≠ j := by
          intro heq; subst heq; exact hIJ (h1.1.symm.trans h1.2)
        dsimp only
        rw [ite_eq_right hij]
      · rw [ite_eq_right h1]
  have hAdd :
      boolGalerkin (casulliMat d w) agg I J =
        boolGalerkin (fun i j => if i = j then d i else 0) agg I J +
          boolGalerkin (lapMat w) agg I J := by
    unfold boolGalerkin casulliMat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : agg i = I ∧ agg j = J
    · simp [h]
    · simp [h]
  rw [hAdd, hDiagPart, boolGalerkin_lapMat_eq]
  rfl

/-- Exact total storage conservation under Boolean aggregation: `∑_I d_c(I) = ∑_i d_i`. -/
lemma sum_coarseStorage_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℝ) (agg : ι → κ) :
    ∑ I : κ, coarseStorage d agg I = ∑ i : ι, d i := by
  unfold coarseStorage
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hI :
      ∑ I : κ, (if agg i = I then d i else 0) = ∑ I : κ, (if I = agg i then d i else 0) := by
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hEq : I = agg i
    · subst hEq; simp
    · simp [hEq, Ne.symm hEq]
  rw [hI]
  simp

/-- Surjective aggregation preserves strict positivity of cell storage on every coarse aggregate. -/
lemma coarseStorage_pos_of_surj {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (d : ι → ℝ) (agg : ι → κ) (hSurj : Function.Surjective agg) (hDPos : ∀ i, 0 < d i) :
    ∀ I : κ, 0 < coarseStorage d agg I := by
  intro I
  rcases hSurj I with ⟨i0, hi0⟩
  unfold coarseStorage
  have hLe : (if agg i0 = I then d i0 else 0) ≤ ∑ i : ι, if agg i = I then d i else 0 :=
    Finset.single_le_sum (f := fun i => if agg i = I then d i else 0)
      (fun i _ => by split_ifs <;> linarith [hDPos i]) (Finset.mem_univ i0)
  rw [ite_eq_left hi0] at hLe
  exact lt_of_lt_of_le (hDPos i0) hLe

/-- Aggregated inter-aggregate conductances preserve symmetry and nonnegativity. -/
lemma coarseConductance_symm_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (w : ι → ι → ℝ) (agg : ι → κ) (hSymm : IsSymmetric w) (hNN : ∀ i j, 0 ≤ w i j) :
    IsSymmetric (coarseConductance w agg) ∧ ∀ I J, 0 ≤ coarseConductance w agg I J := by
  constructor
  · intro I J
    unfold coarseConductance
    by_cases hIJ : I = J
    · subst hIJ; rfl
    · rw [ite_eq_right hIJ, ite_eq_right (Ne.symm hIJ), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : agg i = I ∧ agg j = J
      · have h' : agg j = J ∧ agg i = I := ⟨h.2, h.1⟩
        rw [ite_eq_left h, ite_eq_left h', hSymm i j]
      · have h' : ¬(agg j = J ∧ agg i = I) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
        rw [ite_eq_right h, ite_eq_right h']
  · intro I J
    unfold coarseConductance
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact hNN i j
        · exact le_rfl

end

end FloodLeanEnsembleBatchedPrecond
