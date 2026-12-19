module

public import FloodLeanCompensatedBlrCholesky.Proof.Common

/-!
Proof plan — `Proof/CompensatedBLR` (`BL.3`, `BL.4`, `BL.5`, `BL.4-Program`, `BL.4-Derive`)
Strategy:
- `BL.3` (`compensated_blr_psd_shift`): Decompose `quadForm E x` over off-diagonal block pairs
  `(I, J)` (`I ≠ J`, using `hEblkDiag`), apply `|blkBilinear blk E I J x| ≤ ε I J * ‖x_I‖ * ‖x_J‖`
  and `weighted_am_gm_sqrt` with `a = dmin I`, `b = dmin J`, then swap `(I, J)` using `ε I J = ε J I`
  to prove `|quadForm E x| ≤ compensatedShiftQuad blk dmin ε x`, yielding `0 ≤ xᵀ E x + xᵀ Δ x ≤ 2 xᵀ Δ x`.
- `BL.4` (`compensated_blr_kappa_free_condition`): Rewrite `√(dmin I / dmin J) = dmin I / √(dmin I * dmin J)`,
  bound each block coefficient by `δmax * dmin I`, sum over blocks using `dmin (blk i) ≤ d i` and
  `0 ≤ quadForm T x` to obtain `compensatedShiftQuad ≤ δmax * quadForm (diagMat d + T) x`, and
  combine with `BL.3` for the `1 + 2 δmax` two-sided bound (valid for ALL `δmax ≥ 0`) and Rayleigh spread.
- `BL.5` (`schur_monotonicity_under_psd_shift`): Prove `IsUnit A11.det` from `IsSymPosDef A11` via
  `LinearEquiv.ofBijective` + `LinearMap.toMatrix'`, establish the exact completing-the-square identity
  `quadForm (blockMat A11 A12 A22) (Sum.elim u y) = quadForm A11 (u - uStar) + quadForm (schurComp A11 A12 A22) y`,
  and read off the variational minimum `yᵀ S(A) y ≤ yᵀ S(A') y` and SPD preservation in 4 lines.
- `BL.4-Program` (`verifyCompensatedBlrRat_sound`) & `BL.4-Derive` (`sliver_floodplain_blr_rat_verified`):
  Bridge `verifyCompensatedBlrRat = true` to `CompensatedBlrValid` via `finAll_eq_true_iff`,
  `blkBilinear_le_of_frob_sq`, and `Real.le_sqrt_of_sq_le`; instantiate on `sliverFloodplain*`
  using kernel-checked `norm_num` (no native evaluation).
Lemmas: `compensated_blr_psd_shift`, `compensated_blr_kappa_free_condition`,
  `isUnit_det_of_isSymPosDef`, `schurComp_isSymm`, `blockMat_quadForm_complete_square`,
  `schur_monotonicity_under_psd_shift`, `verifyCompensatedBlrRat_sound`,
  `sliver_floodplain_laplacian_spsd`, `sliver_floodplain_blr_rat_verified` (all proved).
first_unjustified_step: Whether real FP64 RRQR off-diagonal residual norms and diagonal shifts match
the exact real `BlkNormBound` and `compensatedShiftQuad` assumptions on large 2D ND separators
(abstract-input items in `Spec/CompensatedBlrCholesky.lean`, `PENDING-L2`).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-! ### `BL.3` — Unconditional PSD Perturbation Under Storage-Scaled BLR Compensation -/

/-- `BL.3`: Unconditional PSD perturbation under storage-scaled BLR block-diagonal compensation
(`E + Δ ⪰ 0` and `E + Δ ⪯ 2 Δ` for ALL non-negative block error bounds `ε`). -/
theorem compensated_blr_psd_shift
    {n p : ℕ} (blk : Fin n → Fin p) (dmin : Fin p → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ)
    (h : CompensatedBlrShiftValid blk dmin E ε) :
    ∀ x : Fin n → ℝ,
      |quadForm E x| ≤ compensatedShiftQuad blk dmin ε x ∧
      0 ≤ quadForm E x + compensatedShiftQuad blk dmin ε x ∧
      quadForm E x + compensatedShiftQuad blk dmin ε x ≤ 2 * compensatedShiftQuad blk dmin ε x := by
  obtain ⟨hd, _, hEblkDiag, hεnn, hεsym, _, hBlkNorm⟩ := h
  intro x
  have hdiag_zero : ∀ I : Fin p, blkBilinear blk E I I x = 0 := by
    intro I
    unfold blkBilinear
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi' : blk i = I := (Finset.mem_filter.mp hi).2
    have hj' : blk j = I := (Finset.mem_filter.mp hj).2
    rw [hEblkDiag i j (hi'.trans hj'.symm)]
    ring
  have hdecomp : quadForm E x =
      ∑ I : Fin p, ∑ J ∈ Finset.univ.erase I, blkBilinear blk E I J x := by
    rw [quadForm_eq_sum_blkBilinear blk E x]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I), hdiag_zero I, zero_add]
  have habs_le : |quadForm E x| ≤ compensatedShiftQuad blk dmin ε x := by
    rw [hdecomp]
    have h1 : |∑ I : Fin p, ∑ J ∈ Finset.univ.erase I, blkBilinear blk E I J x| ≤
        ∑ I : Fin p, ∑ J ∈ Finset.univ.erase I,
          (Real.sqrt (dmin I / dmin J) * ε I J * blkNormSq blk I x / 2 +
           Real.sqrt (dmin J / dmin I) * ε I J * blkNormSq blk J x / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun I _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun J hJ => ?_
      have hIJ : I ≠ J := Ne.symm (Finset.mem_erase.mp hJ).1
      have hnb := hBlkNorm I J x hIJ
      have ham := weighted_am_gm_sqrt (hd I) (hd J) (u := blkNorm blk I x) (v := blkNorm blk J x)
      rw [blkNorm_sq, blkNorm_sq] at ham
      have hmul := mul_le_mul_of_nonneg_left ham (hεnn I J)
      linarith
    have hswap :
        (∑ I : Fin p, ∑ J ∈ Finset.univ.erase I,
          Real.sqrt (dmin J / dmin I) * ε I J * blkNormSq blk J x / 2) =
        (∑ I : Fin p, ∑ J ∈ Finset.univ.erase I,
          Real.sqrt (dmin I / dmin J) * ε I J * blkNormSq blk I x / 2) := by
      have hrw : ∀ f : Fin p → Fin p → ℝ,
          (∑ I : Fin p, ∑ J ∈ Finset.univ.erase I, f I J) =
          ∑ I : Fin p, ∑ J : Fin p, if J = I then 0 else f I J := by
        intro f
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun J hJ => ?_
        simp [(Finset.mem_erase.mp hJ).1]
      rw [hrw, hrw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      by_cases hIJ : I = J
      · subst hIJ; simp
      · have hJI : J ≠ I := Ne.symm hIJ
        simp only [hIJ, hJI, ↓reduceIte, hεsym J I]
    have hcomb :
        (∑ I : Fin p, ∑ J ∈ Finset.univ.erase I,
          (Real.sqrt (dmin I / dmin J) * ε I J * blkNormSq blk I x / 2 +
           Real.sqrt (dmin J / dmin I) * ε I J * blkNormSq blk J x / 2)) =
        compensatedShiftQuad blk dmin ε x := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap, ← Finset.sum_add_distrib]
      unfold compensatedShiftQuad
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => by ring
    exact h1.trans_eq hcomb
  have hbounds := abs_le.mp habs_le
  exact ⟨habs_le, by linarith, by linarith⟩

/-! ### `BL.4` — `κ(T)`-Independent Spectral Condition Bound `1 + 2 δmax` for `SS-CBLR` -/

/-- `BL.4`: `κ(T)`-independent spectral condition bound `1 + 2 δmax` for `SS-CBLR` holding for
ALL `δmax ≥ 0` (even `δmax ≥ 1`!), completely independent of `κ(T)`. -/
theorem compensated_blr_kappa_free_condition
    {n p : ℕ} (blk : Fin n → Fin p) (d : Fin n → ℝ) (dmin : Fin p → ℝ)
    (T E : Matrix (Fin n) (Fin n) ℝ) (ε : Fin p → Fin p → ℝ) (δmax : ℝ)
    (h : CompensatedBlrValid blk d dmin T E ε δmax) :
    (∀ x : Fin n → ℝ,
      quadForm (diagMat d + T) x ≤
        quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ∧
      quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ≤
        (1 + 2 * δmax) * quadForm (diagMat d + T) x) ∧
    (∀ x y : Fin n → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      ((quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x) /
          quadForm (diagMat d + T) x) /
        ((quadForm (diagMat d + T + E) y + compensatedShiftQuad blk dmin ε y) /
          quadForm (diagMat d + T) y) ≤ 1 + 2 * δmax) ∧
    (δmax = 1 / 20 → 1 + 2 * δmax = 11 / 10) ∧
    (δmax = 1 / 4 → 1 + 2 * δmax = 3 / 2) := by
  obtain ⟨hdmin, hdle, hT, hBlk, hδnn, hBudget⟩ := h
  have hd : ∀ i : Fin n, 0 < d i := fun i => lt_of_lt_of_le (hdmin (blk i)) (hdle i)
  have hPD_A : IsSymPosDef (diagMat d + T) := quadForm_pos_of_pos_diag_spsd d T hd hT
  have hshift_le : ∀ x : Fin n → ℝ,
      compensatedShiftQuad blk dmin ε x ≤ δmax * quadForm (diagMat d + T) x := by
    intro x
    have h1 : compensatedShiftQuad blk dmin ε x =
        ∑ I : Fin p,
          (∑ J ∈ Finset.univ.erase I, ε I J / Real.sqrt (dmin I * dmin J)) *
            (dmin I * blkNormSq blk I x) := by
      unfold compensatedShiftQuad
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [sqrt_div_eq_mul_div_sqrt_mul (hdmin I) (hdmin J)]
      ring
    have h2 : compensatedShiftQuad blk dmin ε x ≤
        δmax * ∑ I : Fin p, dmin I * blkNormSq blk I x := by
      rw [h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      have hnn : 0 ≤ dmin I * blkNormSq blk I x :=
        mul_nonneg (hdmin I).le (blkNormSq_nonneg blk I x)
      have := mul_le_mul_of_nonneg_right (hBudget I) hnn
      linarith
    have h3 : ∑ I : Fin p, dmin I * blkNormSq blk I x ≤ ∑ i : Fin n, d i * (x i) ^ 2 := by
      rw [sum_blkNormSq_weighted]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hdle i) (sq_nonneg _)
    have h4 : ∑ i : Fin n, d i * (x i) ^ 2 ≤ quadForm (diagMat d + T) x := by
      rw [quadForm_add, quadForm_diagMat]
      linarith [hT.2 x]
    exact h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hδnn)
  have hsand : ∀ x : Fin n → ℝ,
      quadForm (diagMat d + T) x ≤
        quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ∧
      quadForm (diagMat d + T + E) x + compensatedShiftQuad blk dmin ε x ≤
        (1 + 2 * δmax) * quadForm (diagMat d + T) x := by
    intro x
    have h3 := compensated_blr_psd_shift blk dmin E ε ⟨hdmin, hBlk⟩ x
    have hAE : quadForm (diagMat d + T + E) x = quadForm (diagMat d + T) x + quadForm E x :=
      quadForm_add (diagMat d + T) E x
    have hs := hshift_le x
    constructor <;> linarith
  refine ⟨hsand, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hspread := rayleigh_spread_of_sandwich (lo := 1) (hi := 1 + 2 * δmax)
      (by norm_num) (hPD_A.2 x hx) (hPD_A.2 y hy)
      (by simpa using (hsand x).1) (hsand x).2
      (by simpa using (hsand y).1) (hsand y).2
    simpa using hspread
  · rintro rfl; norm_num
  · rintro rfl; norm_num

/-! ### `BL.5` — Loewner Schur-Complement Monotonicity Under PSD Shifts -/

/-- Any symmetric positive definite matrix on `Fin m` has invertible determinant. -/
lemma isUnit_det_of_isSymPosDef {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hPD : IsSymPosDef A) :
    IsUnit A.det := by
  have hInj : Function.Injective (Matrix.toLin' A) := by
    intro u v huv
    have hsub : A.mulVec (u - v) = 0 := by
      change Matrix.toLin' A (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hq : quadForm A (u - v) = 0 := by
      rw [quadForm_eq_dotProduct_mulVec, hsub, dotProduct_zero]
    by_contra hne
    have hex : ∃ i, (u - v) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => sub_eq_zero.mp (hall i))
    linarith [hPD.2 (u - v) hex]
  have hSurj : Function.Surjective (Matrix.toLin' A) :=
    LinearMap.injective_iff_surjective.mp hInj
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hInj, hSurj⟩
  let B : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : A * B = 1 := by
    apply (Matrix.toLin').injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, B, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

/-- The inverse of a symmetric invertible matrix is symmetric. -/
lemma inv_isSymm_of_isSymm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hSym : A.IsSymm) (hUnit : IsUnit A.det) :
    A⁻¹.IsSymm := by
  have hL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hUnit
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hUnit
  have h1 : A * (A⁻¹)ᵀ = 1 := by
    calc
      A * (A⁻¹)ᵀ = Aᵀ * (A⁻¹)ᵀ := by rw [hSym.eq]
      _ = (A⁻¹ * A)ᵀ := (Matrix.transpose_mul A⁻¹ A).symm
      _ = (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ := by rw [hL]
      _ = 1 := Matrix.transpose_one
  change (A⁻¹)ᵀ = A⁻¹
  calc
    (A⁻¹)ᵀ = 1 * (A⁻¹)ᵀ := (Matrix.one_mul _).symm
    _ = (A⁻¹ * A) * (A⁻¹)ᵀ := by rw [hL]
    _ = A⁻¹ * (A * (A⁻¹)ᵀ) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ * 1 := by rw [h1]
    _ = A⁻¹ := Matrix.mul_one _

/-- Symmetry of the trailing Schur complement `A22 - A12ᵀ * A11⁻¹ * A12`. -/
lemma schurComp_isSymm {m k : ℕ}
    (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ)
    (A22 : Matrix (Fin k) (Fin k) ℝ)
    (hPD : IsSymPosDef A11) (h22 : A22.IsSymm) :
    (schurComp A11 A12 A22).IsSymm := by
  have hUnit := isUnit_det_of_isSymPosDef A11 hPD
  have hInvSym := inv_isSymm_of_isSymm A11 hPD.1 hUnit
  change (A22 - A12ᵀ * A11⁻¹ * A12)ᵀ = A22 - A12ᵀ * A11⁻¹ * A12
  rw [Matrix.transpose_sub, h22.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hInvSym.eq, Matrix.mul_assoc]

/-- Block quadratic form expansion on `Sum.elim u y`. -/
lemma quadForm_blockMat_elim {m k : ℕ}
    (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ)
    (A22 : Matrix (Fin k) (Fin k) ℝ) (u : Fin m → ℝ) (y : Fin k → ℝ) :
    quadForm (blockMat A11 A12 A22) (Sum.elim u y) =
      quadForm A11 u + 2 * dotProduct u (A12.mulVec y) + quadForm A22 y := by
  unfold quadForm blockMat
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
  have h12 : (∑ i : Fin m, ∑ j : Fin k, u i * A12 i j * y j) = dotProduct u (A12.mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h21 : (∑ i : Fin k, ∑ j : Fin m, y i * A12 j i * u j) = dotProduct u (A12.mulVec y) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h12, h21]
  ring

/-- Completing-the-square variational identity for the Schur complement. -/
lemma blockMat_quadForm_complete_square {m k : ℕ}
    (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ)
    (A22 : Matrix (Fin k) (Fin k) ℝ) (hPD : IsSymPosDef A11)
    (u : Fin m → ℝ) (y : Fin k → ℝ) :
    let uStar : Fin m → ℝ := -(A11⁻¹.mulVec (A12.mulVec y))
    quadForm (blockMat A11 A12 A22) (Sum.elim u y) =
      quadForm A11 (u - uStar) + quadForm (schurComp A11 A12 A22) y := by
  intro uStar
  have hUnit := isUnit_det_of_isSymPosDef A11 hPD
  have hR : A11 * A11⁻¹ = 1 := Matrix.mul_nonsing_inv A11 hUnit
  let v : Fin m → ℝ := A12.mulVec y
  have hAuStar : A11.mulVec uStar = -v := by
    change A11.mulVec (-(A11⁻¹.mulVec v)) = -v
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hsym_dot : ∀ a b : Fin m → ℝ, dotProduct a (A11.mulVec b) = dotProduct b (A11.mulVec a) := by
    intro a b
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPD.1.apply i j]
    ring
  have hQdiff : quadForm A11 (u - uStar) =
      quadForm A11 u + 2 * dotProduct u v + dotProduct (A11⁻¹.mulVec v) v := by
    rw [quadForm_eq_dotProduct_mulVec, Matrix.mulVec_sub, dotProduct_sub,
      sub_dotProduct, sub_dotProduct, hAuStar]
    have h1 : dotProduct u (-v) = -dotProduct u v := dotProduct_neg u v
    have h2 : dotProduct uStar (A11.mulVec u) = -dotProduct u v := by
      rw [hsym_dot uStar u, hAuStar, dotProduct_neg]
    have h3 : dotProduct uStar (-v) = dotProduct (A11⁻¹.mulVec v) v := by
      change dotProduct (-(A11⁻¹.mulVec v)) (-v) = dotProduct (A11⁻¹.mulVec v) v
      rw [neg_dotProduct, dotProduct_neg, neg_neg]
    rw [h1, h2, h3, quadForm_eq_dotProduct_mulVec]
    ring
  have hS : quadForm (schurComp A11 A12 A22) y =
      quadForm A22 y - dotProduct (A11⁻¹.mulVec v) v := by
    unfold schurComp
    rw [quadForm_sub, quadForm_eq_dotProduct_mulVec (A12ᵀ * A11⁻¹ * A12) y]
    have hmul : (A12ᵀ * A11⁻¹ * A12).mulVec y = A12ᵀ.mulVec (A11⁻¹.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul]
    let w : Fin m → ℝ := A11⁻¹.mulVec v
    have hadj : dotProduct y (A12ᵀ.mulVec w) = dotProduct w v := by
      simp only [v, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact congrArg (fun z => quadForm A22 y - z) hadj
  rw [quadForm_blockMat_elim, hQdiff, hS]
  ring

/-- `BL.5`: Loewner Schur-complement monotonicity guaranteeing inductive pivot survival across
the elimination tree under any PSD-preserving perturbation `A ⪯ A'`. -/
theorem schur_monotonicity_under_psd_shift
    {m k : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (A12 : Matrix (Fin m) (Fin k) ℝ)
    (A22 : Matrix (Fin k) (Fin k) ℝ)
    (A11' : Matrix (Fin m) (Fin m) ℝ) (A12' : Matrix (Fin m) (Fin k) ℝ)
    (A22' : Matrix (Fin k) (Fin k) ℝ)
    (h : BlockLoewnerSchurValid A11 A12 A22 A11' A12' A22') :
    IsSymPosDef A11' ∧
    (∀ y : Fin k → ℝ,
      quadForm (schurComp A11 A12 A22) y ≤ quadForm (schurComp A11' A12' A22') y) ∧
    (IsSymPosDef (blockMat A11 A12 A22) →
      IsSymPosDef (schurComp A11 A12 A22) ∧ IsSymPosDef (schurComp A11' A12' A22')) := by
  obtain ⟨hPD11, hSym11', hSym22, hSym22', hLoew⟩ := h
  have hPD11' : IsSymPosDef A11' := by
    refine ⟨hSym11', fun u hu => ?_⟩
    have h1 := hLoew (Sum.elim u 0)
    rw [quadForm_blockMat_elim, quadForm_blockMat_elim] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, quadForm_zero_vec] at h1
    exact lt_of_lt_of_le (hPD11.2 u hu) h1
  have hmono : ∀ y : Fin k → ℝ,
      quadForm (schurComp A11 A12 A22) y ≤ quadForm (schurComp A11' A12' A22') y := by
    intro y
    let uStar' : Fin m → ℝ := -((A11')⁻¹.mulVec (A12'.mulVec y))
    have hA := blockMat_quadForm_complete_square A11 A12 A22 hPD11 uStar' y
    have hA' := blockMat_quadForm_complete_square A11' A12' A22' hPD11' uStar' y
    have h0' : quadForm A11' (uStar' - uStar') = 0 := by
      rw [sub_self, quadForm_zero_vec]
    have hnn : 0 ≤ quadForm A11 (uStar' - -(A11⁻¹.mulVec (A12.mulVec y))) :=
      quadForm_nonneg_of_isSymPosDef A11 hPD11 _
    have hL := hLoew (Sum.elim uStar' y)
    linarith
  refine ⟨hPD11', hmono, ?_⟩
  intro hPDblock
  have hS_PD : IsSymPosDef (schurComp A11 A12 A22) := by
    refine ⟨schurComp_isSymm A11 A12 A22 hPD11 hSym22, fun y hy => ?_⟩
    let uStar : Fin m → ℝ := -(A11⁻¹.mulVec (A12.mulVec y))
    have hA := blockMat_quadForm_complete_square A11 A12 A22 hPD11 uStar y
    have h0 : quadForm A11 (uStar - uStar) = 0 := by rw [sub_self, quadForm_zero_vec]
    have hne : ∃ idx : Fin m ⊕ Fin k, Sum.elim uStar y idx ≠ 0 := by
      obtain ⟨j, hj⟩ := hy
      exact ⟨Sum.inr j, hj⟩
    have hpos := hPDblock.2 (Sum.elim uStar y) hne
    linarith
  have hS'_PD : IsSymPosDef (schurComp A11' A12' A22') :=
    ⟨schurComp_isSymm A11' A12' A22' hPD11' hSym22',
      fun y hy => lt_of_lt_of_le (hS_PD.2 y hy) (hmono y)⟩
  exact ⟨hS_PD, hS'_PD⟩

/-! ### `BL.4-Program` — Soundness of Computable `Rat` Verifier `verifyCompensatedBlrRat` -/

/-- `BL.4-Program`: Soundness of the computable `Rat` `SS-CBLR` certificate checker. -/
theorem verifyCompensatedBlrRat_sound
    {n p : ℕ} (blk : Fin n → Fin p)
    (d : Fin n → ℚ) (dmin : Fin p → ℚ) (sqrtLo : Fin p → ℚ)
    (T : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin n → Fin n → ℚ) (ε : Fin p → Fin p → ℚ) (δmax : ℚ)
    (h : RatCompensatedBlrValid blk d dmin sqrtLo T E ε δmax) :
    CompensatedBlrValid blk (liftVec d) (liftVec dmin) T (liftMat E) (fun I J => (ε I J : ℝ)) (δmax : ℝ) ∧
    (∀ x : Fin n → ℝ,
      quadForm (diagMat (liftVec d) + T) x ≤
        quadForm (diagMat (liftVec d) + T + liftMat E) x +
          compensatedShiftQuad blk (liftVec dmin) (fun I J => (ε I J : ℝ)) x ∧
      quadForm (diagMat (liftVec d) + T + liftMat E) x +
          compensatedShiftQuad blk (liftVec dmin) (fun I J => (ε I J : ℝ)) x ≤
        (1 + 2 * (δmax : ℝ)) * quadForm (diagMat (liftVec d) + T) x) := by
  obtain ⟨hT, hchk⟩ := h
  unfold verifyCompensatedBlrRat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, finAll_eq_true_iff] at hchk
  obtain ⟨⟨⟨⟨⟨hδq, hsqrtq⟩, hdleq⟩, hEq⟩, hεq⟩, hBudq⟩ := hchk
  have hsqrtLo_pos : ∀ I : Fin p, 0 < (sqrtLo I : ℝ) := fun I => by
    exact_mod_cast (hsqrtq I).1
  have hsqrtLo_le : ∀ I : Fin p, (sqrtLo I : ℝ) ≤ Real.sqrt (liftVec dmin I) := by
    intro I
    have hsq : (sqrtLo I : ℝ) ^ 2 ≤ liftVec dmin I := by
      have hq : (sqrtLo I * sqrtLo I : ℚ) ≤ dmin I := (hsqrtq I).2
      have hr : ((sqrtLo I * sqrtLo I : ℚ) : ℝ) ≤ (dmin I : ℝ) := by exact_mod_cast hq
      simpa [liftVec, sq] using hr
    exact Real.le_sqrt_of_sq_le hsq
  have hdmin_pos : ∀ I : Fin p, 0 < liftVec dmin I := by
    intro I
    unfold liftVec
    have hpos : (0 : ℚ) < sqrtLo I * sqrtLo I := mul_pos (hsqrtq I).1 (hsqrtq I).1
    have hlt : (0 : ℚ) < dmin I := lt_of_lt_of_le hpos (hsqrtq I).2
    exact_mod_cast hlt
  have hd_le : ∀ i : Fin n, liftVec dmin (blk i) ≤ liftVec d i := fun i => by
    unfold liftVec
    exact_mod_cast hdleq i
  have hEsym : (liftMat E).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, liftMat, Matrix.of_apply]
    exact_mod_cast (hEq j i).1
  have hEblkDiag : ∀ i j : Fin n, blk i = blk j → liftMat E i j = 0 := by
    intro i j hij
    have h2 := (hEq i j).2
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at h2
    simp [liftMat, h2]
  have hεnn : ∀ I J : Fin p, 0 ≤ (ε I J : ℝ) := fun I J => by
    exact_mod_cast ((hεq I).2 J).1.1
  have hεsym : ∀ I J : Fin p, (ε I J : ℝ) = (ε J I : ℝ) := fun I J => by
    exact_mod_cast ((hεq I).2 J).1.2
  have hεdiag : ∀ I : Fin p, (ε I I : ℝ) = 0 := fun I => by
    exact_mod_cast (hεq I).1
  have hBlkNorm : ∀ I J : Fin p, ∀ x : Fin n → ℝ, I ≠ J →
      |blkBilinear blk (liftMat E) I J x| ≤ (ε I J : ℝ) * blkNorm blk I x * blkNorm blk J x := by
    intro I J x hIJ
    have hf := ((hεq I).2 J).2
    simp only [hIJ, ↓reduceIte, decide_eq_true_eq] at hf
    have hfr : (ratBlkFrobSq blk E I J : ℝ) ≤ ((ε I J * ε I J : ℚ) : ℝ) := by exact_mod_cast hf
    rw [ratBlkFrobSq_cast] at hfr
    have hfr' : (∑ i ∈ Finset.univ.filter (fun i => blk i = I),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = J), (liftMat E i j) ^ 2) ≤ (ε I J : ℝ) ^ 2 := by
      simpa [sq] using hfr
    exact blkBilinear_le_of_frob_sq blk (liftMat E) I J (ε I J : ℝ) (hεnn I J) hfr' x
  have hBudget : ∀ I : Fin p,
      ∑ J ∈ Finset.univ.erase I, (ε I J : ℝ) / Real.sqrt (liftVec dmin I * liftVec dmin J) ≤
        (δmax : ℝ) := by
    intro I
    have hbr : (ratBlockBudget sqrtLo ε I : ℝ) ≤ (δmax : ℝ) := by exact_mod_cast hBudq I
    rw [ratBlockBudget_cast] at hbr
    refine le_trans ?_ hbr
    refine Finset.sum_le_sum fun J _ => ?_
    have hden_pos : 0 < (sqrtLo I : ℝ) * (sqrtLo J : ℝ) :=
      mul_pos (hsqrtLo_pos I) (hsqrtLo_pos J)
    have hden_le : (sqrtLo I : ℝ) * (sqrtLo J : ℝ) ≤
        Real.sqrt (liftVec dmin I * liftVec dmin J) := by
      rw [Real.sqrt_mul (hdmin_pos I).le]
      exact mul_le_mul (hsqrtLo_le I) (hsqrtLo_le J) (hsqrtLo_pos J).le (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_left (hεnn I J) hden_pos hden_le
  have hvalid : CompensatedBlrValid blk (liftVec d) (liftVec dmin) T (liftMat E)
      (fun I J => (ε I J : ℝ)) (δmax : ℝ) :=
    ⟨hdmin_pos, hd_le, hT, ⟨hEsym, hEblkDiag, hεnn, hεsym, hεdiag, hBlkNorm⟩,
      by exact_mod_cast hδq, hBudget⟩
  exact ⟨hvalid, (compensated_blr_kappa_free_condition blk (liftVec d) (liftVec dmin) T
    (liftMat E) (fun I J => (ε I J : ℝ)) (δmax : ℝ) hvalid).1⟩

/-! ### `BL.4-Derive` — Concrete 4-Cell Sliver-vs-Floodplain `SS-CBLR` Verification -/

lemma sliver_floodplain_laplacian_spsd : IsSpsdLaplacian sliverFloodplainLaplacian := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sliverFloodplainLaplacian]
  · intro x
    have hexp : quadForm sliverFloodplainLaplacian x =
        100000000 * (x 0 - x 1) ^ 2 +
        10000 * (x 1 - x 2) ^ 2 +
        10000 * (x 2 - x 3) ^ 2 := by
      unfold quadForm sliverFloodplainLaplacian
      simp only [Fin.sum_univ_four]
      norm_num
      ring
    rw [hexp]
    positivity

/-- `BL.4-Derive`: Exact computable `Rat` verification on the derived 4-cell, 2-block
sliver-vs-floodplain instance (`100×` storage contrast, `w_sliver = 10^8`): accepts at
`δmax = 1 / 20`, rejects at `δmax = 1 / 25`, and certifies `A ⪯ A + E + Δ ⪯ (11 / 10) A`. -/
theorem sliver_floodplain_blr_rat_verified :
    verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 20) = true ∧
    verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 25) = false ∧
    ∀ x : Fin 4 → ℝ,
      quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian) x ≤
        quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian +
          liftMat sliverFloodplainE) x +
          compensatedShiftQuad sliverFloodplainBlk (liftVec sliverFloodplainDmin)
            (fun I J => (sliverFloodplainEps I J : ℝ)) x ∧
      quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian +
          liftMat sliverFloodplainE) x +
          compensatedShiftQuad sliverFloodplainBlk (liftVec sliverFloodplainDmin)
            (fun I J => (sliverFloodplainEps I J : ℝ)) x ≤
        ((11 : ℝ) / 10) *
          quadForm (diagMat (liftVec sliverFloodplainD) + sliverFloodplainLaplacian) x := by
  have hacc : verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 20) = true := by
    norm_num [verifyCompensatedBlrRat, ratBlockBudget, ratBlkFrobSq, finAll, finSum,
      sliverFloodplainBlk, sliverFloodplainD, sliverFloodplainDmin, sliverFloodplainSqrtLo,
      sliverFloodplainE, sliverFloodplainEps]
  have hrej : verifyCompensatedBlrRat sliverFloodplainBlk sliverFloodplainD sliverFloodplainDmin
      sliverFloodplainSqrtLo sliverFloodplainE sliverFloodplainEps (1 / 25) = false := by
    norm_num [verifyCompensatedBlrRat, ratBlockBudget, ratBlkFrobSq, finAll, finSum,
      sliverFloodplainBlk, sliverFloodplainD, sliverFloodplainDmin, sliverFloodplainSqrtLo,
      sliverFloodplainE, sliverFloodplainEps]
  have hsound := (verifyCompensatedBlrRat_sound sliverFloodplainBlk sliverFloodplainD
    sliverFloodplainDmin sliverFloodplainSqrtLo sliverFloodplainLaplacian sliverFloodplainE
    sliverFloodplainEps (1 / 20) ⟨sliver_floodplain_laplacian_spsd, hacc⟩).2
  refine ⟨hacc, hrej, fun x => ?_⟩
  have hx := hsound x
  have hc : (1 + 2 * (((1 : ℚ) / 20 : ℚ) : ℝ)) = (11 : ℝ) / 10 := by norm_num
  rw [hc] at hx
  exact hx

end

end FloodLeanCompensatedBlrCholesky
