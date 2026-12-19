module

public import FloodLeanCompensatedBlrCholesky.Spec.CompensatedBlrCholesky

/-!
Proof plan — `Proof/Common`
Shared algebraic, quadratic-form, weighted AM–GM, Cauchy–Schwarz, Rayleigh-quotient, and
`finSum`/`finAll` bridge lemmas reused across `MMatrixTileDrop`, `CompensatedBLR`,
`Counterexample`, and `Witness/CompensatedBlrCholesky`.
Lemmas: `quadForm_add`, `quadForm_sub`, `quadForm_diagMat`, `quadForm_eq_dotProduct_mulVec`,
  `quadForm_pos_of_pos_diag_spsd`, `weighted_am_gm_sqrt`, `rayleigh_spread_of_sandwich`,
  `blkNormSq_nonneg`, `blkNorm_sq`, `sum_blkNormSq`, `blkBilinear_CauchySchwarz_frob`,
  `finSum_eq_sum`, `finAll_eq_true_iff`, `ratBlkFrobSq_cast`, `ratBlockBudget_cast` (all proved).
first_unjustified_step: Exact-arithmetic algebraic identities in `ℝ` and `ℚ`; FP64 summation order,
RRQR Householder rounding, and compiled-engine timing remain `PENDING-L2` (see `Spec/Common.lean`).
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-! ### Basic quadratic form identities -/

lemma quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma quadForm_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma quadForm_zero_vec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    quadForm A 0 = 0 := by
  simp [quadForm]

lemma quadForm_diagMat {n : ℕ} (d : Fin n → ℝ) (x : Fin n → ℝ) :
    quadForm (diagMat d) x = ∑ i : Fin n, d i * (x i) ^ 2 := by
  simp only [quadForm, diagMat, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]; ring
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma quadForm_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm A x = dotProduct x (A.mulVec x) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma diagMat_isSymm {n : ℕ} (d : Fin n → ℝ) : (diagMat d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, diagMat, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma sum_pos_of_pos_diag {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (x : Fin n → ℝ) (hx : ∃ i, x i ≠ 0) :
    0 < ∑ i : Fin n, d i * (x i) ^ 2 := by
  obtain ⟨i0, hi0⟩ := hx
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _)) ?_
  exact ⟨i0, Finset.mem_univ i0, mul_pos (hd i0) (sq_pos_of_ne_zero hi0)⟩

lemma quadForm_pos_of_pos_diag_spsd {n : ℕ} (d : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i, 0 < d i) (hT : IsSpsdLaplacian T) :
    IsSymPosDef (diagMat d + T) := by
  refine ⟨(diagMat_isSymm d).add hT.1, fun x hx => ?_⟩
  rw [quadForm_add, quadForm_diagMat]
  exact add_pos_of_pos_of_nonneg (sum_pos_of_pos_diag d hd x hx) (hT.2 x)

lemma quadForm_nonneg_of_isSymPosDef {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hPD : IsSymPosDef A) (x : ι → ℝ) :
    0 ≤ quadForm A x := by
  by_cases hx : ∃ i, x i ≠ 0
  · exact (hPD.2 x hx).le
  · push Not at hx
    have h0 : x = 0 := funext hx
    rw [h0, quadForm_zero_vec]

/-! ### Weighted AM–GM & Rayleigh quotient spread -/

/-- Weighted AM–GM inequality: for `a, b > 0` and `u, v ≥ 0`,
`2 u v ≤ √(a / b) u² + √(b / a) v²`. -/
lemma weighted_am_gm_sqrt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * u * v ≤ Real.sqrt (a / b) * u ^ 2 + Real.sqrt (b / a) * v ^ 2 := by
  have hab : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha hb)
  have hba : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hprod : Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
    rw [← Real.sqrt_mul (div_pos ha hb).le]
    have h1 : (a / b) * (b / a) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hsq : 0 ≤ (Real.sqrt (Real.sqrt (a / b)) * u - Real.sqrt (Real.sqrt (b / a)) * v) ^ 2 :=
    sq_nonneg _
  have h1 : Real.sqrt (Real.sqrt (a / b)) ^ 2 = Real.sqrt (a / b) := Real.sq_sqrt hab.le
  have h2 : Real.sqrt (Real.sqrt (b / a)) ^ 2 = Real.sqrt (b / a) := Real.sq_sqrt hba.le
  have h3 : Real.sqrt (Real.sqrt (a / b)) * Real.sqrt (Real.sqrt (b / a)) = 1 := by
    rw [← Real.sqrt_mul hab.le, hprod, Real.sqrt_one]
  have hexp :
      (Real.sqrt (Real.sqrt (a / b)) * u - Real.sqrt (Real.sqrt (b / a)) * v) ^ 2 =
      Real.sqrt (a / b) * u ^ 2 + Real.sqrt (b / a) * v ^ 2 - 2 * u * v := by
    calc
      (Real.sqrt (Real.sqrt (a / b)) * u - Real.sqrt (Real.sqrt (b / a)) * v) ^ 2
          = (Real.sqrt (Real.sqrt (a / b)) ^ 2) * u ^ 2 +
            (Real.sqrt (Real.sqrt (b / a)) ^ 2) * v ^ 2 -
            2 * (Real.sqrt (Real.sqrt (a / b)) * Real.sqrt (Real.sqrt (b / a))) * u * v := by ring
      _ = Real.sqrt (a / b) * u ^ 2 + Real.sqrt (b / a) * v ^ 2 - 2 * u * v := by
            rw [h1, h2, h3]; ring
  linarith

/-- Symmetric `sqrt` identity: `√(a / b) = a / √(a * b)` for `a, b > 0`. -/
lemma sqrt_div_eq_mul_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) = a / Real.sqrt (a * b) := by
  have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [eq_div_iff hab.ne']
  rw [← Real.sqrt_mul (div_pos ha hb).le]
  have h : (a / b) * (a * b) = a * a := by field_simp
  rw [h, Real.sqrt_mul_self ha.le]

/-- Generalized Rayleigh-quotient spread from a two-sided quadratic sandwich `lo * qA ≤ qB ≤ hi * qA`. -/
lemma rayleigh_spread_of_sandwich {lo hi qAx qBx qAy qBy : ℝ}
    (hlo : 0 < lo) (hqAx : 0 < qAx) (hqAy : 0 < qAy)
    (hx_lo : lo * qAx ≤ qBx) (hx_hi : qBx ≤ hi * qAx)
    (hy_lo : lo * qAy ≤ qBy) (hy_hi : qBy ≤ hi * qAy) :
    (qBx / qAx) / (qBy / qAy) ≤ hi / lo := by
  have _ := hx_lo
  have _ := hy_hi
  have hqBy : 0 < qBy := lt_of_lt_of_le (mul_pos hlo hqAy) hy_lo
  have h1 : qBx / qAx ≤ hi := (div_le_iff₀ hqAx).mpr hx_hi
  have h2 : lo ≤ qBy / qAy := (le_div_iff₀ hqAy).mpr hy_lo
  have hpos_r : 0 < qBy / qAy := div_pos hqBy hqAy
  have hhi_nonneg : 0 ≤ hi := le_trans hlo.le (le_trans ((le_div_iff₀ hqAx).mpr hx_lo) h1)
  calc
    (qBx / qAx) / (qBy / qAy) ≤ hi / (qBy / qAy) :=
      div_le_div_of_nonneg_right h1 hpos_r.le
    _ ≤ hi / lo :=
      div_le_div_of_nonneg_left hhi_nonneg hlo h2

/-! ### Block norm and Cauchy–Schwarz helpers -/

lemma blkNormSq_nonneg {n p : ℕ} (blk : Fin n → Fin p) (I : Fin p) (x : Fin n → ℝ) :
    0 ≤ blkNormSq blk I x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blkNorm_nonneg {n p : ℕ} (blk : Fin n → Fin p) (I : Fin p) (x : Fin n → ℝ) :
    0 ≤ blkNorm blk I x :=
  Real.sqrt_nonneg _

lemma blkNorm_sq {n p : ℕ} (blk : Fin n → Fin p) (I : Fin p) (x : Fin n → ℝ) :
    (blkNorm blk I x) ^ 2 = blkNormSq blk I x :=
  Real.sq_sqrt (blkNormSq_nonneg blk I x)

lemma sum_blkNormSq_weighted {n p : ℕ} (blk : Fin n → Fin p) (w : Fin p → ℝ) (x : Fin n → ℝ) :
    ∑ I : Fin p, w I * blkNormSq blk I x = ∑ i : Fin n, w (blk i) * (x i) ^ 2 := by
  simp only [blkNormSq, Finset.mul_sum]
  have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n))) (g := blk)
      (f := fun i => w (blk i) * (x i) ^ 2)
  rw [← h]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter] at hi
  rw [hi.2]

lemma quadForm_eq_sum_blkBilinear {n p : ℕ} (blk : Fin n → Fin p)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm E x = ∑ I : Fin p, ∑ J : Fin p, blkBilinear blk E I J x := by
  unfold quadForm blkBilinear
  have h1 := (Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n))) (g := blk)
      (f := fun i => ∑ j : Fin n, x i * E i j * x j)).symm
  rw [h1]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h2 : ∀ i : Fin n,
      (∑ j : Fin n, x i * E i j * x j) =
      ∑ J : Fin p, ∑ j ∈ Finset.univ.filter (fun j => blk j = J), x i * E i j * x j :=
    fun i => (Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n))) (g := blk)
      (f := fun j => x i * E i j * x j)).symm
  simp_rw [h2]
  exact Finset.sum_comm

/-- Block Frobenius norm bounds the block bilinear form via Cauchy–Schwarz:
`(|x_Iᵀ E_{IJ} x_J|)² ≤ (∑_{i∈I} ∑_{j∈J} E_{ij}²) * ‖x_I‖₂² * ‖x_J‖₂²`. -/
lemma blkBilinear_sq_le_frob {n p : ℕ} (blk : Fin n → Fin p)
    (E : Matrix (Fin n) (Fin n) ℝ) (I J : Fin p) (x : Fin n → ℝ) :
    (blkBilinear blk E I J x) ^ 2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => blk i = I),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = J), (E i j) ^ 2) *
        blkNormSq blk I x * blkNormSq blk J x := by
  let SI := Finset.univ.filter (fun i => blk i = I)
  let SJ := Finset.univ.filter (fun j => blk j = J)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (SI ×ˢ SJ)
      (fun ij : Fin n × Fin n => E ij.1 ij.2)
      (fun ij : Fin n × Fin n => x ij.1 * x ij.2)
  have hL : (∑ ij ∈ SI ×ˢ SJ, E ij.1 ij.2 * (x ij.1 * x ij.2)) = blkBilinear blk E I J x := by
    rw [Finset.sum_product]
    unfold blkBilinear
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hR1 : (∑ ij ∈ SI ×ˢ SJ, (E ij.1 ij.2) ^ 2) =
      ∑ i ∈ SI, ∑ j ∈ SJ, (E i j) ^ 2 := by
    rw [Finset.sum_product]
  have hR2 : (∑ ij ∈ SI ×ˢ SJ, (x ij.1 * x ij.2) ^ 2) =
      blkNormSq blk I x * blkNormSq blk J x := by
    rw [Finset.sum_product]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [hL, hR1, hR2] at hCS
  linarith

/-- Consequence of `blkBilinear_sq_le_frob`: if `‖E_{IJ}‖_F² ≤ ε²` with `ε ≥ 0`, then
`|x_Iᵀ E_{IJ} x_J| ≤ ε * ‖x_I‖₂ * ‖x_J‖₂`. -/
lemma blkBilinear_le_of_frob_sq {n p : ℕ} (blk : Fin n → Fin p)
    (E : Matrix (Fin n) (Fin n) ℝ) (I J : Fin p) (e : ℝ) (he : 0 ≤ e)
    (hfrob : (∑ i ∈ Finset.univ.filter (fun i => blk i = I),
      ∑ j ∈ Finset.univ.filter (fun j => blk j = J), (E i j) ^ 2) ≤ e ^ 2)
    (x : Fin n → ℝ) :
    |blkBilinear blk E I J x| ≤ e * blkNorm blk I x * blkNorm blk J x := by
  have hRnonneg : 0 ≤ e * blkNorm blk I x * blkNorm blk J x :=
    mul_nonneg (mul_nonneg he (blkNorm_nonneg blk I x)) (blkNorm_nonneg blk J x)
  have hsq : (blkBilinear blk E I J x) ^ 2 ≤ (e * blkNorm blk I x * blkNorm blk J x) ^ 2 := by
    calc
      (blkBilinear blk E I J x) ^ 2
          ≤ (∑ i ∈ Finset.univ.filter (fun i => blk i = I),
              ∑ j ∈ Finset.univ.filter (fun j => blk j = J), (E i j) ^ 2) *
              blkNormSq blk I x * blkNormSq blk J x :=
            blkBilinear_sq_le_frob blk E I J x
      _ ≤ e ^ 2 * blkNormSq blk I x * blkNormSq blk J x := by
            have hnn : 0 ≤ blkNormSq blk I x * blkNormSq blk J x :=
              mul_nonneg (blkNormSq_nonneg blk I x) (blkNormSq_nonneg blk J x)
            have := mul_le_mul_of_nonneg_right hfrob hnn
            linarith
      _ = (e * blkNorm blk I x * blkNorm blk J x) ^ 2 := by
            rw [mul_pow, mul_pow, blkNorm_sq, blkNorm_sq]
  have habs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hRnonneg] at habs
  exact habs

/-! ### Computable `Rat` fold bridges -/

lemma finSum_eq_sum : ∀ {n : ℕ} (f : Fin n → ℚ), finSum f = ∑ i : Fin n, f i
  | 0, _ => by simp [finSum]
  | n + 1, f => by
      simp only [finSum, Fin.sum_univ_castSucc]
      rw [finSum_eq_sum (fun i : Fin n => f i.castSucc)]

lemma finAll_eq_true_iff : ∀ {n : ℕ} (p : Fin n → Bool),
    finAll p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => by simp [finAll]
  | n + 1, p => by
      simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff, Fin.forall_fin_succ']

lemma ratBlkFrobSq_cast {n p : ℕ} (blk : Fin n → Fin p)
    (E : Fin n → Fin n → ℚ) (I J : Fin p) :
    (ratBlkFrobSq blk E I J : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i => blk i = I),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = J), (liftMat E i j) ^ 2 := by
  unfold ratBlkFrobSq
  rw [finSum_eq_sum, Rat.cast_sum]
  have houter :
      (∑ i : Fin n, ((if blk i = I then finSum (fun j : Fin n => if blk j = J then E i j * E i j else 0) else 0 : ℚ) : ℝ)) =
      ∑ i : Fin n, if blk i = I then (finSum (fun j : Fin n => if blk j = J then E i j * E i j else 0) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [houter, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finSum_eq_sum, Rat.cast_sum]
  have hinner :
      (∑ j : Fin n, ((if blk j = J then E i j * E i j else 0 : ℚ) : ℝ)) =
      ∑ j : Fin n, if blk j = J then (liftMat E i j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp [liftMat, sq]
    · simp
  rw [hinner, ← Finset.sum_filter]

lemma ratBlockBudget_cast {p : ℕ} (sqrtLo : Fin p → ℚ) (ε : Fin p → Fin p → ℚ) (I : Fin p) :
    (ratBlockBudget sqrtLo ε I : ℝ) =
      ∑ J ∈ Finset.univ.erase I, (ε I J : ℝ) / ((sqrtLo I : ℝ) * (sqrtLo J : ℝ)) := by
  unfold ratBlockBudget
  rw [finSum_eq_sum, Rat.cast_sum]
  have h1 :
      (∑ J : Fin p, ((if J = I then (0 : ℚ) else ε I J / (sqrtLo I * sqrtLo J) : ℚ) : ℝ)) =
      ∑ J ∈ Finset.univ.filter (fun J : Fin p => J ≠ I),
        (ε I J : ℝ) / ((sqrtLo I : ℝ) * (sqrtLo J : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J = I
    · simp [h]
    · simp [h]
  refine h1.trans ?_
  congr 1
  ext J
  simp [Finset.mem_erase, Finset.mem_filter]

end

end FloodLeanCompensatedBlrCholesky
