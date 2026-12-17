module

public import FloodLeanRtzQuantizedSddKron.Spec.RtzQuantization
public import FloodLeanRtzQuantizedSddKron.Proof.Common

/-!
Proof plan — `RtzQuantization` (`RQ.1`, `RQ.2`, `RQ.5`)
Strategy: one scalar fact (`rtz_nonneg_le`: `0 ≤ ⌊2^b x⌋ / 2^b ≤ x` for `x ≥ 0`) gives entrywise
shrinkage, so row radii shrink and `RowNormSdd` is preserved at every precision `b`. One shared
energy bound (`cross_sum_bounds`) then proves BOTH the `(0, 2)` Rayleigh window of `I - Ŵ`
(`rowNormSdd_rayleigh`) and the parabolic window `[1, 1 + 2 Fo]` of `D + L_C`; the Jacobi
scaling is a change of variables `x = D^{-1/2} y`. The RTN refutation evaluates
`⌊2^8 · 1279/1280 + 1/2⌋ = 256` exactly via `Int.floor_eq_iff` and `norm_num`.
Lemmas: `rtz_nonneg_le` · `quadForm_normMat` · `rowNormSdd_rayleigh` · `parabolicMat_apply` ·
  `parabolic_quadForm` · `parabolic_rowMargin` · `parabolic_energy_lower` ·
  `parabolicMat_sddMMatrix` · `parabolic_strictPosDef`
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Whether the integer kernel really truncates (RTZ) on every code path,
including saturation at `2^b - 1` and the accumulation inside each smoother sweep (PENDING-L2).
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.RtzQuantization

/-- Scalar RTZ fact: `0 ≤ rtz b x ≤ x` for every `x ≥ 0` and every precision `b`. -/
theorem rtz_nonneg_le (b : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rtz b x ∧ rtz b x ≤ x := by
  have hpos : (0 : ℝ) < 2 ^ b := pow_pos (by norm_num) b
  unfold rtz
  constructor
  · refine div_nonneg ?_ hpos.le
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hpos.le hx)
  · rw [div_le_iff₀ hpos]
    have hfl := Int.floor_le ((2 : ℝ) ^ b * x)
    linarith

/-- RQ.1a RTZ quantization at ANY precision `b` keeps every weight in `[0, w i j]`. -/
theorem rtz_quant_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    ∀ i j, 0 ≤ quantRtz b w i j ∧ quantRtz b w i j ≤ w i j :=
  fun i j => rtz_nonneg_le b (hw.hNonneg i j)

theorem rtz_offRowSum_le {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) (i : n) :
    offRowSum (quantRtz b w) i ≤ offRowSum w i :=
  Finset.sum_le_sum fun j _ => (rtz_nonneg_le b (hw.hNonneg i j)).2

/-- RQ.1b RTZ quantization at ANY precision `b` preserves the row-normalized symmetric SDD
M-matrix structure, in particular strict diagonal dominance `∑_{j ≠ i} ŵ i j < 1`. -/
theorem rtz_preserves_rowNormSdd {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    RowNormSdd (quantRtz b w) where
  hSymm := by
    intro i j
    show rtz b (w i j) = rtz b (w j i)
    rw [hw.hSymm i j]
  hNonneg := fun i j => (rtz_nonneg_le b (hw.hNonneg i j)).1
  hRowLt := fun i => lt_of_le_of_lt (rtz_offRowSum_le b w hw i) (hw.hRowLt i)

/-- RQ.1c Gershgorin invariance: every RTZ-quantized row radius is nonnegative, does not
exceed the exact radius, and its disk `[1 - r_i, 1 + r_i]` lies strictly inside `(0, 2)`. -/
theorem rtz_gershgorin_disks {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    ∀ i, 0 ≤ offRowSum (quantRtz b w) i ∧ offRowSum (quantRtz b w) i ≤ offRowSum w i ∧
      0 < 1 - offRowSum (quantRtz b w) i ∧ 1 + offRowSum (quantRtz b w) i < 2 := by
  intro i
  have h0 : 0 ≤ offRowSum (quantRtz b w) i :=
    Finset.sum_nonneg fun j _ => (rtz_nonneg_le b (hw.hNonneg i j)).1
  have h1 := rtz_offRowSum_le b w hw i
  have h2 := (rtz_preserves_rowNormSdd b w hw).hRowLt i
  refine ⟨h0, h1, ?_, ?_⟩ <;> linarith

theorem quadForm_normMat {n : Type*} [Fintype n] [DecidableEq n] (v : n → n → ℝ) (x : n → ℝ) :
    quadForm (normMat v) x = ∑ i, x i ^ 2 - ∑ i, ∑ j, x i * offDiag v i j * x j := by
  have hM : normMat v = fun i j => (if i = j then (1 : ℝ) else 0) - offDiag v i j := by
    funext i j
    unfold normMat offDiag
    split_ifs <;> ring
  rw [hM, quadForm_diag_sub (fun _ => (1 : ℝ)) (offDiag v) x]
  simp only [one_mul]

/-- Rayleigh window `(0, 2)` for ANY row-normalized symmetric SDD weight matrix. -/
theorem rowNormSdd_rayleigh {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → n → ℝ) (hv : RowNormSdd v) (x : n → ℝ) (hx : ∃ i, x i ≠ 0) :
    0 < quadForm (normMat v) x ∧ quadForm (normMat v) x < 2 * normSq x := by
  obtain ⟨hlo, hhi⟩ :=
    cross_sum_bounds (offDiag v) x (offDiag_symm v hv.hSymm) (offDiag_nonneg v hv.hNonneg)
  have hR : ∑ i, (∑ j, offDiag v i j) * x i ^ 2 < ∑ i, x i ^ 2 := by
    obtain ⟨k, hk⟩ := hx
    apply Finset.sum_lt_sum
    · intro i _
      rw [sum_offDiag]
      have hlt := hv.hRowLt i
      nlinarith [sq_nonneg (x i)]
    · refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [sum_offDiag]
      have hlt := hv.hRowLt k
      have hk2 : 0 < x k ^ 2 := lt_of_le_of_ne (sq_nonneg (x k)) (Ne.symm (pow_ne_zero 2 hk))
      nlinarith
  have hN : normSq x = ∑ i, x i ^ 2 := by
    unfold normSq dot
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [quadForm_normMat, hN]
  constructor <;> linarith

/-- RQ.1d Rayleigh quotient of the RTZ-quantized `M̂ = I - Ŵ` lies in `(0, 2)`:
`0 < xᵀ M̂ x < 2 ‖x‖₂²` for every nonzero `x` (Jacobi/Chebyshev stability window). -/
theorem rtz_rayleigh_in_open_0_2 {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) (x : n → ℝ) (hx : ∃ i, x i ≠ 0) :
    0 < quadForm (normMat (quantRtz b w)) x ∧
      quadForm (normMat (quantRtz b w)) x < 2 * normSq x :=
  rowNormSdd_rayleigh (quantRtz b w) (rtz_preserves_rowNormSdd b w hw) x hx

/-! ### RQ.2 — round-to-nearest refutation -/

/-- The refuting weights: off-diagonal `1279/1280` (strictly dominant, `r = 0.99921875`). -/
def rtnBreakWeights : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1279 / 1280

theorem rtn8_val : rtn 8 (1279 / 1280) = 1 := by
  unfold rtn
  have h : ⌊(2 : ℝ) ^ 8 * (1279 / 1280) + 1 / 2⌋ = 256 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [h]
  norm_num

theorem rtn8_zero : rtn 8 0 = 0 := by
  unfold rtn
  have h : ⌊(2 : ℝ) ^ 8 * 0 + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [h]
  norm_num

theorem rtnBreak_rowNormSdd : RowNormSdd rtnBreakWeights where
  hSymm := by
    intro i j
    unfold rtnBreakWeights
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  hNonneg := by
    intro i j
    unfold rtnBreakWeights
    split_ifs <;> norm_num
  hRowLt := by
    intro i
    obtain ⟨h0, h1⟩ := offRowSum_fin2 rtnBreakWeights
    rcases fin2_cases i with rfl | rfl
    · rw [h0]
      unfold rtnBreakWeights
      rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)]
      norm_num
    · rw [h1]
      unfold rtnBreakWeights
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
      norm_num

theorem rtnBreak_quant (i j : Fin 2) :
    quantRtn 8 rtnBreakWeights i j = if i = j then 0 else 1 := by
  unfold quantRtn rtnBreakWeights
  split_ifs
  · exact rtn8_zero
  · exact rtn8_val

theorem rtnBreak_normMat (i j : Fin 2) :
    normMat (quantRtn 8 rtnBreakWeights) i j = if i = j then 1 else -1 := by
  unfold normMat
  rw [rtnBreak_quant]
  split_ifs <;> norm_num

theorem rtnBreak_quadForm (x : Fin 2 → ℝ) :
    quadForm (normMat (quantRtn 8 rtnBreakWeights)) x = (x 0 - x 1) ^ 2 := by
  have e00 : normMat (quantRtn 8 rtnBreakWeights) 0 0 = 1 := by
    rw [rtnBreak_normMat]
    exact ite_eq_left rfl
  have e01 : normMat (quantRtn 8 rtnBreakWeights) 0 1 = -1 := by
    rw [rtnBreak_normMat]
    exact ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)
  have e10 : normMat (quantRtn 8 rtnBreakWeights) 1 0 = -1 := by
    rw [rtnBreak_normMat]
    exact ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)
  have e11 : normMat (quantRtn 8 rtnBreakWeights) 1 1 = 1 := by
    rw [rtnBreak_normMat]
    exact ite_eq_left rfl
  unfold quadForm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, e00, e01, e10, e11]
  ring

/-- The alternating test vector `(1, -1)`. -/
def xAlt : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

theorem xAlt0 : xAlt 0 = 1 := by
  unfold xAlt
  exact ite_eq_left rfl

theorem xAlt1 : xAlt 1 = -1 := by
  unfold xAlt
  exact ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)

/-- RQ.2 Machine-checked refutation of round-to-nearest. -/
theorem rtn_breaks_sdd_counterexample :
    ∃ w : Fin 2 → Fin 2 → ℝ, RowNormSdd w ∧ RowNormSdd (quantRtz 8 w) ∧
      ¬ RowNormSdd (quantRtn 8 w) ∧
      (∃ x : Fin 2 → ℝ, (∃ i, x i ≠ 0) ∧ quadForm (normMat (quantRtn 8 w)) x ≤ 0) ∧
      (∃ x : Fin 2 → ℝ, (∃ i, x i ≠ 0) ∧
        2 * normSq x ≤ quadForm (normMat (quantRtn 8 w)) x) := by
  refine ⟨rtnBreakWeights, rtnBreak_rowNormSdd,
    rtz_preserves_rowNormSdd 8 rtnBreakWeights rtnBreak_rowNormSdd, ?_, ?_, ?_⟩
  · intro h
    have h0 := h.hRowLt 0
    rw [(offRowSum_fin2 _).1, rtnBreak_quant, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)] at h0
    exact lt_irrefl _ h0
  · refine ⟨fun _ => 1, ⟨0, one_ne_zero⟩, ?_⟩
    rw [rtnBreak_quadForm]
    norm_num
  · refine ⟨xAlt, ⟨0, by rw [xAlt0]; norm_num⟩, ?_⟩
    have hn : normSq xAlt = 2 := by
      unfold normSq dot
      rw [Fin.sum_univ_two, xAlt0, xAlt1]
      norm_num
    rw [rtnBreak_quadForm, hn, xAlt0, xAlt1]
    norm_num

/-! ### RQ.5 — parabolic Fourier-number conditioning -/

theorem parabolicMat_apply {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (i j : n) :
    parabolicMat D c i j = (if i = j then D i + offRowSum c i else 0) - offDiag c i j := by
  unfold parabolicMat laplacian offDiag
  split_ifs <;> ring

theorem parabolic_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (x : n → ℝ) :
    quadForm (parabolicMat D c) x =
      ∑ i, D i * x i ^ 2 + ∑ i, offRowSum c i * x i ^ 2 - ∑ i, ∑ j, x i * offDiag c i j * x j := by
  have hM : parabolicMat D c = fun i j => (if i = j then D i + offRowSum c i else 0) - offDiag c i j :=
    funext fun i => funext fun j => parabolicMat_apply D c i j
  have hsum : ∑ i, (D i + offRowSum c i) * x i ^ 2 =
      ∑ i, D i * x i ^ 2 + ∑ i, offRowSum c i * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hsum, hM]
  exact quadForm_diag_sub (fun i => D i + offRowSum c i) (offDiag c) x

theorem parabolic_rowMargin {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (i : n) :
    rowMargin Finset.univ (parabolicMat D c) i = D i := by
  unfold rowMargin
  simp only [parabolicMat_apply]
  have hd : ∑ j, (if i = j then D i + offRowSum c i else 0) = D i + offRowSum c i :=
    sum_ite_diag (fun k => D k + offRowSum c k) i
  rw [Finset.sum_sub_distrib, hd, sum_offDiag]
  ring

theorem parabolic_energy_lower {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (hS : IsSymmetric c) (hN : ∀ i j, 0 ≤ c i j) (x : n → ℝ) :
    ∑ i, D i * x i ^ 2 ≤ quadForm (parabolicMat D c) x := by
  have hhi := (cross_sum_bounds (offDiag c) x (offDiag_symm c hS) (offDiag_nonneg c hN)).2
  have hR : ∑ i, (∑ j, offDiag c i j) * x i ^ 2 = ∑ i, offRowSum c i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [sum_offDiag]
  rw [parabolic_quadForm]
  linarith

/-- Derived constructor: `D + L_C` with `D > 0` is a symmetric SDD M-matrix with margin `D`. -/
theorem parabolicMat_sddMMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (hD : ∀ i, 0 < D i) (hS : IsSymmetric c)
    (hN : ∀ i j, 0 ≤ c i j) :
    SddMMatrix (parabolicMat D c) := by
  show SddMMatrixOn Finset.univ (parabolicMat D c)
  refine ⟨fun i _ j _ => ?_, fun i _ j _ hij => ?_, fun i _ => ?_⟩
  · rw [parabolicMat_apply, parabolicMat_apply, offDiag_symm c hS i j]
    by_cases hij : i = j
    · subst hij
      rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  · rw [parabolicMat_apply, ite_eq_right hij]
    have hnn := offDiag_nonneg c hN i j
    linarith
  · rw [parabolic_rowMargin]
    exact hD i

/-- Derived: `D + L_C` with `D > 0` is strictly positive definite. -/
theorem parabolic_strictPosDef {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (hD : ∀ i, 0 < D i) (hS : IsSymmetric c)
    (hN : ∀ i j, 0 ≤ c i j) :
    IsStrictPosDef (parabolicMat D c) := by
  intro x ⟨k, hk⟩
  have hlow := parabolic_energy_lower D c hS hN x
  have hpos : 0 < ∑ i, D i * x i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hD i).le (sq_nonneg (x i)))
      ⟨k, Finset.mem_univ k,
        mul_pos (hD k) (lt_of_le_of_ne (sq_nonneg (x k)) (Ne.symm (pow_ne_zero 2 hk)))⟩
  linarith

/-- RQ.5a Parabolic energy bounds for `A = D + L_C`:
`∑ D_i x_i² ≤ xᵀ A x ≤ (1 + 2 Fo) ∑ D_i x_i²`. -/
theorem fourier_energy_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (Fo : ℝ) (hF : FourierValid D c Fo) (x : n → ℝ) :
    ∑ i, D i * x i ^ 2 ≤ quadForm (parabolicMat D c) x ∧
      quadForm (parabolicMat D c) x ≤ (1 + 2 * Fo) * ∑ i, D i * x i ^ 2 := by
  obtain ⟨hlo, hhi⟩ :=
    cross_sum_bounds (offDiag c) x (offDiag_symm c hF.hSymm) (offDiag_nonneg c hF.hNonneg)
  have hR : ∑ i, (∑ j, offDiag c i j) * x i ^ 2 = ∑ i, offRowSum c i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [sum_offDiag]
  have hdeg : ∀ i, offRowSum c i ≤ Fo * D i := by
    intro i
    have hFo := hF.hFo i
    unfold laplacian at hFo
    rw [ite_eq_left rfl, div_le_iff₀ (hF.hDPos i)] at hFo
    exact hFo
  have hG : ∑ i, offRowSum c i * x i ^ 2 ≤ Fo * ∑ i, D i * x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hdeg i, sq_nonneg (x i)]
  rw [parabolic_quadForm]
  constructor <;> linarith

/-- RQ.5b Jacobi-scaled Rayleigh quotient window: `D^{-1/2} (D + L_C) D^{-1/2}` satisfies
`‖y‖₂² ≤ yᵀ (D^{-1/2} A D^{-1/2}) y ≤ (1 + 2 Fo) ‖y‖₂²`. -/
theorem fourier_jacobi_rayleigh_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (Fo : ℝ) (hF : FourierValid D c Fo) (y : n → ℝ) :
    normSq y ≤ quadForm (jacobiScaled (parabolicMat D c) D) y ∧
      quadForm (jacobiScaled (parabolicMat D c) D) y ≤ (1 + 2 * Fo) * normSq y := by
  have hq : quadForm (jacobiScaled (parabolicMat D c) D) y =
      quadForm (parabolicMat D c) (fun i => y i / Real.sqrt (D i)) := by
    unfold quadForm jacobiScaled
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hn : ∑ i, D i * (y i / Real.sqrt (D i)) ^ 2 = normSq y := by
    unfold normSq dot
    refine Finset.sum_congr rfl fun i _ => ?_
    have hD := hF.hDPos i
    rw [div_pow, Real.sq_sqrt hD.le, mul_div_assoc', mul_comm (D i), mul_div_assoc,
      div_self hD.ne', mul_one, sq]
  obtain ⟨h1, h2⟩ := fourier_energy_bounds D c Fo hF (fun i => y i / Real.sqrt (D i))
  refine ⟨?_, ?_⟩
  · rw [hq, ← hn]
    exact h1
  · rw [hq, ← hn]
    exact h2

end FloodLeanRtzQuantizedSddKron.RtzQuantization
