module

public import FloodLeanRtzQuantizedSddKron.Spec.RtzQuantization

/-! Frozen challenge statements for `RtzQuantization` (`RQ.1`, `RQ.2`, `RQ.5`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanRtzQuantizedSddKron.RtzQuantization

/-- RQ.1a RTZ quantization at ANY precision `b` keeps every weight in `[0, w i j]`. -/
theorem rtz_quant_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    ∀ i j, 0 ≤ quantRtz b w i j ∧ quantRtz b w i j ≤ w i j := sorry

/-- RQ.1b RTZ quantization at ANY precision `b` preserves the row-normalized symmetric SDD
M-matrix structure, in particular strict diagonal dominance `∑_{j ≠ i} ŵ i j < 1`. -/
theorem rtz_preserves_rowNormSdd {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    RowNormSdd (quantRtz b w) := sorry

/-- RQ.1c Gershgorin invariance: every RTZ-quantized row radius is nonnegative, does not
exceed the exact radius, and its disk `[1 - r_i, 1 + r_i]` lies strictly inside `(0, 2)`. -/
theorem rtz_gershgorin_disks {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) :
    ∀ i, 0 ≤ offRowSum (quantRtz b w) i ∧ offRowSum (quantRtz b w) i ≤ offRowSum w i ∧
      0 < 1 - offRowSum (quantRtz b w) i ∧ 1 + offRowSum (quantRtz b w) i < 2 := sorry

/-- RQ.1d Rayleigh quotient of the RTZ-quantized `M̂ = I - Ŵ` lies in `(0, 2)`:
`0 < xᵀ M̂ x < 2 ‖x‖₂²` for every nonzero `x` (Jacobi/Chebyshev stability window). -/
theorem rtz_rayleigh_in_open_0_2 {n : Type*} [Fintype n] [DecidableEq n]
    (b : ℕ) (w : n → n → ℝ) (hw : RowNormSdd w) (x : n → ℝ) (hx : ∃ i, x i ≠ 0) :
    0 < quadForm (normMat (quantRtz b w)) x ∧
      quadForm (normMat (quantRtz b w)) x < 2 * normSq x := sorry

/-- RQ.2 Machine-checked refutation of round-to-nearest: a strictly dominant `2 × 2` row
(`w = 1279/1280`) that RTZ `Q0.8` keeps SDD but RTN `Q0.8` rounds up to `ŵ = 1`, breaking SDD
and producing a nonzero vector with `xᵀ M̂ x ≤ 0` and one with `xᵀ M̂ x ≥ 2 ‖x‖₂²`. -/
theorem rtn_breaks_sdd_counterexample :
    ∃ w : Fin 2 → Fin 2 → ℝ, RowNormSdd w ∧ RowNormSdd (quantRtz 8 w) ∧
      ¬ RowNormSdd (quantRtn 8 w) ∧
      (∃ x : Fin 2 → ℝ, (∃ i, x i ≠ 0) ∧ quadForm (normMat (quantRtn 8 w)) x ≤ 0) ∧
      (∃ x : Fin 2 → ℝ, (∃ i, x i ≠ 0) ∧
        2 * normSq x ≤ quadForm (normMat (quantRtn 8 w)) x) := sorry

/-- RQ.5a Parabolic energy bounds for `A = D + L_C`:
`∑ D_i x_i² ≤ xᵀ A x ≤ (1 + 2 Fo) ∑ D_i x_i²`. -/
theorem fourier_energy_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (Fo : ℝ) (hF : FourierValid D c Fo) (x : n → ℝ) :
    ∑ i, D i * x i ^ 2 ≤ quadForm (parabolicMat D c) x ∧
      quadForm (parabolicMat D c) x ≤ (1 + 2 * Fo) * ∑ i, D i * x i ^ 2 := sorry

/-- RQ.5b Jacobi-scaled Rayleigh quotient window: `D^{-1/2} (D + L_C) D^{-1/2}` satisfies
`‖y‖₂² ≤ yᵀ (D^{-1/2} A D^{-1/2}) y ≤ (1 + 2 Fo) ‖y‖₂²`. -/
theorem fourier_jacobi_rayleigh_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (Fo : ℝ) (hF : FourierValid D c Fo) (y : n → ℝ) :
    normSq y ≤ quadForm (jacobiScaled (parabolicMat D c) D) y ∧
      quadForm (jacobiScaled (parabolicMat D c) D) y ≤ (1 + 2 * Fo) * normSq y := sorry

end FloodLeanRtzQuantizedSddKron.RtzQuantization
