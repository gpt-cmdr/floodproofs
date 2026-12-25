module

public import FloodLeanTiltedWeir.Spec.Models

/-!
Proof plan — Switching
Read complex moduli from the real and imaginary parts of a quadratic.
Factor the product polynomial and follow a real eigenvector under powers.
Lemmas: conjugate_pair, grows, unrestricted_switching_resonance (proved).
first_unjustified_step: Interpreting externally selected masks as a specific adaptive algorithm.
Paired controls in falsify/controls.py bracket a root for each product.
-/

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

open Matrix
open scoped Matrix.Norms.Operator

private theorem conjugate_pair (A : Mat) (disc : A.trace ^ 2 < 4 * A.det)
    (z : ℂ) (hz : Root A z) : Complex.normSq z = A.det := by
  unfold Root at hz
  have re := congrArg Complex.re hz
  have im := congrArg Complex.im hz
  simp [pow_two] at re im
  have nz : z.im ≠ 0 := by
    intro he
    rw [he] at re
    nlinarith [sq_nonneg (2 * z.re - A.trace)]
  have eq : (2 * z.re - A.trace) * z.im = 0 := by linarith
  have part := (mul_eq_zero.mp eq).resolve_right nz
  rw [Complex.normSq_apply]
  nlinarith [congrArg (fun x => x * z.re) part]

private theorem grows (A : Mat) (r : ℝ) (v : Fin 2 → ℝ) (hr : 1 < r) (hv : v ≠ 0)
    (eig : A *ᵥ v = (-r) • v) :
    Filter.Tendsto (fun k : ℕ => ‖A ^ k‖) Filter.atTop Filter.atTop := by
  have powers (k : ℕ) : (A ^ k) *ᵥ v = ((-r) ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, eig, mulVec_smul, ih, ← mul_smul, pow_succ']
  refine Filter.tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt hr)
  intro k
  have bound := Matrix.linfty_opNorm_mulVec (A ^ k) v
  rw [powers, norm_smul, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)] at bound
  exact le_of_mul_le_mul_right bound (norm_pos_iff.mpr hv)

theorem unrestricted_switching_resonance (d : ℝ) (h : Mode d) :
    let E := step 0 d
    let B := step 1 d
    let M := B * E ^ 2
    let ρ := (41 + 3 * Real.sqrt 34) / 55
    let q : ℝ := 99 / 100
    d / 2 = 3 / 5 ∧ d / 2 ≤ 1 ∧
    (∀ z : ℂ, Root E z → Complex.normSq z = 1) ∧
    (∀ z : ℂ, Root B z → Complex.normSq z = 5 / 11) ∧
    M.trace = -82 / 55 ∧ M.det = 5 / 11 ∧
    1 < ρ ∧ Root M (-ρ) ∧ (∀ z : ℂ, Root M z → ‖z‖ ≤ ρ) ∧
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = (-ρ) • v) ∧
    Filter.Tendsto (fun k : ℕ => ‖M ^ k‖) Filter.atTop Filter.atTop ∧
    (∀ z : ℂ, Root (q • E) z → Complex.normSq z < 1) ∧
    (∀ z : ℂ, Root (q • B) z → Complex.normSq z < 1) ∧
    1 < q ^ 3 * ρ ∧ Root ((q • B) * (q • E) ^ 2) (-(q ^ 3 * ρ : ℝ)) ∧
    Filter.Tendsto (fun k : ℕ => ‖((q • B) * (q • E) ^ 2) ^ k‖) Filter.atTop Filter.atTop := by
  let E := step 0 d
  let B := step 1 d
  let M := B * E ^ 2
  let ρ := (41 + 3 * Real.sqrt 34) / 55
  let q : ℝ := 99 / 100
  have eqD : d = 6 / 5 := h
  have em : E = !![4 / 5, -1; 1, 0] := by norm_num [E, step, eqD]
  have bm : B = !![10 / 11, -5 / 11; 1, 0] := by norm_num [B, step, eqD]
  have mm : M = !![-38 / 55, -3 / 11; -9 / 25, -4 / 5] := by
    unfold M
    rw [em, bm, pow_two, mul_fin_two, mul_fin_two]
    norm_num
  have tr : M.trace = -82 / 55 := by norm_num [mm, trace_fin_two]
  have dt : M.det = 5 / 11 := by norm_num [mm, det_fin_two]
  have sq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have lo : 29 / 5 < Real.sqrt 34 := by nlinarith [Real.sqrt_nonneg 34]
  have hi : Real.sqrt 34 < 6 := by nlinarith
  have hr : 1 < ρ := by unfold ρ; linarith
  have hq : 1 < q ^ 3 * ρ := by unfold q ρ; linarith
  have poly : ρ ^ 2 - 82 / 55 * ρ + 5 / 11 = 0 := by
    unfold ρ
    nlinarith
  have cpoly : (ρ : ℂ) ^ 2 - 82 / 55 * ρ + 5 / 11 = 0 := by
    have eq := congrArg Complex.ofReal poly
    push_cast at eq
    exact eq
  let v : Fin 2 → ℝ := ![3 / 11, ρ - 38 / 55]
  have nv : v ≠ 0 := by
    intro he
    have eq := congrFun he 0
    norm_num [v] at eq
  have eig : M *ᵥ v = (-ρ) • v := by
    rw [mm]
    funext i
    fin_cases i <;> norm_num [v, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have scaled : (q • B) * (q • E) ^ 2 = q ^ 3 • M := by
    rw [smul_pow, smul_mul_smul_comm, ← pow_succ']
  refine ⟨by norm_num [eqD], by norm_num [eqD], ?_, ?_, tr, dt, hr, ?_, ?_, ⟨v, nv, eig⟩,
    grows M ρ v hr nv eig, ?_, ?_, hq, ?_, ?_⟩
  · intro z hz
    rw [conjugate_pair E (by norm_num [em, trace_fin_two, det_fin_two]) z hz]
    norm_num [em, det_fin_two]
  · intro z hz
    rw [conjugate_pair B (by norm_num [bm, trace_fin_two, det_fin_two]) z hz]
    norm_num [bm, det_fin_two]
  · change Root M (-ρ)
    unfold Root
    rw [tr, dt]
    push_cast
    linear_combination cpoly
  · intro z hz
    change Root M z at hz
    unfold Root at hz
    rw [tr, dt] at hz
    push_cast at hz
    have fac : (z + ρ) * (z + (↑(82 / 55 - ρ : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination hz - cpoly
    rcases mul_eq_zero.mp fac with he | he
    · rw [eq_neg_of_add_eq_zero_left he, norm_neg, Complex.norm_of_nonneg (by linarith : 0 ≤ ρ)]
    · have pos : 0 ≤ 82 / 55 - ρ := by unfold ρ; linarith
      rw [eq_neg_of_add_eq_zero_left he, norm_neg, Complex.norm_of_nonneg pos]
      linarith
  · intro z hz
    rw [conjugate_pair (q • E) (by norm_num [q, em, trace_fin_two, det_fin_two]) z hz]
    norm_num [q, em, det_fin_two]
  · intro z hz
    rw [conjugate_pair (q • B) (by norm_num [q, bm, trace_fin_two, det_fin_two]) z hz]
    norm_num [q, bm, det_fin_two]
  · change Root ((q • B) * (q • E) ^ 2) (-(q ^ 3 * ρ : ℝ))
    rw [scaled]
    unfold Root
    rw [trace_smul, det_smul, tr, dt, Fintype.card_fin, smul_eq_mul]
    push_cast
    linear_combination (q : ℂ) ^ 6 * cpoly
  · apply grows _ (q ^ 3 * ρ) v hq nv
    rw [scaled, smul_mulVec, eig, ← mul_smul, mul_neg]

end FloodLeanTiltedWeir
