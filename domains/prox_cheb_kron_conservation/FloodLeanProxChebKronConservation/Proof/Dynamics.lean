module

public import FloodLeanProxChebKronConservation.Spec.Steps

/-!
Proof plan
* Use a sign change to the left of −1 and separate real from nonreal roots.
* Test midpoint momentum with the average discharge and telescope chord work.
Lemmas: outsideMode, rootBound and chordWork (proved). Controls: modal and chord.
first_unjustified_step: mapping a changing engine state to one frozen mode or accepted edge.
-/

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

private theorem outsideMode (γ σ : ℝ) (pos : 0 < γ) (over : 1 + γ < σ) :
    ∃ z, root γ σ z ∧ 1 < ‖z‖ := by
  let c := 1 + γ - 2 * σ
  let p := fun x : ℝ => x ^ 2 - c * x + γ
  have lt : c < -1 := by dsimp [c]; linarith
  have left : 0 < p c := by dsimp [p]; nlinarith
  have right : p (-1) < 0 := by dsimp [p, c]; linarith
  have cont : Continuous p :=
    ((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add continuous_const
  obtain ⟨r, hr, zero⟩ := intermediate_value_Icc' lt.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p (-1)) (p c) from ⟨right.le, left.le⟩)
  have strict : r < -1 := hr.2.lt_of_ne fun e => by rw [e] at zero; exact right.ne zero
  refine ⟨(r : ℂ), ?_, ?_⟩
  · unfold root
    have cast := congrArg Complex.ofReal zero
    change (r : ℂ) ^ 2 - (c : ℂ) * (r : ℂ) + (γ : ℂ) = 0
    simpa only [p, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_zero] using (show ((p r : ℝ) : ℂ) = ↑(0 : ℝ) from cast)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : r < 0)]
    linarith

private theorem rootBound {γ σ : ℝ} (h : Mode γ σ) (lim : σ ≤ 1 + γ)
    (z : ℂ) (hz : root γ σ z) : ‖z‖ ≤ 1 := by
  obtain ⟨_, top, nn⟩ := h
  have re := congrArg Complex.re hz
  have im := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at re im
  have sq : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im :=
    (Complex.norm_mul_self_eq_normSq z).trans (Complex.normSq_apply z)
  by_cases real : z.im = 0
  · rw [real] at sq re
    have upper : z.re ≤ 1 := by
      by_contra! bad
      nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr (top.trans_lt bad)),
        mul_nonneg nn (show 0 ≤ z.re by linarith)]
    have lower : -1 ≤ z.re := by
      by_contra! bad
      nlinarith [mul_pos (show 0 < -z.re - 1 by linarith) (show 0 < -z.re - γ by linarith),
        mul_nonneg (sub_nonneg.mpr lim) (show 0 ≤ -z.re by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr lower)]
  · have lin : 2 * z.re - (1 + γ - 2 * σ) = 0 :=
      (mul_eq_zero.mp (show (2 * z.re - (1 + γ - 2 * σ)) * z.im = 0 by linarith)).resolve_right real
    nlinarith [congrArg (fun t : ℝ => t * z.re) lin]

theorem drag_damped_explicit_stability_bound (γ σ : ℝ) (h : Mode γ σ) :
    ((∀ z, root γ σ z → ‖z‖ ≤ 1) ↔ σ ≤ 1 + γ) ∧
    (∃ z, root (1 / 20) (3 / 2) z ∧ 1 < ‖z‖) := by
  refine ⟨⟨?_, rootBound h⟩, outsideMode _ _ (by norm_num) (by norm_num)⟩
  intro all
  by_contra! bad
  obtain ⟨z, hz, over⟩ := outsideMode _ _ h.1 bad
  exact over.not_ge (all z hz)

private theorem chordWork (U η : ℝ → ℝ) (a b : ℝ) :
    U b - U a = chord U η a b * (b - a) := by
  by_cases eq : a = b
  · simp [eq]
  rw [chord, ite_eq_right eq, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm eq))]

theorem volume_chord_multirate_mass_and_energy (e : Edge) (h a b q a' b' q' : ℝ)
    (ok : Update e h a b q a' b' q') :
    a' + b' = a + b ∧
    H e a' b' q' - H e a b q = -h * e.ν * ((q + q') / 2) ^ 2 ∧
    H e a' b' q' ≤ H e a b q ∧ (e.ν = 0 → H e a' b' q' = H e a b q) := by
  obtain ⟨_, _, drag, time, left, right, momentum⟩ := ok
  have work : H e a' b' q' - H e a b q = -h * e.ν * ((q + q') / 2) ^ 2 := by
    have L := chordWork e.left e.stageL a a'
    have R := chordWork e.right e.stageR b b'
    rw [show a' - a = -(h * ((q + q') / 2)) by linarith] at L
    rw [show b' - b = h * ((q + q') / 2) by linarith] at R
    unfold H
    rw [show e.left a' = e.left a + chord e.left e.stageL a a' * -(h * ((q + q') / 2))
          by linarith,
        show e.right b' = e.right b + chord e.right e.stageR b b' * (h * ((q + q') / 2))
          by linarith]
    linarith only [congrArg (fun t : ℝ => t * ((q + q') / 2)) momentum]
  refine ⟨by linarith, work, sub_nonpos.mp ?_, fun zero => sub_eq_zero.mp ?_⟩
  · rw [work, neg_mul, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg time drag) (sq_nonneg _))
  · rw [work, zero, mul_zero, zero_mul]

end FloodLeanProxChebKronConservation
