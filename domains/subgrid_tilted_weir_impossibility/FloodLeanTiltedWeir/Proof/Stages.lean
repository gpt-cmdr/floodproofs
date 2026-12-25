module

public import FloodLeanTiltedWeir.Spec.Models

/-!
Proof plan — Two scalar stability functions
Expand the three-term Legendre recurrence to degree five with a continuous tail.
Normalize at the shifted argument, square the two components, and use continuity.
Complete a square for the ROS2 minimum.
Lemmas: expansion, normalized, modulus, both headline statements (proved).
first_unjustified_step: Applying a scalar test to a particular discretized operator.
Paired controls in falsify/controls.py vary stage count, step size and decay.
-/

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

private def fifth (N : ℂ) : ℂ :=
  N * (N - 2) * (N - 6) * (N - 12) * (N - 20) / 460800

private def jet (N t : ℂ) : ℂ :=
  1 + N / 2 * t + N * (N - 2) / 16 * t ^ 2 +
    N * (N - 2) * (N - 6) / 288 * t ^ 3 +
    N * (N - 2) * (N - 6) * (N - 12) / 9216 * t ^ 4 + fifth N * t ^ 5

set_option maxHeartbeats 4000000 in
private theorem jet_step (n t : ℂ) :
    (2 * n + 3) * (1 + t) * jet ((n + 1) ^ 2 + (n + 1)) t -
        (n + 1) * jet (n ^ 2 + n) t =
      (n + 2) * jet ((n + 2) ^ 2 + (n + 2)) t +
        (2 * n + 3) * fifth ((n + 1) ^ 2 + (n + 1)) * t ^ 6 := by
  unfold jet fifth
  ring

private theorem expansion (s : ℕ) :
    ∃ R : ℂ → ℂ, Continuous R ∧ ∀ t : ℂ,
      legendreP s (1 + t) = jet (orderFactor s) t + t ^ 6 * R t := by
  induction s using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
    norm_num [legendreP, jet, fifth, orderFactor]
  | one =>
    refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
    norm_num [legendreP, jet, fifth, orderFactor]
  | more n ih ih' =>
    obtain ⟨R, cR, hR⟩ := ih
    obtain ⟨S, cS, hS⟩ := ih'
    let a := (n : ℂ)
    have nz : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    refine ⟨fun t => ((2 * a + 3) * (fifth ((a + 1) ^ 2 + (a + 1)) + (1 + t) * S t) -
      (a + 1) * R t) / (a + 2), ?_, fun t => ?_⟩
    · exact Continuous.div_const (by fun_prop) _
    · rw [legendreP, hR, hS]
      unfold orderFactor
      dsimp only [a]
      push_cast
      have stepEq := jet_step (n : ℂ) t
      field_simp at stepEq ⊢
      linear_combination stepEq

private def cubic (N : ℝ) : ℝ := (N - 6) / (9 * (N - 2))
private def fourth (N : ℝ) : ℝ := (N - 6) * (N - 12) / (72 * (N - 2) ^ 2)
private def top (N : ℝ) : ℝ :=
  (N - 6) * (N - 12) * (N - 20) / (900 * (N - 2) ^ 3)

set_option maxHeartbeats 2000000 in
private theorem normalize_jet (N : ℝ) (hN : 6 ≤ N) (z : ℂ) :
    let b : ℂ := (N - 2) / (2 * N)
    let w : ℂ := 4 / (N - 2)
    (1 - b) + b * jet N (w * z) =
      1 + z + z ^ 2 / 2 + (cubic N : ℂ) * z ^ 3 + (fourth N : ℂ) * z ^ 4 +
        (top N : ℂ) * z ^ 5 := by
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast (by linarith : N ≠ 0)
  have nd : (N : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : N ≠ 2))
  dsimp only [jet, fifth, cubic, fourth, top]
  push_cast
  field_simp
  ring

private theorem normalized (s : ℕ) (hs : 6 ≤ orderFactor s) :
    let N := orderFactor s
    ∃ R : ℂ → ℂ, Continuous R ∧ ∀ z : ℂ,
      rkl2 s z = 1 + z + z ^ 2 / 2 + (cubic N : ℂ) * z ^ 3 + (fourth N : ℂ) * z ^ 4 +
        (top N : ℂ) * z ^ 5 + z ^ 6 * R z := by
  let N := orderFactor s
  let b : ℂ := (N - 2) / (2 * N)
  let w : ℂ := 4 / (N - 2)
  obtain ⟨R, cR, hR⟩ := expansion s
  refine ⟨fun z => b * w ^ 6 * R (w * z), by fun_prop, fun z => ?_⟩
  have h := normalize_jet N hs z
  dsimp only [rkl2, N, b, w] at h ⊢
  rw [hR, mul_add, ← add_assoc, h]
  ring

private def rest (A B C y r i : ℝ) : ℝ :=
  -B + B ^ 2 * y ^ 2 + 2 * (1 - y ^ 2 / 2 + B * y ^ 4) * r + y ^ 6 * r ^ 2 +
    A ^ 2 + 2 * C - 2 * A * C * y ^ 2 + C ^ 2 * y ^ 4 +
    2 * (y - A * y ^ 3 + C * y ^ 5) * i + y ^ 6 * i ^ 2

set_option maxHeartbeats 1500000 in
private theorem modulus (A B C y : ℝ) (R : ℂ) :
    let z := (y : ℂ) * Complex.I
    Complex.normSq (1 + z + z ^ 2 / 2 + (A : ℂ) * z ^ 3 + (B : ℂ) * z ^ 4 +
      (C : ℂ) * z ^ 5 + z ^ 6 * R) =
      1 + y ^ 4 * (1 / 4 - 2 * A + 2 * B + y ^ 2 * rest A B C y (-R.re) (-R.im)) := by
  dsimp only
  rw [Complex.normSq_apply]
  simp [pow_succ, rest]
  ring

private theorem margin (s : ℕ) (h : 6 ≤ orderFactor s) : 1 / 18 < quartic s := by
  have pos : 0 < orderFactor s - 2 := by linarith
  have eq : quartic s - 1 / 18 =
      (18 * (orderFactor s - 2) + 40) / (36 * (orderFactor s - 2) ^ 2) := by
    unfold quartic
    dsimp only
    field_simp
    ring
  rw [← sub_pos, eq]
  positivity

theorem rkl2_imaginary_axis_instability (s : ℕ) (h : Stages s) :
    (∀ z : ℂ,
      let N : ℂ := (orderFactor s : ℂ)
      let b : ℂ := (N - 2) / (2 * N)
      let w : ℂ := 4 / (N - 2)
      rkl2 s z = (1 - b) + b * legendreP s (1 + w * z)) ∧
    1 / 18 < quartic s ∧
    (∃ r : ℝ → ℝ, Continuous r ∧ ∀ y : ℝ,
      Complex.normSq (rkl2 s (y * Complex.I)) = 1 + y ^ 4 * (quartic s + y ^ 2 * r y)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, y ≠ 0 → |y| < δ →
      1 < Complex.normSq (rkl2 s (y * Complex.I)) := by
  have st : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s from h)
  have hs : 6 ≤ orderFactor s := by unfold orderFactor; nlinarith
  have lb := margin s hs
  let N := orderFactor s
  obtain ⟨R, cR, hR⟩ := normalized s hs
  let r := fun y : ℝ =>
    rest (cubic N) (fourth N) (top N) y (-(R (y * Complex.I)).re) (-(R (y * Complex.I)).im)
  have cr : Continuous r := by
    unfold r rest
    fun_prop
  have expansion' (y : ℝ) : Complex.normSq (rkl2 s (y * Complex.I)) =
      1 + y ^ 4 * (quartic s + y ^ 2 * r y) := by
    have id : quartic s = 1 / 4 - 2 * cubic N + 2 * fourth N := by
      have nd : 0 < orderFactor s - 2 := by linarith
      dsimp only [quartic, N, cubic, fourth]
      field_simp
      ring
    rw [hR, modulus, id]
  refine ⟨fun _ => rfl, lb, ⟨r, cr, expansion'⟩, ?_⟩
  have cont : Continuous (fun y : ℝ => quartic s + y ^ 2 * r y) := by fun_prop
  have ev := continuousAt_const.eventually_lt (cont.continuousAt (x := 0))
    (show (0 : ℝ) < quartic s + (0 : ℝ) ^ 2 * r 0 by simpa using
      (show 0 < quartic s by linarith))
  obtain ⟨δ, hp, near⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ, hp, fun y hy hδ => ?_⟩
  rw [expansion', lt_add_iff_pos_right]
  exact mul_pos (by positivity) (near (by simpa [Real.dist_eq] using hδ))

theorem ros2_stiff_negative_overshoot (z : ℝ) (h : Stiff z) :
    let x := -(3 * Real.sqrt 2 + 4)
    1 ≤ 1 - gamma * z ∧ ros2 0 = 1 ∧
    x < 0 ∧ ros2 x = -(Real.sqrt 2 - 1) / 2 ∧ ros2 x < 0 ∧
    ros2 x ≤ ros2 z ∧ (ros2 z = ros2 x ↔ z = x) := by
  let t := Real.sqrt 2
  let x := -(3 * t + 4)
  let m := -(t - 1) / 2
  have sq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have pos : 7 / 5 < t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have hi : t < 2 := by nlinarith
  have g : gamma = 1 - t / 2 := by
    have ne : t ≠ 0 := by linarith
    change 1 - 1 / t = 1 - t / 2
    field_simp
    nlinarith
  have pole (y : ℝ) (hy : y ≤ 0) : 1 ≤ 1 - gamma * y :=
    by linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ gamma) hy]
  have cert (y : ℝ) (hy : y ≤ 0) :
      ros2 y - m = ((5 * t - 7) / 4 * (y - x) ^ 2) / (1 - gamma * y) ^ 2 := by
    have ne : 1 - gamma * y ≠ 0 := by linarith [pole y hy]
    unfold ros2
    rw [div_sub' (pow_ne_zero 2 ne)]
    congr 1
    rw [g]
    dsimp only [m, x]
    linear_combination ((t - 5) / 8 * y ^ 2 - 7 * y - (45 * t + 57) / 4) * sq
  have hx : x < 0 := by unfold x; linarith
  have value : ros2 x = m := sub_eq_zero.mp (by rw [cert x hx.le]; simp)
  have hz : z ≤ 0 := h
  have stiffPos : 0 < 1 - gamma * z := by linarith [pole z hz]
  have hp : 0 < (5 * t - 7) / 4 := by linarith
  refine ⟨pole z hz, by norm_num [ros2], hx, value, ?_, ?_, ?_⟩
  · change ros2 x < 0
    rw [value]
    unfold m
    linarith
  · change ros2 x ≤ ros2 z
    rw [value, ← sub_nonneg, cert z hz]
    positivity
  · change ros2 z = ros2 x ↔ z = x
    constructor
    · intro he
      by_contra bad
      have nz := sub_ne_zero.mpr bad
      have lt : 0 < ros2 z - m := by
        rw [cert z hz]
        exact div_pos (mul_pos hp (sq_pos_of_ne_zero nz)) (sq_pos_of_pos stiffPos)
      linarith
    · intro he
      rw [he]

end FloodLeanTiltedWeir
