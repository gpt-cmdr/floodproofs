module

public import FloodLeanTiltedWeir.Spec.Models

/-!
Reference proofs of the five reviewed statements. This module imports only
the trusted model definitions. Solution builds in a separate environment.
-/

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

section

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

end

section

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

end

section

theorem tilted_surface_gauss_balance (L z b c g : ℝ) (h : Wet L z b c g) :
    let l := depth z b c g (-L / 2)
    let r := depth z b c g (L / 2)
    let V := volume L l r
    (∀ x : ℝ, -L / 2 ≤ x → x ≤ L / 2 → 0 ≤ depth z b c g x) ∧
    0 ≤ V ∧ V = L * (c - z) ∧
    thrust r - thrust l - V * g = V * b ∧
    (g = -b → l = c - z ∧ r = c - z ∧ thrust r - thrust l = 0) ∧
    (g = 0 → l + bed z b (-L / 2) = r + bed z b (L / 2) ∧
      V * b - (thrust r - thrust l) = 0) := by
  obtain ⟨hL, hl, hr⟩ := h
  dsimp only
  refine ⟨?_, div_nonneg (mul_nonneg hL.le (add_nonneg hl hr)) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  · intro x xl xr
    unfold depth bed at hl hr ⊢
    rcases le_total 0 (g + b) with pos | neg
    · nlinarith only [hl, mul_nonneg pos (sub_nonneg.mpr xl)]
    · nlinarith only [hr, mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr xr)]
  · unfold volume depth bed
    ring
  · unfold volume thrust depth bed
    ring
  · intro hg
    subst g
    unfold thrust depth bed
    constructor
    · ring
    constructor <;> ring
  · intro hg
    subst g
    unfold volume thrust depth bed
    constructor <;> ring

private theorem capacity_bound (f : ℝ) (hf : 0 ≤ f) :
    capacity f ≤ Real.sqrt ((2 / 3) ^ 3) ∧
    (capacity f = Real.sqrt ((2 / 3) ^ 3) ↔ f = 1) := by
  have hd : 0 < (1 + f ^ 2 / 2) ^ 3 := by positivity
  have hc : 0 ≤ capacity f := by unfold capacity; positivity
  have ident : (2 / 3 : ℝ) ^ 3 * (1 + f ^ 2 / 2) ^ 3 - f ^ 2 =
      (f ^ 2 - 1) ^ 2 * (f ^ 2 + 8) / 27 := by ring
  rw [← sq_le_sq₀ hc (Real.sqrt_nonneg _), ← sq_eq_sq₀ hc (Real.sqrt_nonneg _)]
  unfold capacity
  rw [div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by norm_num), div_le_iff₀ hd,
    div_eq_iff hd.ne']
  constructor
  · rw [← sub_nonneg, ident]
    positivity
  · constructor
    · intro he
      have eq : (f ^ 2 - 1) ^ 2 * (f ^ 2 + 8) = 0 := by linarith
      have h1 := (mul_eq_zero.mp eq).resolve_right (by positivity)
      have h2 : f ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1
      nlinarith
    · rintro rfl
      norm_num

private theorem head_ratio (a u c g : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hc : 0 < c)
    (hg : 0 < g) (link : c ^ 2 = g * a) :
    a * u / (Real.sqrt g * Real.sqrt ((a + u ^ 2 / (2 * g)) ^ 3)) = capacity (u / c) := by
  have head : a + u ^ 2 / (2 * g) = a * (1 + (u / c) ^ 2 / 2) := by
    rw [div_pow, link]
    field_simp
  rw [head]
  unfold capacity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow (Real.sqrt g), Real.sq_sqrt hg.le, Real.sq_sqrt (by positivity),
    div_pow (u / c), Real.sq_sqrt (by positivity), mul_pow a (1 + (u / c) ^ 2 / 2),
    div_pow u, link]
  field_simp

theorem broad_crest_weir_optimum_vs_fwave (a u c : ℝ) (h : Crest a u c) :
    let peak := Real.sqrt ((2 / 3) ^ 3)
    (∀ f : ℝ, 0 ≤ f → capacity f ≤ peak ∧ (capacity f = peak ↔ f = 1)) ∧
    (∀ g : ℝ, 0 < g → c ^ 2 = g * a →
      a * u / (Real.sqrt g * Real.sqrt ((a + u ^ 2 / (2 * g)) ^ 3)) = capacity (u / c)) ∧
    hll a u c - fwave a u c = a * c / 2 ∧
    capacity (1 / 4) = Real.sqrt ((32 / 33) ^ 3) / 4 ∧ capacity (1 / 4) < peak ∧
    (fwave a u c = a * u ↔ u / c = 1 / 4) ∧
    (hll a u c = a * u ↔ u / c = 1) := by
  obtain ⟨ha, hc, hu, _⟩ := h
  have den : u + 2 * c - (u - c) ≠ 0 := by linarith
  have fw : fwave a u c = a * (u + c / 2) / 3 := by
    unfold fwave
    dsimp only
    field_simp
    ring
  have hf : hll a u c = a * (u + 2 * c) / 3 := by
    unfold hll
    dsimp only
    field_simp
    ring
  dsimp only
  refine ⟨capacity_bound, fun g hg link => head_ratio a u c g ha hu hc hg link, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fw, hf]
    ring
  · unfold capacity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, div_pow (Real.sqrt _), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · obtain ⟨hle, heq⟩ := capacity_bound (1 / 4) (by norm_num)
    exact lt_of_le_of_ne hle (fun he => absurd (heq.mp he) (by norm_num))
  · rw [fw, div_eq_iff hc.ne', div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)]
    constructor
    · intro eq
      apply mul_left_cancel₀ ha.ne'
      linarith
    · intro eq
      rw [eq]
      ring
  · rw [hf, div_eq_iff hc.ne', div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)]
    constructor
    · intro eq
      apply mul_left_cancel₀ ha.ne'
      linarith
    · intro eq
      rw [eq]
      ring

end

end FloodLeanTiltedWeir
