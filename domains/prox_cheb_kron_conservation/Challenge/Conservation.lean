module

public import FloodLeanProxChebKronConservation.Spec.Graph
public import FloodLeanProxChebKronConservation.Spec.Steps

/-! Reference proofs of the six reviewed signatures. This root depends only on the
two specification modules. Solution is built in a separate environment. -/

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

section

variable {C : Type} [Fintype C]

private theorem cellInverse (f : ℝ → ℝ) (m : ℝ) (pos : 0 < m) (cont : Continuous f)
    (slope : ∀ a b, a ≤ b → m * (b - a) ≤ f b - f a) :
    StrictMono f ∧ Function.Surjective f := by
  refine ⟨fun a b lt => sub_pos.mp ((mul_pos pos (sub_pos.mpr lt)).trans_le
    (slope a b lt.le)), ?_⟩
  intro y
  let r := |y - f 0| / m
  have nn : 0 ≤ r := div_nonneg (abs_nonneg _) pos.le
  have eq : m * r = |y - f 0| := mul_div_cancel₀ _ pos.ne'
  have lo : f (-r) ≤ y := by
    linarith [slope (-r) 0 (neg_nonpos.mpr nn), neg_le_abs (y - f 0)]
  have hi : y ≤ f r := by
    linarith [slope 0 r nn, le_abs_self (y - f 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self nn) cont.continuousOn
    (show y ∈ Set.Icc (f (-r)) (f r) from ⟨lo, hi⟩)
  exact ⟨x, hx⟩

private theorem lapForm (w : C → C → ℝ) (x : C → ℝ) (i : C) :
    lap w x i = degree w i * x i - ∑ j, w i j * x j := by
  simp only [lap, degree, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

end

theorem prox_casulli_fixed_point_and_contraction {C : Type} [Fintype C] [Nonempty C]
    (V : C → ℝ → ℝ) (w : C → C → ℝ) (s : ℝ) (b : C → ℝ) (h : Storage V w s) :
    let J := jacobi V w b
    (∀ i, Function.Bijective (cell V w i)) ∧
    (∀ x, J x = x ↔ Casulli V w b x) ∧ Monotone J ∧
    0 ≤ factor w s ∧ factor w s < 1 ∧
    (∀ x y, dist (J x) (J y) ≤ factor w s * dist x y) ∧
    ∃ x, Casulli V w b x ∧ (∀ y, Casulli V w b y → y = x) ∧
      ∀ y, Filter.Tendsto (fun n : ℕ => J^[n] y) Filter.atTop (nhds x) := by
  intro J
  obtain ⟨net, pos, cont, slope⟩ := h
  have dn (i) : 0 ≤ degree w i := Finset.sum_nonneg fun j _ => net.1 i j
  have sp (i) : 0 < s + degree w i := add_pos_of_pos_of_nonneg pos (dn i)
  have growth (i : C) (a b : ℝ) (le : a ≤ b) :
      (s + degree w i) * (b - a) ≤ cell V w i b - cell V w i a := by
    unfold cell
    linarith [slope i a b le]
  have inv (i) := cellInverse (cell V w i) _ (sp i)
    ((cont i).add (continuous_const.mul continuous_id)) (growth i)
  have eval (x : C → ℝ) (i : C) : cell V w i (J x i) = load w b x i :=
    Function.rightInverse_invFun (inv i).2 _
  have fixed (x) : J x = x ↔ Casulli V w b x := by
    constructor
    · intro hx i
      have e := eval x i
      rw [hx, cell, load] at e
      rw [lapForm]
      linarith
    · intro hx
      funext i
      apply (inv i).1.injective
      rw [eval, load, cell]
      have eq := hx i
      rw [lapForm] at eq
      linarith
  have mono : Monotone J := by
    intro x y le i
    apply (inv i).1.le_iff_le.mp
    rw [eval, eval]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le j) (net.1 i j))
  have row (i) : degree w i / (s + degree w i) ≤ factor w s :=
    Finset.le_sup' (fun j => degree w j / (s + degree w j)) (Finset.mem_univ i)
  have nn : 0 ≤ factor w s := by
    obtain ⟨i⟩ := ‹Nonempty C›
    exact (div_nonneg (dn i) (sp i).le).trans (row i)
  have small : factor w s < 1 := by
    apply (Finset.sup'_lt_iff _).mpr
    intro i _
    apply (div_lt_iff₀ (sp i)).mpr
    linarith
  have side (x y : C → ℝ) (i : C) : J x i - J y i ≤ factor w s * dist x y := by
    rcases le_total (J x i) (J y i) with le | ge
    · exact (sub_nonpos.mpr le).trans (mul_nonneg nn dist_nonneg)
    have bound : load w b x i - load w b y i ≤ degree w i * dist x y := by
      rw [load, load, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, degree, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (net.1 i j)
      have d := dist_le_pi_dist x y j
      rw [Real.dist_eq] at d
      exact (le_abs_self _).trans d
    have grow := growth i _ _ ge
    rw [eval, eval] at grow
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (row i) (show 0 ≤ dist x y from dist_nonneg))
    rw [div_mul_eq_mul_div, le_div_iff₀ (sp i), mul_comm]
    exact grow.trans bound
  have lip (x y) : dist (J x) (J y) ≤ factor w s * dist x y := by
    apply (dist_pi_le_iff (mul_nonneg nn dist_nonneg)).mpr
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨side x y i, by rw [dist_comm x y]; exact side y x i⟩
  have contract : ContractingWith ⟨factor w s, nn⟩ J :=
    ⟨NNReal.coe_lt_one.mp small, lipschitzWith_iff_dist_le_mul.mpr lip⟩
  refine ⟨fun i => ⟨(inv i).1.injective, (inv i).2⟩, fixed, mono, nn, small, lip,
    contract.fixedPoint J, (fixed _).mp contract.fixedPoint_isFixedPt, ?_,
    contract.tendsto_iterate_fixedPoint⟩
  exact fun y hy => contract.fixedPoint_unique ((fixed y).mpr hy)

section

variable {C : Type} [Fintype C]

private theorem pairSum {w : C → C → ℝ} (net : Network w) (f : C → C → ℝ) :
    (∑ i, ∑ j, w i j * (f i j + f j i)) = 2 * ∑ i, ∑ j, w i j * f i j := by
  simp only [mul_add, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [net.2 j i]

private theorem quadratic {w : C → C → ℝ} (net : Network w) (x : C → ℝ) :
    2 * (∑ i, x i * lap w x i) = ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  have q := pairSum net (fun i j => x i * (x i - x j))
  have eq (i j) : x i * (x i - x j) + x j * (x j - x i) = (x i - x j) ^ 2 := by ring
  simp only [eq] at q
  rw [q]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem netZero {w : C → C → ℝ} (net : Network w) (x : C → ℝ) :
    (∑ i, lap w x i) = 0 := by
  have q := pairSum net (fun i j => x i - x j)
  simp only [sub_add_sub_cancel, sub_self, mul_zero, Finset.sum_const_zero] at q
  unfold lap
  linarith

private theorem chargeSquare (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1 + b / a) * x ^ 2 + (1 + a / b) * y ^ 2 - (x - y) ^ 2 =
      (Real.sqrt (b / a) * x + Real.sqrt (a / b) * y) ^ 2 := by
  have p := (div_pos hb ha).le
  have r := (div_pos ha hb).le
  have one : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
    rw [← Real.sqrt_mul p, show b / a * (a / b) = 1 by field_simp, Real.sqrt_one]
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt p, Real.sq_sqrt r]
  linarith only [congrArg (fun t : ℝ => 2 * t * x * y) one]

end

theorem weighted_edge_charge_coercivity {C : Type} [Fintype C]
    (w : C → C → ℝ) (v S : C → ℝ) (ε : ℝ) (h : Prices w v S ε) :
    ∀ x : C → ℝ,
      (∀ i j, (1 + v j / v i) * x i ^ 2 + (1 + v i / v j) * x j ^ 2 - (x i - x j) ^ 2 =
        (Real.sqrt (v j / v i) * x i + Real.sqrt (v i / v j) * x j) ^ 2) ∧
      (∑ i, x i * lap w x i) ≤ 4 * (1 - ε) * ∑ i, S i * x i ^ 2 ∧
      4 * ε * (∑ i, S i * x i ^ 2) ≤
        4 * (∑ i, S i * x i ^ 2) - ∑ i, x i * lap w x i := by
  intro x
  obtain ⟨net, pos, _, _, _, budget⟩ := h
  let charge := fun i j => (1 + v j / v i) * x i ^ 2
  have localBound (i j) : (x i - x j) ^ 2 ≤ charge i j + charge j i :=
    sub_nonneg.mp ((sq_nonneg _).trans_eq (chargeSquare _ _ (x i) (x j) (pos i) (pos j)).symm)
  have globalBound : (∑ i, x i * lap w x i) ≤ 4 * (1 - ε) * ∑ i, S i * x i ^ 2 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    rw [quadratic net]
    refine le_trans (b := ∑ i, ∑ j, w i j * (charge i j + charge j i)) ?_ ?_
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (localBound i j) (net.1 i j)
    rw [pairSum net, Finset.mul_sum _ (fun i => S i * x i ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    dsimp only [charge]
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (budget i) (sq_nonneg _)
  exact ⟨fun i j => chargeSquare _ _ _ _ (pos i) (pos j), globalBound, by linarith⟩

section

variable {C : Type} [Fintype C]

private theorem pivotRow (a x : C → ℝ) (s t z : ℝ) (hp : 0 < pivot a s) :
    (s * z + ∑ j, a j * (z - x j)) = t ↔ z = back a s t x := by
  rw [back, eq_div_iff hp.ne']
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pivot]
  constructor <;> intro eq <;> linarith

private theorem retainedRow (w : C → C → ℝ) (S a : C → ℝ) (s : ℝ) (b : C → ℝ)
    (t : ℝ) (x : C → ℝ) (i : C) (hp : 0 < pivot a s) :
    transfer a s S s i * x i + lap (fill w a s) x i - transfer a s b t i =
      S i * x i + lap w x i + a i * (x i - back a s t x) - b i := by
  have extra : lap (fill w a s) x i =
      lap w x i + a i / pivot a s * ((∑ j, a j) * x i - ∑ j, a j * x j) := by
    rw [lap, lap, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold fill
    ring
  rw [extra]
  unfold transfer back
  field_simp
  unfold pivot
  ring

private theorem comparison {W : C → C → ℝ} {D : C → ℝ}
    (net : Network W) (pos : ∀ i, 0 < D i) (x : C → ℝ)
    (loads : ∀ i, 0 ≤ D i * x i + lap W x i) (i : C) : 0 ≤ x i := by
  by_contra! neg
  obtain ⟨k, _, lo⟩ := Finset.univ.exists_min_image x ⟨i, Finset.mem_univ i⟩
  have low : lap W x k ≤ 0 := Finset.sum_nonpos fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (net.1 k j) (sub_nonpos.mpr (lo j hj))
  have bad := mul_neg_of_pos_of_neg (pos k) ((lo i (Finset.mem_univ i)).trans_lt neg)
  linarith [loads k]

end

/-- Degree one and degree two are special cases of this single-pivot identity. -/
theorem kron_degree1_schur_conservation_and_mmatrix {C : Type} [Fintype C]
    (w : C → C → ℝ) (S a : C → ℝ) (s : ℝ) (b : C → ℝ) (t : ℝ)
    (h : PivotData w S a s) :
    let W := fill w a s
    let D := transfer a s S s
    0 < pivot a s ∧ Network W ∧ (∀ i, 0 < D i) ∧
    (∀ i, lap W (fun _ => 1) i = 0) ∧
    (∀ x : C → ℝ, 0 ≤ ∑ i, x i * lap W x i) ∧
    (∀ x : C → ℝ, (∑ i, lap W x i) = 0) ∧
    (∀ x : C → ℝ, (∀ i, 0 ≤ D i * x i + lap W x i) → ∀ i, 0 ≤ x i) ∧
    (∀ x z, Full w S a s b t x z →
      (∑ i, S i * x i) + s * z = (∑ i, b i) + t ∧
      (∑ i, D i * x i) = ∑ i, transfer a s b t i) ∧
    ∀ x z, Full w S a s b t x z ↔
      z = back a s t x ∧ ∀ i, D i * x i + lap W x i = transfer a s b t i := by
  intro W D
  obtain ⟨net, pos, edges, storage⟩ := h
  have hp : 0 < pivot a s := add_pos_of_pos_of_nonneg storage (Finset.sum_nonneg fun i _ => edges i)
  have wnet : Network W := by
    constructor
    · exact fun i j => add_nonneg (net.1 i j) (div_nonneg (mul_nonneg (edges i) (edges j)) hp.le)
    · intro i j
      dsimp only [W, fill]
      rw [net.2 i j, mul_comm (a i)]
  have dp (i) : 0 < D i :=
    add_pos_of_pos_of_nonneg (pos i) (div_nonneg (mul_nonneg (edges i) storage.le) hp.le)
  have equiv (x z) : Full w S a s b t x z ↔
      z = back a s t x ∧ ∀ i, D i * x i + lap W x i = transfer a s b t i := by
    rw [Full, pivotRow _ _ _ _ _ hp]
    refine and_congr_right fun eq => ?_
    rw [eq]
    apply forall_congr'
    intro i
    rw [← sub_eq_zero, ← sub_eq_zero (a := D i * x i + lap W x i),
      retainedRow w S a s b t x i hp]
  refine ⟨hp, wnet, dp, fun i => by simp [lap], ?_, netZero wnet, comparison wnet dp, ?_, equiv⟩
  · intro x
    have nn : 0 ≤ 2 * (∑ i, x i * lap W x i) := by
      rw [quadratic wnet]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (wnet.1 i j) (sq_nonneg _)
    linarith
  · intro x z full
    constructor
    · have sum := Finset.sum_congr (rfl : (Finset.univ : Finset C) = Finset.univ) (fun i _ => full.2 i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, netZero net, add_zero] at sum
      have flip : (∑ j, a j * (z - x j)) = -(∑ j, a j * (x j - z)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have row := full.1
      rw [flip] at row
      linarith
    · have sum := Finset.sum_congr (rfl : (Finset.univ : Finset C) = Finset.univ) (fun i _ => ((equiv x z).mp full).2 i)
      rw [Finset.sum_add_distrib, netZero wnet, add_zero] at sum
      exact sum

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

open Matrix

private theorem mvOrder {I J : Type} [Fintype J] (A : Matrix I J ℝ)
    (nn : ∀ i j, 0 ≤ A i j) {x y : J → ℝ} (le : x ≤ y) :
    A.mulVec x ≤ A.mulVec y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nn i j)

private theorem reflectOrder {K : Type} [Fintype K] [DecidableEq K] (A : Matrix K K ℝ)
    (h : Killed A) {x y : K → ℝ} (le : (1 - A).mulVec x ≤ (1 - A).mulVec y) : x ≤ y := by
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at le
  intro i
  by_contra! bad
  obtain ⟨k, _, hi⟩ := Finset.univ.exists_max_image (fun j => x j - y j)
    ⟨i, Finset.mem_univ i⟩
  have pos := (sub_pos.mpr bad).trans_le (hi i (Finset.mem_univ _))
  have lt : (A.mulVec x) k - (A.mulVec y) k < x k - y k := by
    calc
      _ = ∑ j, A k j * (x j - y j) := congrFun (mulVec_sub A x y).symm k
      _ ≤ ∑ j, A k j * (x k - y k) := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (h.1 k j)
      _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_of_lt_one_left pos (h.2 k)
  have row := le k
  simp only [Pi.sub_apply] at row
  linarith

private theorem splitWalk {R K : Type} [Fintype R] [Fintype K]
    (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) (v : R ⊕ K → ℝ) (i : R ⊕ K) :
    P.mulVec v i = (∑ j, P i (.inl j) * v (.inl j)) +
      ∑ j, P i (.inr j) * v (.inr j) :=
  Fintype.sum_sum_type (fun j => P i j * v j)

theorem walk_survival_schur_bound {R K : Type} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) (h : Killed P) :
    IsUnit (interior P) ∧ Killed (returnWalk P) ∧ ∀ (ℓ : ℕ) (i : R),
      ((returnWalk P ^ ℓ).mulVec (fun _ => 1)) i ≤
        ((P ^ ℓ).mulVec (fun _ => 1)) (Sum.inl i) := by
  let A := P.submatrix Sum.inr Sum.inr
  let B := P.submatrix Sum.inr Sum.inl
  let C := P.submatrix Sum.inl Sum.inr
  let D := P.submatrix Sum.inl Sum.inl
  let T := returnWalk P
  have ha : Killed A := by
    refine ⟨fun i j => h.1 _ _, fun i => ?_⟩
    have row := h.2 (.inr i)
    rw [Fintype.sum_sum_type] at row
    exact lt_of_le_of_lt (le_add_of_nonneg_left (Finset.sum_nonneg
      (fun j _ => h.1 (.inr i) (.inl j)))) row
  have unit : IsUnit (interior P) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y eq
    exact le_antisymm (reflectOrder A ha eq.le) (reflectOrder A ha eq.ge)
  let extK := fun x : R → ℝ => ((interior P)⁻¹).mulVec (B.mulVec x)
  have solve (x : R → ℝ) : (1 - A).mulVec (extK x) = B.mulVec x := by
    change (interior P).mulVec (((interior P)⁻¹).mulVec (B.mulVec x)) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit), one_mulVec]
  have formula (x : R → ℝ) : T.mulVec x = D.mulVec x + C.mulVec (extK x) := by
    dsimp only [T, returnWalk, extK]
    rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have mono : Monotone T.mulVec := by
    intro x y xy
    have intLe : extK x ≤ extK y := by
      apply reflectOrder A ha
      rw [solve, solve]
      exact mvOrder B (fun _ _ => h.1 _ _) xy
    rw [formula, formula]
    exact add_le_add (mvOrder D (fun _ _ => h.1 _ _) xy) (mvOrder C (fun _ _ => h.1 _ _) intLe)
  have compare (v : R ⊕ K → ℝ) (dec : P.mulVec v ≤ v) (i : R) :
      T.mulVec (v ∘ Sum.inl) i ≤ P.mulVec v (.inl i) := by
    have bound : extK (v ∘ Sum.inl) ≤ v ∘ Sum.inr := by
      apply reflectOrder A ha
      rw [solve, sub_mulVec, one_mulVec]
      intro k
      apply le_sub_iff_add_le.mpr
      have step := dec (.inr k)
      rw [splitWalk] at step
      exact step
    rw [formula, Pi.add_apply, splitWalk]
    exact add_le_add le_rfl (mvOrder C (fun _ _ => h.1 _ _) bound i)
  let alive := fun n : ℕ => (P ^ n).mulVec (fun _ => 1)
  have first (i : R ⊕ K) : P.mulVec (fun _ => 1) i < 1 := by
    simpa only [mulVec, dotProduct, mul_one] using h.2 i
  have step (n : ℕ) : alive (n + 1) = P.mulVec (alive n) := by
    dsimp only [alive]
    rw [pow_succ', mulVec_mulVec]
  have dec (n : ℕ) : P.mulVec (alive n) ≤ alive n := by
    induction n with
    | zero =>
      simp only [alive, pow_zero, one_mulVec]
      exact fun i => (first i).le
    | succ n ih =>
      rw [step]
      exact mvOrder P h.1 ih
  refine ⟨unit, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    have nn : (0 : R → ℝ) ≤ Pi.single j 1 := by
      intro k
      by_cases eq : k = j <;> simp [eq]
    have val := mono nn
    rw [mulVec_zero, mulVec_single_one] at val
    exact val i
  · intro i
    have row := (compare (fun _ => 1) (fun j => (first j).le) i).trans_lt (first (.inl i))
    simpa only [T, Function.comp_def, mulVec, dotProduct, mul_one] using row
  · intro ℓ
    change (T ^ ℓ).mulVec (fun _ => 1) ≤ alive ℓ ∘ Sum.inl
    induction ℓ with
    | zero => simp [alive, Function.comp_def]
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, step]
      exact fun i => (mono ih i).trans (compare _ (dec n) i)

end FloodLeanProxChebKronConservation
