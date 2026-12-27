module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import FloodLeanChebEftDelestreBarriers.Spec.Operator
public import FloodLeanChebEftDelestreBarriers.Spec.Rounding
public import FloodLeanChebEftDelestreBarriers.Spec.Reconstruction
public import FloodLeanChebEftDelestreBarriers.Spec.RareEvent
public import FloodLeanChebEftDelestreBarriers.Spec.Volume

/-! Concrete inputs to the five statement bundles. -/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

/-- An unequal coupled pair. The second smoothing step is not a multiple of the
first. The vector x is a generalized eigenvector with s = 2/3, which one step
reduces to 1/9 of its size. At s = 1 the residual is −1/3 and then 1/5. -/
theorem sddm_witness :
    ∃ (S : Bool → ℝ) (W : Bool → Bool → ℝ) (v x : Bool → ℝ),
      Sddm S W ∧ S false ≠ S true ∧ 0 < W false true ∧ v ≠ 0 ∧
      diagA S W false = 4 ∧ diagA S W true = 9 ∧
      dot v (applyA S W v) = 17 ∧ 2 * (∑ i, diagA S W i * v i ^ 2) = 26 ∧
      smoother S W v 1 false = 1 / 6 ∧ smoother S W v 1 true = -(2 / 27) ∧
      smoother S W v 2 false = 23 / 90 ∧ smoother S W v 2 true = -(4 / 45) ∧
      (∀ i, applyA S W x i = 2 * (2 / 3) * diagA S W i * x i) ∧
      x false = 3 ∧ x true = -2 ∧ cheb (2 / 3) 1 = 1 / 9 ∧
      smoother S W (applyA S W x) 1 false = 8 / 3 ∧
      smoother S W (applyA S W x) 1 true = -(16 / 9) ∧
      cheb 1 1 = -(1 / 3) ∧ cheb 1 2 = 1 / 5 := by
  refine ⟨fun i => if i then 7 else 2, fun i j => if i = j then 0 else 2,
    fun i => if i then -1 else 1, fun i => if i then -2 else 3,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i; simp
  · norm_num
  · norm_num
  · intro h
    have := congrFun h false
    norm_num at this
  · norm_num [smoother, cheb, diagA, applyA, dot, Fintype.sum_bool, Bool.forall_bool]

/-- The nearest multiple of w. -/
def snap (w x : ℝ) : ℝ := w * round (x / w)

/-- Three significant binary digits on [8, 64), exact elsewhere. Ties round up. -/
def threeBit (x : ℝ) : ℝ :=
  if 8 ≤ x ∧ x < 16 then snap 2 x
  else if 16 ≤ x ∧ x < 32 then snap 4 x
  else if 32 ≤ x ∧ x < 64 then snap 8 x
  else x

theorem snap_error {w : ℝ} (hw : 0 < w) (x : ℝ) : |snap w x - x| ≤ w / 2 := by
  have h := abs_sub_round (x / w)
  have e : snap w x - x = -(w * (x / w - round (x / w))) := by
    unfold snap
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos hw]
  nlinarith

theorem snap_eq {w x : ℝ} (n : ℤ) (h₁ : (n : ℝ) ≤ x / w + 1 / 2)
    (h₂ : x / w + 1 / 2 < n + 1) : snap w x = w * n := by
  unfold snap
  rw [round_eq, Int.floor_eq_iff.mpr ⟨h₁, h₂⟩]

theorem threeBit_rounding : Rounding (1 / 8) (1 / 100) threeBit := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x => ?_⟩
  have hx := le_abs_self x
  have h0 := abs_nonneg x
  unfold threeBit
  split_ifs with h₁ h₂ h₃
  · have := snap_error (w := 2) (by norm_num) x
    linarith [h₁.1]
  · have := snap_error (w := 4) (by norm_num) x
    linarith [h₂.1]
  · have := snap_error (w := 8) (by norm_num) x
    linarith [h₃.1]
  · rw [sub_self, abs_zero]
    linarith

/-- With three digits 7/2 + 14 rounds to 16 and 16 − 7/2 rounds to 12, so b' is
inexact and both parts of the correction are nonzero. In the other order b' is
exact. The two residual lists cancel to 3/2 and −1/2. In the enclosure the
starting guess is nonzero, the comparison vector is not constant and both
rounded operations of inflate change their argument. -/
theorem rounding_witness :
    ∃ (u η : ℝ) (fl : ℝ → ℝ) (κ τ ε : ℝ) (S : Bool → ℝ) (W : Bool → Bool → ℝ)
        (b approx v : Bool → ℝ) (terms : Bool → List ℝ),
      Rounding u η fl ∧ 0 < u ∧ 0 < η ∧
      (fl (7 / 2 + 14) = 16 ∧ fl (16 - 7 / 2) = 12 ∧ (12 : ℝ) ≠ 16 - 7 / 2 ∧
        fl (16 - 12) = 16 - 12 ∧ fl (14 - 12) = 14 - 12 ∧
        fl (7 / 2 - (16 - 12)) = 7 / 2 - (16 - 12) ∧
        fl (7 / 2 + 14 - 16) = 7 / 2 + 14 - 16 ∧
        twoSum fl (7 / 2) 14 = (16, 3 / 2)) ∧
      (fl (16 - 14) = 16 - 14 ∧ twoSum fl 14 (7 / 2) = (16, 3 / 2)) ∧
      Margin u η κ τ ∧ Sddm S W ∧ 0 < W false true ∧
      (∀ i, approx i ≠ 0) ∧ 0 < v true ∧ v true < v false ∧
      terms false = [14, 7 / 2, -16] ∧ terms true = [7 / 2, 14, -16, -2] ∧
      compSum fl (terms false) = 3 / 2 ∧ compSum fl (terms true) = -(1 / 2) ∧
      (∀ i, (terms i).sum = b i - applyA S W approx i) ∧
      (∀ i, fl (radius u η fl (terms i)) ≠ radius u η fl (terms i) ∧
        fl (κ * fl (radius u η fl (terms i)) + τ) ≠
          κ * fl (radius u η fl (terms i)) + τ) ∧
      (∀ i, inflate fl κ τ (radius u η fl (terms i)) ≤ ε * applyA S W v i) ∧
      (∀ i, |b i - applyA S W approx i| ≤ 3 / 2 * S i) := by
  have e₁ : threeBit (35 / 2) = 16 := by
    norm_num [threeBit, snap_eq (w := 4) (x := 35 / 2) 4 (by norm_num) (by norm_num)]
  have e₂ : threeBit (25 / 2) = 12 := by
    norm_num [threeBit, snap_eq (w := 2) (x := 25 / 2) 6 (by norm_num) (by norm_num)]
  have e₃ : threeBit 14 = 14 := by
    norm_num [threeBit, snap_eq (w := 2) (x := 14) 7 (by norm_num) (by norm_num)]
  have low : ∀ x : ℝ, x < 8 → threeBit x = x := by
    intro x hx
    have a : ¬(8 ≤ x ∧ x < 16) := fun h => by linarith [h.1]
    have b : ¬(16 ≤ x ∧ x < 32) := fun h => by linarith [h.1]
    have c : ¬(32 ≤ x ∧ x < 64) := fun h => by linarith [h.1]
    simp only [threeBit, a, b, c, ite_false]
  have t₁ : twoSum threeBit (7 / 2) 14 = (16, 3 / 2) := by
    unfold twoSum
    norm_num [e₁, e₂, low]
  have t₂ : twoSum threeBit 14 (7 / 2) = (16, 3 / 2) := by
    unfold twoSum
    norm_num [e₁, e₃, low]
  have step : ∀ s c p t d : ℝ, threeBit (s + p) = t → threeBit (c + (s + p - t)) = d →
      compStep threeBit (s, c) p = (t, d) := by
    intro s c p t d h₁ h₂
    have h : err s p t = s + p - t := by unfold err; ring
    simp only [compStep, h₁, h, h₂]
  have c₁ : compSum threeBit [14, 7 / 2, -16] = 3 / 2 := by
    simp only [compSum, List.foldl_cons, List.foldl_nil,
      step 0 0 14 14 0 (by norm_num [e₃]) (by norm_num [low]),
      step 14 0 (7 / 2) 16 (3 / 2) (by norm_num [e₁]) (by norm_num [low]),
      step 16 (3 / 2) (-16) 0 (3 / 2) (by norm_num [low]) (by norm_num [low])]
    norm_num [low]
  have c₂ : compSum threeBit [7 / 2, 14, -16, -2] = -(1 / 2) := by
    simp only [compSum, List.foldl_cons, List.foldl_nil,
      step 0 0 (7 / 2) (7 / 2) 0 (by norm_num [low]) (by norm_num [low]),
      step (7 / 2) 0 14 16 (3 / 2) (by norm_num [e₁]) (by norm_num [low]),
      step 16 (3 / 2) (-16) 0 (3 / 2) (by norm_num [low]) (by norm_num [low]),
      step 0 (3 / 2) (-2) (-2) (3 / 2) (by norm_num [low]) (by norm_num [low])]
    norm_num [low]
  have r₁ : 11 < radius (1 / 8) (1 / 100) threeBit [14, 7 / 2, -16] ∧
      radius (1 / 8) (1 / 100) threeBit [14, 7 / 2, -16] < 12 := by
    simp only [radius, c₁]
    norm_num [compBound, sumBound, absSum, abs_of_pos, abs_of_neg]
  have r₂ : 23 < radius (1 / 8) (1 / 100) threeBit [7 / 2, 14, -16, -2] ∧
      radius (1 / 8) (1 / 100) threeBit [7 / 2, 14, -16, -2] < 24 := by
    simp only [radius, c₂]
    norm_num [compBound, sumBound, absSum, abs_of_pos, abs_of_neg]
  have f₁ : ∀ x : ℝ, 11 < x → x < 12 → threeBit x = 12 := by
    intro x h h'
    have a : 8 ≤ x ∧ x < 16 := ⟨by linarith, by linarith⟩
    rw [threeBit, ite_eq_left a, snap_eq 6 (by push_cast; linarith) (by push_cast; linarith)]
    norm_num
  have f₂ : ∀ x : ℝ, 23 < x → x < 24 → threeBit x = 24 := by
    intro x h h'
    have a : ¬(8 ≤ x ∧ x < 16) := fun k => by linarith [k.2]
    have b : 16 ≤ x ∧ x < 32 := ⟨by linarith, by linarith⟩
    rw [threeBit, ite_eq_right a, ite_eq_left b,
      snap_eq 6 (by push_cast; linarith) (by push_cast; linarith)]
    norm_num
  have g₁ : threeBit (4 / 3 * 12 + 1 / 40) = 16 := by
    norm_num [threeBit, snap_eq (w := 4) (x := 641 / 40) 4 (by norm_num) (by norm_num)]
  have g₂ : threeBit (4 / 3 * 24 + 1 / 40) = 32 := by
    norm_num [threeBit, snap_eq (w := 8) (x := 1281 / 40) 4 (by norm_num) (by norm_num)]
  refine ⟨1 / 8, 1 / 100, threeBit, 4 / 3, 1 / 40, 32,
    fun i => if i then 3 else 1, fun i j => if i = j then 0 else 2,
    fun i => if i then -(15 / 2) else 13 / 2, fun i => if i then -1 else 1,
    fun i => if i then 1 else 2,
    fun i => if i then [7 / 2, 14, -16, -2] else [14, 7 / 2, -16],
    threeBit_rounding, by norm_num, by norm_num,
    ⟨by norm_num [e₁], by norm_num [e₂], by norm_num, low _ (by norm_num),
      low _ (by norm_num), low _ (by norm_num), low _ (by norm_num), t₁⟩,
    ⟨low _ (by norm_num), t₂⟩, by norm_num [Margin], ⟨?_, ?_, ?_, ?_⟩, by norm_num,
    ?_, by norm_num, by norm_num, rfl, rfl, c₁, c₂, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i; simp
  · intro i; cases i <;> norm_num
  · intro i; cases i <;> norm_num [applyA]
  · intro i
    cases i
    · change threeBit (radius _ _ _ [14, 7 / 2, -16]) ≠ _ ∧ threeBit
        (4 / 3 * threeBit (radius _ _ _ [14, 7 / 2, -16]) + 1 / 40) ≠
          4 / 3 * threeBit (radius _ _ _ [14, 7 / 2, -16]) + 1 / 40
      rw [f₁ _ r₁.1 r₁.2, g₁]
      exact ⟨r₁.2.ne', by norm_num⟩
    · change threeBit (radius _ _ _ [7 / 2, 14, -16, -2]) ≠ _ ∧ threeBit
        (4 / 3 * threeBit (radius _ _ _ [7 / 2, 14, -16, -2]) + 1 / 40) ≠
          4 / 3 * threeBit (radius _ _ _ [7 / 2, 14, -16, -2]) + 1 / 40
      rw [f₂ _ r₂.1 r₂.2, g₂]
      exact ⟨r₂.2.ne', by norm_num⟩
  · intro i
    cases i
    · change threeBit (4 / 3 * threeBit (radius _ _ _ [14, 7 / 2, -16]) + 1 / 40) ≤ _
      rw [f₁ _ r₁.1 r₁.2, g₁]
      norm_num [applyA]
    · change threeBit (4 / 3 * threeBit (radius _ _ _ [7 / 2, 14, -16, -2]) + 1 / 40) ≤ _
      rw [f₂ _ r₂.1 r₂.2, g₂]
      norm_num [applyA]
  · intro i; cases i <;> norm_num [applyA, abs_of_pos, abs_of_neg]

/-- A one centimetre sheet on an 18 percent plane, in metres with g = 10. The
true source is 36 times the reconstructed one, so equal drag gives 6 times the
speed and the last bound is attained. The other inputs are a step of half the
depth and a still pool below the same step. -/
theorem steepSheet_witness :
    ∃ g dx zL h zR c velH velS : ℝ,
      SteepSheet g dx zL h zR h ∧ h < zL - zR ∧
      hydroSource g dx zL h zR h = 1 / 2000 ∧
      slopeSource g dx h (zL - zR) = 9 / 500 ∧
      tiltedSource g dx h zL h zR h = 9 / 500 ∧
      0 < c ∧ 0 < velH ∧ 0 < velS ∧
      c * velH ^ 2 = hydroSource g dx zL h zR h ∧
      c * velS ^ 2 = slopeSource g dx h (zL - zR) ∧
      (6 : ℝ) ^ 2 * h = 2 * (zL - zR) ∧ velS = 6 * velH ∧
      hydroSource g dx (h / 2) h 0 h = 3 / 8000 ∧
      slopeSource g dx h (h / 2) = 1 / 2000 ∧
      zL + h = zR + 19 / 100 ∧ tiltedSource g dx h zL h zR (19 / 100) = 0 ∧
      hydroSource g dx zL h zR (19 / 100) = 0 := by
  refine ⟨10, 1, 9 / 50, 1 / 100, 0, 9 / 500, 1 / 6, 1, ?_⟩
  norm_num [SteepSheet, hydroSource, slopeSource, tiltedSource, recon]

/-- Partly overlapping events with equal means. Here the control variate helps,
opposite to the closed example in the fourth theorem. The proposal dominates p
on the target event. -/
theorem rareEvent_witness :
    ∃ p q Y X : Fin 4 → ℝ,
      RareEvent p q Y X ∧ Y ≠ X ∧ p ≠ q ∧ mean p Y = 3 / 20 ∧ mean p X = mean p Y ∧
      (∀ ω, Y ω = 1 → p ω ≤ q ω) ∧ (∃ ω, Y ω = 1 ∧ p ω < q ω) ∧
      variance p Y = 51 / 400 ∧ variance q (weighted p q Y) = 3 / 200 ∧
      variance p (fun ω => Y ω - X ω) = 1 / 10 := by
  refine ⟨![1 / 10, 1 / 20, 1 / 20, 4 / 5], ![2 / 5, 1 / 5, 1 / 5, 1 / 5],
    ![1, 1, 0, 0], ![1, 0, 1, 0], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ⟨0, ?_⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro h
    have := congrFun h 1
    norm_num at this
  · intro h
    have := congrFun h 0
    norm_num at this
  · norm_num [mean, Fin.sum_univ_four]
  · norm_num [mean, Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · norm_num [variance, mean, Fin.sum_univ_four]
  · norm_num [variance, mean, weighted, Fin.sum_univ_four]
  · norm_num [variance, mean, Fin.sum_univ_four]

/-- One symmetric conductance over unequal plan areas gives unequal rates in the
two directions. One cell starts dry and receives inflow. The new volumes 14/9
and 31/9 add to the available 5. -/
theorem volumeData_witness :
    ∃ (k w : Bool → Bool → ℝ) (S : Bool → ℝ) (dt : ℝ) (Vold qin V : Bool → ℝ),
      VolumeData k dt Vold qin ∧ k false true ≠ k true false ∧
      (∀ i, 0 < S i) ∧ S false ≠ S true ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, k i j = w i j / S i) ∧
      Vold true = 0 ∧ 0 < qin true ∧ Step k dt Vold qin V ∧
      V false = 14 / 9 ∧ V true = 31 / 9 ∧
      explicitStep k dt Vold qin false < 0 := by
  refine ⟨fun i j => if i = j then 0 else if i then 1 else 3,
    fun i j => if i = j then 0 else 3, fun i => if i then 3 else 1, 2,
    fun i => if i then 0 else 4, fun i => if i then 1 / 2 else 0,
    fun i => if i then 31 / 9 else 14 / 9, ⟨?_, by norm_num, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i; cases i <;> norm_num
  · intro i; cases i <;> norm_num
  · norm_num
  · intro i; cases i <;> norm_num
  · norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num
  · norm_num
  · norm_num
  · intro i; cases i <;> norm_num [exchange]
  · norm_num [explicitStep, exchange]

end FloodLeanChebEftDelestreBarriers
