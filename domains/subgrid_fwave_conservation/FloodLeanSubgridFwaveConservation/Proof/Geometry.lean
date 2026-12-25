module

public import FloodLeanSubgridFwaveConservation.Spec.Hydraulics

/-! Proof plan
Compare the integral with constants, use the secant at the dry datum, then
apply consistency and sum the two signed incidences of each face.
Lemmas proved here: mean_swap, ordered_bounds, dry_thrust, rest_pair and T1–T3.
first_unjustified_step: a concrete solver must use one profile for both cells.
Paired probes: evaluate at the sill, across a width drop and on a closed lake.
-/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

private theorem mean_swap (p : Profile) (a b : ℝ) : meanArea p a b = meanArea p b a := by
  by_cases h : a = b
  · rw [h]
  simp only [meanArea, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [intervalIntegral.integral_symm a b, ← neg_sub b a, neg_div_neg_eq]

private theorem ordered_bounds (p : Profile) (h : Admissible p) {a b : ℝ} (hab : a ≤ b) :
    p.area a ≤ meanArea p a b ∧ meanArea p a b ≤ p.area b := by
  rcases hab.eq_or_lt with eq | lt
  · simp [eq, meanArea]
  have lo : (∫ _ in a..b, p.area a) ≤ ∫ t in a..b, p.area t :=
    intervalIntegral.integral_mono_on lt.le intervalIntegrable_const h.1.intervalIntegrable
      (fun _ ht => h.1 ht.1)
  have hi : (∫ t in a..b, p.area t) ≤ ∫ _ in a..b, p.area b :=
    intervalIntegral.integral_mono_on lt.le h.1.intervalIntegrable intervalIntegrable_const
      (fun _ ht => h.1 ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at lo hi
  rw [meanArea, ite_eq_right lt.ne]
  exact ⟨(le_div_iff₀ (sub_pos.mpr lt)).2 lo, (div_le_iff₀ (sub_pos.mpr lt)).2 hi⟩

theorem secant_thrust_identity_and_bounds (p : Profile) (h : Admissible p) (a b : ℝ) :
    thrust p b - thrust p a = meanArea p a b * (b - a) ∧
    0 ≤ meanArea p a b ∧ p.area (min a b) ≤ meanArea p a b ∧
    meanArea p a b ≤ p.area (max a b) ∧ meanArea p a b = meanArea p b a := by
  have bounds : p.area (min a b) ≤ meanArea p a b ∧ meanArea p a b ≤ p.area (max a b) := by
    rcases le_total a b with ab | ba
    · rw [min_eq_left ab, max_eq_right ab]
      exact ordered_bounds p h ab
    · rw [min_eq_right ba, max_eq_left ba, mean_swap]
      exact ordered_bounds p h ba
  refine ⟨?_, (h.2.1 _).trans bounds.1, bounds.1, bounds.2, mean_swap p a b⟩
  by_cases he : a = b
  · simp [he]
  unfold thrust
  rw [intervalIntegral.integral_interval_sub_left h.1.intervalIntegrable h.1.intervalIntegrable,
    meanArea, ite_eq_right he, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))]

theorem dry_thrust (p : Profile) (h : Admissible p) {t : ℝ} (ht : p.area t = 0) :
    thrust p t = 0 := by
  obtain ⟨eq, hn, _, hu, _⟩ := secant_thrust_identity_and_bounds p h p.sill t
  have zero : p.area (max p.sill t) = 0 := by
    rcases le_total p.sill t with le | le
    · rwa [max_eq_right le]
    · rw [max_eq_left le, h.2.2]
  have hm := le_antisymm (hu.trans_eq zero) hn
  simpa [hm, thrust] using eq

private theorem rest_pair (p : Profile) (h : Admissible p) {a b : ℝ}
    (ht : a = b ∨ (p.area a = 0 ∧ p.area b = 0)) : still p a = still p b := by
  rcases ht with eq | ⟨ha, hb⟩
  · rw [eq]
  · simp [still, ha, hb, dry_thrust p h ha, dry_thrust p h hb]

theorem multi_pond_c_property {C F : Type*} [Fintype F] [DecidableEq C]
    (m : Mesh C F) (η : C → ℝ) (p : F → Profile) (g : ℝ) (flux : F → StillFlux)
    (h : Rest p (η ∘ m.left) (η ∘ m.right) g flux) :
    let q := interfaceFlux p (η ∘ m.left) (η ∘ m.right) flux
    (∀ f, q f = (0, g * thrust (p f) (η (m.left f))) ∧
      q f = (0, g * thrust (p f) (η (m.right f)))) ∧
    (∀ i, net m (fun f => (q f).1) i = 0) ∧
    (∀ i, ∑ f, ((if m.left f = i then (q f).2 - g * thrust (p f) (η i) else 0) -
      (if m.right f = i then (q f).2 - g * thrust (p f) (η i) else 0)) = 0) := by
  intro q
  have balance : ∀ f, q f = (0, g * thrust (p f) (η (m.left f))) ∧
      q f = (0, g * thrust (p f) (η (m.right f))) := by
    intro f
    obtain ⟨hp, ht, same⟩ := h f
    have eq := rest_pair _ hp ht
    dsimp only [q, interfaceFlux]
    exact ⟨by rw [← eq]; exact same _, by rw [eq]; exact same _⟩
  refine ⟨balance, fun i => ?_, fun i => ?_⟩
  · unfold net
    exact Finset.sum_eq_zero fun f _ => by simp [(balance f).1]
  · refine Finset.sum_eq_zero fun f _ => ?_
    have left : (if m.left f = i then (q f).2 - g * thrust (p f) (η i) else 0) = 0 := by
      split
      · next eq => simp [← eq, (balance f).1]
      · rfl
    have right : (if m.right f = i then (q f).2 - g * thrust (p f) (η i) else 0) = 0 := by
      split
      · next eq => simp [← eq, (balance f).2]
      · rfl
    rw [left, right, sub_zero]

theorem subgrid_mass_telescoping {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]
    (m : Mesh C F) (q : F → ℝ) (volume boundary : C → ℝ) (dt : ℝ) :
    (∑ i, net m q i) = 0 ∧
    (∑ i, (volume i - dt * (net m q i + boundary i))) =
      (∑ i, volume i) - dt * ∑ i, boundary i := by
  have cancel : (∑ i, net m q i) = 0 := by
    unfold net
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun f _ => by simp [Finset.sum_sub_distrib]
  refine ⟨cancel, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, cancel, zero_add]

end FloodLeanSubgridFwaveConservation
