module

public import FloodLeanSubgridFwaveConservation.Spec.Hydraulics
public import FloodLeanSubgridFwaveConservation.Spec.Dynamics

/-! Frozen reference statements. These proofs depend on the two specification modules
only. The comparator builds the solution in a separate environment. -/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

theorem secant_thrust_identity_and_bounds (p : Profile) (h : Admissible p) (a b : ℝ) :
    thrust p b - thrust p a = meanArea p a b * (b - a) ∧
    0 ≤ meanArea p a b ∧ p.area (min a b) ≤ meanArea p a b ∧
    meanArea p a b ≤ p.area (max a b) ∧ meanArea p a b = meanArea p b a := by
  have swap : meanArea p a b = meanArea p b a := by
    rcases eq_or_ne a b with eq | ne
    · rw [eq]
    simp only [meanArea, ite_eq_right ne, ite_eq_right (Ne.symm ne)]
    rw [intervalIntegral.integral_symm a b, ← neg_sub b a, neg_div_neg_eq]
  have bound {l r : ℝ} (lt : l < r) :
      p.area l ≤ meanArea p l r ∧ meanArea p l r ≤ p.area r := by
    have hl : (∫ _ in l..r, p.area l) ≤ ∫ x in l..r, p.area x :=
      intervalIntegral.integral_mono_on lt.le intervalIntegrable_const h.1.intervalIntegrable
        fun _ hx => h.1 hx.1
    have hr : (∫ x in l..r, p.area x) ≤ ∫ _ in l..r, p.area r :=
      intervalIntegral.integral_mono_on lt.le h.1.intervalIntegrable intervalIntegrable_const
        fun _ hx => h.1 hx.2
    rw [meanArea, ite_eq_right lt.ne, le_div_iff₀ (sub_pos.mpr lt), div_le_iff₀ (sub_pos.mpr lt)]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r - l)] using And.intro hl hr
  have between : p.area (min a b) ≤ meanArea p a b ∧ meanArea p a b ≤ p.area (max a b) := by
    rcases lt_trichotomy a b with lt | eq | gt
    · rw [min_eq_left lt.le, max_eq_right lt.le]
      exact bound lt
    · simp [eq, meanArea]
    · rw [swap, min_eq_right gt.le, max_eq_left gt.le]
      exact bound gt
  refine ⟨?_, (h.2.1 _).trans between.1, between.1, between.2, swap⟩
  by_cases eq : a = b
  · simp [eq]
  rw [thrust, thrust, meanArea, ite_eq_right eq, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm eq))]
  exact intervalIntegral.integral_interval_sub_left h.1.intervalIntegrable h.1.intervalIntegrable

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
  have dry (r : Profile) (hr : Admissible r) (t : ℝ) (ht : r.area t = 0) :
      still r t = (0, 0) := by
    obtain ⟨delta, nn, _, upper, _⟩ := secant_thrust_identity_and_bounds r hr r.sill t
    have hz : meanArea r r.sill t = 0 := by
      apply le_antisymm _ nn
      rcases le_total r.sill t with lt | ge
      · simpa [max_eq_right lt, ht] using upper
      · simpa [max_eq_left ge, hr.2.2] using upper
    have zero : thrust r t = 0 := by simpa [thrust, hz] using delta
    exact Prod.ext ht zero
  have face (f : F) : q f = (0, g * thrust (p f) (η (m.left f))) ∧
      q f = (0, g * thrust (p f) (η (m.right f))) := by
    obtain ⟨hp, cases, cons⟩ := h f
    have equal : still (p f) ((η ∘ m.left) f) = still (p f) ((η ∘ m.right) f) := by
      rcases cases with eq | ⟨l, r⟩
      · rw [eq]
      · exact (dry _ hp _ l).trans (dry _ hp _ r).symm
    dsimp only [q, interfaceFlux]
    constructor
    · rw [← equal]
      exact cons _
    · rw [equal]
      exact cons _
  refine ⟨face, ?_, ?_⟩
  · intro i
    have zero (f : F) : (q f).1 = 0 := congrArg Prod.fst (face f).1
    simp [net, zero]
  · intro i
    refine Finset.sum_eq_zero fun f _ => sub_eq_zero.mpr ?_
    have left : m.left f = i → (q f).2 - g * thrust (p f) (η i) = 0 := by
      rintro rfl
      simp [(face f).1]
    have right : m.right f = i → (q f).2 - g * thrust (p f) (η i) = 0 := by
      rintro rfl
      simp [(face f).2]
    by_cases hl : m.left f = i
    · simp [left hl]
    · rw [ite_eq_right hl]
      split
      · next hr => exact (right hr).symm
      · rfl

theorem subgrid_mass_telescoping {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]
    (m : Mesh C F) (q : F → ℝ) (volume boundary : C → ℝ) (dt : ℝ) :
    (∑ i, net m q i) = 0 ∧
    (∑ i, (volume i - dt * (net m q i + boundary i))) =
      (∑ i, volume i) - dt * ∑ i, boundary i := by
  have cancel : (∑ i, net m q i) = 0 := by
    unfold net
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib]
  exact ⟨cancel, by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, cancel, zero_add]⟩

theorem hll_branch_free_positivity {F : Type*} [Fintype F] (s : F → Face)
    (dt volume : ℝ) (h : Budget s dt volume) :
    (∀ f, Split (s f)) ∧ 0 ≤ volume - dt * ∑ f, hll (s f) ∧
    (dt * (∑ f, donorL (s f)) < volume → 0 < volume - dt * ∑ f, hll (s f)) := by
  obtain ⟨faces, hdt, budget⟩ := h
  have splitAll (f : F) : Split (s f) := by
    have hs := faces f
    generalize s f = t at hs ⊢
    obtain ⟨ha, hb, hl, hr, lt⟩ := hs
    have L := min_le_right t.l 0
    have R := le_max_right t.r 0
    have lo := (min_le_left t.l 0).trans hl
    have hi := hr.trans (le_max_left t.r 0)
    have d : 0 < gap t := by
      unfold gap
      linarith [min_le_left t.l 0, le_max_left t.r 0]
    have p : 0 ≤ donorL t :=
      div_nonneg (mul_nonneg (mul_nonneg ha R) (sub_nonneg.mpr lo)) d.le
    have q : 0 ≤ donorR t :=
      div_nonneg (mul_nonneg (mul_nonneg hb (neg_nonneg.mpr L)) (sub_nonneg.mpr hi)) d.le
    have eq : hll t = donorL t - donorR t := by
      unfold hll donorL donorR gap
      by_cases le : 0 ≤ t.l
      · have pos := le.trans_lt lt
        rw [ite_eq_left le, min_eq_right le, max_eq_left pos.le]
        field_simp
        ring
      rw [ite_eq_right le]
      by_cases re : t.r ≤ 0
      · have neg := lt.trans_le re
        rw [ite_eq_left re, min_eq_left neg.le, max_eq_right re]
        field_simp
        ring
      have pos := sub_pos.mpr lt
      rw [ite_eq_right re, min_eq_left (le_of_not_ge le), max_eq_left (le_of_not_ge re)]
      field_simp
      ring
    refine ⟨d, eq, p, q, by linarith, by linarith, ?_, ?_⟩
    · apply (div_le_iff₀ d).mpr
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (by unfold gap; linarith) (mul_nonneg ha (sub_nonneg.mpr lo))
    · apply (div_le_iff₀ d).mpr
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (by unfold gap; linarith) (mul_nonneg hb (sub_nonneg.mpr hi))
  have sum : (∑ f, hll (s f)) ≤ ∑ f, donorL (s f) :=
    Finset.sum_le_sum fun f _ => (splitAll f).2.2.2.2.2.1
  have bound := mul_le_mul_of_nonneg_left sum hdt
  exact ⟨splitAll, by linarith, fun _ => by linarith⟩

theorem hll_vs_fwave_sonic_defect (s : Face) (m : ℝ) (h : Straddles s) :
    hll s - fwave s m = psi s m / (s.r - s.l) ∧
    (hll s = fwave s m ↔ psi s m = 0) ∧
    (s.l = 0 → hll s = s.a * s.u ∧
      hll s - fwave s m = (m - s.r * jumpQ s) / s.r) ∧
    (s.r = 0 → hll s = s.b * s.v ∧
      hll s - fwave s m = (m - s.l * jumpQ s) / (-s.l)) := by
  obtain ⟨hl, hr, lt⟩ := h
  have pos := sub_pos.mpr lt
  have trace : hll s - fwave s m = psi s m / (s.r - s.l) := by
    unfold hll fwave psi jumpQ
    split
    · next le =>
        have zero := hl.antisymm le
        rw [zero] at pos ⊢
        simp only [sub_zero, add_zero, zero_add, zero_mul] at pos ⊢
        field_simp
        ring
    · split
      · next le =>
          have zero := hr.antisymm le
          rw [← zero] at pos ⊢
          have neg := lt.trans_eq zero.symm
          simp only [zero_sub, add_zero, mul_zero, zero_mul] at pos ⊢
          simp only [div_neg]
          field_simp [neg.ne]
          ring
      · field_simp
        ring
  refine ⟨trace, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, trace, div_eq_zero_iff]
    simp [pos.ne']
  · intro hzero
    rw [trace]
    simp [hll, psi, hzero]
  · intro hzero
    rw [trace]
    simp [hll, psi, hzero, not_le.mpr (lt.trans_eq hzero)]

theorem switching_damped_energy_dissipation {C F : Type*} [Fintype C] [Fintype F]
    (b : Backbone C F) (D : C → C → ℝ) (z x y : C → ℝ) (h : Step b D z x y) :
    energy b z x - energy b x y = -(implicitHalf b (z - y) + form D (z - y) (z - y)) ∧
    energy b z x - energy b x y ≤ 0 ∧
    (Coercive b → 0 ≤ energy b z x) ∧
    (∀ (Dseq : ℕ → C → C → ℝ) (u : ℕ → C → ℝ),
      (∀ k, Step b (Dseq k) (u (k + 2)) (u (k + 1)) (u k)) →
      ∀ n, energy b (u (n + 1)) (u n) ≤ energy b (u 1) (u 0)) := by
  have sub (u v : C → ℝ) (f : F) : grad b (u - v) f = grad b u f - grad b v f := by
    simp only [grad, Pi.sub_apply]
    ring
  have balance {A : C → C → ℝ} {r s t : C → ℝ} (hs : Step b A r s t) :
      energy b r s - energy b s t = -(implicitHalf b (r - t) + form A (r - t) (r - t)) ∧
      energy b r s - energy b s t ≤ 0 := by
    have test := hs.2.2.2.2 (r - t)
    have eq : energy b r s - energy b s t =
        -(implicitHalf b (r - t) + form A (r - t) (r - t)) := by
      rw [eq_neg_iff_add_eq_zero, ← test, energy, energy, add_sub_add_comm,
        ← add_assoc, add_assoc (_ - _) (_ - _) (implicitHalf _ _)]
      congr 1
      congr 1
      · rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply]
        ring
      · rw [implicitHalf, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        rw [sub]
        ring
    have nn : 0 ≤ implicitHalf b (r - t) := by
      apply Finset.sum_nonneg
      intro f _
      obtain ⟨w, θ, _⟩ := hs.2.1 f
      exact div_nonneg (mul_nonneg (mul_nonneg w θ) (sq_nonneg _)) (by norm_num)
    exact ⟨eq, eq.trans_le (neg_nonpos.mpr (add_nonneg nn (hs.2.2.2.1 _)))⟩
  refine ⟨(balance h).1, (balance h).2, ?_, ?_⟩
  · intro hc
    have diff := hc (z - x)
    simp only [Pi.sub_apply, sub] at diff
    refine diff.trans ?_
    unfold energy
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro f _
    rw [mul_assoc, mul_add]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (h.2.1 f).1 (by norm_num)) (sq_nonneg _))
  · intro Ds u steps n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (sub_nonpos.mp (balance (steps k)).2).trans ih

end FloodLeanSubgridFwaveConservation
