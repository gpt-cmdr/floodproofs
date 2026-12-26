module

public import FloodLeanSubgridFwaveConservation.Spec.Hydraulics

/-! Proof plan
Clip the speed interval and prove the three branches agree with a difference
of donors. Sum the one-sided bound, then compare the two interior traces.
Lemmas proved here: clipped_formula, donor_bound, face_split, middle_trace,
hll_branch_free_positivity and hll_vs_fwave_sonic_defect.
first_unjustified_step: an engine must supply the speed bounds and sonic convention.
Paired probes: reverse a face and drain at and just above the startup limit.
-/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

private theorem clipped_formula (s : Face) (h : s.l < s.r) :
    hll s = donorL s - donorR s := by
  unfold hll donorL donorR gap
  split
  · next hl =>
      have hr := hl.trans_lt h
      rw [min_eq_right hl, max_eq_left hr.le]
      field_simp
      ring
  · split
    · next hr =>
        have hl := h.trans_le hr
        rw [min_eq_left hl.le, max_eq_right hr]
        field_simp
        ring
    · next hl hr =>
        rw [min_eq_left (le_of_not_ge hl), max_eq_left (le_of_not_ge hr)]
        have hd : 0 < s.r - s.l := sub_pos.mpr h
        field_simp
        ring

private theorem donor_bound (a r d u : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hd : 0 < d) (hrd : r ≤ d) :
    0 ≤ a * r * u / d ∧ a * r * u / d ≤ a * u := by
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg ha hr) hu) hd.le, (div_le_iff₀ hd).2 ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hrd (mul_nonneg ha hu)

/-- Both donors are nonnegative, even at either zero-speed boundary. -/
theorem face_split (s : Face) (h : Speeds s) : Split s := by
  obtain ⟨ha, hb, hu, hv, hlr⟩ := h
  have hd : 0 < gap s := sub_pos.mpr
    ((min_le_left s.l 0).trans_lt (hlr.trans_le (le_max_left s.r 0)))
  have hl := min_le_right s.l 0
  have hr := le_max_right s.r 0
  have hp : 0 ≤ donorL s ∧ donorL s ≤ s.a * (s.u - min s.l 0) :=
    donor_bound _ _ _ _ ha hr (sub_nonneg.mpr ((min_le_left _ _).trans hu)) hd
      (by unfold gap; linarith)
  have hq : 0 ≤ donorR s ∧ donorR s ≤ s.b * (max s.r 0 - s.v) :=
    donor_bound _ _ _ _ hb (neg_nonneg.mpr hl) (sub_nonneg.mpr (hv.trans (le_max_left _ _)))
      hd (by unfold gap; linarith)
  have eq := clipped_formula s hlr
  exact ⟨hd, eq, hp.1, hq.1, by linarith [hp.1], by linarith [hq.1], hp.2, hq.2⟩

theorem hll_branch_free_positivity {F : Type*} [Fintype F] (s : F → Face)
    (dt volume : ℝ) (h : Budget s dt volume) :
    (∀ f, Split (s f)) ∧ 0 ≤ volume - dt * ∑ f, hll (s f) ∧
    (dt * (∑ f, donorL (s f)) < volume → 0 < volume - dt * ∑ f, hll (s f)) := by
  obtain ⟨hs, ht, hv⟩ := h
  have splitFace := fun f => face_split (s f) (hs f)
  have bound : dt * (∑ f, hll (s f)) ≤ dt * ∑ f, donorL (s f) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => (splitFace f).2.2.2.2.2.1) ht
  exact ⟨splitFace, sub_nonneg.mpr (bound.trans hv), fun h' => sub_pos.mpr (bound.trans_lt h')⟩

private theorem middle_trace (s : Face) (h : Straddles s) :
    hll s = (s.r * (s.a * s.u) - s.l * (s.b * s.v) + s.l * s.r * (s.b - s.a)) /
      (s.r - s.l) := by
  obtain ⟨hl, hr, hlt⟩ := h
  rw [clipped_formula s hlt]
  unfold donorL donorR gap
  rw [min_eq_left hl, max_eq_left hr]
  have hd : 0 < s.r - s.l := sub_pos.mpr hlt
  field_simp
  ring

theorem hll_vs_fwave_sonic_defect (s : Face) (m : ℝ) (h : Straddles s) :
    hll s - fwave s m = psi s m / (s.r - s.l) ∧
    (hll s = fwave s m ↔ psi s m = 0) ∧
    (s.l = 0 → hll s = s.a * s.u ∧
      hll s - fwave s m = (m - s.r * jumpQ s) / s.r) ∧
    (s.r = 0 → hll s = s.b * s.v ∧
      hll s - fwave s m = (m - s.l * jumpQ s) / (-s.l)) := by
  have hd := sub_pos.mpr h.2.2
  have eq : hll s - fwave s m = psi s m / (s.r - s.l) := by
    rw [middle_trace s h]
    unfold fwave psi jumpQ
    field_simp
    ring
  refine ⟨eq, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, eq, div_eq_zero_iff]
    simp [hd.ne']
  · intro hl
    exact ⟨by simp [hll, hl], by rw [eq]; simp [psi, hl]⟩
  · intro hr
    have hl := h.2.2.trans_eq hr
    exact ⟨by simp [hll, hr, not_le.mpr hl], by rw [eq]; simp [psi, hr]⟩

end FloodLeanSubgridFwaveConservation
