module

public import FloodLeanSubgridFwaveConservation.Spec.Dynamics

/-! Proof plan
Polarize storage and each edge separately and test the weak recurrence
with the two-step difference. Iterate with a common quadratic form.
Lemmas proved here: grad_sub, energy_nonneg, step_balance and T6.
first_unjustified_step: the assembled solver must retain one backbone across steps.
Paired probe: change the damping support at startup and record the energy loss.
-/

@[expose] public section
noncomputable section

namespace FloodLeanSubgridFwaveConservation

section

variable {C F : Type*} [Fintype C] [Fintype F]

omit [Fintype C] [Fintype F] in
private theorem grad_sub (b : Backbone C F) (a c : C → ℝ) (f : F) :
    grad b (a - c) f = grad b a f - grad b c f := by
  simp only [grad, Pi.sub_apply]
  ring

theorem energy_nonneg (b : Backbone C F) (z x : C → ℝ)
    (hw : ∀ f, 0 ≤ b.weight f) (hc : Coercive b) : 0 ≤ energy b z x := by
  have midpoint : 0 ≤ ∑ f, b.weight f / 4 * (grad b z f + grad b x f)^2 :=
    Finset.sum_nonneg fun f _ => mul_nonneg (div_nonneg (hw f) (by norm_num)) (sq_nonneg _)
  have bound := add_nonneg (hc (z - x)) midpoint
  rw [add_assoc, ← Finset.sum_add_distrib] at bound
  simpa only [energy, Pi.sub_apply, grad_sub, mul_add, mul_assoc] using bound

theorem step_balance (b : Backbone C F) (D : C → C → ℝ)
    (z x y : C → ℝ) (h : Step b D z x y) :
    energy b z x - energy b x y = -(implicitHalf b (z - y) + form D (z - y) (z - y)) ∧
    energy b z x ≤ energy b x y := by
  obtain ⟨_, hw, _, psd, test⟩ := h
  have eq : energy b z x - energy b x y =
      -(implicitHalf b (z - y) + form D (z - y) (z - y)) := by
    calc
      _ = (∑ i, b.storage i * (z - y) i * (z i - 2 * x i + y i)) +
          ((∑ f, b.weight f * grad b (z - y) f *
            (b.theta f * grad b z f + (1 - b.theta f) * grad b x f)) -
              implicitHalf b (z - y)) := by
        rw [energy, energy, add_sub_add_comm]
        congr 1
        · rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
        · rw [implicitHalf, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun f _ => by rw [grad_sub]; ring
      _ = _ := by linarith only [test (z - y)]
  have loss : 0 ≤ implicitHalf b (z - y) :=
    Finset.sum_nonneg fun f _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hw f).1 (hw f).2.1) (sq_nonneg _)) (by norm_num)
  exact ⟨eq, sub_nonpos.mp (eq.trans_le (neg_nonpos.mpr (add_nonneg loss (psd _))))⟩

end

theorem switching_damped_energy_dissipation {C F : Type*} [Fintype C] [Fintype F]
    (b : Backbone C F) (D : C → C → ℝ) (z x y : C → ℝ) (h : Step b D z x y) :
    energy b z x - energy b x y = -(implicitHalf b (z - y) + form D (z - y) (z - y)) ∧
    energy b z x - energy b x y ≤ 0 ∧
    (Coercive b → 0 ≤ energy b z x) ∧
    (∀ (Dseq : ℕ → C → C → ℝ) (u : ℕ → C → ℝ),
      (∀ k, Step b (Dseq k) (u (k + 2)) (u (k + 1)) (u k)) →
      ∀ n, energy b (u (n + 1)) (u n) ≤ energy b (u 1) (u 0)) := by
  obtain ⟨eq, le⟩ := step_balance b D z x y h
  refine ⟨eq, sub_nonpos.mpr le, energy_nonneg b z x (fun f => (h.2.1 f).1), ?_⟩
  intro Ds u steps n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (step_balance b _ _ _ _ (steps n)).2.trans ih

end FloodLeanSubgridFwaveConservation
