module

public import FloodLeanMassConservationKrylov.Proof.FluxBalance

/-!
Proof plan — `MC.4` (relative perturbation of a subgrid volume table)
Strategy: the domain volume error is exactly `∑ δ_i V_i`; a uniform `δ` factors out. Stage shifts
follow from solving `(1 + δ) V(η') = V(η)`, exactly for affine storage and by the Lipschitz bound in
general. Mass balance of a step run ON the perturbed table is `MC.3a` applied to that table.
Lemmas: sum_quantVol_sub (proved).
Paired L2 probes: PENDING-L2 (see the `Spec/` Abstraction & Placeholder Ledger).
first_unjustified_step: that a table approximation uses a single factor per cell across stages.
Attaining the signed upper bound also requires the positive bias on every positive volume.
-/

@[expose] public section

open Finset

namespace FloodLeanMassConservationKrylov

variable {C F : Type*} [Fintype C]

theorem sum_quantVol_sub (V : C → ℝ → ℝ) (η δ : C → ℝ) :
    ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i) = ∑ i, δ i * V i (η i) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold quantVol; ring

/-- MC.4a For nonnegative volumes at the given stages and `|δ_i| ≤ δmax < 1`:
1. the domain volume error is exactly `∑ δ_i V_i` and at most `δmax ∑ V_i` in magnitude;
2. for one common bias `δ_i = δmax` on every wet cell it EQUALS `δmax ∑ V_i`, and it is strictly
   positive when `δmax > 0` and some cell is wet (no cancellation);
3. for affine storage `V_i(η) = A_i (η - z_i)` with `A_i > 0`, any stage `η'` that holds the same volume in the
   perturbed table is shifted by exactly `|δ_i| / (1 + δ_i) * (η_i - z_i)`. -/
theorem subgrid_table_quantization_error_bound (V : C → ℝ → ℝ) (η δ : C → ℝ) (δmax : ℝ)
    (h : QuantizedTableValid V η δ δmax) :
    ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i) = ∑ i, δ i * V i (η i) ∧
    |∑ i, quantVol δ V i (η i) - ∑ i, V i (η i)| ≤ δmax * ∑ i, V i (η i) ∧
    ((∀ i, 0 < V i (η i) → δ i = δmax) →
      ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i) = δmax * ∑ i, V i (η i) ∧
      (0 < δmax → (∃ i, 0 < V i (η i)) →
        0 < ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i))) ∧
    (∀ (A z : C → ℝ), (∀ i, 0 < A i) → (∀ i x, V i x = A i * (x - z i)) →
      ∀ i η', quantVol δ V i η' = V i (η i) →
        |η' - η i| = |δ i| / (1 + δ i) * (η i - z i)) := by
  refine ⟨sum_quantVol_sub V η δ, ?_, fun hU => ?_, fun A z hA hV i η' hEq => ?_⟩
  · rw [sum_quantVol_sub, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (h.hVolNonneg i)]
    exact mul_le_mul_of_nonneg_right (h.hBound i) (h.hVolNonneg i)
  · have hSum : ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i) = δmax * ∑ i, V i (η i) := by
      rw [sum_quantVol_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (h.hVolNonneg i).eq_or_lt with h0 | h0
      · rw [← h0]; ring
      · rw [hU i h0]
    refine ⟨hSum, fun hδ ⟨i, hi⟩ => ?_⟩
    rw [hSum]
    exact mul_pos hδ (Finset.sum_pos' (fun j _ => h.hVolNonneg j) ⟨i, Finset.mem_univ i, hi⟩)
  · have hδ : 0 < 1 + δ i := by
      have := (abs_le.mp (h.hBound i)).1
      linarith [h.hMaxLtOne]
    have hDepth : 0 ≤ η i - z i := by
      have := h.hVolNonneg i
      rw [hV] at this
      exact (mul_nonneg_iff_of_pos_left (hA i)).mp this
    have hLin : (1 + δ i) * (η' - z i) = η i - z i := by
      unfold quantVol at hEq
      rw [hV, hV] at hEq
      have : A i * ((1 + δ i) * (η' - z i)) = A i * (η i - z i) := by linarith
      exact mul_left_cancel₀ (hA i).ne' this
    have hShift : η' - η i = -(δ i / (1 + δ i) * (η i - z i)) := by
      have h1 : η' - η i = -(δ i * (η i - z i)) / (1 + δ i) := by
        rw [eq_div_iff hδ.ne']
        linarith
      rw [h1]
      ring
    rw [hShift, abs_neg, abs_mul, abs_div, abs_of_pos hδ, abs_of_nonneg hDepth]

/-- MC.4b Worked number: a `+1 %` volume bias at `10` units of depth in a flat-bottomed cell shifts
the equal-volume stage by exactly `10/101 ≈ 0.0990`, which is more than `9.9` times `0.01`. -/
theorem one_percent_table_shift_at_ten_feet (a z η' : ℝ) (ha : 0 < a)
    (h : (1 + 1 / 100) * (a * (η' - z)) = a * ((z + 10) - z)) :
    |η' - (z + 10)| = 10 / 101 ∧ 9.9 * 0.01 < |η' - (z + 10)| ∧ |η' - (z + 10)| < 0.1 := by
  have h1 : a * ((1 + 1 / 100) * (η' - z)) = a * 10 := by linarith
  have h2 := mul_left_cancel₀ ha.ne' h1
  have h3 : η' - (z + 10) = -(10 / 101) := by linarith
  rw [h3, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 101)]
  norm_num

/-- MC.4c For globally `a`-Lipschitz storage, `a > 0`, `δ > -1` and `V(η) ≥ 0`, any matched
stage has absolute shift at least `|δ| / (1 + δ)` times `V(η) / a`. -/
theorem table_stage_shift_lower_bound (V : ℝ → ℝ) (a δ η η' : ℝ)
    (h : StageShiftValid V a δ η η') :
    |δ| / (1 + δ) * (V η / a) ≤ |η' - η| := by
  have hδ : 0 < 1 + δ := by linarith [h.hDelta]
  have hDiff : V η' - V η = -(δ / (1 + δ) * V η) := by
    have hS := h.hSameVolume
    have h1 : V η' - V η = -(δ * V η) / (1 + δ) := by
      rw [eq_div_iff hδ.ne']
      linarith
    rw [h1]
    ring
  have hL := h.hLipschitz η' η
  rw [hDiff, abs_neg, abs_mul, abs_div, abs_of_pos hδ, abs_of_nonneg h.hVolNonneg] at hL
  rw [← mul_div_assoc, div_le_iff₀ h.hAreaPos]
  linarith

/-- MC.4d Assuming the perturbed-table residual passes the Euclidean test, the absolute defect
is at most `√N ε` on that table. For the same step on the reference table the bound increases
by `∑ |δ_i| |ΔV_i|`. Each multiplier is fixed across both stages. -/
theorem quantized_table_step_mass_bound [DecidableEq C] [Fintype F] (M : FaceMesh C F)
    (s : FvStep C F) (δ : C → ℝ) (ε : ℝ)
    (h : AcceptedL2 M (s.onPerturbedTable δ) ε) :
    |massDefect (s.onPerturbedTable δ)| ≤ Real.sqrt (Fintype.card C) * ε ∧
    |massDefect s| ≤ Real.sqrt (Fintype.card C) * ε +
      ∑ i, |δ i| * |s.vol i (s.etaNew i) - s.vol i (s.etaOld i)| := by
  have h1 : |massDefect (s.onPerturbedTable δ)| ≤ Real.sqrt (Fintype.card C) * ε :=
    (discrete_global_mass_conservation_bound M _ ε h).1
  have h2 : massDefect s = massDefect (s.onPerturbedTable δ) -
      ∑ i, δ i * (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) := by
    have h3 : ∑ i, (quantVol δ s.vol i (s.etaNew i) - quantVol δ s.vol i (s.etaOld i)) =
        ∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) +
          ∑ i, δ i * (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold quantVol; ring
    simp only [massDefect, FvStep.onPerturbedTable, h3]
    ring
  refine ⟨h1, ?_⟩
  rw [h2]
  refine (norm_sub_le (massDefect (s.onPerturbedTable δ)) _).trans (add_le_add h1 ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]

end FloodLeanMassConservationKrylov
