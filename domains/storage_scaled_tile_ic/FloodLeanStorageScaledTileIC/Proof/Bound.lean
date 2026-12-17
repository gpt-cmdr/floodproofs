module

public import FloodLeanStorageScaledTileIC.Proof.Structure

/-! Proof plan — IC.3 and IC.6
Bound the perturbation by a diagonal form and compare nonzero quotients.
Lemmas: perturb_energy, spread, accepted (proved).
first_unjustified_step: PENDING-L2 comparison with a compiled solver. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanStorageScaledTileIC

variable {ι : Type} [Fintype ι]

lemma perturb_energy (d : ι → ℝ) (E : Mat ι) (δ : ℝ) (h : Budget d E δ) (x : ι → ℝ) :
    |energy E x| ≤ δ * ∑ i, d i * x i ^ 2 := by
  let W : Mat ι := fun i j => |E i j|
  have hw : Sym W := fun i j => congrArg abs (h.2.2.1 i j)
  have hp : 2 * |energy E x| ≤ ∑ i, ∑ j, W i j * (x i ^ 2 + x j ^ 2) := by
    unfold energy
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    dsimp [W]
    rw [abs_mul, abs_mul]
    have hs := sq_nonneg (|x i| - |x j|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    nlinarith only [mul_nonneg (abs_nonneg (E i j)) hs]
  rw [pair_sum W hw] at hp
  refine (le_of_mul_le_mul_left hp (by norm_num : (0 : ℝ) < 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2.2.2 i).2 (sq_nonneg _)

lemma spread (A B : Mat ι) (δ : ℝ) (hd : δ < 1) (pa : PD A)
    (sandwich : ∀ x, (1 - δ) * energy A x ≤ energy B x ∧
      energy B x ≤ (1 + δ) * energy A x) : Spectral A B δ := by
  have lo : 0 < 1 - δ := sub_pos.mpr hd
  have pb : PD B := fun x hx => (mul_pos lo (pa x hx)).trans_le (sandwich x).1
  refine ⟨pa, pb, sandwich, ?_⟩
  intro x y hx hy
  have py := pa y hy
  have bx := pb x hx
  have by' := pb y hy
  unfold rq
  rw [div_div_div_eq, div_le_div_iff₀ (mul_pos bx py) lo]
  calc
    _ = (1 - δ) * energy A x * energy B y := by ring
    _ ≤ energy B x * ((1 + δ) * energy A y) :=
      mul_le_mul (sandwich x).1 (sandwich y).2 by'.le bx.le
    _ = _ := by ring

/-- IC.3 A storage-relative perturbation controls the complete Rayleigh spread. -/
theorem storage_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T E : Mat ι) (δ : ℝ) (h : Storage d T E δ) :
    Spectral (system d T) (perturbed (system d T) E) δ ∧
    (δ = 1 / 10 → (1 + δ) / (1 - δ) = 11 / 9) := by
  obtain ⟨_, psd, bud⟩ := h
  have split (x : ι → ℝ) : energy (system d T) x =
      (∑ i, d i * x i ^ 2) + energy T x := by
    simp [energy, system, add_mul, sum_add_distrib, ite_mul, sq, mul_assoc]
  have pa : PD (system d T) := by
    intro x hx
    rw [split]
    exact add_pos_of_pos_of_nonneg (positive_mass d x (fun i => (bud.2.2.2 i).1) hx) (psd x)
  refine ⟨spread _ _ δ bud.2.1 pa ?_, by rintro rfl; norm_num⟩
  intro x
  have he : energy (perturbed (system d T) E) x = energy (system d T) x - energy E x := by
    simp only [energy, perturbed, sub_mul, sum_sub_distrib]
  have hb := abs_le.mp (perturb_energy d E δ bud x)
  rw [he, split]
  constructor <;> nlinarith only [hb.1, hb.2, mul_nonneg bud.1 (psd x)]

lemma accepted {n : ℕ} (d : Fin n → ℚ) (E : Fin n → Fin n → ℚ) (δ : ℚ)
    (h : check d E δ = true) : Budget (fun i => d i) (liftMat E) δ := by
  unfold check at h
  obtain ⟨h0, h1, hs, hd⟩ := of_decide_eq_true h
  refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, ?_, ?_⟩
  · intro i j
    simp only [liftMat, hs i j]
  · intro i
    dsimp only
    obtain ⟨hp, hr⟩ := hd i
    refine ⟨by exact_mod_cast hp, ?_⟩
    unfold liftMat
    exact_mod_cast hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- IC.6 Soundness for any accepted rational certificate and a three-cell cascade. -/
theorem certificate :
    (∀ {n : ℕ} (d : Fin n → ℚ) (E : Fin n → Fin n → ℚ) (δ : ℚ),
      check d E δ = true → ∀ T : Mat (Fin n), Sym T → (∀ x, 0 ≤ energy T x) →
      let A := system (fun i => (d i : ℝ)) T
      Spectral A (perturbed A (liftMat E)) δ) ∧
    check (fun _ => 10) bridge (1 / 10) = true ∧
    check (fun _ => 10) bridge (1 / 11) = false ∧
    let A := system (fun _ => 10) (liftMat cascade)
    Spectral A (perturbed A (liftMat bridge)) (1 / 10) := by
  have sound {n : ℕ} (d : Fin n → ℚ) (E : Fin n → Fin n → ℚ) (δ : ℚ)
      (hc : check d E δ = true) (T : Mat (Fin n)) (hs : Sym T)
      (hp : ∀ x, 0 ≤ energy T x) :=
    (storage_bound _ T _ _ ⟨hs, hp, accepted d E δ hc⟩).1
  have yes : check (fun _ => 10) bridge (1 / 10) = true := by decide +kernel
  refine ⟨@sound, yes, by decide +kernel, ?_⟩
  have hs : Sym (liftMat cascade) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hp : ∀ x, 0 ≤ energy (liftMat cascade) x := by
    intro x
    have form : energy (liftMat cascade) x =
        1000000 * (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
      norm_num [energy, liftMat, cascade, Fin.sum_univ_succ]
      ring
    rw [form]
    positivity
  simpa using sound _ _ _ yes _ hs hp

end FloodLeanStorageScaledTileIC
