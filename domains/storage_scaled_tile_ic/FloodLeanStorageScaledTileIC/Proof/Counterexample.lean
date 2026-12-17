module

public import FloodLeanStorageScaledTileIC.Proof.Structure

/-! Proof plan — IC.4
Evaluate the constant and endpoint modes, then choose conductances from the tolerance.
Lemmas: chain_strict, chain_drop and chain_ratio (proved).
first_unjustified_step: PENDING-L2 comparison with a compiled solver. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanStorageScaledTileIC

lemma chain_strict (g t : ℝ) : Strict (chain g t false) := by
  intro i
  fin_cases i <;> norm_num [margin, chain, Fin.sum_univ_succ]
  linarith

set_option maxHeartbeats 600000 in
lemma chain_drop (g t : ℝ) (hg : 0 < g) (ht : 0 < t) :
    Drop (chain g t false) (chain g t true) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun i => (chain_strict g t i).le, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num at ne <;> norm_num [chain] <;> linarith
  · intro i
    fin_cases i <;> norm_num [chain] <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [chain] <;> linarith
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num at ne <;> norm_num [chain] <;> linarith

lemma chain_ratio (g t : ℝ) (hg : 0 < g) :
    rq (chain g t false) (chain g t true) ![1, 0, 0, 0] /
      rq (chain g t false) (chain g t true) (fun _ => 1) = 1 + t / 2 := by
  have a : energy (chain g t false) (fun _ => 1) = 4 := by
    norm_num [energy, chain, Fin.sum_univ_succ]
    ring
  have b : energy (chain g t true) (fun _ => 1) = 4 + 2 * t := by
    norm_num [energy, chain, Fin.sum_univ_succ]
    ring
  unfold rq
  rw [a, b]
  norm_num [energy, chain, Fin.sum_univ_succ]
  field_simp
  ring

/-- IC.4 No positive diagonal-relative threshold gives a uniform condition bound. -/
theorem diagonal_failure :
    ∀ ε K : ℝ, 0 < ε → ∃ g t : ℝ, 0 < t ∧ t < g ∧ K * t < g ∧
      let A := chain g t false
      let B := chain g t true
      Drop A B ∧ Strict A ∧ PD A ∧ PD B ∧
      (∀ i, ∑ j, |A i j - B i j| ≤ ε * A i i) ∧
      K < rq A B ![1, 0, 0, 0] / rq A B (fun _ => 1) := by
  intro ε K he
  let t := 2 * (|K| + 1)
  have ht : 0 < t := by unfold t; positivity
  let g := t + t ^ 2 + t / ε
  have hk : K < t := by unfold t; linarith [le_abs_self K]
  have hgt : t < g := by unfold g; linarith [sq_nonneg t, div_pos ht he]
  have contrast : K * t < g := by
    unfold g
    nlinarith only [ht, div_pos ht he, mul_lt_mul_of_pos_right hk ht]
  have hg := ht.trans hgt
  have hd := chain_drop g t hg ht
  have hs := chain_strict g t
  have ha := strict_pd _ hd.1 hs
  refine ⟨g, t, ht, hgt, contrast, hd, hs, ha, drop_pd _ _ hd ha, ?_, ?_⟩
  · have hbudget : t ≤ ε * g := by
      unfold g
      rw [mul_add, mul_div_cancel₀ _ he.ne']
      exact le_add_of_nonneg_left (by positivity)
    intro i
    fin_cases i <;> norm_num [chain, Fin.sum_univ_succ, abs_of_pos ht] <;>
      nlinarith only [hbudget, he, ht, mul_pos he ht]
  · rw [chain_ratio g t hg]
    unfold t
    linarith [le_abs_self K]

end FloodLeanStorageScaledTileIC
