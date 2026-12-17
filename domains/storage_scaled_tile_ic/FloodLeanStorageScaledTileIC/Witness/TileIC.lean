module

public import FloodLeanStorageScaledTileIC.Proof.Bound
public import FloodLeanStorageScaledTileIC.Proof.Counterexample

/-! Non-vacuity of the L1 hypotheses. The four-cell input actually drops an edge. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanStorageScaledTileIC

theorem Components_witness :
    ∃ A L B R : Mat (Fin 1), Components A L B R := by
  let M : Mat (Fin 1) := fun _ _ => 1
  have hc : Chol Fin.val M M := by
    refine ⟨fun _ => zero_lt_one, ?_, ?_⟩
    · intro i j h
      omega
    · simp [M]
  exact ⟨M, M, M, M, hc, hc⟩

theorem Drop_witness : ∃ A B : Mat (Fin 4), Drop A B :=
  ⟨_, _, chain_drop 1000000 1 (by norm_num) (by norm_num)⟩

theorem Storage_witness :
    ∃ (d : Fin 3 → ℝ) (T E : Mat (Fin 3)) (δ : ℝ), Storage d T E δ := by
  refine ⟨_, (fun _ _ => 0), _, _, fun _ _ => rfl, ?_,
    accepted (fun _ => 10) bridge (1 / 10) certificate.2.1⟩
  simp [energy]

theorem History_witness :
    ∃ (W : Set (Fin 2)) (u : Fin 4 → Fin 2 → ℝ), History W u := by
  refine ⟨{0}, fun _ i => if i = 0 then 1 else 0, ?_⟩
  intro j i hi
  exact ite_eq_right (show i ≠ 0 from hi)

end FloodLeanStorageScaledTileIC
