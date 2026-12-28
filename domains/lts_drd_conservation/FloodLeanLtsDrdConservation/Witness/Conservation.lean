module

import Mathlib.Algebra.BigOperators.Fin
public import FloodLeanLtsDrdConservation.Spec.Lts
public import FloodLeanLtsDrdConservation.Spec.Redistribution

/-! Concrete inputs to the six statement bundles. -/

@[expose] public section
noncomputable section

namespace FloodLeanLtsDrdConservation

/-- Two clocks, two flux blocks, a sign change and unequal first bookings. -/
theorem admissible_witness :
    ∃ (g : Mesh Bool Unit) (cell : Bool → ℕ) (face : Unit → ℕ)
        (top : ℕ) (dt : ℝ) (q : Unit → ℕ → ℝ),
      Admissible g cell face top ∧ 0 < dt ∧
      cell (g.left ()) < cell (g.right ()) ∧ face () < top ∧
      held (face ()) (q ()) 1 = 3 ∧ held (face ()) (q ()) 2 = -1 ∧
      pulse dt (cell (g.left ())) (face ()) (q ()) 0 = 3 / 2 ∧
      pulse dt (cell (g.right ())) (face ()) (q ()) 0 = 3 := by
  refine ⟨⟨fun _ => false, fun _ => true⟩, fun i => if i then 1 else 0,
    fun _ => 1, 2, 1 / 2, fun _ b => if b = 0 then 3 else -1, ?_⟩
  norm_num [Admissible, BoundedLevels, Bool.forall_bool, held, pulse, period]

/-- The chain 0 → 1 → 2 has face levels 0 and 1. The shared cell picks
the finer clock, while the isolated fourth cell retains its raw level. -/
theorem boundedLevels_witness :
    ∃ (raw : Fin 4 → ℕ) (top : ℕ) (g : Mesh (Fin 4) Bool),
      BoundedLevels raw top ∧
      g.right false = g.left true ∧ haloFace g raw false < haloFace g raw true ∧
      haloCell g raw (g.left true) < haloFace g raw true ∧
      haloCell g raw (g.left true) < haloCell g raw (g.right true) ∧
      haloFace g raw true = haloCell g raw (g.right true) ∧
      1 ≤ haloCell g raw 2 ∧ incident g 3 = ∅ ∧ haloCell g raw 3 = raw 3 ∧ raw 3 = top := by
  refine ⟨Fin.val, 3, ⟨fun f => if f then 1 else 0, fun f => if f then 2 else 1⟩, ?_⟩
  unfold BoundedLevels
  decide

/-- Asymmetric membership gives unequal overlaps and nonzero cross coupling. -/
theorem cover_witness :
    ∃ (S : Bool → ℝ) (M : Bool → Bool → Bool) (dV : Bool → ℝ),
      Cover S M ∧ S false ≠ S true ∧ overlap M false = 2 ∧ overlap M true = 1 ∧
      A S M false true = 1 / 7 ∧ dV false < 0 ∧ 0 < (∑ i, dV i) := by
  refine ⟨pair 1 3, fun i j => !i || j, pair (-1) 2, ?_⟩
  simp only [Cover, Bool.forall_bool, A, P, mergedStorage, overlap, Fintype.sum_bool]
  norm_num [pair]

/-- Two active pairs have different symmetric weights. At cell 1 both global
endpoints give 2, while the pairwise update gives 19/9. -/
theorem pairData_witness :
    ∃ (S : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → Bool) (s : Fin 3 → Fin 3 → ℝ)
        (U dV : Fin 3 → ℝ),
      PairData S M s ∧ s 0 1 = 1 / 3 ∧ s 1 2 = 2 / 3 ∧ s 0 1 ≠ s 1 2 ∧
      0 < exchange S M U 0 1 ∧ 0 < exchange S M U 1 2 ∧
      dV 0 < 0 ∧ 0 < dV 2 ∧ drd S M U dV 1 = 2 ∧
      srd S M (provisional S U dV) 1 = 2 ∧ pairBlend S M U dV s 1 = 19 / 9 := by
  refine ⟨fun _ => 1, fun _ _ => true, fun i k => ((i.val : ℝ) + k.val + 1) / 6,
    fun i => (i.val : ℝ) + 1, fun i => (i.val : ℝ) - 1, ⟨?_, ?_⟩, ?_⟩
  · simp [Cover]
  · intro i k
    change ((i.val : ℝ) + k.val + 1) / 6 = ((k.val : ℝ) + i.val + 1) / 6
    rw [add_comm (i.val : ℝ) (k.val : ℝ)]
  · simp only [pairBlend, exchange, drd, applyA, srd, provisional, mergedVolume,
      A, P, mergedStorage, overlap, Fin.sum_univ_three]
    norm_num

/-- The low cell belongs to both neighborhoods and the high cell to just one. -/
theorem atRest_witness :
    ∃ (S : Bool → ℝ) (M : Bool → Bool → Bool) (dV U : Bool → ℝ),
      AtRest S M dV ∧ M false true = true ∧ M true false = false ∧
      S false ≠ S true ∧ U false < U true := by
  refine ⟨pair 2 1, fun i j => !i || j, fun _ => 0, shoreStage, ?_⟩
  norm_num [AtRest, Cover, shoreStage, bed, pair, Bool.forall_bool]

/-- A negative sliver and a one-sided overlap give two distinct positive volumes. -/
theorem mergedNonneg_witness :
    ∃ (S : Bool → ℝ) (M : Bool → Bool → Bool) (uHat : Bool → ℝ),
      MergedNonneg S M uHat ∧ S false < S true ∧ uHat false < 0 ∧
      M true false = true ∧ M false true = false ∧
      mergedVolume S M uHat false = 1 / 4 ∧ mergedVolume S M uHat true = 3 / 2 := by
  refine ⟨pair (1 / 4) 1, fun i j => i || !j, pair (-5) 3, ?_⟩
  simp only [MergedNonneg, Cover, Bool.forall_bool, mergedVolume, P, overlap, Fintype.sum_bool]
  norm_num [pair]

end FloodLeanLtsDrdConservation
