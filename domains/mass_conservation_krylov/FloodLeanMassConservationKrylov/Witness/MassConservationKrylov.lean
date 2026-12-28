module

public import FloodLeanMassConservationKrylov.Proof.KrylovSpd
public import FloodLeanMassConservationKrylov.Proof.TableQuantization

/-! Non-vacuity witnesses for every hypothesis bundle in `domains/mass_conservation_krylov`, on a
two-cell mesh with one internal face, plus two negative controls:
- `untested_cell_defect_control`: a cellwise test that skips a cell can accept a step whose global
  defect is not small, so the untested-cell term in `MC.3b` is needed.
- `mixed_sign_quantization_cancels_control`: table errors of opposite sign can cancel, so nonzero cell
  errors alone cannot ensure a nonzero total error. -/

@[expose] public section

open Finset Matrix

namespace FloodLeanMassConservationKrylov

/-- Two cells joined by one face oriented from cell `0` to cell `1`. -/
def twoCellMesh : FaceMesh (Fin 2) (Fin 1) := ⟨fun _ => 0, fun _ => 1⟩

/-- Unit-area cells; unit volume moves through the face from cell `0` to cell `1`. -/
def twoCellStep : FvStep (Fin 2) (Fin 1) where
  vol := fun _ x => x
  dt := 1
  etaOld := ![2, 0]
  etaNew := ![1, 1]
  flux := fun _ => 1
  bdry := fun _ => 0
  src := fun _ => 0

theorem twoCellStep_residual (i : Fin 2) : nlResidual twoCellMesh twoCellStep i = 0 := by
  rw [nlResidual, netFlux_eq_sum]
  fin_cases i <;> simp [twoCellMesh, twoCellStep, FaceMesh.sgn]
  norm_num

/-- W.MC2a -/
theorem casulliStellingValid_witness :
    ∃ (α : ℝ) (d : Fin 2 → ℝ) (t : Fin 1 → ℝ), CasulliStellingValid α d t ∧ 0 < t 0 :=
  ⟨1, fun _ => 1, fun _ => 1, ⟨one_pos, fun _ => one_pos, fun _ => zero_le_one⟩, one_pos⟩

/-- W.MC2c Cell `1` has zero storage slope and is anchored through the wet face. -/
theorem anchoredStorageValid_witness :
    ∃ (M : FaceMesh (Fin 2) (Fin 1)) (α : ℝ) (d : Fin 2 → ℝ) (t : Fin 1 → ℝ),
      AnchoredStorageValid M α d t ∧ d 1 = 0 := by
  refine ⟨twoCellMesh, 1, ![1, 0], fun _ => 1, ⟨one_pos, ?_, fun _ => zero_le_one, ?_⟩, by simp⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    refine ⟨0, by simp, ?_⟩
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, one_pos, Or.inr ⟨rfl, rfl⟩⟩

/-- W.MC3a A step with a nonzero face flux and zero residual. -/
theorem acceptedL2_witness :
    ∃ (M : FaceMesh (Fin 2) (Fin 1)) (s : FvStep (Fin 2) (Fin 1)) (ε : ℝ),
      AcceptedL2 M s ε ∧ s.flux 0 ≠ 0 ∧ s.etaNew ≠ s.etaOld := by
  refine ⟨twoCellMesh, twoCellStep, 0, ⟨?_⟩, one_ne_zero, fun h => ?_⟩
  · simp [l2norm, twoCellStep_residual]
  · have := congrFun h 0
    norm_num [twoCellStep] at this

/-- W.MC3b -/
theorem acceptedCellwise_witness :
    ∃ (M : FaceMesh (Fin 2) (Fin 1)) (s : FvStep (Fin 2) (Fin 1)) (W : Finset (Fin 2))
      (a : Fin 2 → ℝ) (τ : ℝ), AcceptedCellwise M s W a τ ∧ W = univ ∧ 0 < τ := by
  refine ⟨twoCellMesh, twoCellStep, univ, fun _ => 1, 1 / 100, ⟨fun i _ => ?_⟩, rfl, by norm_num⟩
  rw [twoCellStep_residual]
  norm_num

/-- W.MC3c Uniform rain on both cells: volume grows every step and every residual is zero. -/
theorem acceptedRun_witness :
    ∃ (M : FaceMesh (Fin 2) (Fin 1)) (V : Fin 2 → ℝ → ℝ) (η : ℕ → Fin 2 → ℝ)
      (s : ℕ → FvStep (Fin 2) (Fin 1)) (ε : ℝ), AcceptedRun M V η s ε ∧ η 0 0 < η 1 0 := by
  refine ⟨twoCellMesh, fun _ x => x, fun n _ => n,
    fun n => ⟨fun _ x => x, 1, fun _ => n, fun _ => (n + 1 : ℕ), fun _ => 0, fun _ => 0,
      fun _ => 1⟩, 0, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun n => ?_⟩, by norm_num⟩
  simp [l2norm, nlResidual, netFlux_eq_sum]

/-- W.MC3d A nonzero correction that solves `A δ = -r` exactly for `A = [[2, -1], [-1, 2]]`. -/
theorem inexactLinearSolve_witness :
    ∃ (r δ : Fin 2 → ℝ) (ε : ℝ),
      InexactLinearSolve (twoCellMesh.casulliStelling 1 (fun _ => 1) (fun _ => 1)) r δ ε ∧
        δ ≠ 0 := by
  refine ⟨![-2, 1], ![1, 0], 0, ⟨?_⟩, fun h => ?_⟩
  · have h : ∀ i, (twoCellMesh.casulliStelling 1 (fun _ => 1) (fun _ => 1) *ᵥ ![1, 0]) i +
        (![-2, 1] : Fin 2 → ℝ) i = 0 := by
      intro i
      rw [casulliStelling_mulVec_apply, netFlux_eq_sum]
      fin_cases i <;> simp [twoCellMesh, FaceMesh.sgn]
      norm_num
    simp [l2norm, h]
  · simpa using congrFun h 0

/-- W.MC4a -/
theorem quantizedTableValid_witness :
    ∃ (V : Fin 2 → ℝ → ℝ) (η δ : Fin 2 → ℝ) (δmax : ℝ),
      QuantizedTableValid V η δ δmax ∧ 0 < δmax ∧ 0 < V 0 (η 0) := by
  refine ⟨fun _ x => x, fun _ => 10, fun _ => 1 / 100, 1 / 100,
    ⟨by norm_num, fun _ => ?_, fun _ => by norm_num⟩, by norm_num, by norm_num⟩
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]

/-- W.MC4c -/
theorem stageShiftValid_witness :
    ∃ (V : ℝ → ℝ) (a δ η η' : ℝ), StageShiftValid V a δ η η' ∧ η' ≠ η :=
  ⟨fun x => x, 1, 1 / 100, 10, 1000 / 101,
    ⟨one_pos, fun x y => by simp, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Negative control for `MC.3b`: only cell `0` is tested, with zero tolerance, and the step is
accepted although one unit of volume appears in cell `1`. -/
theorem untested_cell_defect_control :
    ∃ (M : FaceMesh (Fin 2) (Fin 1)) (s : FvStep (Fin 2) (Fin 1)),
      AcceptedCellwise M s {0} (fun _ => 1) 0 ∧ massDefect s = 1 := by
  refine ⟨twoCellMesh, ⟨fun _ x => x, 1, fun _ => 0, ![0, 1], fun _ => 0, fun _ => 0, fun _ => 0⟩,
    ⟨fun i hi => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    simp [nlResidual, netFlux_eq_sum]
  · simp [massDefect, Fin.sum_univ_two]

/-- Negative control for `MC.4a`: `+1 %` in one cell and `-1 %` in another cancel exactly. -/
theorem mixed_sign_quantization_cancels_control :
    ∃ (V : Fin 2 → ℝ → ℝ) (η δ : Fin 2 → ℝ) (δmax : ℝ),
      QuantizedTableValid V η δ δmax ∧ (∀ i, δ i ≠ 0) ∧ (∀ i, 0 < V i (η i)) ∧
        ∑ i, quantVol δ V i (η i) - ∑ i, V i (η i) = 0 := by
  refine ⟨fun _ x => x, fun _ => 10, ![1 / 100, -(1 / 100)], 1 / 100,
    ⟨by norm_num, fun i => ?_, fun _ => by norm_num⟩, fun i => ?_, fun _ => by norm_num, ?_⟩
  · fin_cases i <;> simp [abs_of_pos]
  · fin_cases i <;> simp
  · rw [sum_quantVol_sub]
    simp [Fin.sum_univ_two]

/-! Additional checks of the *instantiated* hypotheses. The generic witnesses above
leave the right-hand side, preconditioner or perturbed table unspecified. -/

-- MC.2e accepts the identity. MC.4b has an actual equal-volume stage.
example : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ) := isUnit_one
example : ∃ a z y : ℝ, 0 < a ∧ (1 + 1 / 100) * (a * (y - z)) = a * ((z + 10) - z) :=
  ⟨1, 0, 1000 / 101, one_pos, by norm_num⟩

-- MC.3d with an exact inner solve but a unit storage remainder.
-- At stage zero, R = (-2, 1). The correction (1, 0) solves Aδ = -R.
example :
    let step := frozenStep twoCellMesh (fun _ x => x + x ^ 2) 1 0
      (fun _ => 1) 0 0 0 ![2, -1]
    InexactLinearSolve (twoCellMesh.casulliStelling 1 (fun _ => 1) (fun _ => 1))
      (nlResidual twoCellMesh (step 0)) ![1, 0] 0 ∧
    massDefect (step ![1, 0]) = 1 := by
  dsimp only
  constructor
  · constructor
    have hz : ∀ i : Fin 2,
        (twoCellMesh.casulliStelling 1 (fun _ => 1) (fun _ => 1) *ᵥ ![1, 0]) i +
        nlResidual twoCellMesh (frozenStep twoCellMesh (fun _ x => x + x ^ 2) 1 0
          (fun _ => 1) 0 0 0 ![2, -1] 0) i = 0 := by
      intro i
      rw [casulliStelling_mulVec_apply, nlResidual, netFlux_eq_sum, netFlux_eq_sum]
      fin_cases i <;> norm_num [twoCellMesh, FaceMesh.sgn, frozenStep]
    simp [l2norm, hz]
  · norm_num [massDefect, frozenStep, Fin.sum_univ_two]

-- MC.4d with a nonzero perturbation. The reference-table defect attains the extra term.
example :
    let s : FvStep (Fin 2) (Fin 1) := ⟨fun _ x => x, 1, 0, ![1, 0], 0, 0, ![101 / 100, 0]⟩
    AcceptedL2 twoCellMesh (s.onPerturbedTable (fun _ => 1 / 100)) 0 ∧
    massDefect s = -(1 / 100) := by
  dsimp only
  constructor
  · constructor
    norm_num [l2norm, nlResidual, netFlux_eq_sum, FvStep.onPerturbedTable, quantVol,
      Fin.sum_univ_two]
  · norm_num [massDefect, Fin.sum_univ_two]

end FloodLeanMassConservationKrylov
