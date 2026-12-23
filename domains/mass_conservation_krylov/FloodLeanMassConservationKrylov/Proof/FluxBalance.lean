module

public import FloodLeanMassConservationKrylov.Spec.MassConservationKrylov

/-!
Proof plan — `MC.1` and `MC.3` (flux telescoping and global mass balance)
Strategy: rewrite the incident-face sum as a sum over all faces (`netFlux_eq_sum`), swap the finite
sums, and use `∑ i, s_{i,f} = 1 - 1 = 0`. The global defect is then exactly `∑ i, r_i`, and
Cauchy–Schwarz gives `√N ‖r‖₂`. The Newton-step bound adds the storage linearization remainder.
Lemmas: netFlux_eq_sum, sum_sgn, massDefect_eq_sum_residual, abs_sum_le_sqrt_card_mul_l2norm,
casulliStelling_mulVec_apply (all proved).
Paired L2 probes: PENDING-L2 (see the `Spec/` Abstraction & Placeholder Ledger).
first_unjustified_step: that a real solver uses ONE flux value per face and that its returned stage
satisfies the acceptance hypothesis (both are hypotheses of the model, not proved here).
-/

@[expose] public section

open Finset Matrix

namespace FloodLeanMassConservationKrylov

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]

omit [Fintype C] in
/-- The incident-face sum equals the sum over all internal faces: other faces have sign zero. -/
theorem netFlux_eq_sum (M : FaceMesh C F) (Q : F → ℝ) (i : C) :
    M.netFlux Q i = ∑ f, M.sgn i f * Q f := by
  unfold FaceMesh.netFlux FaceMesh.facesOf
  refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
  have h : ¬(M.left f = i ∨ M.right f = i) := by simpa using hf
  rw [not_or] at h
  simp [FaceMesh.sgn, h.1, h.2]

omit [Fintype F] in
/-- Every face leaves one cell and enters one cell, so its signs sum to zero. -/
theorem sum_sgn (M : FaceMesh C F) (f : F) : ∑ i, M.sgn i f = 0 := by
  simp [FaceMesh.sgn, Finset.sum_sub_distrib]

/-! ### `MC.1` — Telescoping -/

/-- MC.1a For ANY internal face flux vector `Q`, however it was computed, the net internal face
fluxes sum to zero over the domain. No hypothesis on `Q`, the stages, or the solver. -/
theorem fv_internal_flux_telescoping (M : FaceMesh C F) (Q : F → ℝ) :
    ∑ i, ∑ f ∈ M.facesOf i, M.sgn i f * Q f = 0 := by
  have h : ∀ i, ∑ f ∈ M.facesOf i, M.sgn i f * Q f = ∑ f, M.sgn i f * Q f :=
    fun i => netFlux_eq_sum M Q i
  simp only [h]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, sum_sgn]

omit [Fintype C] in
/-- MC.1b Local conservation: over any finite set `S` of cells, the summed net flux equals the flux through
the faces that cross the boundary of `S`; faces with both cells inside `S` cancel. -/
theorem fv_subdomain_flux_balance (M : FaceMesh C F) (Q : F → ℝ) (S : Finset C) :
    ∑ i ∈ S, M.netFlux Q i =
      ∑ f, ((if M.left f ∈ S then 1 else 0) - (if M.right f ∈ S then 1 else 0)) * Q f := by
  simp only [netFlux_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_mul]
  simp [FaceMesh.sgn, Finset.sum_sub_distrib]

theorem sum_netFlux (M : FaceMesh C F) (Q : F → ℝ) : ∑ i, M.netFlux Q i = 0 :=
  fv_internal_flux_telescoping M Q

/-! ### `MC.3` — Global volume balance -/

/-- The global volume defect is exactly the sum of the cell residuals. -/
theorem massDefect_eq_sum_residual (M : FaceMesh C F) (s : FvStep C F) :
    massDefect s = ∑ i, nlResidual M s i := by
  have h := sum_netFlux M s.flux
  simp only [massDefect, nlResidual, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h]
  ring

omit [DecidableEq C] in
/-- Cauchy–Schwarz against the constant vector: `|∑ r_i| ≤ √N ‖r‖₂`. -/
theorem abs_sum_le_sqrt_card_mul_l2norm (r : C → ℝ) :
    |∑ i, r i| ≤ Real.sqrt (Fintype.card C) * l2norm r := by
  unfold l2norm
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.abs_le_sqrt
  simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset C)) (f := r)

omit [DecidableEq C] in
/-- `l2norm` is Mathlib's Euclidean norm. -/
theorem l2norm_eq_euclideanNorm (r : C → ℝ) : l2norm r = ‖WithLp.toLp 2 r‖ := by
  simp [l2norm, EuclideanSpace.norm_eq]

/-- MC.3a For any step accepted with `‖r(η^{n+1})‖₂ ≤ ε`, the global volume balance holds up to
`√N ε`. Zero residual implies zero defect. The face fluxes and the new stage are arbitrary,
so the bound does not depend on which linear solver produced them. -/
theorem discrete_global_mass_conservation_bound (M : FaceMesh C F) (s : FvStep C F) (ε : ℝ)
    (h : AcceptedL2 M s ε) :
    |∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) + s.dt * ∑ i, s.bdry i
        - s.dt * ∑ i, s.src i| ≤ Real.sqrt (Fintype.card C) * ε ∧
    ((∀ i, nlResidual M s i = 0) →
      ∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) + s.dt * ∑ i, s.bdry i
        - s.dt * ∑ i, s.src i = 0) := by
  have hSum := massDefect_eq_sum_residual M s
  unfold massDefect at hSum
  rw [hSum]
  refine ⟨(abs_sum_le_sqrt_card_mul_l2norm _).trans
    (mul_le_mul_of_nonneg_left h.hResidual (Real.sqrt_nonneg _)), fun h0 => ?_⟩
  simp [h0]

/-- MC.3b Testing `W` bounds the absolute defect by `τ ∑_W a_i` plus the sum of absolute
volume residuals outside `W`. -/
theorem cellwise_tolerance_mass_bound (M : FaceMesh C F) (s : FvStep C F) (W : Finset C)
    (a : C → ℝ) (τ : ℝ) (h : AcceptedCellwise M s W a τ) :
    |massDefect s| ≤ τ * ∑ i ∈ W, a i + ∑ i ∈ Wᶜ, |nlResidual M s i| := by
  rw [massDefect_eq_sum_residual M s]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_sum_compl W, Finset.mul_sum]
  gcongr with i hi
  exact h.hResidual i hi

/-- MC.3c Over the first `K` steps of an `AcceptedRun` the accumulated volume defect is at most `K √N ε`: residual errors
add at most linearly with the number of steps. -/
theorem multi_step_mass_drift_bound (M : FaceMesh C F) (V : C → ℝ → ℝ) (η : ℕ → C → ℝ)
    (s : ℕ → FvStep C F) (ε : ℝ) (h : AcceptedRun M V η s ε) (K : ℕ) :
    |∑ i, (V i (η K i) - V i (η 0 i)) +
        ∑ n ∈ range K, (s n).dt * (∑ i, (s n).bdry i - ∑ i, (s n).src i)| ≤
      K * (Real.sqrt (Fintype.card C) * ε) := by
  have hTel : ∑ i, (V i (η K i) - V i (η 0 i)) =
      ∑ n ∈ range K, ∑ i, (V i (η (n + 1) i) - V i (η n i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_range_sub (fun n => V i (η n i)) K).symm
  have hStep : ∀ n, |massDefect (s n)| ≤ Real.sqrt (Fintype.card C) * ε := fun n =>
    (discrete_global_mass_conservation_bound M (s n) ε ⟨h.hAccepted n⟩).1
  have hEq : ∑ i, (V i (η K i) - V i (η 0 i)) +
        ∑ n ∈ range K, (s n).dt * (∑ i, (s n).bdry i - ∑ i, (s n).src i) =
      ∑ n ∈ range K, massDefect (s n) := by
    rw [hTel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [massDefect, h.hVol, h.hOld, h.hNew]
    ring
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ => hStep n).trans ?_
  simp

/-! ### `MC.3` — From the inner linear residual to the volume balance -/

omit [Fintype F] in
theorem incidence_mulVec (M : FaceMesh C F) (x : C → ℝ) (f : F) :
    (M.incidence *ᵥ x) f = x (M.left f) - x (M.right f) := by
  simp [FaceMesh.incidence, FaceMesh.sgn, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib]

/-- Row `i` of `A x`: storage term plus `α` times the net flux of `t_f (x_L - x_R)`. -/
theorem casulliStelling_mulVec_apply [DecidableEq F] (M : FaceMesh C F) (α : ℝ) (d : C → ℝ)
    (t : F → ℝ) (x : C → ℝ) (i : C) :
    (M.casulliStelling α d t *ᵥ x) i =
      d i * x i + α * M.netFlux (fun f => t f * (x (M.left f) - x (M.right f))) i := by
  unfold FaceMesh.casulliStelling
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    netFlux_eq_sum]
  have key : (M.incidenceᵀ *ᵥ (Matrix.diagonal t *ᵥ (M.incidence *ᵥ x))) i =
      ∑ f, M.sgn i f * (t f * (x (M.left f) - x (M.right f))) := by
    have h : ∀ f, (Matrix.diagonal t *ᵥ (M.incidence *ᵥ x)) f =
        t f * (x (M.left f) - x (M.right f)) := fun f => by
      rw [Matrix.mulVec_diagonal, incidence_mulVec]
    change ∑ f, M.incidenceᵀ i f * (Matrix.diagonal t *ᵥ (M.incidence *ᵥ x)) f = _
    simp only [h]
    rfl
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, key]

/-- MC.3d One correction with frozen face and boundary coefficients. Let `r₀` be the residual at stage `η` and let `δ` satisfy
`‖A δ + r₀‖₂ ≤ εLin`, with `A` the Casulli–Stelling matrix with storage slopes `d` and
stage-boundary coefficients `p` (diagonal contribution `d + dt * p`). Then:
1. the LINEARIZED volume balance closes to `√N εLin`;
2. the new nonlinear residual is the linear residual plus the storage linearization remainder;
3. the NONLINEAR global volume defect at `η + δ` is at most `√N εLin + ∑ |remainder_i|`;
4. if storage is affine with slope `d_i` between `η_i` and `η_i + δ_i`, the remainder vanishes and
   the defect is at most `√N εLin`. -/
theorem linearized_step_mass_conservation_bound [DecidableEq F] (M : FaceMesh C F)
    (V : C → ℝ → ℝ) (dt : ℝ) (etaOld : C → ℝ) (t q0 : F → ℝ) (g p S d η δ : C → ℝ) (εLin : ℝ)
    (h : InexactLinearSolve (M.casulliStelling dt (fun i => d i + dt * p i) t)
      (nlResidual M (frozenStep M V dt etaOld t q0 g p S η)) δ εLin) :
    |∑ i, (d i + dt * p i) * δ i + ∑ i, nlResidual M (frozenStep M V dt etaOld t q0 g p S η) i| ≤
      Real.sqrt (Fintype.card C) * εLin ∧
    (∀ i, nlResidual M (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j)) i =
      ((M.casulliStelling dt (fun i => d i + dt * p i) t *ᵥ δ) i +
        nlResidual M (frozenStep M V dt etaOld t q0 g p S η) i) +
      (V i (η i + δ i) - V i (η i) - d i * δ i)) ∧
    |massDefect (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j))| ≤
      Real.sqrt (Fintype.card C) * εLin + ∑ i, |V i (η i + δ i) - V i (η i) - d i * δ i| ∧
    ((∀ i, V i (η i + δ i) = V i (η i) + d i * δ i) →
      |massDefect (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j))| ≤
        Real.sqrt (Fintype.card C) * εLin) := by
  set r₀ := nlResidual M (frozenStep M V dt etaOld t q0 g p S η) with hr₀
  set A := M.casulliStelling dt (fun i => d i + dt * p i) t with hA
  have hLin : |∑ i, ((A *ᵥ δ) i + r₀ i)| ≤ Real.sqrt (Fintype.card C) * εLin :=
    (abs_sum_le_sqrt_card_mul_l2norm _).trans
      (mul_le_mul_of_nonneg_left h.hLinResidual (Real.sqrt_nonneg _))
  have hRow : ∀ i, nlResidual M (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j)) i =
      ((A *ᵥ δ) i + r₀ i) + (V i (η i + δ i) - V i (η i) - d i * δ i) := by
    intro i
    have hNet : M.netFlux (fun f => q0 f + t f *
          ((η (M.left f) + δ (M.left f)) - (η (M.right f) + δ (M.right f)))) i =
        M.netFlux (fun f => q0 f + t f * (η (M.left f) - η (M.right f))) i +
        M.netFlux (fun f => t f * (δ (M.left f) - δ (M.right f))) i := by
      simp only [FaceMesh.netFlux, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hA, casulliStelling_mulVec_apply, hr₀]
    simp only [nlResidual, frozenStep, hNet]
    ring
  have hDefect : massDefect (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j)) =
      ∑ i, ((A *ᵥ δ) i + r₀ i) + ∑ i, (V i (η i + δ i) - V i (η i) - d i * δ i) := by
    rw [massDefect_eq_sum_residual M, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hRow i
  have hBound : |massDefect (frozenStep M V dt etaOld t q0 g p S (fun j => η j + δ j))| ≤
      Real.sqrt (Fintype.card C) * εLin + ∑ i, |V i (η i + δ i) - V i (η i) - d i * δ i| := by
    rw [hDefect]
    exact (abs_add_le _ _).trans (add_le_add hLin (Finset.abs_sum_le_sum_abs _ _))
  refine ⟨?_, hRow, hBound, fun hAff => ?_⟩
  · have hSum : ∑ i, ((A *ᵥ δ) i + r₀ i) = ∑ i, (d i + dt * p i) * δ i + ∑ i, r₀ i := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp only [hA, casulliStelling_mulVec_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_netFlux, mul_zero, add_zero]
    rwa [hSum] at hLin
  · have hZero : ∀ i, V i (η i + δ i) - V i (η i) - d i * δ i = 0 := fun i => by
      rw [hAff i]; ring
    simpa [hZero] using hBound

end FloodLeanMassConservationKrylov
