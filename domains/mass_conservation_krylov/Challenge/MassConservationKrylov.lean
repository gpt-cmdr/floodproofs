module

public import FloodLeanMassConservationKrylov.Spec.MassConservationKrylov

/-! Frozen challenge statements for `MassConservationKrylov` (`MC.1`–`MC.4`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset Matrix

namespace FloodLeanMassConservationKrylov

/-! ### `MC.1`, `MC.3` — flux telescoping and global volume balance -/

section FluxBalance

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]

/-- MC.1a For ANY internal face flux vector `Q`, however it was computed, the net internal face
fluxes sum to zero over the domain. No hypothesis on `Q`, the stages, or the solver. -/
theorem fv_internal_flux_telescoping (M : FaceMesh C F) (Q : F → ℝ) :
    ∑ i, ∑ f ∈ M.facesOf i, M.sgn i f * Q f = 0 := sorry

omit [Fintype C] in
/-- MC.1b Local conservation: over any finite set `S` of cells, the summed net flux equals the flux through
the faces that cross the boundary of `S`; faces with both cells inside `S` cancel. -/
theorem fv_subdomain_flux_balance (M : FaceMesh C F) (Q : F → ℝ) (S : Finset C) :
    ∑ i ∈ S, M.netFlux Q i =
      ∑ f, ((if M.left f ∈ S then 1 else 0) - (if M.right f ∈ S then 1 else 0)) * Q f := sorry

/-- MC.3a For any step accepted with `‖r(η^{n+1})‖₂ ≤ ε`, the global volume balance holds up to
`√N ε`. Zero residual implies zero defect. The face fluxes and the new stage are arbitrary,
so the bound does not depend on which linear solver produced them. -/
theorem discrete_global_mass_conservation_bound (M : FaceMesh C F) (s : FvStep C F) (ε : ℝ)
    (h : AcceptedL2 M s ε) :
    |∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) + s.dt * ∑ i, s.bdry i
        - s.dt * ∑ i, s.src i| ≤ Real.sqrt (Fintype.card C) * ε ∧
    ((∀ i, nlResidual M s i = 0) →
      ∑ i, (s.vol i (s.etaNew i) - s.vol i (s.etaOld i)) + s.dt * ∑ i, s.bdry i
        - s.dt * ∑ i, s.src i = 0) := sorry

/-- MC.3b Testing `W` bounds the absolute defect by `τ ∑_W a_i` plus the sum of absolute
volume residuals outside `W`. -/
theorem cellwise_tolerance_mass_bound (M : FaceMesh C F) (s : FvStep C F) (W : Finset C)
    (a : C → ℝ) (τ : ℝ) (h : AcceptedCellwise M s W a τ) :
    |massDefect s| ≤ τ * ∑ i ∈ W, a i + ∑ i ∈ Wᶜ, |nlResidual M s i| := sorry

/-- MC.3c Over the first `K` steps of an `AcceptedRun` the accumulated volume defect is at most `K √N ε`: residual errors
add at most linearly with the number of steps. -/
theorem multi_step_mass_drift_bound (M : FaceMesh C F) (V : C → ℝ → ℝ) (η : ℕ → C → ℝ)
    (s : ℕ → FvStep C F) (ε : ℝ) (h : AcceptedRun M V η s ε) (K : ℕ) :
    |∑ i, (V i (η K i) - V i (η 0 i)) +
        ∑ n ∈ range K, (s n).dt * (∑ i, (s n).bdry i - ∑ i, (s n).src i)| ≤
      K * (Real.sqrt (Fintype.card C) * ε) := sorry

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
        Real.sqrt (Fintype.card C) * εLin) := sorry

end FluxBalance

/-! ### `MC.2` — SPD, Hilbert space, Krylov subspaces -/

section KrylovSpd

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

/-- MC.2a For nonempty cells with positive storage slopes, `α > 0`, and nonnegative transmissivities, the
frozen-coefficient matrix `A = diag d + α Bᵀ diag(t) B` is symmetric, coercive with constant
`min_i d_i > 0`, and positive definite; `(x, y)_A = xᵀ A y` makes `ℝ^N` a Hilbert space. This is a
statement about the finite linear system inside one step, not about any PDE. -/
theorem casulli_stelling_linearization_spd_hilbert [Nonempty C] (M : FaceMesh C F) (α : ℝ)
    (d : C → ℝ) (t : F → ℝ) (h : CasulliStellingValid α d t) :
    (M.casulliStelling α d t)ᵀ = M.casulliStelling α d t ∧
    0 < univ.inf' univ_nonempty d ∧
    (∀ x : C → ℝ, univ.inf' univ_nonempty d * ∑ i, x i ^ 2 ≤
      x ⬝ᵥ M.casulliStelling α d t *ᵥ x) ∧
    (∀ x : C → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.casulliStelling α d t *ᵥ x) ∧
    (M.casulliStelling α d t).PosDef ∧
    InducesHilbertSpace (M.casulliStelling α d t) := sorry

/-- MC.2b Krylov subspaces of the linearized step. `K_m(A, r)` is a linear subspace of `ℝ^N` of
dimension at most `m`, nested, and mapped by `A` into `K_{m+1}`. The linear step has exactly one
solution `x`, `x ∈ K_N(A, r)`, and for every `m` there is exactly one element of `K_m(A, r)` with
smallest energy error. (That exact-arithmetic conjugate gradients from a zero start computes this
element is classical and is not proved here.) -/
theorem casulli_stelling_krylov_subspace_valid (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (r : C → ℝ) (h : CasulliStellingValid α d t) :
    (∀ m, Module.finrank ℝ (krylov (M.casulliStelling α d t) r m) ≤ m) ∧
    (∀ m, krylov (M.casulliStelling α d t) r m ≤ krylov (M.casulliStelling α d t) r (m + 1)) ∧
    (∀ m, ∀ x ∈ krylov (M.casulliStelling α d t) r m,
      M.casulliStelling α d t *ᵥ x ∈ krylov (M.casulliStelling α d t) r (m + 1)) ∧
    ∃ x : C → ℝ, M.casulliStelling α d t *ᵥ x = r ∧
      (∀ y : C → ℝ, M.casulliStelling α d t *ᵥ y = r → y = x) ∧
      x ∈ krylov (M.casulliStelling α d t) r (Fintype.card C) ∧
      ∀ m, ∃! y, y ∈ krylov (M.casulliStelling α d t) r m ∧
        ∀ z ∈ krylov (M.casulliStelling α d t) r m,
          energy (M.casulliStelling α d t) (y - x) ≤ energy (M.casulliStelling α d t) (z - x) := sorry

/-- MC.2e Preconditioned Krylov subspaces. Given `CasulliStellingValid` and one fixed
invertible matrix `P`, the solution of `A x = r` lies in `K_N(P A, P r)`, and every
`K_m(P A, P r)` holds exactly one element with smallest `A`-energy error. The subspace may change. No iterative
algorithm or varying preconditioner is modeled. -/
theorem casulli_stelling_preconditioned_krylov_valid (M : FaceMesh C F) (α : ℝ) (d : C → ℝ)
    (t : F → ℝ) (P : Matrix C C ℝ) (r : C → ℝ) (h : CasulliStellingValid α d t) (hP : IsUnit P) :
    ∃ x : C → ℝ, M.casulliStelling α d t *ᵥ x = r ∧
      x ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) (Fintype.card C) ∧
      ∀ m, ∃! y, y ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) m ∧
        ∀ z ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) m,
          energy (M.casulliStelling α d t) (y - x) ≤
            energy (M.casulliStelling α d t) (z - x) := sorry

/-- MC.2c For positive α and nonnegative storage slopes and transmissivities, `A` is positive
definite and induces a Hilbert space if each cell reaches positive storage through zero or more
faces of positive transmissivity. -/
theorem casulli_stelling_anchored_spd (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (h : AnchoredStorageValid M α d t) :
    (M.casulliStelling α d t).PosDef ∧ InducesHilbertSpace (M.casulliStelling α d t) := sorry

/-- MC.2d On a nonempty cell set with zero storage everywhere, the matrix fails positive
definiteness for any α and any transmissivities. -/
theorem zero_storage_not_posDef [Nonempty C] (M : FaceMesh C F) (α : ℝ) (t : F → ℝ) :
    ¬ (M.casulliStelling α (fun _ => 0) t).PosDef := sorry

end KrylovSpd

/-! ### `MC.4` — volume-table perturbation -/

section TableQuantization

variable {C F : Type*} [Fintype C]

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
        |η' - η i| = |δ i| / (1 + δ i) * (η i - z i)) := sorry

/-- MC.4b Worked number: a `+1 %` volume bias at `10` units of depth in a flat-bottomed cell shifts
the equal-volume stage by exactly `10/101 ≈ 0.0990`, which is more than `9.9` times `0.01`. -/
theorem one_percent_table_shift_at_ten_feet (a z η' : ℝ) (ha : 0 < a)
    (h : (1 + 1 / 100) * (a * (η' - z)) = a * ((z + 10) - z)) :
    |η' - (z + 10)| = 10 / 101 ∧ 9.9 * 0.01 < |η' - (z + 10)| ∧ |η' - (z + 10)| < 0.1 := sorry

/-- MC.4c For globally `a`-Lipschitz storage, `a > 0`, `δ > -1` and `V(η) ≥ 0`, any matched
stage has absolute shift at least `|δ| / (1 + δ)` times `V(η) / a`. -/
theorem table_stage_shift_lower_bound (V : ℝ → ℝ) (a δ η η' : ℝ)
    (h : StageShiftValid V a δ η η') :
    |δ| / (1 + δ) * (V η / a) ≤ |η' - η| := sorry

/-- MC.4d Assuming the perturbed-table residual passes the Euclidean test, the absolute defect
is at most `√N ε` on that table. For the same step on the reference table the bound increases
by `∑ |δ_i| |ΔV_i|`. Each multiplier is fixed across both stages. -/
theorem quantized_table_step_mass_bound [DecidableEq C] [Fintype F] (M : FaceMesh C F)
    (s : FvStep C F) (δ : C → ℝ) (ε : ℝ)
    (h : AcceptedL2 M (s.onPerturbedTable δ) ε) :
    |massDefect (s.onPerturbedTable δ)| ≤ Real.sqrt (Fintype.card C) * ε ∧
    |massDefect s| ≤ Real.sqrt (Fintype.card C) * ε +
      ∑ i, |δ i| * |s.vol i (s.etaNew i) - s.vol i (s.etaOld i)| := sorry

end TableQuantization

end FloodLeanMassConservationKrylov
