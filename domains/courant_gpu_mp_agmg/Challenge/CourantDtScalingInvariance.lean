module

public import FloodLeanCourantGpuMpAgmg.Spec.CourantDtScalingInvariance

/-! Frozen challenge statements for `CourantDtScalingInvariance`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance

/-- DT.1 Symmetry of the Casulli diffusion-wave matrix `A(dt)` for any positive timestep `dt`. -/
theorem casulliMat_isSymmetric {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) :
    ∀ i j, casulliMat D C θ dt i j = casulliMat D C θ dt j i := sorry

/-- DT.2 Strict diagonal dominance and M-matrix sign structure for any `dt > 0`:
positive diagonal, non-positive off-diagonals, and diagonal dominance margin equal to `D i`
independently of `dt`. -/
theorem casulliMat_sdd_m_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) :
    (∀ i, 0 < casulliMat D C θ dt i i) ∧
    (∀ i j, i ≠ j → casulliMat D C θ dt i j ≤ 0) ∧
    (∀ i, casulliMat D C θ dt i i -
      ∑ k ∈ Finset.univ.erase i, |casulliMat D C θ dt i k| = D i) := sorry

/-- DT.3 Scale invariance of AMG off-diagonal strong coupling across Courant halvings/doublings
`dt ↦ α * dt` (`α > 0`): the `θ * dt` factor cancels identically. -/
theorem casulliMat_strong_coupling_dt_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt α β : ℝ)
    (hα : 0 < α) {i j k : n} (hij : i ≠ j) (hik : i ≠ k) :
    isStrongCoupling (casulliMat D C θ (α * dt)) β i j k ↔
      isStrongCoupling (casulliMat D C θ dt) β i j k := sorry

/-- DT.4 Exact invariance of the storage-free off-diagonal ratio `max(t_i, t_j)/(-A_ij)`
under `dt ↦ α * dt` (`α > 0`). Does NOT hold for storage-coupled `notayFullMu` (refuted
by witness `notay_full_mu_not_dt_invariant`). -/
theorem casulliMat_storage_free_ratio_dt_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt α : ℝ)
    (hα : 0 < α) {i j : n} (hij : i ≠ j) :
    storageFreeOffDiagRatio (casulliMat D C θ (α * dt)) i j =
      storageFreeOffDiagRatio (casulliMat D C θ dt) i j := sorry

/-- DT.5 Exact symmetric face-flux telescoping column-sum identity: summing `(A(dt) x)_i` over
all cells cancels all interior off-diagonal fluxes for every `dt > 0`, leaving `∑ i, D i * x i`.
(Linear-algebraic column-sum identity only; omits boundary diagonals, sources, nonlinear `V(η)`,
and finish-phase bed-invert clamps.) -/
theorem casulliMat_flux_telescoping_column_sum {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) (x : n → ℝ) :
    ∑ i, matVec (casulliMat D C θ dt) x i = ∑ i, D i * x i := sorry

/-- DT.6 Non-worsening Euclidean residual norm guarantee for the residual-guarded warm-start
selector: `‖b - A x_guarded‖₂² ≤ ‖b‖₂²`. (Does NOT bound `A`-energy error norm.) -/
theorem guardedWarmStart_residual_nonworsening {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x0 : n → ℝ) :
    normSq (residual A b (guardedWarmStart A b x0)) ≤ normSq b := sorry

end FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance
