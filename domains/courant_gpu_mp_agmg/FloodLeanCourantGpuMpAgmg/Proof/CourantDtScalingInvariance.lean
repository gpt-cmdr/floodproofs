module

public import FloodLeanCourantGpuMpAgmg.Spec.CourantDtScalingInvariance

/-!
Proof plan — `CourantDtScalingInvariance` (`DT.1`–`DT.6`)
Strategy: Prove structural matrix invariants of `A(dt) = D + θ * dt * L_C` directly from
`Finset` algebra, prove exact cancellation of `α > 0` under `dt ↦ α * dt` for off-diagonal
strong coupling and the storage-free ratio (while refuting `dt`-invariance of storage-coupled
`notayFullMu` in `Witness/`), prove telescoping interior face-flux cancellation for the
column-sum identity, and close the guarded warm-start Euclidean residual bound by case split.
Lemmas: `offDiagSum_casulliMat` · `casulliMat_isSymmetric` · `casulliMat_sdd_m_matrix` ·
  `casulliMat_strong_coupling_dt_invariant` · `casulliMat_storage_free_ratio_dt_invariant` ·
  `casulliMat_flux_telescoping_column_sum` · `guardedWarmStart_residual_nonworsening`
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Whether storage-coupled Notay `μ(dt)` shifts across real Courant
halvings/doublings enough to require rebuilding Frozen-`P` (since `notayFullMu` is proved
NOT `dt`-invariant in `Witness/`), plus omitted dry-cell `D=0` singular components,
stage-BC outer diagonal weights, and `f32` Courant threshold rounding (all PENDING-L2).
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance

private lemma offDiagSum_casulliMat {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ) (i : n) :
    offDiagSum (casulliMat D C θ dt) i =
      θ * dt * ∑ k ∈ Finset.univ.erase i, C i k := by
  unfold offDiagSum casulliMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hik : i ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
  rw [ite_eq_right hik]
  ring

/-- DT.1 Symmetry of the Casulli diffusion-wave matrix `A(dt)` for any positive timestep `dt`. -/
theorem casulliMat_isSymmetric {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) :
    ∀ i j, casulliMat D C θ dt i j = casulliMat D C θ dt j i := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · unfold casulliMat
    rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.hCSymm i j]

/-- DT.2 Strict diagonal dominance and M-matrix sign structure for any `dt > 0`:
positive diagonal, non-positive off-diagonals, and diagonal dominance margin equal to `D i`
independently of `dt`. -/
theorem casulliMat_sdd_m_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) :
    (∀ i, 0 < casulliMat D C θ dt i i) ∧
    (∀ i j, i ≠ j → casulliMat D C θ dt i j ≤ 0) ∧
    (∀ i, casulliMat D C θ dt i i -
      ∑ k ∈ Finset.univ.erase i, |casulliMat D C θ dt i k| = D i) := by
  have htd : 0 < θ * dt := mul_pos h.hThetaPos h.hDtPos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold casulliMat
    rw [ite_eq_left rfl]
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, C i k :=
      Finset.sum_nonneg fun k _ => h.hCNonneg i k
    have hmul : 0 ≤ θ * dt * ∑ k ∈ Finset.univ.erase i, C i k :=
      mul_nonneg (le_of_lt htd) hsum
    linarith [h.hDPos i]
  · intro i j hij
    unfold casulliMat
    rw [ite_eq_right hij]
    have hmul : 0 ≤ θ * dt * C i j := mul_nonneg (le_of_lt htd) (h.hCNonneg i j)
    linarith
  · intro i
    unfold casulliMat
    rw [ite_eq_left rfl]
    have habs :
        ∑ k ∈ Finset.univ.erase i, |if i = k then D i + θ * dt * ∑ k' ∈ Finset.univ.erase i, C i k' else -(θ * dt * C i k)| =
          θ * dt * ∑ k ∈ Finset.univ.erase i, C i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hik : i ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
      rw [ite_eq_right hik, abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt htd) (h.hCNonneg i k))]
    rw [habs]
    ring

/-- DT.3 Scale invariance of AMG off-diagonal strong coupling across Courant halvings/doublings
`dt ↦ α * dt` (`α > 0`): the `θ * dt` factor cancels identically. -/
theorem casulliMat_strong_coupling_dt_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt α β : ℝ)
    (hα : 0 < α) {i j k : n} (hij : i ≠ j) (hik : i ≠ k) :
    isStrongCoupling (casulliMat D C θ (α * dt)) β i j k ↔
      isStrongCoupling (casulliMat D C θ dt) β i j k := by
  unfold isStrongCoupling casulliMat
  simp only [ite_eq_right hij, ite_eq_right hik, neg_neg]
  have hL : θ * (α * dt) * C i j = α * (θ * dt * C i j) := by ring
  have hR : β * (θ * (α * dt) * C i k) = α * (β * (θ * dt * C i k)) := by ring
  rw [hL, hR]
  constructor
  · intro hge
    exact le_of_mul_le_mul_left hge hα
  · intro hge
    exact mul_le_mul_of_nonneg_left hge (le_of_lt hα)

/-- DT.4 Exact invariance of the storage-free off-diagonal ratio `max(t_i, t_j)/(-A_ij)`
under `dt ↦ α * dt` (`α > 0`). Does NOT hold for storage-coupled `notayFullMu` (refuted
by witness `notay_full_mu_not_dt_invariant`). -/
theorem casulliMat_storage_free_ratio_dt_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt α : ℝ)
    (hα : 0 < α) {i j : n} (hij : i ≠ j) :
    storageFreeOffDiagRatio (casulliMat D C θ (α * dt)) i j =
      storageFreeOffDiagRatio (casulliMat D C θ dt) i j := by
  unfold storageFreeOffDiagRatio
  rw [offDiagSum_casulliMat, offDiagSum_casulliMat, offDiagSum_casulliMat, offDiagSum_casulliMat]
  unfold casulliMat
  simp only [ite_eq_right hij, neg_neg]
  have h1 : θ * (α * dt) * ∑ k ∈ Finset.univ.erase i, C i k =
      α * (θ * dt * ∑ k ∈ Finset.univ.erase i, C i k) := by ring
  have h2 : θ * (α * dt) * ∑ k ∈ Finset.univ.erase j, C j k =
      α * (θ * dt * ∑ k ∈ Finset.univ.erase j, C j k) := by ring
  have h3 : θ * (α * dt) * C i j = α * (θ * dt * C i j) := by ring
  rw [h1, h2, h3, ← mul_max_of_nonneg _ _ (le_of_lt hα)]
  exact mul_div_mul_left _ _ (ne_of_gt hα)

/-- DT.5 Exact symmetric face-flux telescoping column-sum identity: summing `(A(dt) x)_i` over
all cells cancels all interior off-diagonal fluxes for every `dt > 0`, leaving `∑ i, D i * x i`. -/
theorem casulliMat_flux_telescoping_column_sum {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (C : n → n → ℝ) (θ dt : ℝ)
    (h : CasulliValid D C θ dt) (x : n → ℝ) :
    ∑ i, matVec (casulliMat D C θ dt) x i = ∑ i, D i * x i := by
  have hrow : ∀ i : n,
      matVec (casulliMat D C θ dt) x i =
        D i * x i +
          (∑ j : n, if i = j then 0 else θ * dt * C i j * x i) -
          (∑ j : n, if i = j then 0 else θ * dt * C i j * x j) := by
    intro i
    unfold matVec
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    unfold casulliMat
    rw [ite_eq_left rfl]
    have hdiag_sum :
        (θ * dt * ∑ k ∈ Finset.univ.erase i, C i k) * x i =
          ∑ j : n, if i = j then 0 else θ * dt * C i j * x i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      rw [ite_eq_right hij]
    have hoff_sum :
        ∑ j ∈ Finset.univ.erase i,
          (if i = j then D i + θ * dt * ∑ k ∈ Finset.univ.erase i, C i k else -(θ * dt * C i j)) * x j =
          -(∑ j : n, if i = j then 0 else θ * dt * C i j * x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add,
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      rw [ite_eq_right hij, ite_eq_right hij]
      ring
    calc
      (D i + θ * dt * ∑ k ∈ Finset.univ.erase i, C i k) * x i +
          ∑ j ∈ Finset.univ.erase i,
            (if i = j then D i + θ * dt * ∑ k ∈ Finset.univ.erase i, C i k else -(θ * dt * C i j)) * x j
          = D i * x i + (θ * dt * ∑ k ∈ Finset.univ.erase i, C i k) * x i +
            ∑ j ∈ Finset.univ.erase i,
              (if i = j then D i + θ * dt * ∑ k ∈ Finset.univ.erase i, C i k else -(θ * dt * C i j)) * x j := by ring
      _ = D i * x i + (∑ j : n, if i = j then 0 else θ * dt * C i j * x i) +
            -(∑ j : n, if i = j then 0 else θ * dt * C i j * x j) := by
          rw [hdiag_sum, hoff_sum]
      _ = D i * x i + (∑ j : n, if i = j then 0 else θ * dt * C i j * x i) -
            (∑ j : n, if i = j then 0 else θ * dt * C i j * x j) := by ring
  have hflux_cancel :
      (∑ i : n, ∑ j : n, if i = j then 0 else θ * dt * C i j * x i) =
        ∑ i : n, ∑ j : n, if i = j then 0 else θ * dt * C i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, h.hCSymm j i]
  calc
    ∑ i : n, matVec (casulliMat D C θ dt) x i
        = ∑ i : n, (D i * x i +
            (∑ j : n, if i = j then 0 else θ * dt * C i j * x i) -
            (∑ j : n, if i = j then 0 else θ * dt * C i j * x j)) :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ = (∑ i : n, D i * x i) +
          (∑ i : n, ∑ j : n, if i = j then 0 else θ * dt * C i j * x i) -
          (∑ i : n, ∑ j : n, if i = j then 0 else θ * dt * C i j * x j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ i : n, D i * x i := by rw [hflux_cancel]; ring

/-- DT.6 Non-worsening Euclidean residual norm guarantee for the residual-guarded warm-start
selector: `‖b - A x_guarded‖₂² ≤ ‖b‖₂²`. (Does NOT bound `A`-energy error norm.) -/
theorem guardedWarmStart_residual_nonworsening {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x0 : n → ℝ) :
    normSq (residual A b (guardedWarmStart A b x0)) ≤ normSq b := by
  unfold guardedWarmStart
  split_ifs with hlt
  · exact le_of_lt hlt
  · have hres0 : residual A b (fun _ => 0) = b := by
      funext i
      unfold residual matVec
      simp
    rw [hres0]

end FloodLeanCourantGpuMpAgmg.CourantDtScalingInvariance
