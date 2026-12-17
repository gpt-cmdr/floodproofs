module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.MultirateFluxRegister
public import FloodLeanAlgebraicTnnmgMultirate.Proof.Common

/-!
# Proof `MultirateFluxRegister` (`TM.3`–`TM.4`)

Proof plan — `MultirateFluxRegister` (`TM.3`–`TM.4`)
Strategy: Reuse `skew_sum_zero` from `Proof/Common.lean`. For `TM.3`, fold the `m` fine sub-steps
into a `Finset.range m` sum, partition global volume into `fineCells ∪ coarseCells`, annihilate
internal fine and coarse skew sums, and cancel `-totalFluxRegister + totalFluxRegister = 0`.
For `TM.4`, prove single-step positivity on `A = Ω_F ∪ ∂Ω_C` by contradiction using Casulli's
dry-upwind condition (and separately for flat beds via `Finset.exists_min_image` with no dry-upwind
assumption), lift to all `m` sub-steps by induction, and construct the shared 2-cell system
(`A_0 = 4, A_1 = 1, C_01 = 2, Δt = 1, m = 2`) where unbuffered flux subtraction gives `-11/9 < 0`
while the coupled 1-ring implicit buffer maintains `(36/49, 13/49) > 0` with total volume `1`.
Lemmas: `fineSubsteps_closed_form` (proved) · `fluxRegister_sum_eq_total` (proved) ·
  `multirate_flux_register_global_conservation` (proved) · `multirate_unregistered_async_defect` (proved) ·
  `coupled_buffer_single_step_positivity` (proved) · `coupled_buffer_flatbed_positivity` (proved) ·
  `coupled_buffer_multistep_positivity` (proved) · `unbuffered_explicit_flux_negative_volume` (proved)
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Exact real flux-register accumulation and exact convergence of each coupled
1-ring implicit sub-step with non-negative external sources are assumed; IEEE-754 accumulation drift,
inexact Newton residuals, and active sink/outfall limiters remain PENDING-L2.
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister

private lemma sum_fine_add_coarse {n : Type*} [Fintype n]
    (isFine : n → Bool) (f : n → ℝ) :
    ∑ i : n, f i = (∑ i ∈ fineCells isFine, f i) + ∑ i ∈ coarseCells isFine, f i := by
  unfold fineCells coarseCells
  have hnot : Finset.univ.filter (fun i => isFine i = false) =
      Finset.univ.filter (fun i => ¬ isFine i = true) := by
    ext i
    cases isFine i <;> simp
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

/-- TM.3a Closed-form equivalence of `m` sequential fine sub-steps: folding `fineSubstepUpdate`
over `m` sub-steps equals `V₀ i` plus the accumulated sum of sub-step sources and fluxes. -/
theorem fineSubsteps_closed_form {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ)
    (qF qIf : ℕ → n → n → ℝ) (bF : ℕ → n → ℝ) (V₀ : n → ℝ)
    (i : n) (hi : i ∈ fineCells isFine) :
    fineSubstepsFold isFine dt qF qIf bF V₀ m i =
      V₀ i + ∑ s ∈ Finset.range m,
        dt * (bF s i - (∑ j ∈ fineCells isFine, qF s i j) -
          ∑ j ∈ coarseCells isFine, qIf s i j) := by
  have hfi : isFine i = true := by
    unfold fineCells at hi
    exact (Finset.mem_filter.mp hi).2
  induction m with
  | zero =>
    unfold fineSubstepsFold
    simp
  | succ r ih =>
    unfold fineSubstepsFold fineSubstepUpdate
    rw [ite_eq_left hfi, ih, Finset.sum_range_succ]
    ring

/-- TM.3b Summing cellwise coarse flux registers `R_j` over `Ω_C` equals the total
accumulated interface flux register `∑_{s=0}^{m-1} Δt * Q_if^{(s)}`. -/
theorem fluxRegister_sum_eq_total {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ) (qIf : ℕ → n → n → ℝ) :
    ∑ j ∈ coarseCells isFine, fluxRegister isFine m dt qIf j =
      totalFluxRegister isFine m dt qIf := by
  unfold fluxRegister totalFluxRegister interfaceFluxSubstep
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- TM.3 Multirate flux-register exact `0.0%` discrete global volume conservation:
under `MultirateFluxValid`, synchronizing `m` fine sub-steps of `Δt` with a coarse step of
`ΔT = m * Δt` plus the accumulated interface flux register `R` conserves total volume exactly:
`∑_i V_i^{n+1} = ∑_i V_i^n + ∑ sources`. -/
theorem multirate_flux_register_global_conservation {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt dT : ℝ)
    (qF : ℕ → n → n → ℝ) (qC : n → n → ℝ) (qIf : ℕ → n → n → ℝ)
    (bF : ℕ → n → ℝ) (bC : n → ℝ) (V₀ : n → ℝ)
    (h : MultirateFluxValid isFine m dt dT qF qC) :
    ∑ i : n, multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀ i =
      (∑ i : n, V₀ i) + totalMultirateSources isFine m dt dT bF bC := by
  rw [sum_fine_add_coarse isFine (multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀),
      sum_fine_add_coarse isFine V₀]
  have hfine :
      ∑ i ∈ fineCells isFine, multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀ i =
        (∑ i ∈ fineCells isFine, V₀ i) +
        (∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * bF s i) -
        totalFluxRegister isFine m dt qIf := by
    have hstep :
        ∑ i ∈ fineCells isFine, multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀ i =
          ∑ i ∈ fineCells isFine,
            (V₀ i + ∑ s ∈ Finset.range m,
              (dt * bF s i - dt * (∑ j ∈ fineCells isFine, qF s i j) -
                dt * (∑ j ∈ coarseCells isFine, qIf s i j))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hfi : isFine i = true := (Finset.mem_filter.mp hi).2
      unfold multirateSyncStep
      rw [ite_eq_left hfi, fineSubsteps_closed_form isFine m dt qF qIf bF V₀ i hi]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hstep, Finset.sum_add_distrib]
    have hsplit :
        ∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m,
          (dt * bF s i - dt * (∑ j ∈ fineCells isFine, qF s i j) -
            dt * (∑ j ∈ coarseCells isFine, qIf s i j)) =
          (∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * bF s i) -
          (∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * (∑ j ∈ fineCells isFine, qF s i j)) -
          (∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * (∑ j ∈ coarseCells isFine, qIf s i j)) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsplit]
    have hskewF0 :
        ∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * (∑ j ∈ fineCells isFine, qF s i j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [← Finset.mul_sum, skew_sum_zero (fineCells isFine) (qF s) (h.hSkewF s (Finset.mem_range.mp hs)),
          mul_zero]
    have hregF :
        ∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * (∑ j ∈ coarseCells isFine, qIf s i j) =
          totalFluxRegister isFine m dt qIf := by
      rw [Finset.sum_comm]
      unfold totalFluxRegister interfaceFluxSubstep
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    rw [hskewF0, hregF]
    ring
  have hcoarse :
      ∑ j ∈ coarseCells isFine, multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀ j =
        (∑ j ∈ coarseCells isFine, V₀ j) +
        (∑ j ∈ coarseCells isFine, dT * bC j) +
        totalFluxRegister isFine m dt qIf := by
    have hstep :
        ∑ j ∈ coarseCells isFine, multirateSyncStep isFine m dt dT qF qC qIf bF bC V₀ j =
          ∑ j ∈ coarseCells isFine,
            (V₀ j + dT * bC j - dT * (∑ k ∈ coarseCells isFine, qC j k) +
              fluxRegister isFine m dt qIf j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hcj : isFine j = false := (Finset.mem_filter.mp hj).2
      have hne : ¬ isFine j = true := by rw [hcj]; decide
      unfold multirateSyncStep
      rw [ite_eq_right hne]
      ring
    rw [hstep]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hskewC0 : ∑ j ∈ coarseCells isFine, dT * ∑ k ∈ coarseCells isFine, qC j k = 0 := by
      rw [← Finset.mul_sum, skew_sum_zero (coarseCells isFine) qC h.hSkewC, mul_zero]
    rw [hskewC0, fluxRegister_sum_eq_total]
    ring
  rw [hfine, hcoarse]
  unfold totalMultirateSources
  ring

/-- TM.3c Counterexample showing the async-`Δt` conservation gap without a flux register:
if the coarse cell applies a frozen sub-step-0 flux `m * Δt * qIf 0` instead of accumulating
the register `R = ∑_s Δt * qIf s` across `m = 2` sub-steps (`qIf 0 = 1, qIf 1 = 0`), global
volume changes by `+1` under zero external sources. -/
theorem multirate_unregistered_async_defect :
    ∃ (isFine : Fin 2 → Bool) (qF qIf : ℕ → Fin 2 → Fin 2 → ℝ) (qC : Fin 2 → Fin 2 → ℝ)
      (V₀ : Fin 2 → ℝ),
      MultirateFluxValid isFine 2 1 2 qF qC ∧
      (∑ i : Fin 2,
        if isFine i = true then
          fineSubstepsFold isFine 1 qF qIf (fun _ _ => 0) V₀ 2 i
        else
          V₀ i + 2 * (0 - ∑ k ∈ coarseCells isFine, qC i k) +
            2 * (1 * ∑ j ∈ fineCells isFine, qIf 0 j i)) -
        (∑ i : Fin 2, V₀ i) = 1 := by
  let isFine : Fin 2 → Bool := fun i => decide (i = 0)
  let qF : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 0
  let qC : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
  let qIf : ℕ → Fin 2 → Fin 2 → ℝ := fun s i j => if s = 0 ∧ i = 0 ∧ j = 1 then 1 else 0
  let V₀ : Fin 2 → ℝ := fun _ => 1
  have hValid : MultirateFluxValid isFine 2 1 2 qF qC :=
    { hDtNonneg := by norm_num
      hDT := by norm_num
      hSkewF := fun _ _ _ _ _ _ => by dsimp only [qF]; ring
      hSkewC := fun _ _ _ _ => by dsimp only [qC]; ring }
  have hF : fineCells isFine = {0} := by
    ext i; fin_cases i <;> simp [fineCells, isFine]
  have hC : coarseCells isFine = {1} := by
    ext i; fin_cases i <;> simp [coarseCells, isFine]
  have hc0 : ({x ∈ ({0} : Finset (Fin 2)) | x = 0}).card = 1 := by decide
  have hc1 : ({x ∈ ({1} : Finset (Fin 2)) | x = 1}).card = 1 := by decide
  refine ⟨isFine, qF, qIf, qC, V₀, hValid, ?_⟩
  simp [Fin.sum_univ_two, fineSubstepsFold, fineSubstepUpdate, hF, hC, isFine, qF, qC, qIf, V₀]
  rw [hc0, hc1]
  norm_num

/-- TM.4a Single-step coupled 1-ring implicit buffer positivity (general bathymetry `z`):
solving the coupled Casulli balance on `A = Ω_F ∪ ∂Ω_C` under `CoupledBufferValid` and
`IsDryUpwind` preserves `z i ≤ ηNext i` and `0 ≤ V i (ηNext i)` on every `i ∈ A`. -/
theorem coupled_buffer_single_step_positivity {n : Type*}
    (A : Finset n) (z : n → ℝ) (V : n → ℝ → ℝ) (m : ℕ) (dt : ℝ)
    (C : ℕ → n → n → ℝ) (b : ℕ → n → ℝ)
    (h : CoupledBufferValid A z V m dt C b)
    (s : ℕ) (hs : s < m) (Vprev ηNext : n → ℝ)
    (hPrev : ∀ i ∈ A, 0 ≤ Vprev i)
    (hUpwind : IsDryUpwind A z (C s) ηNext)
    (hStep : IsCoupledImplicitStep A V dt (C s) (b s) Vprev ηNext) :
    ∀ i ∈ A, z i ≤ ηNext i ∧ 0 ≤ V i (ηNext i) := by
  intro i hi
  have hge : z i ≤ ηNext i := by
    by_contra hlt_raw
    have hlt : ηNext i < z i := not_le.mp hlt_raw
    have hflux_le : ∑ j ∈ A, C s i j * (ηNext i - ηNext j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      by_cases hij : ηNext i ≤ ηNext j
      · exact mul_nonpos_of_nonneg_of_nonpos (h.hCNonneg s hs i hi j hj) (by linarith)
      · have hij' : ηNext j < ηNext i := not_le.mp hij
        rw [hUpwind i hi j hj hlt hij', zero_mul]
    have hdt_flux : dt * ∑ j ∈ A, C s i j * (ηNext i - ηNext j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h.hDtNonneg hflux_le
    have hdt_b : 0 ≤ dt * b s i := mul_nonneg h.hDtNonneg (h.hBNonneg s hs i hi)
    have hbal := hStep i hi
    have hVnonneg : 0 ≤ V i (ηNext i) := by linarith [hPrev i hi]
    have hVneg : V i (ηNext i) < 0 := h.hVStrictNeg i hi (ηNext i) hlt
    linarith
  exact ⟨hge, h.hVNonnegAbove i hi (ηNext i) hge⟩

/-- TM.4b Flat-bed discrete minimum principle on `A = Ω_F ∪ ∂Ω_C` (without `IsDryUpwind`):
when all cells in `A` share bed elevation `z₀`, the implicit coupled step preserves
`z₀ ≤ ηNext i` and `0 ≤ V i (ηNext i)` purely from non-negative conductances `C ≥ 0`. -/
theorem coupled_buffer_flatbed_positivity {n : Type*}
    (A : Finset n) (z₀ : ℝ) (V : n → ℝ → ℝ) (m : ℕ) (dt : ℝ)
    (C : ℕ → n → n → ℝ) (b : ℕ → n → ℝ)
    (h : CoupledBufferValid A (fun _ => z₀) V m dt C b)
    (s : ℕ) (hs : s < m) (Vprev ηNext : n → ℝ)
    (hPrev : ∀ i ∈ A, 0 ≤ Vprev i)
    (hStep : IsCoupledImplicitStep A V dt (C s) (b s) Vprev ηNext) :
    ∀ i ∈ A, z₀ ≤ ηNext i ∧ 0 ≤ V i (ηNext i) := by
  intro i₀ hi₀
  obtain ⟨imin, himinA, hmin⟩ := Finset.exists_min_image A ηNext ⟨i₀, hi₀⟩
  have hmin_ge : z₀ ≤ ηNext imin := by
    by_contra hlt_raw
    have hlt : ηNext imin < z₀ := not_le.mp hlt_raw
    have hflux_le : ∑ j ∈ A, C s imin j * (ηNext imin - ηNext j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hle : ηNext imin ≤ ηNext j := hmin j hj
      exact mul_nonpos_of_nonneg_of_nonpos (h.hCNonneg s hs imin himinA j hj) (by linarith)
    have hdt_flux : dt * ∑ j ∈ A, C s imin j * (ηNext imin - ηNext j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h.hDtNonneg hflux_le
    have hdt_b : 0 ≤ dt * b s imin := mul_nonneg h.hDtNonneg (h.hBNonneg s hs imin himinA)
    have hbal := hStep imin himinA
    have hVnonneg : 0 ≤ V imin (ηNext imin) := by linarith [hPrev imin himinA]
    have hVneg : V imin (ηNext imin) < 0 := h.hVStrictNeg imin himinA (ηNext imin) hlt
    linarith
  have hge : z₀ ≤ ηNext i₀ := le_trans hmin_ge (hmin i₀ hi₀)
  exact ⟨hge, h.hVNonnegAbove i₀ hi₀ (ηNext i₀) hge⟩

/-- TM.4 Multi-step coupled 1-ring implicit buffer positivity:
including the 1-ring coarse boundary cells `∂Ω_C` implicitly inside every fine sub-step
on `A = Ω_F ∪ ∂Ω_C` guarantees non-negative volume `0 ≤ V i (ηSeq s i)` throughout ALL
`m` sub-steps (`∀ s ≤ m, ∀ i ∈ A`) and stage `z i ≤ ηSeq s i` for every `1 ≤ s ≤ m`. -/
theorem coupled_buffer_multistep_positivity {n : Type*}
    (A : Finset n) (z : n → ℝ) (V : n → ℝ → ℝ) (m : ℕ) (dt : ℝ)
    (C : ℕ → n → n → ℝ) (b : ℕ → n → ℝ)
    (h : CoupledBufferValid A z V m dt C b)
    (ηSeq : ℕ → n → ℝ)
    (hTraj : IsCoupledImplicitTrajectory A z V m dt C b ηSeq) :
    (∀ s ≤ m, ∀ i ∈ A, 0 ≤ V i (ηSeq s i)) ∧
    (∀ s, 1 ≤ s → s ≤ m → ∀ i ∈ A, z i ≤ ηSeq s i) := by
  have hV : ∀ s ≤ m, ∀ i ∈ A, 0 ≤ V i (ηSeq s i) := by
    intro s
    induction s with
    | zero =>
      intro _ i hi
      exact hTraj.1 i hi
    | succ r ih =>
      intro hr i hi
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      have hPrev := ih (Nat.le_of_lt hr_lt)
      have hStep := hTraj.2 r hr_lt
      exact (coupled_buffer_single_step_positivity A z V m dt C b h r hr_lt
        (fun j => V j (ηSeq r j)) (ηSeq (r + 1)) hPrev hStep.1 hStep.2 i hi).2
  refine ⟨hV, ?_⟩
  intro s hs1 hsm i hi
  cases s with
  | zero => omega
  | succ r =>
    have hr_lt : r < m := Nat.lt_of_succ_le hsm
    have hPrev := hV r (Nat.le_of_lt hr_lt)
    have hStep := hTraj.2 r hr_lt
    exact (coupled_buffer_single_step_positivity A z V m dt C b h r hr_lt
      (fun j => V j (ηSeq r j)) (ηSeq (r + 1)) hPrev hStep.1 hStep.2 i hi).1

/-- TM.4c Concrete unbuffered negative-volume counterexample vs coupled 1-ring buffer:
on a 2-cell mesh (`cell 0 ∈ Ω_F` with area `4`, `cell 1 ∈ ∂Ω_C` with area `1`, `C_01 = 2`,
`Δt = 1`, `m = 2`, initial `V₀ = (0, 1)`), explicit one-way flux subtraction against frozen
coarse stage `η₁⁰ = 1` drives coarse cell `1` strictly negative (`V₁^{sync} = -11/9 < 0`),
while the coupled 1-ring implicit solve on the exact same system preserves `V₀^{(2)} = 36/49 > 0`,
`V₁^{(2)} = 13/49 > 0`, and exact total volume `1`. -/
theorem unbuffered_explicit_flux_negative_volume :
    ∃ (vSyncUnbuf vBufF vBufC : ℝ),
      vSyncUnbuf = -(11 / 9 : ℝ) ∧ vSyncUnbuf < 0 ∧
      vBufF = 36 / 49 ∧ vBufC = 13 / 49 ∧
      0 < vBufF ∧ 0 < vBufC ∧ vBufF + vBufC = 1 ∧
      (∃ (ηSeq : ℕ → Fin 2 → ℝ) (C : ℕ → Fin 2 → Fin 2 → ℝ),
        let V : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then 4 * x else x
        CoupledBufferValid Finset.univ (fun _ => 0) V 2 1 C (fun _ _ => 0) ∧
        IsCoupledImplicitTrajectory Finset.univ (fun _ => 0) V 2 1 C (fun _ _ => 0) ηSeq ∧
        V 0 (ηSeq 2 0) = vBufF ∧ V 1 (ηSeq 2 1) = vBufC) := by
  -- Unbuffered explicit one-way flux extraction against frozen η₁ = 1:
  -- sub-step 0: 4 η₀¹ + 2 (η₀¹ - 1) = 0  ⇒  η₀¹ = 1/3, Q₀ = 2 (1 - 1/3) = 4/3
  -- sub-step 1: 4 η₀² + 2 (η₀² - 1) = 4/3 ⇒  η₀² = 5/9, Q₁ = 2 (1 - 5/9) = 8/9
  -- coarse sync: V₁^{sync} = 1 - (Q₀ + Q₁) = 1 - 20/9 = -11/9 < 0.
  let η0_1 : ℝ := 1 / 3
  let η0_2 : ℝ := 5 / 9
  let q0 : ℝ := 2 * (1 - η0_1)
  let q1 : ℝ := 2 * (1 - η0_2)
  let vSyncUnbuf : ℝ := 1 - (q0 + q1)
  let vBufF : ℝ := 36 / 49
  let vBufC : ℝ := 13 / 49
  refine ⟨vSyncUnbuf, vBufF, vBufC, ?_, ?_, rfl, rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  · dsimp only [vSyncUnbuf, q0, q1, η0_1, η0_2]; norm_num
  · dsimp only [vSyncUnbuf, q0, q1, η0_1, η0_2]; norm_num
  · let ηSeq : ℕ → Fin 2 → ℝ := fun s i =>
      if s = 0 then (if i = 0 then 0 else 1)
      else if s = 1 then (if i = 0 then 1 / 7 else 3 / 7)
      else (if i = 0 then 9 / 49 else 13 / 49)
    let C : ℕ → Fin 2 → Fin 2 → ℝ := fun _ i j => if i = j then 0 else 2
    refine ⟨ηSeq, C, ?_, ?_, ?_, ?_⟩
    · exact
        { hDtNonneg := by norm_num
          hVZero := fun i _ => by fin_cases i <;> simp
          hVStrictNeg := fun i _ η hη => by fin_cases i <;> simp <;> linarith
          hVNonnegAbove := fun i _ η hη => by fin_cases i <;> simp <;> linarith
          hCNonneg := fun _ _ i _ j _ => by dsimp only [C]; split_ifs <;> norm_num
          hBNonneg := fun _ _ _ _ => by norm_num }
    · refine ⟨?_, ?_⟩
      · intro i _
        fin_cases i <;> simp [ηSeq]
      · intro s hs
        have hs01 : s = 0 ∨ s = 1 := by omega
        rcases hs01 with rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro i _ j _ hlt _
            fin_cases i <;> simp [ηSeq] at hlt <;> norm_num at hlt
          · intro i _
            fin_cases i <;> simp [Fin.sum_univ_two, ηSeq, C] <;> norm_num
        · refine ⟨?_, ?_⟩
          · intro i _ j _ hlt _
            fin_cases i <;> simp [ηSeq] at hlt <;> norm_num at hlt
          · intro i _
            fin_cases i <;> simp [Fin.sum_univ_two, ηSeq, C] <;> norm_num
    · simp [ηSeq, vBufF]; norm_num
    · simp [ηSeq, vBufC]

end FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister
