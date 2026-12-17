module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.MultirateFluxRegister

/-! Frozen challenge statements for `MultirateFluxRegister` (`TM.3`–`TM.4`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister

/-- TM.3a Closed-form equivalence of `m` sequential fine sub-steps: folding `fineSubstepUpdate`
over `m` sub-steps equals `V₀ i` plus the accumulated sum of sub-step sources and fluxes. -/
theorem fineSubsteps_closed_form {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ)
    (qF qIf : ℕ → n → n → ℝ) (bF : ℕ → n → ℝ) (V₀ : n → ℝ)
    (i : n) (hi : i ∈ fineCells isFine) :
    fineSubstepsFold isFine dt qF qIf bF V₀ m i =
      V₀ i + ∑ s ∈ Finset.range m,
        dt * (bF s i - (∑ j ∈ fineCells isFine, qF s i j) -
          ∑ j ∈ coarseCells isFine, qIf s i j) := sorry

/-- TM.3b Summing cellwise coarse flux registers `R_j` over `Ω_C` equals the total
accumulated interface flux register `∑_{s=0}^{m-1} Δt * Q_if^{(s)}`. -/
theorem fluxRegister_sum_eq_total {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ) (qIf : ℕ → n → n → ℝ) :
    ∑ j ∈ coarseCells isFine, fluxRegister isFine m dt qIf j =
      totalFluxRegister isFine m dt qIf := sorry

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
      (∑ i : n, V₀ i) + totalMultirateSources isFine m dt dT bF bC := sorry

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
        (∑ i : Fin 2, V₀ i) = 1 := sorry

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
    ∀ i ∈ A, z i ≤ ηNext i ∧ 0 ≤ V i (ηNext i) := sorry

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
    ∀ i ∈ A, z₀ ≤ ηNext i ∧ 0 ≤ V i (ηNext i) := sorry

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
    (∀ s, 1 ≤ s → s ≤ m → ∀ i ∈ A, z i ≤ ηSeq s i) := sorry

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
        V 0 (ηSeq 2 0) = vBufF ∧ V 1 (ηSeq 2 1) = vBufC) := sorry

end FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister
