module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.Common

/-!
# Spec `MultirateFluxRegister` (`TM.3`–`TM.4`)

Formal exact-arithmetic specification of:
1. **`TM.3` — Multirate Flux-Register Exact Global Volume Conservation:**
   A coarse subdomain `Ω_C` stepping at `ΔT = m * Δt` coupled to a fine subdomain `Ω_F`
   taking `m` sub-steps of size `Δt` with an accumulated interface flux register
   `R_j = ∑_{s=0}^{m-1} Δt * ∑_{i ∈ Ω_F} q_if^{(s)}(i, j)` applied to each coarse cell
   `j ∈ Ω_C` at synchronization, achieving exact `0.0%` global discrete volume conservation
   (directly closing the asynchronous-`Δt` conservation gap).
2. **`TM.4` — Coupled 1-Ring Implicit Buffer Positivity + Unbuffered Counterexample:**
   Including the 1-ring coarse boundary cells `∂Ω_C` implicitly inside each fine sub-step
   on the coupled active set `A = Ω_F ∪ ∂Ω_C` with monotone subgrid volume `V_i` guarantees
   non-negative volume `V_i ≥ 0` (and stage `η_i ≥ z_i`) throughout all `m` sub-steps,
   whereas explicit one-way flux subtraction without the buffer can drive coarse cell volume
   strictly negative (`V_j < 0`).

Definitions only. Trusted statement surface; provers never edit this file.

Literature context (public): M. J. Berger & P. Colella (1989), *J. Comput. Phys.* 82(1), 64–84,
DOI `10.1016/0021-9991(89)90035-1` (conservative refluxing / flux registers for adaptive
local time stepping); V. Casulli (2009), *Int. J. Numer. Meth. Fluids* 60(4), 391–408,
DOI `10.1002/fld.1896` (implicit subgrid volume positivity).

## Abstraction & Placeholder Ledger — `MultirateFluxRegister`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Exact real sub-step fluxes `qF`, `qC`, `qIf` (omits IEEE-754 float accumulation drift in long flux registers) | abstract-input | Multirate finite-volume face-flux assembly (analytical L1 model) | `PENDING-L2: fp64 flux-register long-horizon mass-drift check` |
| Static fine/coarse partition `isFine : n → Bool` within one coarse synchronization interval `ΔT = m Δt` (dynamic mid-step re-partitioning omitted) | skipped-branch | Subdomain multirate scheduler (analytical L1 model) | `PENDING-L2: dynamic fine/coarse re-partition boundary synchronization probe` |
| Nonlinear subgrid volume law `V_i(η)` with `V_i(z_i) = 0`, `η < z_i → V_i(η) < 0`, `η ≥ z_i → V_i(η) ≥ 0` and Casulli dry-upwind conductance `IsDryUpwind` (assumes exact convergence of each coupled 1-ring nonlinear implicit sub-step; omits finite outer Newton residuals) | abstract-input | Coupled 1-ring Casulli implicit sub-step solver (analytical L1 model) | `PENDING-L2: inexact Newton residual & wet/dry threshold positivity probe` |
| Non-negative sub-step sources `b s i ≥ 0` in `CoupledBufferValid` (outfall/siphon extraction sinks `b < 0` are outside the positivity hypothesis and must be limited separately) | skipped-branch | Boundary-condition sink/outfall limiter (analytical L1 model) | `PENDING-L2: active-sink / evaporation boundary positivity probe` |
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister

/-! ### Part 1: Multirate Sub-Stepping & Flux Register (`TM.3`) -/

/-- Fine subdomain cell set `Ω_F = {i | isFine i = true}`. -/
def fineCells {n : Type*} [Fintype n] (isFine : n → Bool) : Finset n :=
  Finset.univ.filter (fun i => isFine i = true)

/-- Coarse subdomain cell set `Ω_C = {i | isFine i = false}`. -/
def coarseCells {n : Type*} [Fintype n] (isFine : n → Bool) : Finset n :=
  Finset.univ.filter (fun i => isFine i = false)

/-- Validity bundle for a two-rate multirate coupling:
`ΔT = m * Δt` (`dt ≥ 0`), internal fine fluxes skew-symmetric on `Ω_F` at every sub-step,
and internal coarse fluxes skew-symmetric on `Ω_C`. -/
structure MultirateFluxValid {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt dT : ℝ)
    (qF : ℕ → n → n → ℝ) (qC : n → n → ℝ) : Prop where
  hDtNonneg : 0 ≤ dt
  hDT : dT = (m : ℝ) * dt
  hSkewF : ∀ s < m, IsSkewOn (fineCells isFine) (qF s)
  hSkewC : IsSkewOn (coarseCells isFine) qC

/-- Single fine sub-step volume update on `Ω_F` (coarse cells held pending synchronization). -/
def fineSubstepUpdate {n : Type*} [Fintype n]
    (isFine : n → Bool) (dt : ℝ)
    (qF qIf : n → n → ℝ) (bF : n → ℝ) (V : n → ℝ) : n → ℝ :=
  fun i =>
    if isFine i = true then
      V i + dt * (bF i - (∑ j ∈ fineCells isFine, qF i j) -
        ∑ j ∈ coarseCells isFine, qIf i j)
    else
      V i

/-- Iterated execution of `r` fine sub-steps starting from initial volume vector `V₀`. -/
def fineSubstepsFold {n : Type*} [Fintype n]
    (isFine : n → Bool) (dt : ℝ)
    (qF qIf : ℕ → n → n → ℝ) (bF : ℕ → n → ℝ) (V₀ : n → ℝ) : ℕ → (n → ℝ)
  | 0 => V₀
  | r + 1 =>
    fineSubstepUpdate isFine dt (qF r) (qIf r) (bF r)
      (fineSubstepsFold isFine dt qF qIf bF V₀ r)

/-- Accumulated interface flux register `R_j` deposited into coarse cell `j ∈ Ω_C`
over `m` fine sub-steps: `R_j = ∑_{s=0}^{m-1} Δt * ∑_{i ∈ Ω_F} q_if^{(s)}(i, j)`. -/
def fluxRegister {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ)
    (qIf : ℕ → n → n → ℝ) (j : n) : ℝ :=
  ∑ s ∈ Finset.range m, dt * ∑ i ∈ fineCells isFine, qIf s i j

/-- Aggregate interface flux leaving `Ω_F` into `Ω_C` during sub-step `s`. -/
def interfaceFluxSubstep {n : Type*} [Fintype n]
    (isFine : n → Bool) (qIf : ℕ → n → n → ℝ) (s : ℕ) : ℝ :=
  ∑ i ∈ fineCells isFine, ∑ j ∈ coarseCells isFine, qIf s i j

/-- Total accumulated interface flux register `R = ∑_{s=0}^{m-1} Δt * Q_if^{(s)}`. -/
def totalFluxRegister {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt : ℝ) (qIf : ℕ → n → n → ℝ) : ℝ :=
  ∑ s ∈ Finset.range m, dt * interfaceFluxSubstep isFine qIf s

/-- Complete synchronized multirate step `V^{n+1}`:
fine cells take `m` sub-steps of `Δt`; coarse cells take one step of `ΔT = m * Δt`
plus the accumulated interface flux register `R_j`. -/
def multirateSyncStep {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt dT : ℝ)
    (qF : ℕ → n → n → ℝ) (qC : n → n → ℝ) (qIf : ℕ → n → n → ℝ)
    (bF : ℕ → n → ℝ) (bC : n → ℝ) (V₀ : n → ℝ) : n → ℝ :=
  fun i =>
    if isFine i = true then
      fineSubstepsFold isFine dt qF qIf bF V₀ m i
    else
      V₀ i + dT * (bC i - ∑ k ∈ coarseCells isFine, qC i k) +
        fluxRegister isFine m dt qIf i

/-- Total external volume injected by fine sub-step sources and coarse-step sources. -/
def totalMultirateSources {n : Type*} [Fintype n]
    (isFine : n → Bool) (m : ℕ) (dt dT : ℝ)
    (bF : ℕ → n → ℝ) (bC : n → ℝ) : ℝ :=
  (∑ i ∈ fineCells isFine, ∑ s ∈ Finset.range m, dt * bF s i) +
    (∑ j ∈ coarseCells isFine, dT * bC j)

/-! ### Part 2: Coupled 1-Ring Implicit Buffer Positivity (`TM.4`) -/

/-- Validity bundle for a coupled 1-ring implicit multirate sub-stepping region
`A = Ω_F ∪ ∂Ω_C`: non-negative timestep, bed-anchored monotone stage-volume law `V_i`,
non-negative conductances `C`, and non-negative external inflows `b`. -/
structure CoupledBufferValid {n : Type*}
    (A : Finset n) (z : n → ℝ) (V : n → ℝ → ℝ) (m : ℕ) (dt : ℝ)
    (C : ℕ → n → n → ℝ) (b : ℕ → n → ℝ) : Prop where
  hDtNonneg : 0 ≤ dt
  hVZero : ∀ i ∈ A, V i (z i) = 0
  hVStrictNeg : ∀ i ∈ A, ∀ η, η < z i → V i η < 0
  hVNonnegAbove : ∀ i ∈ A, ∀ η, z i ≤ η → 0 ≤ V i η
  hCNonneg : ∀ s < m, ∀ i ∈ A, ∀ j ∈ A, 0 ≤ C s i j
  hBNonneg : ∀ s < m, ∀ i ∈ A, 0 ≤ b s i

/-- Casulli dry-upwind conductance condition: a cell below its bed elevation (`η i < z i`)
cannot send positive outflow to a strictly lower neighbor (`η j < η i`). -/
def IsDryUpwind {n : Type*} (A : Finset n) (z : n → ℝ) (C : n → n → ℝ) (η : n → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, η i < z i → η j < η i → C i j = 0

/-- Implicit coupled Casulli volume-balance equation on the active region `A = Ω_F ∪ ∂Ω_C`:
`V_i(η_i^{s+1}) + Δt ∑_{j ∈ A} C_{ij} (η_i^{s+1} - η_j^{s+1}) = V_i^{prev} + Δt b_i`. -/
def IsCoupledImplicitStep {n : Type*}
    (A : Finset n) (V : n → ℝ → ℝ) (dt : ℝ)
    (C : n → n → ℝ) (b Vprev ηNext : n → ℝ) : Prop :=
  ∀ i ∈ A,
    V i (ηNext i) + dt * ∑ j ∈ A, C i j * (ηNext i - ηNext j) = Vprev i + dt * b i

/-- Multi-step coupled 1-ring implicit trajectory over `m` sub-steps on `A = Ω_F ∪ ∂Ω_C`. -/
def IsCoupledImplicitTrajectory {n : Type*}
    (A : Finset n) (z : n → ℝ) (V : n → ℝ → ℝ) (m : ℕ) (dt : ℝ)
    (C : ℕ → n → n → ℝ) (b : ℕ → n → ℝ) (ηSeq : ℕ → n → ℝ) : Prop :=
  (∀ i ∈ A, 0 ≤ V i (ηSeq 0 i)) ∧
  (∀ s < m,
    IsDryUpwind A z (C s) (ηSeq (s + 1)) ∧
    IsCoupledImplicitStep A V dt (C s) (b s) (fun i => V i (ηSeq s i)) (ηSeq (s + 1)))

end FloodLeanAlgebraicTnnmgMultirate.MultirateFluxRegister
