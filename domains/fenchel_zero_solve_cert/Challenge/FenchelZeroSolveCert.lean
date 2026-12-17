module

public import FloodLeanFenchelZeroSolveCert.Spec.FenchelZeroSolveCert

/-! Frozen challenge statements for `FenchelZeroSolveCert` (`FC.1`–`FC.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

/-! ### `FC.1` — Casulli Energy Convexity & Uniqueness Under Non-Convex `V_i` -/

/-- FC.1a Casulli energy convexity and global root optimality requiring only monotone non-decreasing
storage `V_i = Ψ_i'` (no convexity assumption on `V_i`, surviving Control `C4`). Any root `η*` of
`V(η*) + L_C η* = b` is a global minimizer with exact Bregman + Laplacian-energy excess identity. -/
theorem casulliEnergy_convexOn_and_root_min {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b : ι → ℝ)
    (h : CasulliEnergyValid G Ψ V) :
    ConvexOn ℝ Set.univ (casulliEnergy G Ψ b) ∧
    ∀ ηStar : ι → ℝ, IsCasulliRoot G V b ηStar →
      (∀ η : ι → ℝ,
        casulliEnergy G Ψ b η - casulliEnergy G Ψ b ηStar =
          (∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i)) +
          (1 / 2) * laplacianEnergy G (fun i => η i - ηStar i)) ∧
      (∀ η : ι → ℝ, casulliEnergy G Ψ b ηStar ≤ casulliEnergy G Ψ b η) := sorry

/-- FC.1b Strict convexity and uniqueness of the global minimizer and root under coercivity
(`CasulliEnergyCoercive`). -/
theorem casulliEnergy_strictConvexOn_and_unique_root {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b : ι → ℝ)
    (h : CasulliEnergyCoercive G Ψ V) :
    StrictConvexOn ℝ Set.univ (casulliEnergy G Ψ b) ∧
    ∀ ηStar : ι → ℝ, IsCasulliRoot G V b ηStar →
      (∀ η : ι → ℝ, η ≠ ηStar → casulliEnergy G Ψ b ηStar < casulliEnergy G Ψ b η) ∧
      (∀ η : ι → ℝ, IsCasulliRoot G V b η → η = ηStar) := sorry

/-- FC.1c Control `C4` survival: piecewise-linear storage `c4StrictStorage` has decreasing segment
slopes (`A_1 = 10 > A_2 = 2`) and is explicitly NOT convex on `[0, ∞)`, yet is strictly monotone
with convex antiderivative `c4StrictPotential`, so `FC.1a` and `FC.1b` apply. -/
theorem c4_decreasing_slope_survives_fc1 :
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) c4StrictStorage ∧
    (∀ x : ℝ, HasDerivAt c4StrictPotential (c4StrictStorage x) x) ∧
    StrictMono c4StrictStorage := sorry

/-! ### `FC.2` — Fenchel–Rockafellar Flux-Space Primal–Dual Error Certificate -/

/-- FC.2a Exact `κ`-independent Fenchel–Rockafellar duality-gap upper bound: for any candidate
stage `η̂`, any admissible edge flux `q`, and any comparison stage `η` (in particular `η*`),
`Φ(η̂) - Φ(η) ≤ E_dual(η̂, q)`. -/
theorem fenchel_primal_dual_gap_bound {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ : ι → ℝ → ℝ) (b ηHat η : ι → ℝ) (q : E → ℝ)
    (h : FenchelDualAdmissible G Ψ b q) :
    casulliEnergy G Ψ b ηHat - casulliEnergy G Ψ b η ≤ fenchelDualGap G Ψ b ηHat q := sorry

/-- FC.2b Strong duality / tightness: at any exact root `η*` paired with exact Darcy flux
`q*_e = C_e Δ_e η*`, the flux is dual-admissible and the primal–dual gap vanishes identically. -/
theorem fenchel_primal_dual_gap_exact_at_root {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b ηStar : ι → ℝ)
    (h : CasulliEnergyValid G Ψ V)
    (hCPos : ∀ e : E, 0 < G.C e)
    (hRoot : IsCasulliRoot G V b ηStar) :
    let qStar : E → ℝ := fun e => G.C e * edgeGrad G ηStar e
    FenchelDualAdmissible G Ψ b qStar ∧ fenchelDualGap G Ψ b ηStar qStar = 0 := sorry

/-! ### `FC.3` — Zero-Solve Skipping Soundness -/

/-- FC.3 Zero-solve skipping soundness: if any untrusted candidate `(η̂, q)` passes the `O(|V|+|E|)`
dual-gap certificate `E_dual(η̂, q) ≤ ε`, then `(1/2) ‖η̂ - η*‖_{L_C}² ≤ ε` unconditionally and
`(1/2) ∑_{i ∈ W} m_i (η̂_i - η*_i)² ≤ ε` on wet cells `W`, with zero sparse linear solves. -/
theorem zero_solve_skip_soundness {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b ηHat ηStar : ι → ℝ) (q : E → ℝ) (ε : ℝ)
    (W : Finset ι) (z₀ m : ι → ℝ)
    (h : ZeroSolveCertValid G Ψ V b ηHat q ε W z₀ m)
    (hRoot : IsCasulliRoot G V b ηStar) :
    (1 / 2) * laplacianEnergy G (fun i => ηHat i - ηStar i) ≤ ε ∧
    ((∀ i ∈ W, z₀ i ≤ ηHat i ∧ z₀ i ≤ ηStar i) →
      (1 / 2) * ∑ i ∈ W, m i * (ηHat i - ηStar i) ^ 2 ≤ ε) := sorry

/-! ### `FC.4` — Componentwise Monotone Inexactness Lemma & Normwise Counterexample -/

/-- FC.4a Componentwise monotone inexactness lemma: for convex `V`, inverse-positive Jacobian
`A = D + T`, and `F(η) ≥ 0`, an inexact Newton step with `0 ≤ r ≤ F(η)` componentwise preserves
`F(η_next) ≥ r ≥ 0` and `η* ≤ η_next ≤ η` componentwise. -/
theorem inexact_newton_componentwise_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → ℝ → ℝ) (D : ι → ℝ) (T : ι → ι → ℝ) (b η ηStar δ r : ι → ℝ)
    (h : InexactNewtonValid V D T b η ηStar δ r) :
    (∀ i : ι, r i ≤ casulliResidual V T b (fun j => η j - δ j) i) ∧
    (∀ i : ι, 0 ≤ casulliResidual V T b (fun j => η j - δ j) i) ∧
    (∀ i : ι, ηStar i ≤ η i - δ i ∧ η i - δ i ≤ η i) := sorry

/-- FC.4b M-matrix inverse-positivity: every strictly diagonally dominant Z-matrix is
inverse-positive (`A v ≥ 0 → v ≥ 0`). -/
theorem sdd_zmatrix_invPos {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (h : SddZMatrix A) :
    InvPos A := sorry

/-- FC.4c Normwise-residual counterexample: for every `ε > 0`, there is a coupled 2-cell convex
Casulli system with strictly diagonally dominant Z-matrix Jacobian, strictly positive residual
`F(η) > 0`, and an inexact Newton step with arbitrarily small normwise residual `‖r‖₂² < ε²`
that violates BOTH `F(η_next) ≥ 0` and `η* ≤ η_next`. -/
theorem inexact_newton_normwise_counterexample (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Fin 2 → ℝ → ℝ) (D : Fin 2 → ℝ) (T : Fin 2 → Fin 2 → ℝ)
      (b η ηStar δ r : Fin 2 → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (V i)) ∧
      (∀ i, HasDerivAt (V i) (D i) (η i)) ∧
      SddZMatrix (jacobianMat D T) ∧
      (∀ i, casulliResidual V T b ηStar i = 0) ∧
      (∀ i, 0 < casulliResidual V T b η i) ∧
      (∀ i, matVec (jacobianMat D T) δ i = casulliResidual V T b η i - r i) ∧
      normSq r < ε ^ 2 ∧
      casulliResidual V T b (fun j => η j - δ j) 0 < 0 ∧
      η 0 - δ 0 < ηStar 0 := sorry

/-! ### `FC.5` — Brugnano–Sestini Singular-`T` Dry-Basin Trichotomy -/

/-- FC.5 Brugnano–Sestini singular-`T` dry-basin trichotomy: on a connected pure-Neumann closed
sub-basin (`∑ (L_C η)_i = 0`, dry below `z₀`), solvability of `V(η) + L_C η = b` is governed
strictly by total forcing `∑ b_i`: infeasible for `< 0`, non-unique infinite dry ray for `= 0`,
and unique solution (`∃!`) for `> 0`. -/
theorem dry_basin_trichotomy {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (z₀ b : ι → ℝ)
    (h : DryBasinValid G Ψ V z₀) :
    (∑ i : ι, b i < 0 → ¬ ∃ η : ι → ℝ, IsCasulliRoot G V b η) ∧
    (∑ i : ι, b i = 0 →
      (∃ η : ι → ℝ, IsCasulliRoot G V b η) ∧
      (∀ η : ι → ℝ, IsCasulliRoot G V b η →
        (∀ i : ι, η i ≤ z₀ i) ∧
        ∀ c : ℝ, 0 ≤ c → IsCasulliRoot G V b (fun i => η i - c)) ∧
      (∃ η₁ η₂ : ι → ℝ, η₁ ≠ η₂ ∧ IsCasulliRoot G V b η₁ ∧ IsCasulliRoot G V b η₂)) ∧
    (0 < ∑ i : ι, b i → ∃! η : ι → ℝ, IsCasulliRoot G V b η) := sorry

/-! ### `FC.6` — Computable `Rat` Checker Soundness & Derived Multi-Cell Verification -/

/-- FC.6a Soundness of the computable `Rat` checker `verifyZeroSolveGap` against `FC.2` and `FC.3`:
passing `verifyZeroSolveGap inst etaHat q eps = true` implies the real Fenchel dual gap, the
`L_C`-energy distance, and the weighted wet-cell `L²` error are all `≤ eps`. -/
theorem verifyZeroSolveGap_sound {n m : Nat}
    (inst : RatSubgridInstance n m)
    (etaHat : Fin n → Rat) (q : Fin m → Rat) (eps : Rat)
    (h : RatCheckerValid inst etaHat q eps)
    (ηStar : Fin n → ℝ)
    (hRoot : IsCasulliRoot (realGraph inst) (realV inst) (realRhs inst) ηStar) :
    fenchelDualGap (realGraph inst) (realPsi inst) (realRhs inst)
      (fun i => (etaHat i : ℝ)) (fun e => (q e : ℝ)) ≤ (eps : ℝ) ∧
    (1 / 2) * laplacianEnergy (realGraph inst) (fun i => (etaHat i : ℝ) - ηStar i) ≤ (eps : ℝ) ∧
    (∀ W : Finset (Fin n),
      (∀ i ∈ W, (inst.bed i : ℝ) ≤ (etaHat i : ℝ) ∧ (inst.bed i : ℝ) ≤ ηStar i) →
      (1 / 2) * ∑ i ∈ W, (inst.area i : ℝ) * ((etaHat i : ℝ) - ηStar i) ^ 2 ≤ (eps : ℝ)) := sorry

/-- FC.6b Computable rational checker verification (`norm_num`): the programmatically derived
5-cell heterogeneous sloping cascade with perturbed candidate `η̂ = η_ref ± 1/100` passes
`verifyZeroSolveGap` at tolerance `ε = 1 / 250` with zero linear solves. -/
theorem cascade5_checker_verified :
    verifyZeroSolveGap (mkCascadeNetwork 3) (mkCascadePred 3) (mkCascadeFlux 3) (1 / 250) = true := sorry

/-- FC.6c Real-valued `L_C`-energy error bound on the derived 5-cell sloping cascade obtained by
composing `verifyZeroSolveGap_sound` with `cascade5_checker_verified`. -/
theorem cascade5_zero_solve_error_bound (ηStar : Fin 5 → ℝ)
    (hRoot : IsCasulliRoot (realGraph (mkCascadeNetwork 3)) (realV (mkCascadeNetwork 3))
      (realRhs (mkCascadeNetwork 3)) ηStar) :
    (1 / 2) * laplacianEnergy (realGraph (mkCascadeNetwork 3))
      (fun i => (mkCascadePred 3 i : ℝ) - ηStar i) ≤ (1 / 250 : ℝ) := sorry

end FloodLeanFenchelZeroSolveCert
