module

public import FloodLeanCourantGpuMpAgmg.Spec.MixedPrecisionFcgPrecond

/-! Frozen challenge statements for `MixedPrecisionFcgPrecond`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond

/-- MP.1 Outer true-residual root-distance bound with engine acceptance slack `cAcc ≥ 0`
(e.g., `cAcc = 1.05` in the coarse-grid solver): if `‖b - A x‖₂² ≤ cAcc * (τ * normB)²` for a
`lam`-coercive operator `A`, then `lam² * ‖x - x*‖₂² ≤ cAcc * (τ * normB)²`, independently
of the preconditioner's internal precision or variability. -/
theorem fp64_true_residual_error_bound {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar : n → ℝ) (lam cAcc τ normB : ℝ)
    (hCoerc : Coercive A lam)
    (hAcc : 0 ≤ cAcc)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hRes : normSq (fun i => b i - matVec A x i) ≤ cAcc * (τ * normB) ^ 2) :
    lam ^ 2 * normSq (fun i => x i - xStar i) ≤ cAcc * (τ * normB) ^ 2 := sorry

/-- MP.2 Galerkin coarsening `A_c = Pᵀ A P` preserves symmetry and strict positive definiteness
for any full-column-rank prolongator `P`. -/
theorem galerkin_preserves_symmetry_spd {n m : Type*} [Fintype n] [Fintype m]
    (A : n → n → ℝ) (P : n → m → ℝ)
    (hSymm : IsSymmetric A) (hSPD : IsStrictPosDef A) (hRank : FullColRank P) :
    IsSymmetric (galerkinMat A P) ∧ IsStrictPosDef (galerkinMat A P) := sorry

/-- MP.3 Boolean-aggregation Galerkin preserves the symmetric SDD M-matrix structure with
exact coarse diagonal-dominance margin `D_c(I) = ∑_{agg i = I} D_i > 0` for any surjective
aggregation map `agg : n → m`. -/
theorem bool_galerkin_preserves_sdd_m_matrix {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : n → n → ℝ) (D : n → ℝ) (agg : n → m)
    (hSDD : SddMMatrix A D)
    (hSurj : Function.Surjective agg) :
    SddMMatrix (boolGalerkin A agg) (coarseMargin D agg) := sorry

/-- MP.4 Row-normalized coarse matrix bounds (matching `D⁻¹ A` storage in the coarse-grid solver):
for any SDD M-matrix `Ac` with margin `Dc`, every diagonal entry is positive, every off-diagonal
row-normalized entry lies in `(-1, 0]`, and the off-diagonal row sum of magnitudes is strictly
less than `1`: `∑_{J ≠ I} |Ac I J / Ac I I| < 1`. -/
theorem sdd_m_matrix_row_norm_bounded {m : Type*} [Fintype m] [DecidableEq m]
    (Ac : m → m → ℝ) (Dc : m → ℝ)
    (hSDD : SddMMatrix Ac Dc) :
    (∀ I, 0 < Ac I I) ∧
    (∀ I J, I ≠ J → -1 < Ac I J / Ac I I ∧ Ac I J / Ac I I ≤ 0) ∧
    (∀ I, ∑ J ∈ Finset.univ.erase I, |Ac I J / Ac I I| < 1) := sorry

/-- MP.5 Exact single-step `A`-energy line-search identity along any direction `d` with
`dᵀ A d ≠ 0`: `‖e_next‖_A² = ‖e‖_A² - ⟨r, d⟩² / (dᵀ A d)`. -/
theorem fcg_line_search_energy_identity {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar d : n → ℝ)
    (hSymm : IsSymmetric A)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hDen : quadForm A d ≠ 0) :
    quadForm A (fun i => fcgNext A x (fun k => b k - matVec A x k) d i - xStar i) =
      quadForm A (fun i => x i - xStar i) -
        (dot (fun k => b k - matVec A x k) d) ^ 2 / quadForm A d := sorry

/-- MP.6 Strict single-step `A`-energy descent along any nonzero direction `d` satisfying
`⟨r, d⟩ ≠ 0` (including directions produced by variable or non-symmetric preconditioners). -/
theorem fcg_line_search_strict_descent {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar d : n → ℝ)
    (hSymm : IsSymmetric A) (hSPD : IsStrictPosDef A)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hDNe : ∃ i, d i ≠ 0)
    (hDotNe : dot (fun k => b k - matVec A x k) d ≠ 0) :
    quadForm A (fun i => fcgNext A x (fun k => b k - matVec A x k) d i - xStar i) <
      quadForm A (fun i => x i - xStar i) := sorry

end FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond
