module

public import FloodLeanWettingFrontNlPredictor.Spec.WettingFrontNlPredictor

/-! Frozen challenge statements for `WettingFrontNlPredictor` (`WF.1`–`WF.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset

namespace FloodLeanWettingFrontNlPredictor

/-! ### `WF.1` — Explicit Sliver Overshoot Counterexample & `IC.5` Zero-Support Obstruction -/

/-- WF.1a Explicit hypothesis-free counterexample on a high-Fourier breakline sliver cell
(`A = 50`, `w = 100000`, `Fo = 2000`, `zmin = 0`, wet neighbor `z_nbr = 2`): 1-step explicit
flux extrapolation `z_exp = zmin + w * (z_nbr - zmin) / A` yields `z_exp = 4000 > 1000 * z_nbr`
(`2000x` overshoot above the wet neighbor), whereas point-implicit `NL-Jacobi-WFP` yields
`z_wfp = 4000 / 2001 ∈ (0, 2)` with zero overshoot. -/
theorem explicit_wfp_sliver_overshoot_counterexample :
    let A : ℝ := 50
    let w : ℝ := 100000
    let zmin : ℝ := 0
    let zNbr : ℝ := 2
    let dV_exp : ℝ := w * (zNbr - zmin)
    let z_exp : ℝ := zmin + dV_exp / A
    let z_wfp : ℝ := (w * zNbr + A * zmin) / (A + w)
    w / A = 2000 ∧
    z_exp = 4000 ∧
    1000 * zNbr < z_exp ∧
    z_wfp = 4000 / 2001 ∧
    zmin < z_wfp ∧
    z_wfp < zNbr ∧
    1999 / 1000 < z_wfp := sorry

/-- WF.1b `IC.5` Zero-Support Wetting-Front Obstruction: any linear subspace predictor
`z0 + ∑_k c_k U_k` whose basis modes vanish on a newly-wetting cell `i₀` leaves cell `i₀`
strictly frozen at `z0 i₀` for every coefficient vector `c`. -/
theorem pod_zero_support_obstruction {n m : Nat}
    (z0 : Fin n → ℝ) (U : Fin m → Fin n → ℝ) (i₀ : Fin n)
    (h : ZeroSupportValid U i₀) :
    ∀ c : Fin m → ℝ, z0 i₀ + ∑ k : Fin m, c k * U k i₀ = z0 i₀ := sorry

/-! ### `WF.2` — `NL-Jacobi-WFP` Strict Monotonicity, Unique Invertibility & Isotonicity -/

/-- WF.2a Scalar point-implicit strict monotonicity and bijectivity: for any continuous monotone
storage `V` and diagonal conductance `T_ii ≥ 0` satisfying `PointImplicitValid V T_ii`,
`φ(z) = V(z) + T_ii * z` is strictly increasing, bijective, and uniquely invertible on `ℝ`. -/
theorem pointImplicit_strictMono_and_bijective
    (V : ℝ → ℝ) (Tii : ℝ) (h : PointImplicitValid V Tii) :
    StrictMono (pointImplicitPhi V Tii) ∧
    Function.Bijective (pointImplicitPhi V Tii) ∧
    ∀ β : ℝ, ∃! z : ℝ, pointImplicitPhi V Tii z = β := sorry

/-- WF.2b Finite multi-knot piecewise-linear subgrid table well-posedness and exact computable
`Rat` inversion: for any valid `RatPwlTable` and `Tii > 0`, `z ↦ realPwlEval tab z + Tii * z`
is continuous, strictly increasing, bijective, and inverted identically by `ratPwlPhiInv`. -/
theorem pwl_pointImplicit_strictMono_and_inv
    (tab : RatPwlTable) (Tii : Rat) (h : RatPwlPhiValid tab Tii) :
    Continuous (realPwlEval tab) ∧
    Monotone (realPwlEval tab) ∧
    StrictMono (pointImplicitPhi (realPwlEval tab) (Tii : ℝ)) ∧
    Function.Bijective (pointImplicitPhi (realPwlEval tab) (Tii : ℝ)) ∧
    (∀ β : Rat, ratPwlPhi tab Tii (ratPwlPhiInv tab Tii β) = β) ∧
    (∀ z : Rat, ratPwlPhiInv tab Tii (ratPwlPhi tab Tii z) = z) ∧
    (∀ β : Rat,
      pointImplicitPhi (realPwlEval tab) (Tii : ℝ) (ratPwlPhiInv tab Tii β : ℝ) = (β : ℝ)) := sorry

/-- WF.2c Isotonicity (order-preservation) of the multi-cell `NL-Jacobi-WFP` operator:
if `z₁ ≤ z₂` componentwise, then `nlJacobiStep V w b z₁ ≤ nlJacobiStep V w b z₂` componentwise. -/
theorem nlJacobiStep_monotone {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (h : NlJacobiSystemValid V w) :
    ∀ z₁ z₂ : Fin n → ℝ, (∀ j, z₁ j ≤ z₂ j) →
      ∀ i : Fin n, nlJacobiStep V w b z₁ i ≤ nlJacobiStep V w b z₂ i := sorry

/-! ### `WF.3` — Unconditional Discrete Maximum Principle (Overshoot-Free at Arbitrary `Fo`) -/

/-- WF.3a Unconditional Discrete Maximum Principle for zero-source `NL-Jacobi-WFP`: for any
non-negative conductances `w i j ≥ 0` (arbitrary Fourier number `Fo → ∞`), every updated stage
satisfies `L ≤ z_i^WFP ≤ U` whenever `∀ j, L ≤ z_j ≤ U`, and in particular
`min_j z_j ≤ z_i^WFP ≤ max_j z_j`. -/
theorem nlJacobi_unconditional_dmp {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (h : NlJacobiSystemValid V w) :
    ∀ i : Fin n,
      (∀ L U : ℝ, (∀ j : Fin n, L ≤ z j ∧ z j ≤ U) →
        L ≤ nlJacobiStepZeroSource V w z i ∧ nlJacobiStepZeroSource V w z i ≤ U) ∧
      (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ z ≤ nlJacobiStepZeroSource V w z i ∧
        nlJacobiStepZeroSource V w z i ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ z) := sorry

/-- WF.3b Concrete `Fo = 10^12` sliver witness: even at extreme Fourier number `Fo = 10^12`
(`A = 1`, `w = 10^12`, `z₀ = 0`, `z₁ = 2`), the `NL-Jacobi-WFP` update has zero overshoot
(`0 < z₀^WFP < 2`). -/
theorem nlJacobi_fo_1e12_sliver_no_overshoot :
    let A : ℝ := 1
    let w : ℝ := 10 ^ 12
    let z0 : ℝ := 0
    let z1 : ℝ := 2
    let zWfp : ℝ := (w * z1 + A * z0) / (A + w)
    w / A = 10 ^ 12 ∧
    A * zWfp + w * zWfp = A * z0 + w * z1 ∧
    z0 < zWfp ∧
    zWfp < z1 := sorry

/-! ### `WF.4` — Strict 1-Ring Wetting Guarantee (Defeating `IC.5`) -/

/-- WF.4 Strict 1-ring wetting guarantee: for any dry cell `i` (`z i = zmin i`) with active-face
dry-sill consistency, non-negative source `S i ≥ 0`, and at least one wet neighbor `j ≠ i` with
`w i j > 0` and `z j > zmin i`, `NL-Jacobi-WFP` strictly wets cell `i` (`zmin i < z_i^WFP`)
before linear solve #1. -/
theorem nlJacobi_strict_one_ring_wetting {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (zmin z S : Fin n → ℝ) (i : Fin n)
    (h : DryCellWettingValid V w zmin z S i) :
    zmin i < nlJacobiStep V w (fun k => V k (z k) + S k) z i := sorry

/-! ### `WF.5` — Rising-Limb Sub-Solution Sandwich & `Front-ASPIN-Lite` Local Cluster Theorem -/

/-- WF.5a Rising-limb monotone sub-solution sandwich: under `z0 ≤ zStar`, exact global Casulli
root `G(zStar) = 0`, and sub-solution `G(z0) ≤ 0`, iterating `𝓙 = nlJacobiStep V w b` preserves
the exact monotone sandwich `z0 ≤ 𝓙^m(z0) ≤ 𝓙^{m+1}(z0) ≤ zStar` for every `m : ℕ` (and in
particular for all `m ≥ 1`). -/
theorem rising_limb_subsolution_sandwich {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (b z0 zStar : Fin n → ℝ)
    (h : RisingLimbSubsolutionValid V w b z0 zStar) :
    ∀ m : Nat,
      (∀ i : Fin n, z0 i ≤ (nlJacobiStep V w b)^[m] z0 i) ∧
      (∀ i : Fin n, (nlJacobiStep V w b)^[m] z0 i ≤ (nlJacobiStep V w b)^[m + 1] z0 i) ∧
      (∀ i : Fin n, (nlJacobiStep V w b)^[m] z0 i ≤ zStar i) := sorry

/-- WF.5b `Front-ASPIN-Lite` local nonlinear cluster existence, uniqueness, and rising-limb
sandwich: on any front subset `S` with exterior coupling or strict storage, there exists a
unique local solution `zS` agreeing with `z0` outside `S` and solving `G_i(zS) = 0` on `S`,
and it satisfies the exact sandwich `z0 ≤ zS ≤ zStar`. -/
theorem front_aspin_local_existence_uniqueness_sandwich {n : Nat}
    (S : Finset (Fin n)) (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z0 zStar : Fin n → ℝ) (h : FrontAspinValid S V w b z0 zStar) :
    ∃! zS : Fin n → ℝ,
      (∀ i : Fin n, i ∉ S → zS i = z0 i) ∧
      (∀ i : Fin n, i ∈ S → casulliResidual V w b zS i = 0) ∧
      (∀ i : Fin n, z0 i ≤ zS i ∧ zS i ≤ zStar i) := sorry

/-! ### `WF.6` — Computable `Rat` `NL-Jacobi-WFP` Verifier Soundness & `Fo = 2,000` Sliver Examples -/

/-- WF.6a Soundness of the computable `Rat` multi-cell `NL-Jacobi-WFP` solver against `WF.3`:
whenever `verifyRatWfpInstance inst = true`, the exact rational output `ratNlJacobiStep inst`
coincides with the real operator `nlJacobiStepZeroSource` and satisfies the unconditional
Discrete Maximum Principle `min_j z_j ≤ z_i^WFP ≤ max_j z_j` on every cell. -/
theorem ratNlJacobiStep_sound {n : Nat}
    (inst : RatWfpInstance n) (h : RatWfpValid inst) :
    NlJacobiSystemValid (realTables inst) (realWeights inst) ∧
    (∀ i : Fin n,
      (ratNlJacobiStep inst i : ℝ) =
        nlJacobiStepZeroSource (realTables inst) (realWeights inst) (realStage inst) i) ∧
    (∀ i : Fin n,
      Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (realStage inst) ≤ (ratNlJacobiStep inst i : ℝ) ∧
      (ratNlJacobiStep inst i : ℝ) ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (realStage inst)) := sorry

/-- WF.6b Soundness of the computable `Rat` wetting checker against `WF.4`: whenever
`verifyRatWfpWetting inst i = true`, the exact rational update `ratNlJacobiStep inst i` equals
the real point-implicit update and strictly wets dry cell `i` above its bed `(inst.tables i).z0`. -/
theorem ratNlJacobiStep_wetting_sound {n : Nat}
    (inst : RatWfpInstance n) (i : Fin n) (h : RatWfpWettingValid inst i) :
    (ratNlJacobiStep inst i : ℝ) =
      nlJacobiStep (realTables inst) (realWeights inst)
        (fun k => realTables inst k (realStage inst k) + realSource inst k) (realStage inst) i ∧
    ((inst.tables i).z0 : ℝ) < (ratNlJacobiStep inst i : ℝ) := sorry

/-- WF.6c Concrete `Fo = 2,000` sliver wetting-front verification via exact computable `Rat`
execution: verifies BOTH the 2-cell `Fo = 2,000` sliver (`mkSliverFront2 50 100000 2` yielding
`4000 / 2001 ∈ (0, 2)`) and the 3-cell multi-knot `10x` subgrid notch sliver
(`mkNotchSliverFront3` yielding `4009 / 2010 ∈ (1, 2)`, crossing the `z = 1` notch kink with
zero overshoot and strict 1-ring wetting). -/
theorem sliver_fo2000_rat_verified :
    verifyRatWfpInstance (mkSliverFront2 50 100000 2) = true ∧
    verifyRatWfpWetting (mkSliverFront2 50 100000 2) 0 = true ∧
    ratNlJacobiStep (mkSliverFront2 50 100000 2) 0 = 4000 / 2001 ∧
    (0 : ℝ) < (ratNlJacobiStep (mkSliverFront2 50 100000 2) 0 : ℝ) ∧
    (ratNlJacobiStep (mkSliverFront2 50 100000 2) 0 : ℝ) < 2 ∧
    verifyRatWfpInstance mkNotchSliverFront3 = true ∧
    verifyRatWfpWetting mkNotchSliverFront3 0 = true ∧
    ratNlJacobiStep mkNotchSliverFront3 0 = 4009 / 2010 ∧
    (1 : ℝ) < (ratNlJacobiStep mkNotchSliverFront3 0 : ℝ) ∧
    (ratNlJacobiStep mkNotchSliverFront3 0 : ℝ) < 2 := sorry

end FloodLeanWettingFrontNlPredictor
