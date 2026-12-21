module

public import FloodLeanEnsembleBatchedPrecond.Spec.EnsembleBatchedPrecond

/-! Frozen challenge statements for `EnsembleBatchedPrecond` (`EN.1`–`EN.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Finset

namespace FloodLeanEnsembleBatchedPrecond

/-! ### `EN.1` — Geometric-Mean Uniform Spectral Equivalence Across `B` Storms -/

/-- EN.1a Geometric-mean reference preconditioner `Ā` is symmetric, strictly diagonally dominant
M-matrix, and SPD, and satisfies the two-sided Loewner bound `(1 / √R) Ā ⪯ A^(s) ⪯ √R Ā` for every
storm `s ∈ Fin B`, implying uniform preconditioned Rayleigh condition number `≤ R`. -/
theorem ensemble_geometric_mean_spectral_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    (d : Fin B → ι → ℝ) (w : Fin B → ι → ι → ℝ)
    (dLo dHi : ι → ℝ) (wLo wHi : ι → ι → ℝ) (R : ℝ)
    (h : EnsembleBoxValid d w dLo dHi wLo wHi R) :
    let Abar := geomMeanMat dLo dHi wLo wHi
    SddMMatrix Abar (fun i => Real.sqrt (dLo i * dHi i)) ∧
    IsStrictPosDef Abar ∧
    (∀ b : Fin B, ∀ x : ι → ℝ,
      (1 / Real.sqrt R) * quadForm Abar x ≤ quadForm (casulliMat (d b) (w b)) x ∧
      quadForm (casulliMat (d b) (w b)) x ≤ Real.sqrt R * quadForm Abar x) ∧
    (∀ b : Fin B, ∀ x y : ι → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighRatio (casulliMat (d b) (w b)) Abar x /
        rayleighRatio (casulliMat (d b) (w b)) Abar y ≤ R) := sorry

/-! ### `EN.2` — Quadratic Minimax Optimality (`√R`) of the Geometric Mean -/

/-- EN.2a Scalar unique minimax optimality: over any positive interval `[aLo, aHi]`, the geometric
mean `m* = √(aLo * aHi)` uniquely minimizes the worst-case two-sided distortion
`max (m / aLo) (aHi / m)` with exact optimal value `√(aHi / aLo)`, strictly beating every
`m ≠ m*`. -/
theorem geometric_mean_unique_minimax (aLo aHi : ℝ)
    (h : PositiveRangeValid aLo aHi) :
    let mStar := Real.sqrt (aLo * aHi)
    max (mStar / aLo) (aHi / mStar) = Real.sqrt (aHi / aLo) ∧
    (∀ m : ℝ, 0 < m → Real.sqrt (aHi / aLo) ≤ max (m / aLo) (aHi / m)) ∧
    (∀ m : ℝ, 0 < m → m ≠ mStar → Real.sqrt (aHi / aLo) < max (m / aLo) (aHi / m)) := sorry

/-- EN.2b Monotone return-period quadratic condition-number bound: for monotone extreme hydraulic
operators `(dLo, wLo) ≤ (dHi, wHi)` spanning ratio `R ≥ 1`, the geometric-mean preconditioner `Ā`
sandwiches `(1 / √R) Ā ⪯ A_lo ⪯ Ā ⪯ A_hi ⪯ √R Ā`, giving Rayleigh condition number `≤ √R` for
both endpoints and for every one-sided intermediate storm (`A_lo ⪯ A^(s) ⪯ Ā` or
`Ā ⪯ A^(s) ⪯ A_hi`). -/
theorem monotone_return_period_sqrt_kappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dLo dHi : ι → ℝ) (wLo wHi : ι → ι → ℝ) (R : ℝ)
    (h : MonotoneEndpointsValid dLo dHi wLo wHi R) :
    let Abar := geomMeanMat dLo dHi wLo wHi
    let Alo := casulliMat dLo wLo
    let Ahi := casulliMat dHi wHi
    (∀ x : ι → ℝ, (1 / Real.sqrt R) * quadForm Abar x ≤ quadForm Alo x ∧
      quadForm Alo x ≤ quadForm Abar x) ∧
    (∀ x : ι → ℝ, quadForm Abar x ≤ quadForm Ahi x ∧
      quadForm Ahi x ≤ Real.sqrt R * quadForm Abar x) ∧
    (∀ x y : ι → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighRatio Alo Abar x / rayleighRatio Alo Abar y ≤ Real.sqrt R ∧
      rayleighRatio Ahi Abar x / rayleighRatio Ahi Abar y ≤ Real.sqrt R) := sorry

/-! ### `EN.3` — Counterexample: Arithmetic-Mean Preconditioning Degrades Linearly as `(1 + R) / 2` -/

/-- EN.3a Parametric 2×2 SPD SDD M-matrix counterexample: for every `R > 1`, there exist two
monotone 2-cell Casulli operators `A₁ ⪯ A₂` spanning ratio `R` such that the arithmetic-mean
preconditioner `A_arith = (A₁ + A₂) / 2` suffers exact Rayleigh condition ratio `(1 + R) / 2` on
`A₁`, whereas the geometric-mean preconditioner `A_geom` achieves `√R < (1 + R) / 2` on both `A₁`
and `A₂`. -/
theorem arithmetic_mean_linear_degradation (R : ℝ) (hR : 1 < R) :
    let d1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1
    let d2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else R
    let w0 : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let A1 := casulliMat d1 w0
    let A2 := casulliMat d2 w0
    let Aarith := arithMeanMat A1 A2
    let Ageom := geomMeanMat d1 d2 w0 w0
    let e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    rayleighRatio A1 Aarith e0 / rayleighRatio A1 Aarith e1 = (1 + R) / 2 ∧
    rayleighRatio A1 Ageom e0 / rayleighRatio A1 Ageom e1 = Real.sqrt R ∧
    rayleighRatio A2 Ageom e1 / rayleighRatio A2 Ageom e0 = Real.sqrt R ∧
    Real.sqrt R < (1 + R) / 2 := sorry

/-- EN.3b Concrete `R = 100` witness: arithmetic-mean preconditioning suffers condition number
`50.5` versus `10` for the geometric mean (over `5×` worse). -/
theorem arithmetic_mean_suboptimal_witness_R100 :
    let R : ℝ := 100
    let d1 : Fin 2 → ℝ := fun _ => 1
    let d2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else R
    let w0 : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let A1 := casulliMat d1 w0
    let A2 := casulliMat d2 w0
    let Aarith := arithMeanMat A1 A2
    let Ageom := geomMeanMat d1 d2 w0 w0
    let e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    rayleighRatio A1 Aarith e0 / rayleighRatio A1 Aarith e1 = 50.5 ∧
    rayleighRatio A1 Ageom e0 / rayleighRatio A1 Ageom e1 = 10 ∧
    5 * (rayleighRatio A1 Ageom e0 / rayleighRatio A1 Ageom e1) <
      rayleighRatio A1 Aarith e0 / rayleighRatio A1 Aarith e1 := sorry

/-! ### `EN.4` — Shared Max-Envelope Boolean-`P` M-Matrix & Mass Conservation Across All `B` Storms -/

/-- EN.4 Simultaneous multi-storm Galerkin preservation: a single surjective Boolean aggregation
map `agg : ι → κ` (prolongator `P`) preserves symmetry, SDD M-matrix structure, SPD, exact coarse
Laplacian discrete volume conservation `1ᵀ (Pᵀ T^(s) P) = 0ᵀ`, exact total storage conservation,
and exact constant near-nullspace simultaneously for EVERY storm `s ∈ Fin B`. -/
theorem shared_boolean_P_m_matrix_and_mass_conservation
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {B : ℕ}
    (agg : ι → κ) (d : Fin B → ι → ℝ) (w : Fin B → ι → ι → ℝ)
    (h : SharedHierarchyValid agg d w) :
    ∀ b : Fin B,
      let As := casulliMat (d b) (w b)
      let Ts := lapMat (w b)
      SddMMatrix (boolGalerkin As agg) (coarseStorage (d b) agg) ∧
      IsStrictPosDef (boolGalerkin As agg) ∧
      (∀ J : κ, ∑ I : κ, boolGalerkin Ts agg I J = 0) ∧
      (∑ I : κ, coarseStorage (d b) agg I = ∑ i : ι, d b i) ∧
      (∀ c : ℝ, quadForm (boolGalerkin As agg) (fun _ => c) = c ^ 2 * ∑ i : ι, d b i) := sorry

/-! ### `EN.5` — Counterexample: Dry-Edge Zero-Envelope Blowup Witnesses -/

/-- EN.5a Parametric 2-cell dry-edge preconditioner blowup: if a reference matrix `Abar` omits an
edge that is dry in the template storm (`w = 0`) but active with conductance `W > 0` in another
storm `Astorm`, the preconditioned Rayleigh quotient on `x = (1, -1)` equals `1 + 2 W` (unbounded
as `W → ∞`, reaching `2,000,001` at `W = 10⁶`). -/
theorem dry_edge_zero_envelope_precond_blowup (W : ℝ) (hW : 0 < W) :
    let d : Fin 2 → ℝ := fun _ => 1
    let wDry : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let wWet : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then W else 0
    let Abar := casulliMat d wDry
    let Astorm := casulliMat d wWet
    let xPlus : Fin 2 → ℝ := fun _ => 1
    let xMinus : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    rayleighRatio Astorm Abar xPlus = 1 ∧
    rayleighRatio Astorm Abar xMinus = 1 + 2 * W ∧
    (W = 1000000 → rayleighRatio Astorm Abar xMinus = 2000001) := sorry

/-- EN.5b Parametric 3-cell non-envelope coarse-grid approximation blowup: a single-storm Boolean
aggregation `aggBad` built when edge `(0, 1)` is dry merges `{1, 2}` and splits `{0, 1}`. When
storm 2 activates strong coupling `W > 0` on edge `(0, 1)` (with large channel storage `d₂ = W`),
the fine vector `v = (1, 1, 0)` has `vᵀ A^(2) v = 2`, yet EVERY coarse vector `y : Fin 2 → ℝ`
suffers AMG two-grid approximation ratio `‖v - P_bad y‖_{D_A}² / (vᵀ A^(2) v) ≥ W / 4`, whereas
max-envelope aggregation `aggEnv` (`{0, 1}, {2}`) represents `v` with exact error `0`. -/
theorem dry_edge_non_envelope_coarse_blowup (W : ℝ) (hW : 0 < W) :
    let d2 : Fin 3 → ℝ := fun i => if i.val = 2 then W else 1
    let w2 : Fin 3 → Fin 3 → ℝ := fun i j =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then W else 0
    let A2 := casulliMat d2 w2
    let aggBad : Fin 3 → Fin 2 := fun i => if i.val = 0 then 0 else 1
    let aggEnv : Fin 3 → Fin 2 := fun i => if i.val = 2 then 1 else 0
    let v : Fin 3 → ℝ := fun i => if i.val = 2 then 0 else 1
    quadForm A2 v = 2 ∧
    (∀ y : Fin 2 → ℝ,
      W / 4 ≤ diagNormSq A2 (fun i => v i - boolProlong aggBad y i) / quadForm A2 v) ∧
    (∃ y : Fin 2 → ℝ,
      diagNormSq A2 (fun i => v i - boolProlong aggEnv y i) = 0) := sorry

/-! ### `EN.6` — `G`-Cluster Logarithmic Partitioning Bound & Computable `Rat` Checker -/

/-- EN.6a `G`-cluster logarithmic partitioning bound: partitioning `[1, R]` into `G ≥ 1` equal
log-ratio clusters yields per-cluster ratio `γ = R^(1/G) ≥ 1` with `γ^G = R`, geometric-mean
distortion `√γ = R^(1/(2G))`, full coverage of every `a ∈ [1, R]` within factor `R^(1/(2G))` of
its cluster geometric midpoint, and strict improvement `R^(1/(2G)) < √R` whenever `1 < R` and
`1 < G`. -/
theorem log_cluster_partition_bound (G : ℕ) (R : ℝ)
    (h : LogClusterValid G R) :
    let γ := R ^ (1 / (G : ℝ))
    1 ≤ γ ∧
    γ ^ G = R ∧
    Real.sqrt γ = R ^ (1 / (2 * (G : ℝ))) ∧
    (∀ a : ℝ, 1 ≤ a → a ≤ R →
      ∃ k : Fin G,
        let bLo := R ^ ((k.val : ℝ) / (G : ℝ))
        let bHi := R ^ (((k.val : ℝ) + 1) / (G : ℝ))
        let mK := Real.sqrt (bLo * bHi)
        bLo ≤ a ∧ a ≤ bHi ∧
        (1 / R ^ (1 / (2 * (G : ℝ)))) * mK ≤ a ∧
        a ≤ R ^ (1 / (2 * (G : ℝ))) * mK) ∧
    (1 < R → 1 < G → R ^ (1 / (2 * (G : ℝ))) < Real.sqrt R) := sorry

/-- EN.6b Soundness of the computable `Rat` ensemble verifier `verifyEnsembleCert`: passing
`verifyEnsembleCert inst sBound R = true` proves `EnsembleBoxValid`, exact equality of the rational
and real geometric-mean preconditioners, two-sided `(1 / sBound) .. sBound` spectral equivalence
across all `B` storms, and `≤ sBound` endpoint Rayleigh condition bounds. -/
theorem verifyEnsembleCert_sound {n B : Nat}
    (inst : RatEnsembleInstance n B) (sBound R : Rat)
    (h : RatEnsembleCertValid inst sBound R) :
    let Abar := casulliMat (realDGeom inst) (realWGeom inst)
    EnsembleBoxValid (realD inst) (realW inst) (realDLo inst) (realDHi inst)
      (realWLo inst) (realWHi inst) (R : ℝ) ∧
    geomMeanMat (realDLo inst) (realDHi inst) (realWLo inst) (realWHi inst) = Abar ∧
    (∀ b : Fin B, ∀ x : Fin n → ℝ,
      (1 / (sBound : ℝ)) * quadForm Abar x ≤ quadForm (casulliMat (realD inst b) (realW inst b)) x ∧
      quadForm (casulliMat (realD inst b) (realW inst b)) x ≤ (sBound : ℝ) * quadForm Abar x) ∧
    (∀ x y : Fin n → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighRatio (casulliMat (realDLo inst) (realWLo inst)) Abar x /
        rayleighRatio (casulliMat (realDLo inst) (realWLo inst)) Abar y ≤ (sBound : ℝ) ∧
      rayleighRatio (casulliMat (realDHi inst) (realWHi inst)) Abar x /
        rayleighRatio (casulliMat (realDHi inst) (realWHi inst)) Abar y ≤ (sBound : ℝ)) := sorry

/-- EN.6c Kernel-checked rational verification (`norm_num`): the programmatically derived 4-cell,
4-storm coupled return-period watershed (`mkReturnPeriodEnsemble`, `R = 100`, `√R = 10`) passes
`verifyEnsembleCert`. -/
theorem returnPeriod4_checker_verified :
    verifyEnsembleCert mkReturnPeriodEnsemble 10 100 = true := sorry

/-- EN.6d Derived 4-cell, 4-storm coupled watershed comparison: composing `verifyEnsembleCert_sound`
and `returnPeriod4_checker_verified` establishes uniform `1/10 .. 10` spectral equivalence across
all 4 return-period storms and endpoint condition number `≤ 10` for the geometric-mean
preconditioner, while the arithmetic-mean preconditioner `(A_lo + A_hi) / 2` suffers Rayleigh
condition ratio `50.5` on the 10-year storm. -/
theorem returnPeriod4_geom_beats_arith_bound :
    let inst := mkReturnPeriodEnsemble
    let Abar := casulliMat (realDGeom inst) (realWGeom inst)
    let Alo := casulliMat (realDLo inst) (realWLo inst)
    let Ahi := casulliMat (realDHi inst) (realWHi inst)
    let Aarith := arithMeanMat Alo Ahi
    let e0 : Fin 4 → ℝ := fun i => if i.val = 0 then 1 else 0
    let e3 : Fin 4 → ℝ := fun i => if i.val = 3 then 1 else 0
    (∀ b : Fin 4, ∀ x : Fin 4 → ℝ,
      (1 / 10 : ℝ) * quadForm Abar x ≤ quadForm (casulliMat (realD inst b) (realW inst b)) x ∧
      quadForm (casulliMat (realD inst b) (realW inst b)) x ≤ 10 * quadForm Abar x) ∧
    (∀ x y : Fin 4 → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighRatio Alo Abar x / rayleighRatio Alo Abar y ≤ 10 ∧
      rayleighRatio Ahi Abar x / rayleighRatio Ahi Abar y ≤ 10) ∧
    rayleighRatio Alo Aarith e0 / rayleighRatio Alo Aarith e3 = 50.5 := sorry

end FloodLeanEnsembleBatchedPrecond
