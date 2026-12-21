module

public import FloodLeanEnsembleBatchedPrecond.Spec.EnsembleBatchedPrecond
public import FloodLeanEnsembleBatchedPrecond.Proof.Common

/-!
Proof plan — `EnsembleBatchedPrecond` (`EN.1`–`EN.6`)
Strategy: Compose the reusable quadratic-form, geometric-mean, and Boolean Galerkin primitives from
`Proof/Common.lean` to prove all six theorem families:
- `EN.1` (`ensemble_geometric_mean_spectral_equiv`): apply `geom_mean_bounds_of_box`,
  `quadForm_casulliMat_monotone`, `casulliMat_sddMMatrix`, `casulliMat_isStrictPosDef`, and
  `rayleighRatio_div_le_of_spectral_bounds`.
- `EN.2` (`geometric_mean_unique_minimax`, `monotone_return_period_sqrt_kappa`): prove exact
  minimax optimality via the product invariant `(m / aLo) * (aHi / m) = aHi / aLo`, then lift to
  Loewner-ordered endpoint hydraulic operators for `κ ≤ √R`.
- `EN.3` (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`): evaluate
  exact 2×2 Rayleigh quotients on basis modes `e₀, e₁` and prove `√R < (1 + R) / 2` via
  `(√R - 1)² > 0`.
- `EN.4` (`shared_boolean_P_m_matrix_and_mass_conservation`): apply `boolGalerkin_casulliMat_eq`,
  `boolGalerkin_lapMat_eq`, `casulliMat_sddMMatrix`, `casulliMat_isStrictPosDef`,
  `sum_lapMat_col_zero`, `sum_coarseStorage_eq`, and `quadForm_casulliMat_eq` uniformly over
  `b : Fin B`.
- `EN.5` (`dry_edge_zero_envelope_precond_blowup`, `dry_edge_non_envelope_coarse_blowup`): evaluate
  exact 2×2 Rayleigh blowup `1 + 2 W` and exact 3×3 AMG diagonal-norm lower bound `W / 4` via
  completing the square `(1 - y₁)² + y₁² ≥ 1 / 2`.
- `EN.6` (`log_cluster_partition_bound`, `verifyEnsembleCert_sound`, `returnPeriod4_checker_verified`,
  `returnPeriod4_geom_beats_arith_bound`): prove `G`-cluster log-ratio covering via `Finset.max'`,
  bridge `verifyEnsembleCert` through `finAll_eq_true_iff` to `EN.1`/`EN.2b`, discharge the 4-cell
  4-storm coupled watershed by kernel `decide`, and compute its exact `50.5` arithmetic-mean ratio.
Paired L2 probes: PENDING-L2 (see `Spec/EnsembleBatchedPrecond.lean` Abstraction & Placeholder Ledger).
first_unjustified_step: Whether dynamic wet-union clustering on real 2D meshes keeps intra-cluster
dynamic range bounded without frequent re-factorization and whether FP64 BLAS-3 TRSM/GEMM achieves
the projected roofline throughput (both PENDING-L2; outside exact-arithmetic L1).
-/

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
        rayleighRatio (casulliMat (d b) (w b)) Abar y ≤ R) := by
  intro Abar
  have hRPos : 0 < R := by linarith [h.hRGeOne]
  have hSqrtRPos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  have hDBarPos : ∀ i, 0 < Real.sqrt (dLo i * dHi i) := fun i =>
    Real.sqrt_pos.mpr (mul_pos (h.hDLoPos i) (lt_of_lt_of_le (h.hDLoPos i) (h.hDLoLeHi i)))
  have hWBarNN : ∀ i j, 0 ≤ Real.sqrt (wLo i j * wHi i j) := fun _ _ => Real.sqrt_nonneg _
  have hWBarSymm : IsSymmetric (fun i j => Real.sqrt (wLo i j * wHi i j)) := by
    intro i j
    dsimp only
    rw [h.hWLoSymm i j, h.hWHiSymm i j]
  have hSdd : SddMMatrix Abar (fun i => Real.sqrt (dLo i * dHi i)) :=
    casulliMat_sddMMatrix _ _ hDBarPos hWBarNN hWBarSymm
  have hSpd : IsStrictPosDef Abar :=
    casulliMat_isStrictPosDef _ _ hDBarPos hWBarNN hWBarSymm
  have hSpec : ∀ b : Fin B, ∀ x : ι → ℝ,
      (1 / Real.sqrt R) * quadForm Abar x ≤ quadForm (casulliMat (d b) (w b)) x ∧
      quadForm (casulliMat (d b) (w b)) x ≤ Real.sqrt R * quadForm Abar x := by
    intro b x
    constructor
    · exact quadForm_casulliMat_monotone (1 / Real.sqrt R) _ (d b) _ (w b)
        hWBarSymm (h.hWSymm b)
        (fun i =>
          le_trans
            (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLoLeHi i) (h.hDRatio i)).1
            (h.hDBnd b i).1)
        (fun i j =>
          le_trans
            (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLoLeHi i j) (h.hWRatio i j)).1
            (h.hWBnd b i j).1)
        x
    · have hUp :
          (1 / Real.sqrt R) * quadForm (casulliMat (d b) (w b)) x ≤ quadForm Abar x :=
        quadForm_casulliMat_monotone (1 / Real.sqrt R) (d b) _ (w b) _
          (h.hWSymm b) hWBarSymm
          (fun i => by
            have hhi :=
              (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLoLeHi i) (h.hDRatio i)).2.2.2
            have hb : d b i ≤ Real.sqrt R * Real.sqrt (dLo i * dHi i) := le_trans (h.hDBnd b i).2 hhi
            rw [one_div, inv_mul_le_iff₀ hSqrtRPos]
            exact hb)
          (fun i j => by
            have hhi :=
              (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLoLeHi i j) (h.hWRatio i j)).2.2.2
            have hb : w b i j ≤ Real.sqrt R * Real.sqrt (wLo i j * wHi i j) := le_trans (h.hWBnd b i j).2 hhi
            rw [one_div, inv_mul_le_iff₀ hSqrtRPos]
            exact hb)
          x
      have hMul := mul_le_mul_of_nonneg_left hUp (le_of_lt hSqrtRPos)
      have hCancel : Real.sqrt R * ((1 / Real.sqrt R) * quadForm (casulliMat (d b) (w b)) x) =
          quadForm (casulliMat (d b) (w b)) x := by
        field_simp [ne_of_gt hSqrtRPos]
      linarith
  have hCond : ∀ b : Fin B, ∀ x y : ι → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighRatio (casulliMat (d b) (w b)) Abar x /
        rayleighRatio (casulliMat (d b) (w b)) Abar y ≤ R := by
    intro b x y hx hy
    have hBound := rayleighRatio_div_le_of_spectral_bounds (casulliMat (d b) (w b)) Abar
      (1 / Real.sqrt R) (Real.sqrt R) (div_pos one_pos hSqrtRPos) hSpd (hSpec b) hx hy
    have hRatioEq : Real.sqrt R / (1 / Real.sqrt R) = R := by
      rw [one_div, div_inv_eq_mul, Real.mul_self_sqrt (le_of_lt hRPos)]
    rwa [hRatioEq] at hBound
  exact ⟨hSdd, hSpd, hSpec, hCond⟩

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
    (∀ m : ℝ, 0 < m → m ≠ mStar → Real.sqrt (aHi / aLo) < max (m / aLo) (aHi / m)) := by
  intro mStar
  have hLoPos : 0 < aLo := h.hLoPos
  have hHiPos : 0 < aHi := lt_of_lt_of_le hLoPos h.hLoLeHi
  have hmStarPos : 0 < mStar := Real.sqrt_pos.mpr (mul_pos hLoPos hHiPos)
  have hSqrtLoPos : 0 < Real.sqrt aLo := Real.sqrt_pos.mpr hLoPos
  have hSqrtHiPos : 0 < Real.sqrt aHi := Real.sqrt_pos.mpr hHiPos
  have hLeftEq : mStar / aLo = Real.sqrt (aHi / aLo) := by
    dsimp only [mStar]
    rw [Real.sqrt_mul (le_of_lt hLoPos), Real.sqrt_div (le_of_lt hHiPos),
      div_eq_div_iff (ne_of_gt hLoPos) (ne_of_gt hSqrtLoPos)]
    calc
      Real.sqrt aLo * Real.sqrt aHi * Real.sqrt aLo
          = Real.sqrt aHi * (Real.sqrt aLo * Real.sqrt aLo) := by ring
      _ = Real.sqrt aHi * aLo := by rw [Real.mul_self_sqrt (le_of_lt hLoPos)]
  have hRightEq : aHi / mStar = Real.sqrt (aHi / aLo) := by
    dsimp only [mStar]
    rw [Real.sqrt_mul (le_of_lt hLoPos), Real.sqrt_div (le_of_lt hHiPos),
      div_eq_div_iff (ne_of_gt (mul_pos hSqrtLoPos hSqrtHiPos)) (ne_of_gt hSqrtLoPos)]
    calc
      aHi * Real.sqrt aLo
          = (Real.sqrt aHi * Real.sqrt aHi) * Real.sqrt aLo := by
            rw [Real.mul_self_sqrt (le_of_lt hHiPos)]
      _ = Real.sqrt aHi * (Real.sqrt aLo * Real.sqrt aHi) := by ring
  have hMaxEq : max (mStar / aLo) (aHi / mStar) = Real.sqrt (aHi / aLo) := by
    rw [hLeftEq, hRightEq, max_self]
  have hStrict : ∀ m : ℝ, 0 < m → m ≠ mStar →
      Real.sqrt (aHi / aLo) < max (m / aLo) (aHi / m) := by
    intro m hm hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hRightLt : aHi / mStar < aHi / m :=
        div_lt_div_of_pos_left hHiPos hm hlt
      rw [hRightEq] at hRightLt
      exact lt_of_lt_of_le hRightLt (le_max_right _ _)
    · have hLeftLt : mStar / aLo < m / aLo :=
        div_lt_div_of_pos_right hgt hLoPos
      rw [hLeftEq] at hLeftLt
      exact lt_of_lt_of_le hLeftLt (le_max_left _ _)
  refine ⟨hMaxEq, ?_, hStrict⟩
  intro m hm
  by_cases heq : m = mStar
  · subst heq; rw [hMaxEq]
  · exact le_of_lt (hStrict m hm heq)

/-- EN.2b Monotone return-period quadratic condition-number bound: for monotone extreme hydraulic
operators `(dLo, wLo) ≤ (dHi, wHi)` spanning ratio `R ≥ 1`, the geometric-mean preconditioner `Ā`
sandwiches `(1 / √R) Ā ⪯ A_lo ⪯ Ā ⪯ A_hi ⪯ √R Ā`, giving Rayleigh condition number `≤ √R` for
both endpoints and for every one-sided intermediate storm. -/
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
      rayleighRatio Ahi Abar x / rayleighRatio Ahi Abar y ≤ Real.sqrt R) := by
  intro Abar Alo Ahi
  have hRPos : 0 < R := by linarith [h.hRGeOne]
  have hSqrtRPos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  have hDBarPos : ∀ i, 0 < Real.sqrt (dLo i * dHi i) := fun i =>
    Real.sqrt_pos.mpr (mul_pos (h.hDLoPos i) (lt_of_lt_of_le (h.hDLoPos i) (h.hDLe i)))
  have hWBarNN : ∀ i j, 0 ≤ Real.sqrt (wLo i j * wHi i j) := fun _ _ => Real.sqrt_nonneg _
  have hWBarSymm : IsSymmetric (fun i j => Real.sqrt (wLo i j * wHi i j)) := by
    intro i j
    dsimp only
    rw [h.hWLoSymm i j, h.hWHiSymm i j]
  have hSpd : IsStrictPosDef Abar :=
    casulliMat_isStrictPosDef _ _ hDBarPos hWBarNN hWBarSymm
  have hLoSand : ∀ x : ι → ℝ,
      (1 / Real.sqrt R) * quadForm Abar x ≤ quadForm Alo x ∧ quadForm Alo x ≤ quadForm Abar x := by
    intro x
    constructor
    · exact quadForm_casulliMat_monotone (1 / Real.sqrt R) _ dLo _ wLo
        hWBarSymm h.hWLoSymm
        (fun i => (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLe i) (h.hDRatio i)).1)
        (fun i j => (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLe i j) (h.hWRatio i j)).1)
        x
    · have h1 := quadForm_casulliMat_monotone 1 dLo _ wLo _
        h.hWLoSymm hWBarSymm
        (fun i => by
          simpa using (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLe i) (h.hDRatio i)).2.1)
        (fun i j => by
          simpa using (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLe i j) (h.hWRatio i j)).2.1)
        x
      dsimp only [Alo, Abar, geomMeanMat]
      simpa using h1
  have hHiSand : ∀ x : ι → ℝ,
      quadForm Abar x ≤ quadForm Ahi x ∧ quadForm Ahi x ≤ Real.sqrt R * quadForm Abar x := by
    intro x
    constructor
    · have h1 := quadForm_casulliMat_monotone 1 _ dHi _ wHi
        hWBarSymm h.hWHiSymm
        (fun i => by
          simpa using (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLe i) (h.hDRatio i)).2.2.1)
        (fun i j => by
          simpa using (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLe i j) (h.hWRatio i j)).2.2.1)
        x
      dsimp only [Abar, Ahi, geomMeanMat]
      simpa using h1
    · have hUp : (1 / Real.sqrt R) * quadForm Ahi x ≤ quadForm Abar x :=
        quadForm_casulliMat_monotone (1 / Real.sqrt R) dHi _ wHi _
          h.hWHiSymm hWBarSymm
          (fun i => by
            have hhi := (geom_mean_bounds_of_box h.hRGeOne (le_of_lt (h.hDLoPos i)) (h.hDLe i) (h.hDRatio i)).2.2.2
            rw [one_div, inv_mul_le_iff₀ hSqrtRPos]
            exact hhi)
          (fun i j => by
            have hhi := (geom_mean_bounds_of_box h.hRGeOne (h.hWLoNonneg i j) (h.hWLe i j) (h.hWRatio i j)).2.2.2
            rw [one_div, inv_mul_le_iff₀ hSqrtRPos]
            exact hhi)
          x
      have hMul := mul_le_mul_of_nonneg_left hUp (le_of_lt hSqrtRPos)
      have hCancel : Real.sqrt R * ((1 / Real.sqrt R) * quadForm Ahi x) = quadForm Ahi x := by
        field_simp [ne_of_gt hSqrtRPos]
      linarith
  refine ⟨hLoSand, hHiSand, ?_⟩
  intro x y hx hy
  constructor
  · have hB := rayleighRatio_div_le_of_spectral_bounds Alo Abar
      (1 / Real.sqrt R) 1 (div_pos one_pos hSqrtRPos) hSpd
      (fun z => ⟨(hLoSand z).1, by simpa using (hLoSand z).2⟩) hx hy
    have hEq : (1 : ℝ) / (1 / Real.sqrt R) = Real.sqrt R := by
      field_simp [ne_of_gt hSqrtRPos]
    rwa [hEq] at hB
  · have hB := rayleighRatio_div_le_of_spectral_bounds Ahi Abar
      1 (Real.sqrt R) one_pos hSpd
      (fun z => ⟨by simpa using (hHiSand z).1, (hHiSand z).2⟩) hx hy
    simpa using hB

/-! ### `EN.3` — Counterexample: Arithmetic-Mean Preconditioning Degrades Linearly as `(1 + R) / 2` -/

/-- EN.3a Parametric 2×2 SPD SDD M-matrix counterexample: for every `R > 1`, there exist two
monotone 2-cell Casulli operators `A₁ ⪯ A₂` spanning ratio `R` such that `A_arith = (A₁ + A₂) / 2`
suffers exact Rayleigh condition ratio `(1 + R) / 2` on `A₁`, whereas `A_geom` achieves
`√R < (1 + R) / 2` on both `A₁` and `A₂`. -/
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
    Real.sqrt R < (1 + R) / 2 := by
  intro d1 d2 w0 A1 A2 Aarith Ageom e0 e1
  have hRPos : 0 < R := by linarith
  have hSqrtRPos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRPos
  have h1pRPos : 0 < 1 + R := by linarith
  have hA1e0 : quadForm A1 e0 = 1 := by
    unfold quadForm A1 casulliMat lapMat d1 w0 e0
    simp
  have hA1e1 : quadForm A1 e1 = 1 := by
    unfold quadForm A1 casulliMat lapMat d1 w0 e1
    simp
  have hA2e0 : quadForm A2 e0 = 1 := by
    unfold quadForm A2 casulliMat lapMat d2 w0 e0
    simp
  have hA2e1 : quadForm A2 e1 = R := by
    unfold quadForm A2 casulliMat lapMat d2 w0 e1
    simp
  have hArith0 : quadForm Aarith e0 = 1 := by
    unfold quadForm Aarith arithMeanMat A1 A2 casulliMat lapMat d1 d2 w0 e0
    simp
  have hArith1 : quadForm Aarith e1 = (1 + R) / 2 := by
    unfold quadForm Aarith arithMeanMat A1 A2 casulliMat lapMat d1 d2 w0 e1
    simp
  have hGeom0 : quadForm Ageom e0 = 1 := by
    unfold quadForm Ageom geomMeanMat casulliMat lapMat d1 d2 w0 e0
    simp
  have hGeom1 : quadForm Ageom e1 = Real.sqrt R := by
    unfold quadForm Ageom geomMeanMat casulliMat lapMat d1 d2 w0 e1
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rayleighRatio
    rw [hA1e0, hA1e1, hArith0, hArith1]
    field_simp [ne_of_gt h1pRPos]
  · unfold rayleighRatio
    rw [hA1e0, hA1e1, hGeom0, hGeom1]
    field_simp [ne_of_gt hSqrtRPos]
  · unfold rayleighRatio
    rw [hA2e1, hA2e0, hGeom1, hGeom0, div_one, div_one]
    exact (div_eq_iff (ne_of_gt hSqrtRPos)).mpr (Real.mul_self_sqrt (le_of_lt hRPos)).symm
  · have hNe : Real.sqrt R ≠ 1 := by
      intro heq
      have hsq : (Real.sqrt R) ^ 2 = 1 ^ 2 := by rw [heq]
      rw [Real.sq_sqrt (le_of_lt hRPos)] at hsq
      linarith
    have hPos : 0 < (Real.sqrt R - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)
    have hSq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt (le_of_lt hRPos)
    nlinarith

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
      rayleighRatio A1 Aarith e0 / rayleighRatio A1 Aarith e1 := by
  have h := arithmetic_mean_linear_degradation 100 (by norm_num)
  have hSqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1) = (fun _ => (1 : ℝ)) := by
    funext i; split_ifs <;> rfl
  simp only [h1, hSqrt100] at h
  refine ⟨?_, ?_, ?_⟩
  · linarith [h.1]
  · exact h.2.1
  · linarith [h.1, h.2.1]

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
      (∀ c : ℝ, quadForm (boolGalerkin As agg) (fun _ => c) = c ^ 2 * ∑ i : ι, d b i) := by
  intro b As Ts
  have hDPos : ∀ I : κ, 0 < coarseStorage (d b) agg I :=
    coarseStorage_pos_of_surj (d b) agg h.hSurj (h.hDPos b)
  obtain ⟨hWSymm, hWNN⟩ :=
    coarseConductance_symm_nonneg (w b) agg (h.hWSymm b) (h.hWNonneg b)
  have hGalAs :
      boolGalerkin As agg = casulliMat (coarseStorage (d b) agg) (coarseConductance (w b) agg) :=
    boolGalerkin_casulliMat_eq (d b) (w b) agg
  have hGalTs :
      boolGalerkin Ts agg = lapMat (coarseConductance (w b) agg) :=
    boolGalerkin_lapMat_eq (w b) agg
  have hMassStorage : ∑ I : κ, coarseStorage (d b) agg I = ∑ i : ι, d b i :=
    sum_coarseStorage_eq (d b) agg
  refine ⟨?_, ?_, ?_, hMassStorage, ?_⟩
  · rw [hGalAs]
    exact casulliMat_sddMMatrix _ _ hDPos hWNN hWSymm
  · rw [hGalAs]
    exact casulliMat_isStrictPosDef _ _ hDPos hWNN hWSymm
  · intro J
    rw [hGalTs]
    exact sum_lapMat_col_zero (coarseConductance (w b) agg) hWSymm J
  · intro c
    rw [boolGalerkin_quadForm_eq, quadForm_casulliMat_eq (d b) (w b) (h.hWSymm b)]
    unfold diagQuad edgeEnergy boolProlong
    have hEdgeZero :
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w b i j * (c - c) ^ 2 = 0 := by
      simp
    rw [hEdgeZero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### `EN.5` — Counterexample: Dry-Edge Zero-Envelope Blowup Witnesses -/

/-- EN.5a Parametric 2-cell dry-edge preconditioner blowup: omitting a storm-active edge `W > 0`
from the reference matrix `Abar` makes the preconditioned Rayleigh quotient on `x = (1, -1)` equal
`1 + 2 W` (unbounded as `W → ∞`, reaching `2,000,001` at `W = 10⁶`). -/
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
    (W = 1000000 → rayleighRatio Astorm Abar xMinus = 2000001) := by
  intro d wDry wWet Abar Astorm xPlus xMinus
  have hSymmDry : IsSymmetric wDry := fun _ _ => rfl
  have hSymmWet : IsSymmetric wWet := by
    intro i j
    unfold wWet
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hBarPlus : quadForm Abar xPlus = 2 := by
    rw [quadForm_casulliMat_eq d wDry hSymmDry xPlus]
    unfold diagQuad edgeEnergy d wDry xPlus
    simp
  have hStormPlus : quadForm Astorm xPlus = 2 := by
    rw [quadForm_casulliMat_eq d wWet hSymmWet xPlus]
    unfold diagQuad edgeEnergy d wWet xPlus
    simp
  have hBarMinus : quadForm Abar xMinus = 2 := by
    rw [quadForm_casulliMat_eq d wDry hSymmDry xMinus]
    unfold diagQuad edgeEnergy d wDry xMinus
    simp
  have hStormMinus : quadForm Astorm xMinus = 2 + 4 * W := by
    rw [quadForm_casulliMat_eq d wWet hSymmWet xMinus]
    unfold diagQuad edgeEnergy d wWet xMinus
    simp [Fin.sum_univ_two]
    ring
  have hRPlus : rayleighRatio Astorm Abar xPlus = 1 := by
    unfold rayleighRatio; rw [hStormPlus, hBarPlus]; norm_num
  have hRMinus : rayleighRatio Astorm Abar xMinus = 1 + 2 * W := by
    unfold rayleighRatio; rw [hStormMinus, hBarMinus]; ring
  have _ : 0 < W := hW
  refine ⟨hRPlus, hRMinus, ?_⟩
  intro hEq
  rw [hRMinus, hEq]
  norm_num

/-- EN.5b Parametric 3-cell non-envelope coarse-grid approximation blowup: a single-storm
aggregation `aggBad` built when edge `(0, 1)` is dry merges `{1, 2}` and splits `{0, 1}`, forcing
AMG two-grid approximation ratio `≥ W / 4` for ALL coarse vectors `y`, whereas max-envelope
aggregation `aggEnv` (`{0, 1}, {2}`) represents `v = (1, 1, 0)` with exact error `0`. -/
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
      diagNormSq A2 (fun i => v i - boolProlong aggEnv y i) = 0) := by
  intro d2 w2 A2 aggBad aggEnv v
  have hSymm2 : IsSymmetric w2 := by
    intro i j
    unfold w2
    by_cases h : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
    · have h' : (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0) := by tauto
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬((j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0)) := by tauto
      rw [ite_eq_right h, ite_eq_right h']
  have hQv : quadForm A2 v = 2 := by
    rw [quadForm_casulliMat_eq d2 w2 hSymm2 v]
    unfold diagQuad edgeEnergy d2 w2 v
    simp only [Fin.sum_univ_three]
    norm_num
  have hDiag0 : A2 0 0 = 1 + W := by
    unfold A2 casulliMat lapMat d2 w2
    simp only [ite_true, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
    norm_num
  have hDiag1 : A2 1 1 = 1 + W := by
    unfold A2 casulliMat lapMat d2 w2
    simp only [ite_true, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 3)), Fin.sum_univ_three]
    norm_num
  have hDiag2 : A2 2 2 = W := by
    unfold A2 casulliMat lapMat d2 w2
    simp only [ite_true, Finset.sum_erase_eq_sub (Finset.mem_univ (2 : Fin 3)), Fin.sum_univ_three]
    norm_num
  refine ⟨hQv, ?_, ?_⟩
  · intro y
    rw [hQv]
    unfold diagNormSq boolProlong
    rw [Fin.sum_univ_three, hDiag0, hDiag1, hDiag2]
    dsimp only
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 1 := rfl
    have hv2 : v 2 = 0 := rfl
    have ha0 : aggBad 0 = 0 := rfl
    have ha1 : aggBad 1 = 1 := rfl
    have ha2 : aggBad 2 = 1 := rfl
    rw [hv0, hv1, hv2, ha0, ha1, ha2]
    have hNorm :
        (1 + W) * (1 - y 0) ^ 2 + (1 + W) * (1 - y 1) ^ 2 + W * (0 - y 1) ^ 2 ≥ W / 2 := by
      have hSq0 : 0 ≤ (1 + W) * (1 - y 0) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hSq1 : 0 ≤ (1 - y 1) ^ 2 := sq_nonneg _
      have hHalf : (1 / 2 : ℝ) ≤ (1 - y 1) ^ 2 + (y 1) ^ 2 := by nlinarith [sq_nonneg (2 * y 1 - 1)]
      nlinarith
    linarith
  · refine ⟨fun I => if I = 0 then 1 else 0, ?_⟩
    unfold diagNormSq boolProlong
    rw [Fin.sum_univ_three]
    dsimp only [v, aggEnv]
    simp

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
    (1 < R → 1 < G → R ^ (1 / (2 * (G : ℝ))) < Real.sqrt R) := by
  intro γ
  have hRPos : 0 < R := by linarith [h.hRGeOne]
  have hGPosR : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr h.hGPos
  have hGammaGeOne : 1 ≤ γ := Real.one_le_rpow h.hRGeOne (by positivity)
  have hGammaPow : γ ^ G = R := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRPos)]
    rw [one_div_mul_cancel (ne_of_gt hGPosR), Real.rpow_one]
  have hSqrtGamma : Real.sqrt γ = R ^ (1 / (2 * (G : ℝ))) := by
    dsimp only [γ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hRPos)]
    congr 1
    ring
  refine ⟨hGammaGeOne, hGammaPow, hSqrtGamma, ?_, ?_⟩
  · intro a ha1 haR
    let S : Finset (Fin G) := Finset.univ.filter (fun k : Fin G => R ^ ((k.val : ℝ) / (G : ℝ)) ≤ a)
    have h0Mem : (⟨0, h.hGPos⟩ : Fin G) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, zero_div,
        Real.rpow_zero]
      exact ha1
    have hSNonempty : S.Nonempty := ⟨⟨0, h.hGPos⟩, h0Mem⟩
    let k : Fin G := S.max' hSNonempty
    have hkMem : k ∈ S := Finset.max'_mem S hSNonempty
    have hLoLeA : R ^ ((k.val : ℝ) / (G : ℝ)) ≤ a := (Finset.mem_filter.mp hkMem).2
    have hALeHi : a ≤ R ^ (((k.val : ℝ) + 1) / (G : ℝ)) := by
      by_cases hLast : k.val + 1 = G
      · have hExp : ((k.val : ℝ) + 1) / (G : ℝ) = 1 := by
          have hCast : ((k.val : ℝ) + 1) = (G : ℝ) := by exact_mod_cast hLast
          rw [hCast, div_self (ne_of_gt hGPosR)]
        rw [hExp, Real.rpow_one]
        exact haR
      · have hLt : k.val + 1 < G := Nat.lt_of_le_of_ne k.isLt hLast
        let k' : Fin G := ⟨k.val + 1, hLt⟩
        have hk'NotMem : k' ∉ S := by
          intro hMem
          have hLe : k' ≤ k := Finset.le_max' S k' hMem
          have hVal : k.val + 1 ≤ k.val := hLe
          omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk'NotMem
        have hCast : (k'.val : ℝ) = (k.val : ℝ) + 1 := by simp [k']
        rw [hCast] at hk'NotMem
        exact le_of_not_ge hk'NotMem
    let bLo := R ^ ((k.val : ℝ) / (G : ℝ))
    let bHi := R ^ (((k.val : ℝ) + 1) / (G : ℝ))
    let mK := Real.sqrt (bLo * bHi)
    have hbLoPos : 0 < bLo := Real.rpow_pos_of_pos hRPos _
    have hbHiEq : bHi = γ * bLo := by
      dsimp only [bHi, bLo, γ]
      rw [show ((k.val : ℝ) + 1) / (G : ℝ) = 1 / (G : ℝ) + (k.val : ℝ) / (G : ℝ) by ring]
      exact Real.rpow_add hRPos _ _
    have hbLoLeHi : bLo ≤ bHi := le_trans hLoLeA hALeHi
    have hBox := geom_mean_bounds_of_box hGammaGeOne (le_of_lt hbLoPos) hbLoLeHi (le_of_eq hbHiEq)
    refine ⟨k, hLoLeA, hALeHi, ?_, ?_⟩
    · rw [← hSqrtGamma]
      exact le_trans hBox.1 hLoLeA
    · rw [← hSqrtGamma]
      exact le_trans hALeHi hBox.2.2.2
  · intro hR1 hG1
    rw [Real.sqrt_eq_rpow]
    have hG1R : (1 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
    have hExpLt : 1 / (2 * (G : ℝ)) < (1 / 2 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact Real.rpow_lt_rpow_of_exponent_lt hR1 hExpLt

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
        rayleighRatio (casulliMat (realDHi inst) (realWHi inst)) Abar y ≤ (sBound : ℝ)) := by
  intro Abar
  have hPass := h.hPass
  unfold verifyEnsembleCert at hPass
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hPass
  rcases hPass with ⟨⟨⟨⟨⟨⟨hSGe1Q, hRGe1Q⟩, hSSqQ⟩, hDEnvQ⟩, hDBndQ⟩, hWEnvQ⟩, hWBndQ⟩
  have hSGe1 : (1 : ℝ) ≤ (sBound : ℝ) := by exact_mod_cast hSGe1Q
  have hRGe1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRGe1Q
  have hSSq : (sBound : ℝ) * (sBound : ℝ) = (R : ℝ) := by exact_mod_cast hSSqQ
  have hSqrtR : Real.sqrt (R : ℝ) = (sBound : ℝ) := by
    rw [← hSSq, Real.sqrt_mul_self (by linarith)]
  have hBox :
      EnsembleBoxValid (realD inst) (realW inst) (realDLo inst) (realDHi inst)
        (realWLo inst) (realWHi inst) (R : ℝ) := by
    refine
      { hRGeOne := hRGe1
        hDLoPos := fun i => by unfold realDLo; exact_mod_cast (hDEnvQ i).1.1.1.1
        hDLoLeHi := fun i => by unfold realDLo realDHi; exact_mod_cast (hDEnvQ i).1.1.1.2
        hDBnd := fun b i =>
          ⟨by unfold realDLo realD; exact_mod_cast (hDBndQ b i).1,
           by unfold realD realDHi; exact_mod_cast (hDBndQ b i).2⟩
        hDRatio := fun i => by unfold realDHi realDLo; exact_mod_cast (hDEnvQ i).1.1.2
        hWLoNonneg := fun i j => by unfold realWLo; exact_mod_cast (hWEnvQ i j).1.1.1.1.1.1.1
        hWLoLeHi := fun i j => by unfold realWLo realWHi; exact_mod_cast (hWEnvQ i j).1.1.1.1.2
        hWSymm := fun b i j => by unfold realW; exact_mod_cast (hWBndQ b i j).1.1
        hWLoSymm := fun i j => by unfold realWLo; exact_mod_cast (hWEnvQ i j).1.1.1.1.1.1.2
        hWHiSymm := fun i j => by unfold realWHi; exact_mod_cast (hWEnvQ i j).1.1.1.1.1.2
        hWBnd := fun b i j =>
          ⟨by unfold realWLo realW; exact_mod_cast (hWBndQ b i j).1.2,
           by unfold realW realWHi; exact_mod_cast (hWBndQ b i j).2⟩
        hWRatio := fun i j => by unfold realWHi realWLo; exact_mod_cast (hWEnvQ i j).1.1.1.2 }
  have hGeomEq :
      geomMeanMat (realDLo inst) (realDHi inst) (realWLo inst) (realWHi inst) = Abar := by
    unfold geomMeanMat Abar
    have hdEq : (fun i : Fin n => Real.sqrt (realDLo inst i * realDHi inst i)) = realDGeom inst := by
      funext i
      have hPos : (0 : ℝ) < realDGeom inst i := by
        unfold realDGeom; exact_mod_cast (hDEnvQ i).1.2
      have hSq : realDGeom inst i * realDGeom inst i = realDLo inst i * realDHi inst i := by
        unfold realDGeom realDLo realDHi; exact_mod_cast (hDEnvQ i).2
      rw [← hSq, Real.sqrt_mul_self (le_of_lt hPos)]
    have hwEq :
        (fun i j : Fin n => Real.sqrt (realWLo inst i j * realWHi inst i j)) = realWGeom inst := by
      funext i j
      have hNN : (0 : ℝ) ≤ realWGeom inst i j := by
        unfold realWGeom; exact_mod_cast (hWEnvQ i j).1.1.2
      have hSq :
          realWGeom inst i j * realWGeom inst i j = realWLo inst i j * realWHi inst i j := by
        unfold realWGeom realWLo realWHi; exact_mod_cast (hWEnvQ i j).2
      rw [← hSq, Real.sqrt_mul_self hNN]
    rw [hdEq, hwEq]
  have hEN1 := ensemble_geometric_mean_spectral_equiv (realD inst) (realW inst)
    (realDLo inst) (realDHi inst) (realWLo inst) (realWHi inst) (R : ℝ) hBox
  have hMono :
      MonotoneEndpointsValid (realDLo inst) (realDHi inst) (realWLo inst) (realWHi inst) (R : ℝ) :=
    { hRGeOne := hBox.hRGeOne
      hDLoPos := hBox.hDLoPos
      hDLe := hBox.hDLoLeHi
      hDRatio := hBox.hDRatio
      hWLoNonneg := hBox.hWLoNonneg
      hWLoSymm := hBox.hWLoSymm
      hWHiSymm := hBox.hWHiSymm
      hWLe := hBox.hWLoLeHi
      hWRatio := hBox.hWRatio }
  have hEN2 := monotone_return_period_sqrt_kappa (realDLo inst) (realDHi inst)
    (realWLo inst) (realWHi inst) (R : ℝ) hMono
  refine ⟨hBox, hGeomEq, ?_, ?_⟩
  · intro b x
    have hbx := hEN1.2.2.1 b x
    rwa [hGeomEq, hSqrtR] at hbx
  · intro x y hx hy
    have hxy := hEN2.2.2 x y hx hy
    rwa [hGeomEq, hSqrtR] at hxy

/-- EN.6c Kernel-checked rational verification (`norm_num`): the programmatically derived 4-cell,
4-storm coupled return-period watershed (`mkReturnPeriodEnsemble`, `R = 100`, `√R = 10`) passes
`verifyEnsembleCert`. -/
theorem returnPeriod4_checker_verified :
    verifyEnsembleCert mkReturnPeriodEnsemble 10 100 = true := by
  unfold verifyEnsembleCert
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num [mkReturnPeriodEnsemble]
  · intro b i; fin_cases b <;> fin_cases i <;> norm_num [mkReturnPeriodEnsemble]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [mkReturnPeriodEnsemble, mkTransect4]
  · intro b i j; fin_cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [mkReturnPeriodEnsemble, mkTransect4]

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
    rayleighRatio Alo Aarith e0 / rayleighRatio Alo Aarith e3 = 50.5 := by
  intro inst Abar Alo Ahi Aarith e0 e3
  have hSound := verifyEnsembleCert_sound inst 10 100 ⟨returnPeriod4_checker_verified⟩
  have h10 : ((10 : Rat) : ℝ) = (10 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro b x
    have hbx := hSound.2.2.1 b x
    rwa [h10] at hbx
  · intro x y hx hy
    have hxy := hSound.2.2.2 x y hx hy
    rwa [h10] at hxy
  · have hArithQuad : ∀ x : Fin 4 → ℝ, quadForm Aarith x = (quadForm Alo x + quadForm Ahi x) / 2 := by
      intro x
      unfold quadForm Aarith arithMeanMat
      have hTerm : ∀ i j : Fin 4,
          x i * ((Alo i j + Ahi i j) / 2) * x j =
            (x i * Alo i j * x j + x i * Ahi i j * x j) / 2 := fun i j => by ring
      calc
        ∑ i : Fin 4, ∑ j : Fin 4, x i * ((Alo i j + Ahi i j) / 2) * x j
            = ∑ i : Fin 4, ∑ j : Fin 4, (x i * Alo i j * x j + x i * Ahi i j * x j) / 2 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j
        _ = (∑ i : Fin 4, ∑ j : Fin 4, (x i * Alo i j * x j + x i * Ahi i j * x j)) / 2 := by
            simp only [Finset.sum_div]
        _ = ((∑ i : Fin 4, ∑ j : Fin 4, x i * Alo i j * x j) +
              ∑ i : Fin 4, ∑ j : Fin 4, x i * Ahi i j * x j) / 2 := by
            simp only [Finset.sum_add_distrib]
    have hSymmLo : IsSymmetric (realWLo inst) := hSound.1.hWLoSymm
    have hSymmHi : IsSymmetric (realWHi inst) := hSound.1.hWHiSymm
    have hLo0 : quadForm Alo e0 = 101 := by
      rw [quadForm_casulliMat_eq _ _ hSymmLo e0]
      unfold diagQuad edgeEnergy realDLo realWLo inst mkReturnPeriodEnsemble mkTransect4 e0
      simp only [Fin.sum_univ_four]
      norm_num
    have hLo3 : quadForm Alo e3 = 2 := by
      rw [quadForm_casulliMat_eq _ _ hSymmLo e3]
      unfold diagQuad edgeEnergy realDLo realWLo inst mkReturnPeriodEnsemble mkTransect4 e3
      simp only [Fin.sum_univ_four]
      norm_num
    have hHi0 : quadForm Ahi e0 = 101 := by
      rw [quadForm_casulliMat_eq _ _ hSymmHi e0]
      unfold diagQuad edgeEnergy realDHi realWHi inst mkReturnPeriodEnsemble mkTransect4 e0
      simp only [Fin.sum_univ_four]
      norm_num
    have hHi3 : quadForm Ahi e3 = 200 := by
      rw [quadForm_casulliMat_eq _ _ hSymmHi e3]
      unfold diagQuad edgeEnergy realDHi realWHi inst mkReturnPeriodEnsemble mkTransect4 e3
      simp only [Fin.sum_univ_four]
      norm_num
    unfold rayleighRatio
    rw [hArithQuad e0, hArithQuad e3, hLo0, hLo3, hHi0, hHi3]
    norm_num

end FloodLeanEnsembleBatchedPrecond
