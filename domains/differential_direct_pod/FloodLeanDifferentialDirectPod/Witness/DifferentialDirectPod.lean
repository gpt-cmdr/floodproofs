module

public import FloodLeanDifferentialDirectPod.Spec.DifferentialDirectPod
public import FloodLeanDifferentialDirectPod.Proof.DifferentialDirectPod

/-! Non-vacuity witnesses for `DD.1`--`DD.6`: small concrete exact instances of every
hypothesis bundle (derived programmatically from a handful of diagonal/basis data),
plus `decide`-discharged rational checker examples for `ratRayleighCheck` and
`ratEnergyLeCheck`. -/

@[expose] public section

noncomputable section

open Finset
open FloodLeanDifferentialDirectPod.Common

namespace FloodLeanDifferentialDirectPod.DifferentialDirectPod

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private lemma fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (by have hi := i.isLt; omega)

private lemma sum1_cases (x : Fin 1 ⊕ Fin 1) :
    x = Sum.inl 0 ∨ x = Sum.inr 0 := by
  cases x with
  | inl k =>
      have hk : k = 0 := fin1_eq_zero k
      subst hk
      exact Or.inl rfl
  | inr k =>
      have hk : k = 0 := fin1_eq_zero k
      subst hk
      exact Or.inr rfl

/-- Shared concrete positive diagonal `(2, 3)` on `Fin 2`. -/
private def wD : Fin 2 → ℝ := fun i => if i = 0 then 2 else 3

private lemma wD_0 : wD 0 = 2 := by
  unfold wD
  rw [ite_eq_left rfl]

private lemma wD_1 : wD 1 = 3 := by
  unfold wD
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma wD_pos : ∀ i, 0 < wD i := by
  intro i
  rcases fin2_cases i with rfl | rfl
  · rw [wD_0]; norm_num
  · rw [wD_1]; norm_num

private lemma diagMat_wD_spd : IsStrictPosDef (diagMat wD) := by
  intro x ⟨i, hi⟩
  unfold quadForm bilin dot
  simp only [Fin.sum_univ_two]
  rw [matVec_diagMat, matVec_diagMat, wD_0, wD_1]
  have hdecomp : x 0 * (2 * x 0) + x 1 * (3 * x 1) = 2 * (x 0 ^ 2) + 3 * (x 1 ^ 2) := by
    ring
  rw [hdecomp]
  rcases fin2_cases i with rfl | rfl
  · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
    have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
    linarith
  · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
    have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
    linarith

private lemma diagMat_symmetric {n : Type*} [DecidableEq n] (d : n → ℝ) :
    IsSymmetric (diagMat d) := by
  intro i j
  unfold diagMat
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
  · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.symm)]

-- DD.1 witness: `T = [[1, -1], [-1, 1]] ⪰ 0`, `d0 = (1, 2)`, `dk = (2, 2)`.

private def wT : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1

private def wd0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

private def wdk : Fin 2 → ℝ := fun _ => 2

private lemma wT_00 : wT 0 0 = 1 := by
  unfold wT
  rw [ite_eq_left rfl]

private lemma wT_11 : wT 1 1 = 1 := by
  unfold wT
  rw [ite_eq_left rfl]

private lemma wT_01 : wT 0 1 = -1 := by
  unfold wT
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

private lemma wT_10 : wT 1 0 = -1 := by
  unfold wT
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- W.DD1 Non-vacuity witness for `FixedLLTValid` with a genuinely coupled singular
positive-semidefinite `T` (quadratic form `(x₀ - x₁)²`) and diagonal ratio `dk 0 / d0 0 = 2`. -/
theorem fixedLLTValid_witness :
    ∃ (T : Fin 2 → Fin 2 → ℝ) (d0 dk : Fin 2 → ℝ),
      FixedLLTValid T d0 dk ∧ T 0 1 = -1 ∧ dk 0 / d0 0 = 2 := by
  refine ⟨wT, wd0, wdk, ?_, wT_01, by norm_num [wd0, wdk]⟩
  refine
    { hTsymm := fun i j => by
        unfold wT
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
        · rw [ite_eq_right hij, ite_eq_right (fun h => hij h.symm)]
      hTpsd := fun x => by
        unfold quadForm bilin dot matVec
        simp only [Fin.sum_univ_two]
        rw [wT_00, wT_01, wT_10, wT_11]
        have hdecomp : x 0 * (1 * x 0 + -1 * x 1) + x 1 * (-1 * x 0 + 1 * x 1) =
            (x 0 - x 1) ^ 2 := by ring
        rw [hdecomp]
        exact sq_nonneg _
      hd0 := fun i => by
        rcases fin2_cases i with rfl | rfl <;> norm_num [wd0]
      hdk := fun i => by norm_num [wdk] }

-- DD.2 witness: one subtree node coupled to one separator node.

private def wL : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ := fun i j =>
  match i, j with
  | Sum.inl _, Sum.inl _ => 2
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 3
  | Sum.inr _, Sum.inr _ => 4

private def wL' : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ := fun i j =>
  match i, j with
  | Sum.inl _, Sum.inl _ => 2
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 3
  | Sum.inr _, Sum.inr _ => 5

private def wA : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ :=
  matMul wL (transposeMat wL)

private def wA' : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ :=
  matMul wL' (transposeMat wL')

private def wΔ : (Fin 1 ⊕ Fin 1) → ℝ := fun i =>
  match i with
  | Sum.inl _ => 0
  | Sum.inr _ => 9

private lemma wL_chol : CholFactorSum wA wL := by
  refine
    { hLower := fun p q hpq => by
        rcases sum1_cases p with rfl | rfl <;> rcases sum1_cases q with rfl | rfl
        · exact (hpq (le_refl (0 : Fin 1))).elim
        · rfl
        · exact (hpq trivial).elim
        · exact (hpq (le_refl (0 : Fin 1))).elim
      hDiagPos := fun p => by
        rcases sum1_cases p with rfl | rfl
        · show (0 : ℝ) < 2
          norm_num
        · show (0 : ℝ) < 4
          norm_num
      hFac := fun i j => rfl }

private lemma wL'_chol : CholFactorSum wA' wL' := by
  refine
    { hLower := fun p q hpq => by
        rcases sum1_cases p with rfl | rfl <;> rcases sum1_cases q with rfl | rfl
        · exact (hpq (le_refl (0 : Fin 1))).elim
        · rfl
        · exact (hpq trivial).elim
        · exact (hpq (le_refl (0 : Fin 1))).elim
      hDiagPos := fun p => by
        rcases sum1_cases p with rfl | rfl
        · show (0 : ℝ) < 2
          norm_num
        · show (0 : ℝ) < 5
          norm_num
      hFac := fun i j => rfl }

private lemma wA'_update : wA' = diagUpdate wA wΔ := by
  funext p q
  rcases sum1_cases p with rfl | rfl <;> rcases sum1_cases q with rfl | rfl <;>
    simp [diagUpdate, wA, wA', matMul, transposeMat, Fintype.sum_sum_type,
      wL, wL', wΔ]
  norm_num

/-- W.DD2 Non-vacuity witness for `UntouchedSubtreeValid`: subtree factor entry `2`,
separator coupling entry `3`, and a separator-only diagonal update `Δ = 9` moving the
separator pivot from `4` to `5` (`25 = 3² + 4²` becomes `34 = 3² + 5²`). -/
theorem untouchedSubtreeValid_witness :
    ∃ (A A' L L' : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ) (Δ : (Fin 1 ⊕ Fin 1) → ℝ),
      UntouchedSubtreeValid A A' L L' Δ ∧
        L (Sum.inr 0) (Sum.inl 0) = 3 ∧ Δ (Sum.inr 0) = 9 :=
  ⟨wA, wA', wL, wL', wΔ,
    { hFac := wL_chol, hFac' := wL'_chol, hUpdate := wA'_update,
      hSupport := fun _ => rfl },
    rfl, rfl⟩

-- DD.3 witness: `D_V = (2, 3)`, `L_C = diag(4, 6)`, `u = (1, 1)`, `λ = 2`.

private def wLCd : Fin 2 → ℝ := fun i => if i = 0 then 4 else 6

private def wu : Fin 2 → ℝ := fun _ => 1

/-- W.DD3 Non-vacuity witness for `DtShiftValid` with eigenvalue `λ = 2`. -/
theorem dtShiftValid_witness :
    ∃ (DV : Fin 2 → ℝ) (LC : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ) (lam : ℝ),
      DtShiftValid DV LC u lam ∧ lam = 2 ∧ DV 0 = 2 := by
  refine ⟨wD, diagMat wLCd, wu, 2, ?_, rfl, wD_0⟩
  refine
    { hDVpos := wD_pos
      hEig := fun i => by
        rw [matVec_diagMat]
        rcases fin2_cases i with rfl | rfl <;> norm_num [wLCd, wD, wu]
      huNe := ⟨0, by norm_num [wu]⟩ }

-- DD.4 witness: `A = diag(2, 3)`, `b = (2, 3)`, `x0 = 0`, `x* = (1, 1)`,
-- one basis vector `U 0 = (1, 0)` and Galerkin coefficient `c = 1`.

private def wx0 : Fin 2 → ℝ := fun _ => 0

private def wxstar : Fin 2 → ℝ := fun _ => 1

private def wU : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else 0

private def wc : Fin 1 → ℝ := fun _ => 1

private lemma wcorr : corrVec wU wc = (fun i => if i = 0 then (1 : ℝ) else 0) := by
  funext i
  unfold corrVec
  rw [Fin.sum_univ_one]
  simp [wU, wc]

private lemma wmv : ∀ i, matVec (diagMat wD) (corrVec wU wc) i =
    if i = 0 then (2 : ℝ) else 0 := by
  intro i
  rw [matVec_diagMat, wcorr]
  rcases fin2_cases i with rfl | rfl <;> simp [wD]

private lemma wres : ∀ i, residualVec (diagMat wD) wD wx0 i = wD i := by
  intro i
  unfold residualVec
  rw [matVec_diagMat]
  simp [wx0]

/-- W.DD4 Non-vacuity witness for `PodValid`: the one-dimensional Galerkin predictor
moves `x0 = 0` to `(1, 0)`, matching the first component of `x* = (1, 1)` exactly. -/
theorem podValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (b x0 xstar : Fin 2 → ℝ) (U : Fin 1 → Fin 2 → ℝ)
      (c : Fin 1 → ℝ),
      PodValid A b x0 xstar U c ∧ podVec x0 U c 0 = 1 ∧ xstar 1 = 1 := by
  refine ⟨diagMat wD, wD, wx0, wxstar, wU, wc, ?_, ?_, by norm_num [wxstar]⟩
  · refine
      { hSymm := diagMat_symmetric wD
        hSPD := diagMat_wD_spd
        hStar := fun i => by
          rw [matVec_diagMat]
          simp [wxstar]
        hGram := fun p => by
          have hp : p = 0 := fin1_eq_zero p
          subst hp
          simp [dot, Fin.sum_univ_two, wmv, wres, wU, wD]
        hUInj := fun d hd p => by
          have hp : p = 0 := fin1_eq_zero p
          subst hp
          have h0 : corrVec wU d 0 = 0 := by
            rw [hd]
          unfold corrVec at h0
          rw [Fin.sum_univ_one] at h0
          simpa [wU] using h0 }
  · unfold podVec vadd
    rw [wcorr]
    simp [wx0]

-- DD.5 witness: one affine storage segment per cell, predictor at the origin.

private def wV : (Fin 2 → ℝ) → Fin 2 → ℝ := fun η i =>
  if i = 0 then 2 * η i + 1 else 3 * η i - 1

private def wEtaStar : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

private def wrhs : Fin 2 → ℝ := fun i => if i = 0 then 3 else 5

/-- W.DD5 Non-vacuity witness for `PiecewiseNewtonValid` with solution `(1, 2)` and
target storage `(3, 5)` on the segment through the origin predictor. -/
theorem piecewiseNewtonValid_witness :
    ∃ (V : (Fin 2 → ℝ) → Fin 2 → ℝ) (D ηhat ηstar rhs : Fin 2 → ℝ),
      PiecewiseNewtonValid V D ηhat ηstar rhs ∧ ηstar 0 = 1 ∧ ηstar 1 = 2 := by
  refine ⟨wV, wD, wx0, wEtaStar, wrhs, ?_,
    by norm_num [wEtaStar], by norm_num [wEtaStar]⟩
  refine
    { hDpos := wD_pos
      hAffine := fun i => by
        rcases fin2_cases i with rfl | rfl <;>
          norm_num [wV, wx0, wEtaStar, wD]
      hSol := fun i => by
        rcases fin2_cases i with rfl | rfl <;>
          norm_num [wV, wEtaStar, wrhs] }

-- DD.6 witness: `A1 = diag(2, 3)`, `b1 = (2, 3)`, `η1 = η2 = (1, 1)`.

/-- W.DD6 Non-vacuity witness for `OuterSkipValid` with a nonzero converged stage. -/
theorem outerSkipValid_witness :
    ∃ (A1 : Fin 2 → Fin 2 → ℝ) (b1 η1 η2 : Fin 2 → ℝ),
      OuterSkipValid A1 b1 η1 η2 ∧ η1 0 = 1 ∧ b1 1 = 3 := by
  refine ⟨diagMat wD, wD, wxstar, wxstar, ?_, by norm_num [wxstar], wD_1⟩
  refine
    { hSymm := diagMat_symmetric wD
      hSPD := diagMat_wD_spd
      hStep := fun i => by
        rw [matVec_diagMat]
        simp [wxstar] }

-- Computable rational checker examples, discharged by `decide` and reused through the
-- once-proved soundness lemmas `ratRayleighCheck_sound` / `ratEnergyLeCheck_sound`.

/-- Rational Rayleigh-ratio check: ratios of `(2, 2) / (1, 2)` lie in `[1, 2]`. -/
theorem rat_rayleigh_example :
    ratRayleighCheck (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 2) (fun _ => 2) 1 2 =
      true := by
  unfold ratRayleighCheck
  rw [decide_eq_true_eq]
  intro i
  rcases fin2_cases i with rfl | rfl <;> norm_num

/-- Rational energy check: `(1, 0)` has no more `diag(2, 3)`-energy than `(1, 1)`. -/
theorem rat_energy_example :
    ratEnergyLeCheck (fun i : Fin 2 => if i = 0 then (2 : ℚ) else 3)
      (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) (fun _ => 1) = true := by
  unfold ratEnergyLeCheck
  rw [decide_eq_true_eq]
  unfold ratDiagQuad
  simp only [Fin.sum_univ_two]
  norm_num

end FloodLeanDifferentialDirectPod.DifferentialDirectPod
