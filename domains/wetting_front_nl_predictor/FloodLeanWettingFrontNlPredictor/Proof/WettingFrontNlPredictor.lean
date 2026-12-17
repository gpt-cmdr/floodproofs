module

public import FloodLeanWettingFrontNlPredictor.Proof.Common

/-!
Proof plan — `WettingFrontNlPredictor` (`WF.1`–`WF.6`)
Strategy: Compose the shared point-implicit operator, multi-knot PWL inversion, and rational-fold
lemmas from `Proof/Common.lean` to prove:
- `WF.1`: exact arithmetic evaluation of the `Fo = 2,000` sliver explicit overshoot counterexample
  (`WF.1a`) and zero-sum collapse for the `IC.5` zero-support obstruction (`WF.1b`).
- `WF.2`: general scalar bijectivity (`WF.2a`), multi-knot PWL strict monotonicity and exact `Rat`
  left/right inversion (`WF.2b`), and multi-cell isotonicity (`WF.2c`).
- `WF.3`: unconditional zero-source Discrete Maximum Principle via `diagCond` / `offDiagFlux`
  comparison (`WF.3a`) and concrete `Fo = 10^12` sliver witness (`WF.3b`).
- `WF.4`: strict 1-ring wetting by splitting the positive wet-neighbor term out of `offDiagFlux`
  under active-face dry-sill consistency.
- `WF.5`: inductive rising-limb monotone sandwich for `𝓙^m` (`WF.5a`), and `Front-ASPIN-Lite`
  existence via monotone supremum `⨆ m, (frontAspinStep ...)^[m] z0` + `tendsto_atTop_ciSup` +
  continuity, paired with max-difference uniqueness on `S` (`WF.5b`).
- `WF.6`: `Rat`-to-`ℝ` soundness bridges against `WF.3` (`WF.6a`) and `WF.4` (`WF.6b`), plus
  concrete `norm_num`-discharged verification on `mkSliverFront2 50 100000 2` and
  `mkNotchSliverFront3` (`WF.6c`).
Lemmas: `explicit_wfp_sliver_overshoot_counterexample` (proved) ·
  `pod_zero_support_obstruction` (proved) · `pointImplicit_strictMono_and_bijective` (proved) ·
  `pwl_pointImplicit_strictMono_and_inv` (proved) · `nlJacobiStep_monotone` (proved) ·
  `nlJacobi_unconditional_dmp` (proved) · `nlJacobi_fo_1e12_sliver_no_overshoot` (proved) ·
  `nlJacobi_strict_one_ring_wetting` (proved) · `rising_limb_subsolution_sandwich` (proved) ·
  `frontAspin_le_of_res` (proved) · `front_aspin_local_existence_uniqueness_sandwich` (proved) ·
  `ratNlJacobiStep_sound` (proved) · `ratNlJacobiStep_wetting_sound` (proved) ·
  `sliver_fo2000_rat_verified` (proved)
Paired L2 probes: PENDING-L2 (see `Spec/WettingFrontNlPredictor.lean` Abstraction & Placeholder
Ledger; includes C8 dry-start wetting-front and high-Fo sliver magnitude sweeps).
first_unjustified_step: Whether real 2D solver active-face conductances obey exact dry-sill
zeroing (`w_ij = 0` for lower dry neighbors) and whether FP64 scalar inversion matches exact `Rat`
inversion on high-Fo micro-notch slivers within solver tolerance (abstract/skipped-branch items
in `Spec/WettingFrontNlPredictor.lean`, PENDING-L2).
-/

@[expose] public section

open Finset Filter Topology

namespace FloodLeanWettingFrontNlPredictor

noncomputable section

/-! ### `WF.1` — Explicit Sliver Overshoot Counterexample & `IC.5` Zero-Support Obstruction -/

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
    1999 / 1000 < z_wfp := by
  dsimp only
  norm_num

theorem pod_zero_support_obstruction {n m : Nat}
    (z0 : Fin n → ℝ) (U : Fin m → Fin n → ℝ) (i₀ : Fin n)
    (h : ZeroSupportValid U i₀) :
    ∀ c : Fin m → ℝ, z0 i₀ + ∑ k : Fin m, c k * U k i₀ = z0 i₀ := by
  intro c
  have hsum : ∑ k : Fin m, c k * U k i₀ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [h.hDryMode k]
    ring
  rw [hsum, add_zero]

/-! ### `WF.2` — `NL-Jacobi-WFP` Strict Monotonicity, Unique Invertibility & Isotonicity -/

theorem pointImplicit_strictMono_and_bijective
    (V : ℝ → ℝ) (Tii : ℝ) (h : PointImplicitValid V Tii) :
    StrictMono (pointImplicitPhi V Tii) ∧
    Function.Bijective (pointImplicitPhi V Tii) ∧
    ∀ β : ℝ, ∃! z : ℝ, pointImplicitPhi V Tii z = β := by
  have hSM := pointImplicit_strictMono V Tii h
  have hBij := pointImplicit_bijective V Tii h
  refine ⟨hSM, hBij, fun β => ?_⟩
  obtain ⟨z, hz⟩ := hBij.surjective β
  exact ⟨z, hz, fun y hy => hBij.injective (hy.trans hz.symm)⟩

theorem pwl_pointImplicit_strictMono_and_inv
    (tab : RatPwlTable) (Tii : Rat) (h : RatPwlPhiValid tab Tii) :
    Continuous (realPwlEval tab) ∧
    Monotone (realPwlEval tab) ∧
    StrictMono (pointImplicitPhi (realPwlEval tab) (Tii : ℝ)) ∧
    Function.Bijective (pointImplicitPhi (realPwlEval tab) (Tii : ℝ)) ∧
    (∀ β : Rat, ratPwlPhi tab Tii (ratPwlPhiInv tab Tii β) = β) ∧
    (∀ z : Rat, ratPwlPhiInv tab Tii (ratPwlPhi tab Tii z) = z) ∧
    (∀ β : Rat,
      pointImplicitPhi (realPwlEval tab) (Tii : ℝ) (ratPwlPhiInv tab Tii β : ℝ) = (β : ℝ)) := by
  have hCont := continuous_realPwlEval tab
  have hMono := monotone_realPwlEval tab h.hTabValid
  have hTPosR : (0 : ℝ) < (Tii : ℝ) := by exact_mod_cast h.hTPos
  have hValid : PointImplicitValid (realPwlEval tab) (Tii : ℝ) :=
    ⟨hMono, hCont, le_of_lt hTPosR, Or.inl hTPosR⟩
  have hSM := pointImplicit_strictMono _ _ hValid
  have hBij := pointImplicit_bijective _ _ hValid
  have hRight : ∀ β : Rat, ratPwlPhi tab Tii (ratPwlPhiInv tab Tii β) = β :=
    fun β => ratPwlPhi_ratPwlPhiInv tab Tii β h
  have hRealInv : ∀ β : Rat,
      pointImplicitPhi (realPwlEval tab) (Tii : ℝ) (ratPwlPhiInv tab Tii β : ℝ) = (β : ℝ) := by
    intro β
    have hq : ((ratPwlPhi tab Tii (ratPwlPhiInv tab Tii β) : Rat) : ℝ) = (β : ℝ) := by
      rw [hRight β]
    unfold ratPwlPhi at hq
    rw [Rat.cast_add, Rat.cast_mul, ratCast_ratPwlEval] at hq
    exact hq
  have hLeft : ∀ z : Rat, ratPwlPhiInv tab Tii (ratPwlPhi tab Tii z) = z := by
    intro z
    apply Rat.cast_injective (α := ℝ)
    apply hSM.injective
    rw [hRealInv (ratPwlPhi tab Tii z)]
    unfold pointImplicitPhi ratPwlPhi
    rw [Rat.cast_add, Rat.cast_mul, ratCast_ratPwlEval]
  exact ⟨hCont, hMono, hSM, hBij, hRight, hLeft, hRealInv⟩

theorem nlJacobiStep_monotone {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (h : NlJacobiSystemValid V w) :
    ∀ z₁ z₂ : Fin n → ℝ, (∀ j, z₁ j ≤ z₂ j) →
      ∀ i : Fin n, nlJacobiStep V w b z₁ i ≤ nlJacobiStep V w b z₂ i := by
  intro z₁ z₂ hle i
  apply nlJacobiStep_le_of_phi_le V w b z₁ h i (nlJacobiStep V w b z₂ i)
  rw [nlJacobiStep_spec V w b z₂ h i]
  have hflux : offDiagFlux w z₁ i ≤ offDiagFlux w z₂ i := by
    unfold offDiagFlux
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hle j) (h.hWNonneg i j)
  linarith

/-! ### `WF.3` — Unconditional Discrete Maximum Principle (Overshoot-Free at Arbitrary `Fo`) -/

theorem nlJacobi_unconditional_dmp {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (h : NlJacobiSystemValid V w) :
    ∀ i : Fin n,
      (∀ L U : ℝ, (∀ j : Fin n, L ≤ z j ∧ z j ≤ U) →
        L ≤ nlJacobiStepZeroSource V w z i ∧ nlJacobiStepZeroSource V w z i ≤ U) ∧
      (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ z ≤ nlJacobiStepZeroSource V w z i ∧
        nlJacobiStepZeroSource V w z i ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ z) := by
  intro i
  have hLU : ∀ L U : ℝ, (∀ j : Fin n, L ≤ z j ∧ z j ≤ U) →
      L ≤ nlJacobiStepZeroSource V w z i ∧ nlJacobiStepZeroSource V w z i ≤ U := by
    intro L U hBnd
    constructor
    · apply le_nlJacobiStep_of_phi_le V w (fun k => V k (z k)) z h i L
      unfold pointImplicitPhi diagCond offDiagFlux
      have hVL : V i L ≤ V i (z i) := (h.hPhiValid i).hMono (hBnd i).1
      have hSum : (∑ j ∈ Finset.univ.erase i, w i j) * L ≤
          ∑ j ∈ Finset.univ.erase i, w i j * z j := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hBnd j).1 (h.hWNonneg i j)
      linarith
    · apply nlJacobiStep_le_of_phi_le V w (fun k => V k (z k)) z h i U
      unfold pointImplicitPhi diagCond offDiagFlux
      have hVU : V i (z i) ≤ V i U := (h.hPhiValid i).hMono (hBnd i).2
      have hSum : ∑ j ∈ Finset.univ.erase i, w i j * z j ≤
          (∑ j ∈ Finset.univ.erase i, w i j) * U := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hBnd j).2 (h.hWNonneg i j)
      linarith
  refine ⟨hLU, ?_⟩
  apply hLU (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ z) (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ z)
  intro j
  exact ⟨Finset.inf'_le z (Finset.mem_univ j), Finset.le_sup' z (Finset.mem_univ j)⟩

theorem nlJacobi_fo_1e12_sliver_no_overshoot :
    let A : ℝ := 1
    let w : ℝ := 10 ^ 12
    let z0 : ℝ := 0
    let z1 : ℝ := 2
    let zWfp : ℝ := (w * z1 + A * z0) / (A + w)
    w / A = 10 ^ 12 ∧
    A * zWfp + w * zWfp = A * z0 + w * z1 ∧
    z0 < zWfp ∧
    zWfp < z1 := by
  dsimp only
  norm_num

/-! ### `WF.4` — Strict 1-Ring Wetting Guarantee (Defeating `IC.5`) -/

theorem nlJacobi_strict_one_ring_wetting {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (zmin z S : Fin n → ℝ) (i : Fin n)
    (h : DryCellWettingValid V w zmin z S i) :
    zmin i < nlJacobiStep V w (fun k => V k (z k) + S k) z i := by
  apply lt_nlJacobiStep_of_phi_lt V w (fun k => V k (z k) + S k) z h.hSys i (zmin i)
  unfold pointImplicitPhi diagCond offDiagFlux
  rw [h.hDryAt]
  obtain ⟨j₀, hj₀ne, hwpos, hzj₀⟩ := h.hWetNbr
  have hDiffPos : 0 < ∑ j ∈ Finset.univ.erase i, w i j * (z j - zmin i) := by
    have hj₀mem : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩
    have hterm_pos : 0 < w i j₀ * (z j₀ - zmin i) := mul_pos hwpos (by linarith)
    have hnonneg : ∀ j ∈ Finset.univ.erase i, 0 ≤ w i j * (z j - zmin i) := by
      intro j hj
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases lt_or_eq_of_le (h.hSys.hWNonneg i j) with hwlt | hweq
      · exact mul_nonneg (le_of_lt hwlt) (by linarith [h.hSillActive j hjne hwlt])
      · rw [← hweq, zero_mul]
    have hsingle : w i j₀ * (z j₀ - zmin i) ≤
        ∑ j ∈ Finset.univ.erase i, w i j * (z j - zmin i) :=
      Finset.single_le_sum hnonneg hj₀mem
    linarith
  have hExpand : ∑ j ∈ Finset.univ.erase i, w i j * (z j - zmin i) =
      (∑ j ∈ Finset.univ.erase i, w i j * z j) -
        (∑ j ∈ Finset.univ.erase i, w i j) * zmin i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hSnn := h.hSourceNonneg
  linarith

/-! ### `WF.5` — Rising-Limb Sub-Solution Sandwich & `Front-ASPIN-Lite` Local Cluster Theorem -/

theorem rising_limb_subsolution_sandwich {n : Nat}
    (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ) (b z0 zStar : Fin n → ℝ)
    (h : RisingLimbSubsolutionValid V w b z0 zStar) :
    ∀ m : Nat,
      (∀ i : Fin n, z0 i ≤ (nlJacobiStep V w b)^[m] z0 i) ∧
      (∀ i : Fin n, (nlJacobiStep V w b)^[m] z0 i ≤ (nlJacobiStep V w b)^[m + 1] z0 i) ∧
      (∀ i : Fin n, (nlJacobiStep V w b)^[m] z0 i ≤ zStar i) := by
  have hStep0 : ∀ i : Fin n, z0 i ≤ nlJacobiStep V w b z0 i := by
    intro i
    apply le_nlJacobiStep_of_phi_le V w b z0 h.hSys i (z0 i)
    have hres := h.hSubSol i
    unfold casulliResidual at hres
    linarith
  have hFix : nlJacobiStep V w b zStar = zStar :=
    nlJacobiStep_fixed_of_root V w b zStar h.hSys h.hRoot
  have hMono := nlJacobiStep_monotone V w b h.hSys
  intro m
  induction m with
  | zero =>
      refine ⟨fun _ => le_rfl, hStep0, h.hSub⟩
  | succ k ih =>
      rcases ih with ⟨hLo, hInc, hHi⟩
      refine ⟨fun i => le_trans (hLo i) (hInc i), ?_, ?_⟩
      · intro i
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hMono _ _ hInc i
      · intro i
        rw [Function.iterate_succ_apply']
        have h1 := hMono _ _ hHi i
        rwa [hFix] at h1

private lemma frontAspin_le_of_res {n : Nat}
    (S : Finset (Fin n)) (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z1 z2 : Fin n → ℝ)
    (hSys : NlJacobiSystemValid V w)
    (hCoupled : ∀ i ∈ S, StrictMono (V i) ∨ 0 < ∑ j ∈ Finset.univ \ S, w i j)
    (hExt : ∀ i : Fin n, i ∉ S → z1 i = z2 i)
    (hRes1 : ∀ i : Fin n, i ∈ S → casulliResidual V w b z1 i = 0)
    (hRes2 : ∀ i : Fin n, i ∈ S → casulliResidual V w b z2 i = 0) :
    ∀ i : Fin n, z1 i ≤ z2 i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁gt⟩ := hnot
  have hi₁S : i₁ ∈ S := by
    by_contra hnotS
    have heq := hExt i₁ hnotS
    linarith
  have hSne : S.Nonempty := ⟨i₁, hi₁S⟩
  let d : Fin n → ℝ := fun i => z1 i - z2 i
  obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S d hSne
  have hd0_pos : 0 < d i₀ := lt_of_lt_of_le (by dsimp only [d]; linarith) (hi₀max i₁ hi₁S)
  have hd_le : ∀ j : Fin n, d j ≤ d i₀ := by
    intro j
    by_cases hjS : j ∈ S
    · exact hi₀max j hjS
    · have hj0 : d j = 0 := by dsimp only [d]; linarith [hExt j hjS]
      linarith
  have hDiffEq :
      (V i₀ (z1 i₀) - V i₀ (z2 i₀)) +
        ∑ j ∈ Finset.univ.erase i₀, w i₀ j * (d i₀ - d j) = 0 := by
    have hr1 := hRes1 i₀ hi₀S
    have hr2 := hRes2 i₀ hi₀S
    unfold casulliResidual pointImplicitPhi diagCond offDiagFlux at hr1 hr2
    have hsum : ∑ j ∈ Finset.univ.erase i₀, w i₀ j * (d i₀ - d j) =
        ((∑ j ∈ Finset.univ.erase i₀, w i₀ j) * z1 i₀ -
          ∑ j ∈ Finset.univ.erase i₀, w i₀ j * z1 j) -
        ((∑ j ∈ Finset.univ.erase i₀, w i₀ j) * z2 i₀ -
          ∑ j ∈ Finset.univ.erase i₀, w i₀ j * z2 j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [d]
      ring
    rw [hsum]
    linarith
  have hVnn : 0 ≤ V i₀ (z1 i₀) - V i₀ (z2 i₀) := by
    have hle : z2 i₀ ≤ z1 i₀ := by dsimp only [d] at hd0_pos; linarith
    linarith [(hSys.hPhiValid i₀).hMono hle]
  have hTermNN : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ w i₀ j * (d i₀ - d j) := by
    intro j _
    exact mul_nonneg (hSys.hWNonneg i₀ j) (by linarith [hd_le j])
  have hSumNN : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, w i₀ j * (d i₀ - d j) :=
    Finset.sum_nonneg hTermNN
  rcases hCoupled i₀ hi₀S with hVStrict | hExtPos
  · have hVpos : 0 < V i₀ (z1 i₀) - V i₀ (z2 i₀) := by
      have hlt : z2 i₀ < z1 i₀ := by dsimp only [d] at hd0_pos; linarith
      linarith [hVStrict hlt]
    linarith
  · have hex : ∃ j₀ ∈ Finset.univ \ S, 0 < w i₀ j₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j ∈ Finset.univ \ S, w i₀ j = 0 :=
        Finset.sum_eq_zero fun j hj => le_antisymm (hall j hj) (hSys.hWNonneg i₀ j)
      linarith
    obtain ⟨j₀, hj₀mem, hwpos⟩ := hex
    have hj₀notS : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀mem).2
    have hj₀ne : j₀ ≠ i₀ := fun h => hj₀notS (h ▸ hi₀S)
    have hj₀erase : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩
    have hdj₀ : d j₀ = 0 := by dsimp only [d]; linarith [hExt j₀ hj₀notS]
    have hterm_pos : 0 < w i₀ j₀ * (d i₀ - d j₀) := by
      rw [hdj₀, sub_zero]
      exact mul_pos hwpos hd0_pos
    have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i₀, w i₀ j * (d i₀ - d j) :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum hTermNN hj₀erase)
    linarith

theorem front_aspin_local_existence_uniqueness_sandwich {n : Nat}
    (S : Finset (Fin n)) (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z0 zStar : Fin n → ℝ) (h : FrontAspinValid S V w b z0 zStar) :
    ∃! zS : Fin n → ℝ,
      (∀ i : Fin n, i ∉ S → zS i = z0 i) ∧
      (∀ i : Fin n, i ∈ S → casulliResidual V w b zS i = 0) ∧
      (∀ i : Fin n, z0 i ≤ zS i ∧ zS i ≤ zStar i) := by
  have hSys := h.hRise.hSys
  have hMonoJ := nlJacobiStep_monotone V w b hSys
  have hFix := nlJacobiStep_fixed_of_root V w b zStar hSys h.hRise.hRoot
  let F : (Fin n → ℝ) → (Fin n → ℝ) := frontAspinStep S V w b z0
  have hFMono : ∀ u v : Fin n → ℝ, (∀ j, u j ≤ v j) → ∀ i, F u i ≤ F v i := by
    intro u v huv i
    dsimp only [F, frontAspinStep]
    split_ifs
    · exact hMonoJ u v huv i
    · exact le_rfl
  have hFStep0 : ∀ i : Fin n, z0 i ≤ F z0 i := by
    intro i
    dsimp only [F, frontAspinStep]
    split_ifs
    · apply le_nlJacobiStep_of_phi_le V w b z0 hSys i (z0 i)
      have hres := h.hRise.hSubSol i
      unfold casulliResidual at hres
      linarith
    · exact le_rfl
  have hFUpper : ∀ i : Fin n, F zStar i ≤ zStar i := by
    intro i
    dsimp only [F, frontAspinStep]
    split_ifs
    · rw [hFix]
    · exact h.hRise.hSub i
  let u : Nat → Fin n → ℝ := fun m => F^[m] z0
  have huProps : ∀ m : Nat,
      (∀ i : Fin n, z0 i ≤ u m i) ∧
      (∀ i : Fin n, u m i ≤ u (m + 1) i) ∧
      (∀ i : Fin n, u m i ≤ zStar i) ∧
      (∀ i : Fin n, i ∉ S → u m i = z0 i) := by
    intro m
    induction m with
    | zero =>
        exact ⟨fun _ => le_rfl, hFStep0, h.hRise.hSub, fun _ _ => rfl⟩
    | succ k ih =>
        rcases ih with ⟨hLo, hInc, hHi, hExt⟩
        refine ⟨fun i => le_trans (hLo i) (hInc i), ?_, ?_, ?_⟩
        · intro i
          dsimp only [u]
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hFMono _ _ hInc i
        · intro i
          dsimp only [u]
          rw [Function.iterate_succ_apply']
          exact le_trans (hFMono _ _ hHi i) (hFUpper i)
        · intro i hiNotS
          dsimp only [u]
          rw [Function.iterate_succ_apply']
          dsimp only [F, frontAspinStep]
          simp only [hiNotS, ↓reduceIte]
  let zS : Fin n → ℝ := fun i => ⨆ m : Nat, u m i
  have hBdd : ∀ i : Fin n, BddAbove (Set.range fun m : Nat => u m i) := by
    intro i
    refine ⟨zStar i, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (huProps m).2.2.1 i
  have hMonoSeq : ∀ i : Fin n, Monotone (fun m : Nat => u m i) := by
    intro i
    exact monotone_nat_of_le_succ fun m => (huProps m).2.1 i
  have hLim : ∀ i : Fin n, Tendsto (fun m : Nat => u m i) atTop (𝓝 (zS i)) :=
    fun i => tendsto_atTop_ciSup (hMonoSeq i) (hBdd i)
  have hExtLim : ∀ i : Fin n, i ∉ S → zS i = z0 i := by
    intro i hiNotS
    have hconst : (fun m : Nat => u m i) = fun _ => z0 i :=
      funext fun m => (huProps m).2.2.2 i hiNotS
    have h1 := hLim i
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hSandLim : ∀ i : Fin n, z0 i ≤ zS i ∧ zS i ≤ zStar i := by
    intro i
    constructor
    · exact le_ciSup (hBdd i) 0
    · exact ciSup_le fun m => (huProps m).2.2.1 i
  have hResLim : ∀ i : Fin n, i ∈ S → casulliResidual V w b zS i = 0 := by
    intro i hiS
    have hEqStep : ∀ m : Nat,
        pointImplicitPhi (V i) (diagCond w i) (u (m + 1) i) =
          b i + offDiagFlux w (u m) i := by
      intro m
      have hsucc : u (m + 1) i = nlJacobiStep V w b (u m) i := by
        dsimp only [u]
        rw [Function.iterate_succ_apply']
        dsimp only [F, frontAspinStep]
        simp only [hiS, ↓reduceIte]
      rw [hsucc]
      exact nlJacobiStep_spec V w b (u m) hSys i
    have hLimSucc : Tendsto (fun m : Nat => u (m + 1) i) atTop (𝓝 (zS i)) :=
      (hLim i).comp (tendsto_add_atTop_nat 1)
    have hPhiCont : Continuous (pointImplicitPhi (V i) (diagCond w i)) :=
      (hSys.hPhiValid i).hCont.add (continuous_const.mul continuous_id)
    have hLhsLim :
        Tendsto (fun m : Nat => pointImplicitPhi (V i) (diagCond w i) (u (m + 1) i))
          atTop (𝓝 (pointImplicitPhi (V i) (diagCond w i) (zS i))) :=
      (hPhiCont.tendsto (zS i)).comp hLimSucc
    have hRhsLim :
        Tendsto (fun m : Nat => b i + offDiagFlux w (u m) i)
          atTop (𝓝 (b i + offDiagFlux w zS i)) := by
      unfold offDiagFlux
      refine tendsto_const_nhds.add ?_
      have hSumLim : ∀ (s : Finset (Fin n)),
          Tendsto (fun m : Nat => ∑ j ∈ s, w i j * u m j)
            atTop (𝓝 (∑ j ∈ s, w i j * zS j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp
        | insert a s ha ih =>
            have hfn : (fun m : Nat => ∑ j ∈ insert a s, w i j * u m j) =
                fun m : Nat => w i a * u m a + ∑ j ∈ s, w i j * u m j :=
              funext fun m => Finset.sum_insert ha
            rw [hfn, Finset.sum_insert ha]
            exact (tendsto_const_nhds.mul (hLim a)).add ih
      exact hSumLim (Finset.univ.erase i)
    have hEqFn :
        (fun m : Nat => pointImplicitPhi (V i) (diagCond w i) (u (m + 1) i)) =
          (fun m : Nat => b i + offDiagFlux w (u m) i) :=
      funext hEqStep
    rw [hEqFn] at hLhsLim
    have hFinalEq : pointImplicitPhi (V i) (diagCond w i) (zS i) = b i + offDiagFlux w zS i :=
      tendsto_nhds_unique hLhsLim hRhsLim
    unfold casulliResidual
    linarith
  refine ⟨zS, ⟨hExtLim, hResLim, hSandLim⟩, ?_⟩
  rintro zAlt ⟨hAltExt, hAltRes, _⟩
  funext i
  have h1 := frontAspin_le_of_res S V w b zAlt zS hSys h.hCoupledOrStrict
    (fun j hj => by rw [hAltExt j hj, hExtLim j hj]) hAltRes hResLim i
  have h2 := frontAspin_le_of_res S V w b zS zAlt hSys h.hCoupledOrStrict
    (fun j hj => by rw [hExtLim j hj, hAltExt j hj]) hResLim hAltRes i
  exact le_antisymm h1 h2

/-! ### `WF.6` — Computable `Rat` `NL-Jacobi-WFP` Verifier Soundness & `Fo = 2,000` Sliver Examples -/

private lemma ratDiagCond_cast {n : Nat} (w : Fin n → Fin n → Rat) (i : Fin n) :
    ((ratDiagCond w i : Rat) : ℝ) = diagCond (fun a b => (w a b : ℝ)) i := by
  unfold ratDiagCond diagCond
  exact ratCast_finSum_ite_ne i (fun j => w i j)

private lemma ratOffDiagFlux_cast {n : Nat} (w : Fin n → Fin n → Rat) (z : Fin n → Rat)
    (i : Fin n) :
    ((ratOffDiagFlux w z i : Rat) : ℝ) =
      offDiagFlux (fun a b => (w a b : ℝ)) (fun j => (z j : ℝ)) i := by
  unfold ratOffDiagFlux offDiagFlux
  have h := ratCast_finSum_ite_ne i (fun j => w i j * z j)
  rw [h]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma ratSysValid_of_checks {n : Nat} (inst : RatWfpInstance n)
    (hTab : ∀ i : Fin n, ratPwlValid (inst.tables i) = true)
    (hW : ∀ i j : Fin n, 0 ≤ inst.w i j)
    (hT : ∀ i : Fin n, 0 < ratDiagCond inst.w i) :
    NlJacobiSystemValid (realTables inst) (realWeights inst) := by
  refine ⟨fun i j => by unfold realWeights; exact_mod_cast hW i j, fun i => ?_⟩
  have hTPosR : (0 : ℝ) < diagCond (realWeights inst) i := by
    have hq : (0 : ℝ) < ((ratDiagCond inst.w i : Rat) : ℝ) := by exact_mod_cast hT i
    rwa [ratDiagCond_cast] at hq
  exact
    { hMono := monotone_realPwlEval (inst.tables i) (hTab i)
      hCont := continuous_realPwlEval (inst.tables i)
      hTNonneg := le_of_lt hTPosR
      hStrictOrPos := Or.inl hTPosR }

private lemma ratNlJacobiCell_eq_real {n : Nat} (inst : RatWfpInstance n)
    (hTab : ∀ i : Fin n, ratPwlValid (inst.tables i) = true)
    (hW : ∀ i j : Fin n, 0 ≤ inst.w i j)
    (hT : ∀ i : Fin n, 0 < ratDiagCond inst.w i) (i : Fin n) :
    (ratNlJacobiStep inst i : ℝ) =
      nlJacobiStep (realTables inst) (realWeights inst)
        (fun k => realTables inst k (realStage inst k) + realSource inst k) (realStage inst) i := by
  have hSys := ratSysValid_of_checks inst hTab hW hT
  apply nlJacobiStep_eq_of_eq (realTables inst) (realWeights inst)
    (fun k => realTables inst k (realStage inst k) + realSource inst k) (realStage inst) hSys i
  unfold ratNlJacobiStep ratNlJacobiCell
  simp only [not_le.mpr (hT i), ↓reduceIte]
  have hInv := (pwl_pointImplicit_strictMono_and_inv (inst.tables i) (ratDiagCond inst.w i)
    ⟨hTab i, hT i⟩).2.2.2.2.2.2
    (ratPwlEval (inst.tables i) (inst.z i) + inst.source i + ratOffDiagFlux inst.w inst.z i)
  unfold realTables realWeights realStage realSource
  rw [← ratDiagCond_cast inst.w i]
  rw [hInv]
  rw [Rat.cast_add, Rat.cast_add, ratCast_ratPwlEval, ratOffDiagFlux_cast]

theorem ratNlJacobiStep_sound {n : Nat}
    (inst : RatWfpInstance n) (h : RatWfpValid inst) :
    NlJacobiSystemValid (realTables inst) (realWeights inst) ∧
    (∀ i : Fin n,
      (ratNlJacobiStep inst i : ℝ) =
        nlJacobiStepZeroSource (realTables inst) (realWeights inst) (realStage inst) i) ∧
    (∀ i : Fin n,
      Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (realStage inst) ≤ (ratNlJacobiStep inst i : ℝ) ∧
      (ratNlJacobiStep inst i : ℝ) ≤ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (realStage inst)) := by
  have hp := h.hPass
  unfold verifyRatWfpInstance at hp
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨hTab, hW⟩, hT⟩, hSrc⟩
  have hSys := ratSysValid_of_checks inst hTab hW hT
  have hEq : ∀ i : Fin n,
      (ratNlJacobiStep inst i : ℝ) =
        nlJacobiStepZeroSource (realTables inst) (realWeights inst) (realStage inst) i := by
    intro i
    rw [ratNlJacobiCell_eq_real inst hTab hW hT i]
    have hSrcFn : (fun k => realTables inst k (realStage inst k) + realSource inst k) =
        (fun k => realTables inst k (realStage inst k)) := by
      funext k
      unfold realSource
      rw [hSrc k, Rat.cast_zero, add_zero]
    rw [hSrcFn]
    rfl
  refine ⟨hSys, hEq, fun i => ?_⟩
  rw [hEq i]
  exact (nlJacobi_unconditional_dmp (realTables inst) (realWeights inst) (realStage inst) hSys i).2

theorem ratNlJacobiStep_wetting_sound {n : Nat}
    (inst : RatWfpInstance n) (i : Fin n) (h : RatWfpWettingValid inst i) :
    (ratNlJacobiStep inst i : ℝ) =
      nlJacobiStep (realTables inst) (realWeights inst)
        (fun k => realTables inst k (realStage inst k) + realSource inst k) (realStage inst) i ∧
    ((inst.tables i).z0 : ℝ) < (ratNlJacobiStep inst i : ℝ) := by
  have hp := h.hPass
  unfold verifyRatWfpWetting at hp
  simp only [Bool.and_eq_true, finAll_eq_true_iff, finAny_eq_true_iff, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨hTab, hW⟩, hT⟩, hSrcNN⟩, hDryAt⟩, hSill⟩, ⟨j₀, hj₀ne, hj₀w, hj₀z⟩⟩
  have hSys := ratSysValid_of_checks inst hTab hW hT
  have hEq := ratNlJacobiCell_eq_real inst hTab hW hT i
  refine ⟨hEq, ?_⟩
  rw [hEq]
  let zmin : Fin n → ℝ := fun k => ((inst.tables k).z0 : ℝ)
  have hDryValid : DryCellWettingValid (realTables inst) (realWeights inst) zmin
      (realStage inst) (realSource inst) i := by
    refine
      { hSys := hSys
        hDryAt := by unfold realStage zmin; exact_mod_cast hDryAt
        hSourceNonneg := by unfold realSource; exact_mod_cast hSrcNN
        hSillActive := fun j hjne hwpos => ?_
        hWetNbr := ⟨j₀, hj₀ne, by unfold realWeights; exact_mod_cast hj₀w,
          by unfold realStage zmin; exact_mod_cast hj₀z⟩ }
    have hwposQ : (0 : Rat) < inst.w i j := by
      unfold realWeights at hwpos
      exact_mod_cast hwpos
    rcases hSill j with hjeq | hw0 | hle
    · exact absurd hjeq hjne
    · linarith
    · unfold realStage zmin; exact_mod_cast hle
  exact nlJacobi_strict_one_ring_wetting (realTables inst) (realWeights inst) zmin
    (realStage inst) (realSource inst) i hDryValid

end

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
    (ratNlJacobiStep mkNotchSliverFront3 0 : ℝ) < 2 := by
  have h1 : verifyRatWfpInstance (mkSliverFront2 50 100000 2) = true := by
    simp only [verifyRatWfpInstance, mkSliverFront2, finAll, ratPwlValid,
      ratDiagCond, finSum, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_last]
    norm_num [ratPwlSegsValid_nil]
  have h2 : verifyRatWfpWetting (mkSliverFront2 50 100000 2) 0 = true := by
    simp only [verifyRatWfpWetting, mkSliverFront2, finAll, finAny, ratPwlValid,
      ratDiagCond, finSum, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    norm_num [ratPwlSegsValid_nil]
  have h3 : ratNlJacobiStep (mkSliverFront2 50 100000 2) 0 = 4000 / 2001 := by
    simp only [ratNlJacobiStep, ratNlJacobiCell, mkSliverFront2, ratDiagCond, ratOffDiagFlux,
      finSum, ratPwlEval, ratPwlPhiInv, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    norm_num [ratPwlEvalAux_nil, ratPwlPhiInvAux_nil]
  have h4 : verifyRatWfpInstance mkNotchSliverFront3 = true := by
    simp only [verifyRatWfpInstance, mkNotchSliverFront3, finAll, ratPwlValid,
      ratDiagCond, finSum, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_last]
    norm_num
    simp only [ratPwlSegsValid_cons, ratPwlSegsValid_nil, Bool.and_eq_true, decide_eq_true_eq]
    norm_num
  have h5 : verifyRatWfpWetting mkNotchSliverFront3 0 = true := by
    simp only [verifyRatWfpWetting, mkNotchSliverFront3, finAll, finAny, ratPwlValid,
      ratDiagCond, finSum, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_last]
    norm_num
    simp only [ratPwlSegsValid_cons, ratPwlSegsValid_nil, Bool.and_eq_true, decide_eq_true_eq]
    norm_num
  have h6 : ratNlJacobiStep mkNotchSliverFront3 0 = 4009 / 2010 := by
    simp only [ratNlJacobiStep, ratNlJacobiCell, mkNotchSliverFront3, ratDiagCond, ratOffDiagFlux,
      finSum, ratPwlEval, ratPwlPhiInv, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    norm_num
    simp only [ratPwlEvalAux_cons, ratPwlEvalAux_nil, ratPwlPhiInvAux_cons, ratPwlPhiInvAux_nil]
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_, h4, h5, h6, ?_, ?_⟩
  · rw [h3]; norm_num
  · rw [h3]; norm_num
  · rw [h6]; norm_num
  · rw [h6]; norm_num

end FloodLeanWettingFrontNlPredictor
