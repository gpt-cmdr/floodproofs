module

public import FloodLeanFenchelZeroSolveCert.Spec.FenchelZeroSolveCert
public import FloodLeanFenchelZeroSolveCert.Proof.Common
public import FloodLeanFenchelZeroSolveCert.Proof.FenchelZeroSolveCert

/-! Non-vacuity witnesses for every hypothesis bundle in `domains/fenchel_zero_solve_cert`:
- `casulliEnergyValid_c4_witness` & `casulliEnergyCoercive_c4_witness`: 2-cell coupled graph
  using the Control `C4` non-convex piecewise-linear storage curve (`A_1 = 10 > A_2 = 2`).
- `fenchelDualAdmissible_witness`: admissible dual flux on a 2-cell subgrid graph.
- `zeroSolveCertValid_witness`: inhabits `ZeroSolveCertValid` on the programmatically derived
  5-cell sloping cascade via `cascade5_checker_verified` (`decide`).
- `sddZMatrix_witness` & `inexactNewtonValid_witness`: coupled 2-cell SDD M-matrix Casulli
  system with nonzero componentwise inexact Newton residual `0 < r < F(η)`.
- `dryBasinValid_witness` & `dryBasin_all_three_regimes_witness`: 2-cell connected pure-Neumann
  sub-basin with dry-bed subgrid storage witnessing all three Brugnano–Sestini regimes.
- `ratCheckerValid_witness`: inhabits `RatCheckerValid` via `cascade5_checker_verified`. -/

@[expose] public section

open Finset Filter

namespace FloodLeanFenchelZeroSolveCert

noncomputable section

/-- Shared 2-cell, 1-edge coupled graph (`0 → 1`, `C = 3`) for compact witnesses. -/
private def wGraph2 : WeightedGraph (Fin 2) (Fin 1) where
  src := fun _ => 0
  dst := fun _ => 1
  C := fun _ => 3

private lemma wGraph2_connected : GraphConnected wGraph2 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.refl

/-- W.FC1a Non-vacuity witness for `CasulliEnergyValid` using Control `C4` non-convex storage
(`A_1 = 10 > A_2 = 2`). -/
theorem casulliEnergyValid_c4_witness :
    ∃ (G : WeightedGraph (Fin 2) (Fin 1)) (Ψ V : Fin 2 → ℝ → ℝ),
      CasulliEnergyValid G Ψ V ∧ ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (V 0) := by
  have hc4 := c4_decreasing_slope_survives_fc1
  refine ⟨wGraph2, (fun _ => c4StrictPotential), (fun _ => c4StrictStorage), ?_, hc4.1⟩
  exact
    { hCNonneg := fun _ => by unfold wGraph2; norm_num
      hDeriv := fun _ x => hc4.2.1 x
      hMono := fun _ => hc4.2.2.monotone }

/-- W.FC1b Non-vacuity witness for `CasulliEnergyCoercive` using Control `C4` non-convex storage. -/
theorem casulliEnergyCoercive_c4_witness :
    ∃ (G : WeightedGraph (Fin 2) (Fin 1)) (Ψ V : Fin 2 → ℝ → ℝ),
      CasulliEnergyCoercive G Ψ V ∧ ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (V 0) := by
  have hc4 := c4_decreasing_slope_survives_fc1
  refine ⟨wGraph2, (fun _ => c4StrictPotential), (fun _ => c4StrictStorage), ?_, hc4.1⟩
  refine
    { hValid :=
        { hCNonneg := fun _ => by unfold wGraph2; norm_num
          hDeriv := fun _ x => hc4.2.1 x
          hMono := fun _ => hc4.2.2.monotone }
      hCoerc := fun η₁ η₂ hne => ?_ }
  have hex : ∃ i : Fin 2, η₁ i ≠ η₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact Or.inr ⟨i, hi, hc4.2.2⟩

/-- W.FC2 Non-vacuity witness for `FenchelDualAdmissible` on a 2-cell subgrid graph. -/
theorem fenchelDualAdmissible_witness :
    ∃ (G : WeightedGraph (Fin 2) (Fin 1)) (Ψ : Fin 2 → ℝ → ℝ) (b : Fin 2 → ℝ) (q : Fin 1 → ℝ),
      FenchelDualAdmissible G Ψ b q := by
  let Ψ : Fin 2 → ℝ → ℝ := fun _ x => subgridPsi 2 0 x
  let b : Fin 2 → ℝ := fun _ => 5
  let q : Fin 1 → ℝ := fun _ => 1
  refine ⟨wGraph2, Ψ, b, q, ⟨fun _ => by unfold wGraph2; norm_num, fun i => ?_⟩⟩
  have hdual : 0 ≤ b i - edgeDiv wGraph2 q i := by
    unfold edgeDiv wGraph2
    rw [Fin.sum_univ_one]
    fin_cases i <;> norm_num [b, q]
  exact (fenchelConj_subgridPsi (A := 2) (z := 0) (by norm_num) hdual).1

/-- W.FC3 Non-vacuity witness for `ZeroSolveCertValid` derived programmatically from the 5-cell
cascade network (`mkCascadeNetwork 3`) and discharged via `cascade5_checker_verified`. -/
theorem zeroSolveCertValid_witness :
    ∃ (G : WeightedGraph (Fin 5) (Fin 4)) (Ψ V : Fin 5 → ℝ → ℝ) (b ηHat : Fin 5 → ℝ)
      (q : Fin 4 → ℝ) (ε : ℝ) (W : Finset (Fin 5)) (z₀ m : Fin 5 → ℝ),
      ZeroSolveCertValid G Ψ V b ηHat q ε W z₀ m ∧ ε = 1 / 250 := by
  let inst := mkCascadeNetwork 3
  let etaHatQ := mkCascadePred 3
  let qQ := mkCascadeFlux 3
  let epsQ : Rat := 1 / 250
  have hPass := cascade5_checker_verified
  unfold verifyZeroSolveGap at hPass
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hPass
  rcases hPass with ⟨⟨⟨hAreaQ, hCondQ⟩, hDualNNQ⟩, _⟩
  have hAreaR : ∀ i : Fin 5, (0 : ℝ) < (inst.area i : ℝ) :=
    fun i => by exact_mod_cast hAreaQ i
  have hCondR : ∀ e : Fin 4, (0 : ℝ) < (realGraph inst).C e :=
    fun e => show (0 : ℝ) < ((inst.edges e).cond : ℝ) by exact_mod_cast hCondQ e
  -- Exact reference root of `mkCascadeNetwork 3`: `η_ref`.
  let ηRef : Fin 5 → ℝ := fun i => (mkCascadeRef 3 i : ℝ)
  have hRefRoot : IsCasulliRoot (realGraph inst) (realV inst) (realRhs inst) ηRef := by
    intro i
    have hgrad : ∀ e : Fin 4,
        (realGraph inst).C e * edgeGrad (realGraph inst) ηRef e = (mkCascadeFlux 3 e : ℝ) := by
      intro e
      fin_cases e <;>
        norm_num [realGraph, edgeGrad, mkCascadeNetwork, mkCascadeEdges, mkCascadeRef, mkCascadeFlux,
          inst, ηRef]
    have hlap : laplacian (realGraph inst) ηRef i =
        edgeDiv (realGraph inst) (fun e => (mkCascadeFlux 3 e : ℝ)) i := by
      unfold laplacian edgeDiv
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only
      rw [hgrad e]
    rw [hlap]
    have hrhs : realRhs inst i =
        realV inst i (ηRef i) + edgeDiv (realGraph inst) (fun e => (mkCascadeFlux 3 e : ℝ)) i := by
      unfold realRhs realV subgridV inst ηRef mkCascadeNetwork
      have hdiv : ((ratEdgeDiv (mkCascadeEdges 3) (mkCascadeFlux 3) i : Rat) : ℝ) =
          edgeDiv (realGraph (mkCascadeNetwork 3)) (fun e => (mkCascadeFlux 3 e : ℝ)) i := by
        unfold ratEdgeDiv edgeDiv realGraph mkCascadeNetwork
        rw [ratCast_finSum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Rat.cast_sub]
        by_cases h1 : (mkCascadeEdges 3 e).src = i <;>
          by_cases h2 : (mkCascadeEdges 3 e).dst = i <;> simp [h1, h2]
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
      rw [hdiv]
      rfl
    linarith
  have hGapLe := (verifyZeroSolveGap_sound inst etaHatQ qQ epsQ ⟨cascade5_checker_verified⟩
    ηRef hRefRoot).1
  have hcast : ((epsQ : Rat) : ℝ) = (1 / 250 : ℝ) := by dsimp only [epsQ]; norm_num
  rw [hcast] at hGapLe
  have hDualNNR : ∀ i : Fin 5,
      (0 : ℝ) ≤ realRhs inst i - edgeDiv (realGraph inst) (fun e => (qQ e : ℝ)) i := by
    intro i
    have hdiv : ((ratDiv inst qQ i : Rat) : ℝ) =
        edgeDiv (realGraph inst) (fun e => (qQ e : ℝ)) i := by
      unfold ratDiv ratEdgeDiv edgeDiv realGraph
      rw [ratCast_finSum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Rat.cast_sub]
      by_cases h1 : (inst.edges e).src = i <;>
        by_cases h2 : (inst.edges e).dst = i <;> simp [h1, h2]
    have hq : (0 : ℝ) ≤ ((inst.rhs i - ratDiv inst qQ i : Rat) : ℝ) := by
      exact_mod_cast hDualNNQ i
    rw [Rat.cast_sub, hdiv] at hq
    exact hq
  refine ⟨realGraph inst, realPsi inst, realV inst, realRhs inst,
    (fun i => (etaHatQ i : ℝ)), (fun e => (qQ e : ℝ)), (1 / 250 : ℝ),
    Finset.univ, (fun i => (inst.bed i : ℝ)), (fun i => (inst.area i : ℝ)), ?_, rfl⟩
  refine
    { hEnergy :=
        { hCNonneg := fun e => le_of_lt (hCondR e)
          hDeriv := fun i x => hasDerivAt_subgridPsi (inst.area i : ℝ) (inst.bed i : ℝ) x
          hMono := fun i x y hxy => by
            unfold realV subgridV
            exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (le_of_lt (hAreaR i)) }
      hDual :=
        ⟨hCondR, fun i => (fenchelConj_subgridPsi (hAreaR i) (hDualNNR i)).1⟩
      hGap := hGapLe
      hWetPos := fun i _ => hAreaR i
      hWetSlope := fun i _ x y hx hxy => by
        unfold realV subgridV
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - (inst.bed i : ℝ)),
            max_eq_right (by linarith : (0 : ℝ) ≤ x - (inst.bed i : ℝ))]
        linarith }

/-- W.FC4a Non-vacuity witness for `SddZMatrix`: coupled 2×2 Casulli matrix `[[2, -1], [-1, 2]]`. -/
theorem sddZMatrix_witness :
    ∃ A : Fin 2 → Fin 2 → ℝ, SddZMatrix A := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 2 else -1
  refine ⟨A, ?_, ?_⟩
  · intro i j hij; simp [A, hij]
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [A]

/-- W.FC4b Non-vacuity witness for `InexactNewtonValid`: coupled 2-cell convex system with
strictly positive residual `F(η) = (2, 2)` and strictly positive inexact residual `r = (1, 1)`. -/
theorem inexactNewtonValid_witness :
    ∃ (V : Fin 2 → ℝ → ℝ) (D : Fin 2 → ℝ) (T : Fin 2 → Fin 2 → ℝ)
      (b η ηStar δ r : Fin 2 → ℝ),
      InexactNewtonValid V D T b η ηStar δ r := by
  let V : Fin 2 → ℝ → ℝ := fun _ x => x
  let D : Fin 2 → ℝ := fun _ => 1
  let T : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1
  let b : Fin 2 → ℝ := fun _ => 0
  let ηStar : Fin 2 → ℝ := fun _ => 0
  let η : Fin 2 → ℝ := fun _ => 2
  let r : Fin 2 → ℝ := fun _ => 1
  let δ : Fin 2 → ℝ := fun _ => 1
  have hSdd : SddZMatrix (jacobianMat D T) := by
    refine ⟨?_, ?_⟩
    · intro i j hij; unfold jacobianMat; simp [T, hij]
    · intro i; rw [Fin.sum_univ_two]; fin_cases i <;> norm_num [jacobianMat, D, T]
  refine ⟨V, D, T, b, η, ηStar, δ, r, ?_⟩
  refine
    { hVConvex := fun _ => convexOn_id convex_univ
      hVDeriv := fun i => hasDerivAt_id (η i)
      hInvPos := sdd_zmatrix_invPos (jacobianMat D T) hSdd
      hRoot := fun i => by
        unfold casulliResidual matVec; rw [Fin.sum_univ_two]; fin_cases i <;> simp [V, T, b, ηStar]
      hResNonneg := fun i => by
        unfold casulliResidual matVec; rw [Fin.sum_univ_two]
        fin_cases i <;> norm_num [V, T, b, η]
      hStep := fun i => by
        unfold casulliResidual matVec jacobianMat; rw [Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases i <;> norm_num [V, D, T, b, η, δ, r]
      hInexact := fun i => by
        unfold casulliResidual matVec; rw [Fin.sum_univ_two]
        fin_cases i <;> norm_num [V, T, b, η, r] }

/-- W.FC5a Non-vacuity witness for `DryBasinValid`: connected 2-cell pure-Neumann sub-basin with
piecewise-linear dry-below-bed storage `V_i(η) = 2 * max(0, η - z₀_i)`. -/
theorem dryBasinValid_witness :
    ∃ (G : WeightedGraph (Fin 2) (Fin 1)) (Ψ V : Fin 2 → ℝ → ℝ) (z₀ : Fin 2 → ℝ),
      DryBasinValid G Ψ V z₀ := by
  let z₀ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  let Ψ : Fin 2 → ℝ → ℝ := fun i x => subgridPsi 2 (z₀ i) x
  let V : Fin 2 → ℝ → ℝ := fun i x => subgridV 2 (z₀ i) x
  refine ⟨wGraph2, Ψ, V, z₀, ?_⟩
  refine
    { hNonempty := ⟨0⟩
      hCPos := fun _ => by unfold wGraph2; norm_num
      hConn := wGraph2_connected
      hDeriv := fun i x => hasDerivAt_subgridPsi 2 (z₀ i) x
      hCont := fun i => by
        unfold V subgridV
        exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
      hDry := fun i x hx => by
        unfold V subgridV
        rw [max_eq_left (by linarith)]; ring
      hWetStrict := fun i x y hx hxy => by
        unfold V subgridV
        rw [max_eq_right (by linarith : 0 ≤ x - z₀ i),
            max_eq_right (by linarith : 0 ≤ y - z₀ i)]
        linarith
      hTop := fun i => by
        unfold V subgridV
        rw [Filter.tendsto_atTop]
        intro B
        rw [Filter.eventually_atTop]
        refine ⟨max (z₀ i) (z₀ i + B / 2), fun x hx => ?_⟩
        have h1 : z₀ i ≤ x := le_trans (le_max_left _ _) hx
        have h2 : z₀ i + B / 2 ≤ x := le_trans (le_max_right _ _) hx
        rw [max_eq_right (by linarith)]
        linarith }

/-- W.FC5b Companion concrete witness exercising all three Brugnano–Sestini regimes (`∑ b < 0`,
`∑ b = 0`, `∑ b > 0`) on the `dryBasinValid_witness` 2-cell closed sub-basin. -/
theorem dryBasin_all_three_regimes_witness :
    ∃ (G : WeightedGraph (Fin 2) (Fin 1)) (Ψ V : Fin 2 → ℝ → ℝ) (z₀ : Fin 2 → ℝ)
      (bNeg bZero bPos : Fin 2 → ℝ),
      DryBasinValid G Ψ V z₀ ∧
      (¬ ∃ η, IsCasulliRoot G V bNeg η) ∧
      (∃ η₁ η₂, η₁ ≠ η₂ ∧ IsCasulliRoot G V bZero η₁ ∧ IsCasulliRoot G V bZero η₂) ∧
      (∃! η, IsCasulliRoot G V bPos η) := by
  obtain ⟨G, Ψ, V, z₀, hDB⟩ := dryBasinValid_witness
  let bNeg : Fin 2 → ℝ := fun _ => -1
  let bZero : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  let bPos : Fin 2 → ℝ := fun _ => 1
  have h1 := (dry_basin_trichotomy G Ψ V z₀ bNeg hDB).1 (by
    rw [Fin.sum_univ_two]; norm_num [bNeg])
  have h2 := ((dry_basin_trichotomy G Ψ V z₀ bZero hDB).2.1 (by
    rw [Fin.sum_univ_two]; norm_num [bZero])).2.2
  have h3 := (dry_basin_trichotomy G Ψ V z₀ bPos hDB).2.2 (by
    rw [Fin.sum_univ_two]; norm_num [bPos])
  exact ⟨G, Ψ, V, z₀, bNeg, bZero, bPos, hDB, h1, h2, h3⟩

/-- W.FC6 Non-vacuity witness for `RatCheckerValid` via `norm_num` evaluation of the computable
rational checker on the derived 5-cell sloping cascade. -/
theorem ratCheckerValid_witness :
    ∃ (inst : RatSubgridInstance 5 4) (etaHat : Fin 5 → Rat) (q : Fin 4 → Rat) (eps : Rat),
      RatCheckerValid inst etaHat q eps :=
  ⟨mkCascadeNetwork 3, mkCascadePred 3, mkCascadeFlux 3, 1 / 250, ⟨cascade5_checker_verified⟩⟩

end

end FloodLeanFenchelZeroSolveCert
