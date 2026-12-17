module

public import FloodLeanFenchelZeroSolveCert.Spec.FenchelZeroSolveCert
public import FloodLeanFenchelZeroSolveCert.Proof.Common

/-!
Proof plan — `FenchelZeroSolveCert` (`FC.1`–`FC.6`)
Strategy: Reuse every shared graph-Laplacian, Bregman, Fenchel, and convex-subgradient lemma from
`Proof/Common.lean` (Bram Cohen Principles 1 & 2): derive `FC.1` convexity/uniqueness from the
exact Bregman + Laplacian excess identity (surviving Control `C4`); prove `FC.2` via Fenchel–Young
plus completing the square on edges; combine `FC.1` + `FC.2` for `FC.3` zero-solve soundness;
prove `FC.4` from supporting hyperplanes and `InvPos` (plus a parametric 2-cell normwise-residual
counterexample); prove `FC.5` Brugnano–Sestini trichotomy via compact-box energy minimization and
Fiedler coercivity; and prove `FC.6` rational-checker soundness once to discharge the derived
5-cell cascade via `decide`.
Lemmas: `casulliEnergy_sub_identity` (proved) · `casulliEnergy_convex_excess` (proved) ·
  `casulliEnergy_convexOn_and_root_min` (proved) · `casulliEnergy_strictConvexOn_and_unique_root`
  (proved) · `c4_decreasing_slope_survives_fc1` (proved) · `fenchel_primal_dual_gap_bound`
  (proved) · `fenchel_primal_dual_gap_exact_at_root` (proved) · `zero_solve_skip_soundness`
  (proved) · `inexact_newton_componentwise_monotone` (proved) · `sdd_zmatrix_invPos` (proved) ·
  `inexact_newton_normwise_counterexample` (proved) · `dry_basin_trichotomy` (proved) ·
  `verifyZeroSolveGap_sound` (proved) · `cascade5_checker_verified` (proved) ·
  `cascade5_zero_solve_error_bound` (proved)
Paired L2 probes: PENDING-L2 (see `Spec/FenchelZeroSolveCert.lean` Abstraction & Placeholder Ledger).
first_unjustified_step: Whether IEEE-754 `f64` rounding in production dual-gap evaluation or
stage-dependent face-conductance updates preserve the exact-arithmetic `FC.2`/`FC.3` skip margin
and `FC.4` componentwise monotonicity on real 2D meshes (all PENDING-L2).
-/

@[expose] public section

open Finset Set Filter Topology

namespace FloodLeanFenchelZeroSolveCert

noncomputable section

/-! ### Memoized Energy Excess Helpers (Principle 2) -/

private lemma casulliEnergy_sub_identity {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b η η₀ : ι → ℝ) :
    casulliEnergy G Ψ b η - casulliEnergy G Ψ b η₀ =
      dot (fun i => V i (η₀ i) + laplacian G η₀ i - b i) (fun i => η i - η₀ i) +
      (∑ i : ι, bregman (Ψ i) (V i) (η i) (η₀ i)) +
      (1 / 2) * laplacianEnergy G (fun i => η i - η₀ i) := by
  unfold casulliEnergy
  have hlap := laplacianEnergy_sub_expand G η η₀
  have hcells :
      (∑ i : ι, Ψ i (η i)) - (∑ i : ι, Ψ i (η₀ i)) =
        (∑ i : ι, V i (η₀ i) * (η i - η₀ i)) +
          ∑ i : ι, bregman (Ψ i) (V i) (η i) (η₀ i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bregman; ring
  have hdot :
      dot (fun i => V i (η₀ i) + laplacian G η₀ i - b i) (fun i => η i - η₀ i) =
        (∑ i : ι, V i (η₀ i) * (η i - η₀ i)) +
          dot (laplacian G η₀) (fun i => η i - η₀ i) - (dot b η - dot b η₀) := by
    unfold dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma casulliEnergy_convex_excess {ι E : Type*} [Fintype ι] [Fintype E]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b x y : ι → ℝ) {a c : ℝ} (hac : a + c = 1) :
    let m : ι → ℝ := fun i => a * x i + c * y i
    a * casulliEnergy G Ψ b x + c * casulliEnergy G Ψ b y - casulliEnergy G Ψ b m =
      a * (∑ i : ι, bregman (Ψ i) (V i) (x i) (m i)) +
      c * (∑ i : ι, bregman (Ψ i) (V i) (y i) (m i)) +
      (a * c / 2) * laplacianEnergy G (fun i => x i - y i) := by
  intro m
  have hlap := laplacianEnergy_convex_identity G x y hac
  have hcell :
      a * (∑ i : ι, Ψ i (x i)) + c * (∑ i : ι, Ψ i (y i)) - (∑ i : ι, Ψ i (m i)) =
        a * (∑ i : ι, bregman (Ψ i) (V i) (x i) (m i)) +
        c * (∑ i : ι, bregman (Ψ i) (V i) (y i) (m i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bregman
    have h1 : a * Ψ i (x i) + c * Ψ i (y i) - Ψ i (m i) =
        a * (Ψ i (x i) - Ψ i (m i) - V i (m i) * (x i - m i)) +
        c * (Ψ i (y i) - Ψ i (m i) - V i (m i) * (y i - m i)) +
        (a + c - 1) * Ψ i (m i) + V i (m i) * (a * x i + c * y i - (a + c) * m i) := by ring
    rw [h1, hac]
    dsimp only [m]
    ring
  have hlin : a * dot b x + c * dot b y - dot b m = 0 := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [m]; ring
  unfold casulliEnergy
  linarith

/-! ### `FC.1` — Casulli Energy Convexity & Uniqueness Under Non-Convex `V_i` -/

theorem casulliEnergy_convexOn_and_root_min {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b : ι → ℝ)
    (h : CasulliEnergyValid G Ψ V) :
    ConvexOn ℝ Set.univ (casulliEnergy G Ψ b) ∧
    ∀ ηStar : ι → ℝ, IsCasulliRoot G V b ηStar →
      (∀ η : ι → ℝ,
        casulliEnergy G Ψ b η - casulliEnergy G Ψ b ηStar =
          (∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i)) +
          (1 / 2) * laplacianEnergy G (fun i => η i - ηStar i)) ∧
      (∀ η : ι → ℝ, casulliEnergy G Ψ b ηStar ≤ casulliEnergy G Ψ b η) := by
  constructor
  · refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    have hex := casulliEnergy_convex_excess G Ψ V b x y hac
    have hbx : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (x i) (a * x i + c * y i) :=
      Finset.sum_nonneg fun i _ => bregman_nonneg (h.hDeriv i) (h.hMono i) _ _
    have hby : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (y i) (a * x i + c * y i) :=
      Finset.sum_nonneg fun i _ => bregman_nonneg (h.hDeriv i) (h.hMono i) _ _
    have hle : 0 ≤ (a * c / 2) * laplacianEnergy G (fun i => x i - y i) :=
      mul_nonneg (by nlinarith) (laplacianEnergy_nonneg G h.hCNonneg _)
    have hsmul : a • x + c • y = fun i => a * x i + c * y i := by
      funext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, smul_eq_mul, smul_eq_mul]
    have hax : 0 ≤ a * ∑ i : ι, bregman (Ψ i) (V i) (x i) (a * x i + c * y i) := mul_nonneg ha hbx
    have hcy : 0 ≤ c * ∑ i : ι, bregman (Ψ i) (V i) (y i) (a * x i + c * y i) := mul_nonneg hc hby
    dsimp only at hex
    linarith
  · intro ηStar hRoot
    have hexact : ∀ η : ι → ℝ,
        casulliEnergy G Ψ b η - casulliEnergy G Ψ b ηStar =
          (∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i)) +
          (1 / 2) * laplacianEnergy G (fun i => η i - ηStar i) := by
      intro η
      have hid := casulliEnergy_sub_identity G Ψ V b η ηStar
      have hdot0 : dot (fun i => V i (ηStar i) + laplacian G ηStar i - b i)
          (fun i => η i - ηStar i) = 0 := by
        unfold dot
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only
        rw [hRoot i]; ring
      linarith
    refine ⟨hexact, fun η => ?_⟩
    have hb : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i) :=
      Finset.sum_nonneg fun i _ => bregman_nonneg (h.hDeriv i) (h.hMono i) _ _
    have hl : 0 ≤ (1 / 2) * laplacianEnergy G (fun i => η i - ηStar i) :=
      mul_nonneg (by norm_num) (laplacianEnergy_nonneg G h.hCNonneg _)
    linarith [hexact η]

theorem casulliEnergy_strictConvexOn_and_unique_root {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b : ι → ℝ)
    (h : CasulliEnergyCoercive G Ψ V) :
    StrictConvexOn ℝ Set.univ (casulliEnergy G Ψ b) ∧
    ∀ ηStar : ι → ℝ, IsCasulliRoot G V b ηStar →
      (∀ η : ι → ℝ, η ≠ ηStar → casulliEnergy G Ψ b ηStar < casulliEnergy G Ψ b η) ∧
      (∀ η : ι → ℝ, IsCasulliRoot G V b η → η = ηStar) := by
  have hBase := casulliEnergy_convexOn_and_root_min G Ψ V b h.hValid
  constructor
  · refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac => ?_⟩
    have hex := casulliEnergy_convex_excess G Ψ V b x y hac
    let m : ι → ℝ := fun i => a * x i + c * y i
    have hbx : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (x i) (m i) :=
      Finset.sum_nonneg fun i _ => bregman_nonneg (h.hValid.hDeriv i) (h.hValid.hMono i) _ _
    have hby : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (y i) (m i) :=
      Finset.sum_nonneg fun i _ => bregman_nonneg (h.hValid.hDeriv i) (h.hValid.hMono i) _ _
    have hl : 0 ≤ (a * c / 2) * laplacianEnergy G (fun i => x i - y i) :=
      mul_nonneg (by nlinarith) (laplacianEnergy_nonneg G h.hValid.hCNonneg _)
    have hsmul : a • x + c • y = m := by
      funext i; simp [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, smul_eq_mul, smul_eq_mul]
    rcases h.hCoerc x y hxy with hLpos | ⟨i0, hi0ne, hStrict⟩
    · have hlpos : 0 < (a * c / 2) * laplacianEnergy G (fun i => x i - y i) :=
        mul_pos (by nlinarith) hLpos
      have hax : 0 ≤ a * ∑ i : ι, bregman (Ψ i) (V i) (x i) (m i) := mul_nonneg (le_of_lt ha) hbx
      have hcy : 0 ≤ c * ∑ i : ι, bregman (Ψ i) (V i) (y i) (m i) := mul_nonneg (le_of_lt hc) hby
      dsimp only at hex
      linarith
    · have hxne : x i0 ≠ m i0 := by
        intro heq
        have hdiff : x i0 - m i0 = c * (x i0 - y i0) := by
          dsimp only [m]
          have : a = 1 - c := by linarith
          rw [this]; ring
        have h0 : c * (x i0 - y i0) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hc0 | hxy0
        · exact (ne_of_gt hc) hc0
        · exact hi0ne (sub_eq_zero.mp hxy0)
      have hpos_i0 : 0 < bregman (Ψ i0) (V i0) (x i0) (m i0) :=
        bregman_pos_of_strictMono (h.hValid.hDeriv i0) hStrict hxne
      have hle_sum : bregman (Ψ i0) (V i0) (x i0) (m i0) ≤
          ∑ i : ι, bregman (Ψ i) (V i) (x i) (m i) :=
        Finset.single_le_sum
          (fun i _ => bregman_nonneg (h.hValid.hDeriv i) (h.hValid.hMono i) _ _)
          (Finset.mem_univ i0)
      have haxpos : 0 < a * ∑ i : ι, bregman (Ψ i) (V i) (x i) (m i) :=
        mul_pos ha (lt_of_lt_of_le hpos_i0 hle_sum)
      have hcy : 0 ≤ c * ∑ i : ι, bregman (Ψ i) (V i) (y i) (m i) := mul_nonneg (le_of_lt hc) hby
      dsimp only at hex
      linarith
  · intro ηStar hRoot
    have hstrictMin : ∀ η : ι → ℝ, η ≠ ηStar →
        casulliEnergy G Ψ b ηStar < casulliEnergy G Ψ b η := by
      intro η hne
      have hex := (hBase.2 ηStar hRoot).1 η
      have hb : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i) :=
        Finset.sum_nonneg fun i _ => bregman_nonneg (h.hValid.hDeriv i) (h.hValid.hMono i) _ _
      have hl : 0 ≤ (1 / 2) * laplacianEnergy G (fun i => η i - ηStar i) :=
        mul_nonneg (by norm_num) (laplacianEnergy_nonneg G h.hValid.hCNonneg _)
      rcases h.hCoerc η ηStar hne with hLpos | ⟨i0, hi0ne, hStrict⟩
      · linarith
      · have hpos_i0 : 0 < bregman (Ψ i0) (V i0) (η i0) (ηStar i0) :=
          bregman_pos_of_strictMono (h.hValid.hDeriv i0) hStrict hi0ne
        have hle_sum : bregman (Ψ i0) (V i0) (η i0) (ηStar i0) ≤
            ∑ i : ι, bregman (Ψ i) (V i) (η i) (ηStar i) :=
          Finset.single_le_sum
            (fun i _ => bregman_nonneg (h.hValid.hDeriv i) (h.hValid.hMono i) _ _)
            (Finset.mem_univ i0)
        linarith
    refine ⟨hstrictMin, fun η hRoot2 => ?_⟩
    by_contra hne
    have hlt1 := hstrictMin η hne
    have hle2 := (hBase.2 η hRoot2).2 ηStar
    linarith

theorem c4_decreasing_slope_survives_fc1 :
    ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) c4StrictStorage ∧
    (∀ x : ℝ, HasDerivAt c4StrictPotential (c4StrictStorage x) x) ∧
    StrictMono c4StrictStorage := by
  refine ⟨?_, ?_, ?_⟩
  · intro hConv
    have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hmem2 : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hineq := hConv.2 hmem0 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hineq
    have hpt : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hpt] at hineq
    unfold c4StrictStorage at hineq
    norm_num at hineq
  · intro x
    unfold c4StrictPotential c4StrictStorage
    refine hasDerivAt_ite_le_all
      (g := fun t => 5 * t ^ 2)
      (h := fun t => 5 + 10 * (t - 1) + (t - 1) ^ 2)
      (g' := fun t => 10 * t)
      (h' := fun t => 10 + 2 * (t - 1))
      (by norm_num) (by norm_num) (fun t _ => ?_) (fun t _ => ?_) x
    · have h1 := (hasDerivAt_sq_comp (hasDerivAt_id t)).const_mul (5 : ℝ)
      have hder : (5 : ℝ) * (2 * id t * 1) = 10 * t := by simp; ring
      rwa [hder] at h1
    · have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h1 := ((hsub.const_mul 10).const_add 5).add (hasDerivAt_sq_comp hsub)
      have hder : 10 * (1 : ℝ) + 2 * (t - 1) * 1 = 10 + 2 * (t - 1) := by ring
      rwa [hder] at h1
  · intro x y hxy
    unfold c4StrictStorage
    split_ifs <;> linarith

/-! ### `FC.2` — Fenchel–Rockafellar Flux-Space Primal–Dual Error Certificate -/

theorem fenchel_primal_dual_gap_bound {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ : ι → ℝ → ℝ) (b ηHat η : ι → ℝ) (q : E → ℝ)
    (h : FenchelDualAdmissible G Ψ b q) :
    casulliEnergy G Ψ b ηHat - casulliEnergy G Ψ b η ≤ fenchelDualGap G Ψ b ηHat q := by
  let s : ι → ℝ := fun i => b i - edgeDiv G q i
  -- Step 1: Cellwise Fenchel–Young lower bound on `Ψ_i(η_i)`.
  have hFY : ∑ i : ι, (s i * η i - fenchelConj (Ψ i) (s i)) ≤ ∑ i : ι, Ψ i (η i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsup : s i * η i - Ψ i (η i) ≤ fenchelConj (Ψ i) (s i) :=
      le_csSup (h.hBdd i) ⟨η i, rfl⟩
    linarith
  -- Step 2: Edgewise completing-the-square lower bound on `(1/2) C_e (Δ_e η)^2 - q_e Δ_e η`.
  have hEdgeLow :
      ∑ e : E, (-(1 / 2) * (q e ^ 2 / G.C e)) ≤
        (1 / 2) * laplacianEnergy G η - ∑ e : E, q e * edgeGrad G η e := by
    unfold laplacianEnergy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hCne : G.C e ≠ 0 := ne_of_gt (h.hCPos e)
    have hsq : 0 ≤ (1 / 2) * G.C e * (edgeGrad G η e - q e / G.C e) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (h.hCPos e))) (sq_nonneg _)
    have hid :
        (1 / 2) * G.C e * (edgeGrad G η e - q e / G.C e) ^ 2 =
          (1 / 2) * (G.C e * (edgeGrad G η e) ^ 2) - q e * edgeGrad G η e +
            (1 / 2) * (q e ^ 2 / G.C e) := by
      field_simp [hCne]; ring
    linarith
  -- Step 3: Exact edgewise square expansion at `ηHat`.
  have hEdgeHat :
      (1 / 2) * ∑ e : E, G.C e * (edgeGrad G ηHat e - q e / G.C e) ^ 2 =
        (1 / 2) * laplacianEnergy G ηHat - ∑ e : E, q e * edgeGrad G ηHat e +
          ∑ e : E, (1 / 2) * (q e ^ 2 / G.C e) := by
    unfold laplacianEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hCne : G.C e ≠ 0 := ne_of_gt (h.hCPos e)
    field_simp [hCne]; ring
  -- Step 4: Discrete Green's identity links `edgeDiv G q` to `edgeGrad G` for both `η` and `ηHat`.
  have hGreen_η : ∑ i : ι, s i * η i = dot b η - ∑ e : E, q e * edgeGrad G η e := by
    have hg := dot_edgeDiv_eq_edgeGrad G q η
    unfold dot at hg ⊢
    dsimp only [s]
    rw [← hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hGreen_hat : ∑ i : ι, ηHat i * s i = dot b ηHat - ∑ e : E, q e * edgeGrad G ηHat e := by
    have hg := dot_edgeDiv_eq_edgeGrad G q ηHat
    unfold dot at hg ⊢
    dsimp only [s]
    rw [← hg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hWeak :
      -(∑ i : ι, fenchelConj (Ψ i) (s i)) - ∑ e : E, (1 / 2) * (q e ^ 2 / G.C e) ≤
        casulliEnergy G Ψ b η := by
    unfold casulliEnergy
    rw [Finset.sum_sub_distrib] at hFY
    have hneg : ∑ e : E, (-(1 / 2) * (q e ^ 2 / G.C e)) =
        -(∑ e : E, (1 / 2) * (q e ^ 2 / G.C e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hGapEq :
      fenchelDualGap G Ψ b ηHat q =
        casulliEnergy G Ψ b ηHat + (∑ i : ι, fenchelConj (Ψ i) (s i)) +
          ∑ e : E, (1 / 2) * (q e ^ 2 / G.C e) := by
    unfold fenchelDualGap casulliEnergy
    rw [hEdgeHat]
    have hcellSum :
        ∑ i : ι, (Ψ i (ηHat i) + fenchelConj (Ψ i) (s i) - ηHat i * s i) =
          (∑ i : ι, Ψ i (ηHat i)) + (∑ i : ι, fenchelConj (Ψ i) (s i)) - ∑ i : ι, ηHat i * s i := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    dsimp only [s] at hcellSum hGreen_hat ⊢
    linarith
  linarith

theorem fenchel_primal_dual_gap_exact_at_root {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b ηStar : ι → ℝ)
    (h : CasulliEnergyValid G Ψ V)
    (hCPos : ∀ e : E, 0 < G.C e)
    (hRoot : IsCasulliRoot G V b ηStar) :
    let qStar : E → ℝ := fun e => G.C e * edgeGrad G ηStar e
    FenchelDualAdmissible G Ψ b qStar ∧ fenchelDualGap G Ψ b ηStar qStar = 0 := by
  intro qStar
  have hsEq : ∀ i : ι, b i - edgeDiv G qStar i = V i (ηStar i) := by
    intro i
    have hr := hRoot i
    change V i (ηStar i) + edgeDiv G qStar i = b i at hr
    linarith
  have hConj : ∀ i : ι,
      BddAbove (Set.range fun u : ℝ => (b i - edgeDiv G qStar i) * u - Ψ i u) ∧
      fenchelConj (Ψ i) (b i - edgeDiv G qStar i) =
        V i (ηStar i) * ηStar i - Ψ i (ηStar i) := by
    intro i
    rw [hsEq i]
    exact fenchelConj_eq_of_deriv (h.hDeriv i) (h.hMono i) rfl
  refine ⟨⟨hCPos, fun i => (hConj i).1⟩, ?_⟩
  unfold fenchelDualGap
  have hCell0 :
      ∑ i : ι, (Ψ i (ηStar i) + fenchelConj (Ψ i) (b i - edgeDiv G qStar i) -
        ηStar i * (b i - edgeDiv G qStar i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hConj i).2, hsEq i]
    ring
  have hEdge0 :
      ∑ e : E, G.C e * (edgeGrad G ηStar e - qStar e / G.C e) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    dsimp only [qStar]
    have hCne : G.C e ≠ 0 := ne_of_gt (hCPos e)
    have hdiv : G.C e * edgeGrad G ηStar e / G.C e = edgeGrad G ηStar e :=
      mul_div_cancel_left₀ _ hCne
    rw [hdiv]
    ring
  rw [hCell0, hEdge0]
  ring

/-! ### `FC.3` — Zero-Solve Skipping Soundness -/

theorem zero_solve_skip_soundness {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b ηHat ηStar : ι → ℝ) (q : E → ℝ) (ε : ℝ)
    (W : Finset ι) (z₀ m : ι → ℝ)
    (h : ZeroSolveCertValid G Ψ V b ηHat q ε W z₀ m)
    (hRoot : IsCasulliRoot G V b ηStar) :
    (1 / 2) * laplacianEnergy G (fun i => ηHat i - ηStar i) ≤ ε ∧
    ((∀ i ∈ W, z₀ i ≤ ηHat i ∧ z₀ i ≤ ηStar i) →
      (1 / 2) * ∑ i ∈ W, m i * (ηHat i - ηStar i) ^ 2 ≤ ε) := by
  have hExcess := ((casulliEnergy_convexOn_and_root_min G Ψ V b h.hEnergy).2 ηStar hRoot).1 ηHat
  have hDual := fenchel_primal_dual_gap_bound G Ψ b ηHat ηStar q h.hDual
  have hTot :
      (∑ i : ι, bregman (Ψ i) (V i) (ηHat i) (ηStar i)) +
        (1 / 2) * laplacianEnergy G (fun i => ηHat i - ηStar i) ≤ ε := by
    linarith [h.hGap]
  have hBregNN : ∀ i : ι, 0 ≤ bregman (Ψ i) (V i) (ηHat i) (ηStar i) :=
    fun i => bregman_nonneg (h.hEnergy.hDeriv i) (h.hEnergy.hMono i) _ _
  have hLapNN : 0 ≤ (1 / 2) * laplacianEnergy G (fun i => ηHat i - ηStar i) :=
    mul_nonneg (by norm_num) (laplacianEnergy_nonneg G h.hEnergy.hCNonneg _)
  constructor
  · have hSumNN : 0 ≤ ∑ i : ι, bregman (Ψ i) (V i) (ηHat i) (ηStar i) :=
      Finset.sum_nonneg fun i _ => hBregNN i
    linarith
  · intro hWet
    have hWle :
        (1 / 2) * ∑ i ∈ W, m i * (ηHat i - ηStar i) ^ 2 ≤
          ∑ i ∈ W, bregman (Ψ i) (V i) (ηHat i) (ηStar i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hq := bregman_ge_half_quad_on (h.hEnergy.hDeriv i) (h.hWetSlope i hi)
        (hWet i hi).2 (hWet i hi).1
      linarith
    have hSubLe :
        ∑ i ∈ W, bregman (Ψ i) (V i) (ηHat i) (ηStar i) ≤
          ∑ i : ι, bregman (Ψ i) (V i) (ηHat i) (ηStar i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun i _ _ => hBregNN i
    linarith

/-! ### `FC.4` — Componentwise Monotone Inexactness Lemma & Normwise Counterexample -/

private lemma matVec_sub {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (u v : ι → ℝ) (i : ι) :
    matVec A (fun j => u j - v j) i = matVec A u i - matVec A v i := by
  unfold matVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma matVec_jacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → ℝ) (T : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :
    matVec (jacobianMat D T) v i = D i * v i + matVec T v i := by
  unfold matVec jacobianMat
  have hsplit :
      ∑ j : ι, ((if i = j then D i else 0) + T i j) * v j =
        (∑ j : ι, if i = j then D i * v j else 0) + ∑ j : ι, T i j * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

theorem inexact_newton_componentwise_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → ℝ → ℝ) (D : ι → ℝ) (T : ι → ι → ℝ) (b η ηStar δ r : ι → ℝ)
    (h : InexactNewtonValid V D T b η ηStar δ r) :
    (∀ i : ι, r i ≤ casulliResidual V T b (fun j => η j - δ j) i) ∧
    (∀ i : ι, 0 ≤ casulliResidual V T b (fun j => η j - δ j) i) ∧
    (∀ i : ι, ηStar i ≤ η i - δ i ∧ η i - δ i ≤ η i) := by
  -- 1. `A δ = F(η) - r ≥ 0` ⇒ `δ ≥ 0` via `InvPos A`.
  have hDeltaNN : ∀ i : ι, 0 ≤ δ i := by
    refine h.hInvPos δ fun i => ?_
    rw [h.hStep i]
    linarith [(h.hInexact i).2]
  -- 2. Convexity of `V` at `η` gives `F(η - δ) ≥ r ≥ 0`.
  have hResGeR : ∀ i : ι, r i ≤ casulliResidual V T b (fun j => η j - δ j) i := by
    intro i
    have hsub := convexOn_subgrad_ineq (h.hVConvex i) (h.hVDeriv i) (η i - δ i)
    have hstep := h.hStep i
    rw [matVec_jacobian] at hstep
    unfold casulliResidual at hstep ⊢
    rw [matVec_sub]
    linarith
  have hResNN : ∀ i : ι, 0 ≤ casulliResidual V T b (fun j => η j - δ j) i :=
    fun i => le_trans (h.hInexact i).1 (hResGeR i)
  -- 3. `A ((η - δ) - η*) = (V(η*) - V(η) - D(η* - η)) + r ≥ 0` ⇒ `η* ≤ η - δ`.
  have hLower : ∀ i : ι, ηStar i ≤ η i - δ i := by
    have hdiffNN : ∀ i : ι, 0 ≤ (η i - δ i) - ηStar i := by
      refine h.hInvPos (fun j => (η j - δ j) - ηStar j) fun i => ?_
      have hconv := convexOn_subgrad_ineq (h.hVConvex i) (h.hVDeriv i) (ηStar i)
      have hstep := h.hStep i
      have hroot := h.hRoot i
      rw [matVec_jacobian] at hstep ⊢
      rw [matVec_sub, matVec_sub]
      unfold casulliResidual at hstep hroot
      linarith [(h.hInexact i).1]
    intro i
    linarith [hdiffNN i]
  exact ⟨hResGeR, hResNN, fun i => ⟨hLower i, by linarith [hDeltaNN i]⟩⟩

theorem sdd_zmatrix_invPos {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (h : SddZMatrix A) :
    InvPos A := by
  intro v hAv
  by_cases hEmp : IsEmpty ι
  · intro i; exact hEmp.elim i
  · have hNe : (Finset.univ : Finset ι).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact not_isEmpty_iff.mp hEmp
    obtain ⟨i₀, _, hi₀Min⟩ := Finset.exists_min_image Finset.univ v hNe
    have hminNN : 0 ≤ v i₀ := by
      by_contra hlt
      push Not at hlt
      have hrowLe : matVec A v i₀ ≤ (∑ j : ι, A i₀ j) * v i₀ := by
        unfold matVec
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : i₀ = j
        · subst hj; exact le_rfl
        · exact mul_le_mul_of_nonpos_left (hi₀Min j (Finset.mem_univ j)) (h.hOffNonpos i₀ j hj)
      have hneg : (∑ j : ι, A i₀ j) * v i₀ < 0 :=
        mul_neg_of_pos_of_neg (h.hRowSumPos i₀) hlt
      linarith [hAv i₀]
    intro i
    exact le_trans hminNN (hi₀Min i (Finset.mem_univ i))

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
      η 0 - δ 0 < ηStar 0 := by
  let α : ℝ := min (ε / 2) (1 / 2)
  have hαPos : 0 < α := lt_min (by linarith) (by norm_num)
  have hαLe : α ≤ ε / 2 := min_le_left _ _
  let V : Fin 2 → ℝ → ℝ := fun _ x => x
  let D : Fin 2 → ℝ := fun _ => 1
  let T : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1
  let b : Fin 2 → ℝ := fun _ => 0
  let ηStar : Fin 2 → ℝ := fun _ => 0
  let η : Fin 2 → ℝ := fun i => if i = 0 then 1 + α / 3 else 2 + α / 6
  let r : Fin 2 → ℝ := fun i => if i = 0 then -(α / 2) else 0
  let δ : Fin 2 → ℝ := fun i => if i = 0 then 1 + 2 * α / 3 else 2 + α / 3
  refine ⟨V, D, T, b, η, ηStar, δ, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact convexOn_id convex_univ
  · intro i; exact hasDerivAt_id (η i)
  · refine ⟨?_, ?_⟩
    · intro i j hij
      unfold jacobianMat
      simp only [hij, ↓reduceIte, T]
      norm_num
    · intro i
      rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num [jacobianMat, D, T]
  · intro i
    unfold casulliResidual matVec
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [V, T, b, ηStar]
  · intro i
    unfold casulliResidual matVec
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [V, T, b, η] <;> linarith
  · intro i
    unfold casulliResidual matVec jacobianMat
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> simp [V, D, T, b, η, δ, r] <;> ring
  · unfold normSq dot
    rw [Fin.sum_univ_two]
    simp only [r, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    nlinarith
  · unfold casulliResidual matVec
    rw [Fin.sum_univ_two]
    simp only [V, T, b, η, δ, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linarith
  · simp only [η, δ, ηStar, Fin.isValue, ↓reduceIte]
    linarith

/-! ### `FC.5` — Brugnano–Sestini Singular-`T` Dry-Basin Trichotomy -/

private lemma dryBasin_V_nonneg {ι E : Type*} [Fintype ι] [Fintype E]
    {G : WeightedGraph ι E} {Ψ V : ι → ℝ → ℝ} {z₀ : ι → ℝ}
    (h : DryBasinValid G Ψ V z₀) (i : ι) (x : ℝ) :
    0 ≤ V i x := by
  by_cases hx : x ≤ z₀ i
  · rw [h.hDry i x hx]
  · push Not at hx
    have hlt := h.hWetStrict i (z₀ i) x le_rfl hx
    rw [h.hDry i (z₀ i) le_rfl] at hlt
    exact le_of_lt hlt

private lemma dryBasin_V_mono {ι E : Type*} [Fintype ι] [Fintype E]
    {G : WeightedGraph ι E} {Ψ V : ι → ℝ → ℝ} {z₀ : ι → ℝ}
    (h : DryBasinValid G Ψ V z₀) (i : ι) :
    Monotone (V i) := by
  intro x y hxy
  by_cases hx : x ≤ z₀ i
  · rw [h.hDry i x hx]
    exact dryBasin_V_nonneg h i y
  · push Not at hx
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h.hWetStrict i x y (le_of_lt hx) hlt)

private lemma dot_le_quad_split {ι : Type*} [Fintype ι]
    (b w : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dot b w ≤ (lam / 2) * normSq w + normSq b / (2 * lam) := by
  have hcs := cauchy_schwarz_sq b w
  have hrhsNN : 0 ≤ (lam / 2) * normSq w + normSq b / (2 * lam) :=
    add_nonneg (mul_nonneg (by linarith) (normSq_nonneg w))
      (div_nonneg (normSq_nonneg b) (by linarith))
  have hsq : (dot b w) ^ 2 ≤ ((lam / 2) * normSq w + normSq b / (2 * lam)) ^ 2 := by
    have hdiff :
        ((lam / 2) * normSq w + normSq b / (2 * lam)) ^ 2 - normSq b * normSq w =
          ((lam / 2) * normSq w - normSq b / (2 * lam)) ^ 2 := by
      field_simp [ne_of_gt hlam]; ring
    nlinarith [sq_nonneg ((lam / 2) * normSq w - normSq b / (2 * lam))]
  nlinarith

private lemma hasDerivAt_casulliEnergy_update {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (Ψ V : ι → ℝ → ℝ) (b η : ι → ℝ)
    (hDeriv : ∀ (i : ι) (x : ℝ), HasDerivAt (Ψ i) (V i x) x) (i : ι) :
    HasDerivAt (fun t : ℝ => casulliEnergy G Ψ b (Function.update η i t))
      (V i (η i) + laplacian G η i - b i) (η i) := by
  have hPsi : HasDerivAt (fun t : ℝ => ∑ j : ι, Ψ j (Function.update η i t j))
      (V i (η i)) (η i) := by
    have hterm : ∀ j : ι,
        HasDerivAt (fun t : ℝ => Ψ j (Function.update η i t j))
          (if j = i then V i (η i) else 0) (η i) := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hfn : (fun t : ℝ => Ψ j (Function.update η j t j)) = fun t => Ψ j t := by
          funext t; simp
        rw [hfn, ite_eq_left rfl]
        exact hDeriv j (η j)
      · have hfn : (fun t : ℝ => Ψ j (Function.update η i t j)) = fun _ => Ψ j (η j) := by
          funext t; simp [hj]
        rw [hfn, ite_eq_right hj]
        exact hasDerivAt_const (η i) (Ψ j (η j))
    have htot := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have hsum : ∑ j : ι, (if j = i then V i (η i) else 0) = V i (η i) := by
      rw [Finset.sum_ite_eq']; simp
    rwa [hsum] at htot
  have hLap := hasDerivAt_half_laplacianEnergy_update G η i
  have hDot : HasDerivAt (fun t : ℝ => dot b (Function.update η i t)) (b i) (η i) := by
    unfold dot
    have hterm : ∀ j : ι,
        HasDerivAt (fun t : ℝ => b j * Function.update η i t j)
          (if j = i then b i else 0) (η i) := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hfn : (fun t : ℝ => b j * Function.update η j t j) = fun t => b j * t := by
          funext t; simp
        rw [hfn, ite_eq_left rfl]
        simpa using (hasDerivAt_id (η j)).const_mul (b j)
      · have hfn : (fun t : ℝ => b j * Function.update η i t j) = fun _ => b j * η j := by
          funext t; simp [hj]
        rw [hfn, ite_eq_right hj]
        exact hasDerivAt_const (η i) (b j * η j)
    have htot := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have hsum : ∑ j : ι, (if j = i then b i else 0) = b i := by
      rw [Finset.sum_ite_eq']; simp
    rwa [hsum] at htot
  unfold casulliEnergy
  exact (hPsi.add hLap).sub hDot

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
    (0 < ∑ i : ι, b i → ∃! η : ι → ℝ, IsCasulliRoot G V b η) := by
  have hNeUniv : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact h.hNonempty
  have hCardPos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : Nonempty ι := h.hNonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hRootSum : ∀ η : ι → ℝ, IsCasulliRoot G V b η → ∑ i : ι, V i (η i) = ∑ i : ι, b i := by
    intro η hR
    have hsum : ∑ i : ι, (V i (η i) + laplacian G η i) = ∑ i : ι, b i :=
      Finset.sum_congr rfl fun i _ => hR i
    rw [Finset.sum_add_distrib, sum_laplacian_eq_zero, add_zero] at hsum
    exact hsum
  have hVMono : ∀ i : ι, Monotone (V i) := fun i => dryBasin_V_mono h i
  obtain ⟨lam, hlamPos, hFiedler⟩ := connected_fiedler_coercive G h.hNonempty h.hCPos h.hConn
  refine ⟨?_, ?_, ?_⟩
  -- Branch 1: `∑ b_i < 0` → infeasible.
  · intro hbNeg ⟨η, hRoot⟩
    have hnn : 0 ≤ ∑ i : ι, V i (η i) := Finset.sum_nonneg fun i _ => dryBasin_V_nonneg h i (η i)
    linarith [hRootSum η hRoot]
  -- Branch 2: `∑ b_i = 0` → infinite downward ray of dry solutions.
  · intro hbZero
    have hRay : ∀ η : ι → ℝ, IsCasulliRoot G V b η →
        (∀ i : ι, η i ≤ z₀ i) ∧
        ∀ c : ℝ, 0 ≤ c → IsCasulliRoot G V b (fun i => η i - c) := by
      intro η hRoot
      have hsum0 : ∑ i : ι, V i (η i) = 0 := by rw [hRootSum η hRoot, hbZero]
      have hV0 : ∀ i : ι, V i (η i) = 0 := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => dryBasin_V_nonneg h i (η i))).mp hsum0
        exact fun i => hall i (Finset.mem_univ i)
      have hDryAll : ∀ i : ι, η i ≤ z₀ i := by
        intro i
        by_contra hgt
        push Not at hgt
        have hlt := h.hWetStrict i (z₀ i) (η i) le_rfl hgt
        rw [h.hDry i (z₀ i) le_rfl, hV0 i] at hlt
        exact lt_irrefl 0 hlt
      refine ⟨hDryAll, fun c hc i => ?_⟩
      have hshift : (fun j => η j - c) = fun j => η j + (-c) := by funext j; ring
      rw [h.hDry i (η i - c) (by linarith [hDryAll i]), hshift, laplacian_shift_const]
      have hr := hRoot i
      rw [hV0 i, zero_add] at hr
      linarith
    have hEx0 : ∃ η : ι → ℝ, IsCasulliRoot G V b η := by
      let E_q : (ι → ℝ) → ℝ := fun w => (1 / 2) * laplacianEnergy G w - dot b w
      have hEqShift : ∀ (w : ι → ℝ) (c : ℝ), E_q (fun j => w j + c) = E_q w := by
        intro w c
        dsimp only [E_q]
        rw [laplacianEnergy_shift_const]
        have hdot : dot b (fun j => w j + c) = dot b w := by
          unfold dot
          have h1 : ∑ j : ι, b j * (w j + c) = (∑ j : ι, b j * w j) + c * ∑ j : ι, b j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hbZero, mul_zero, add_zero]
        rw [hdot]
      have hRArgPos : 0 < normSq b / lam ^ 2 + 1 :=
        add_pos_of_nonneg_of_pos (div_nonneg (normSq_nonneg b) (sq_nonneg lam)) zero_lt_one
      let R : ℝ := Real.sqrt (normSq b / (lam ^ 2) + 1)
      have hRPos : 0 < R := Real.sqrt_pos.mpr hRArgPos
      have hRSq : R ^ 2 = normSq b / (lam ^ 2) + 1 := Real.sq_sqrt (le_of_lt hRArgPos)
      let K : Set (ι → ℝ) :=
        {w | ∑ i : ι, w i = 0} ∩ Set.pi Set.univ (fun _ : ι => Set.Icc (-R) R)
      have hKClosed : IsClosed K := by
        have h1 : IsClosed {w : ι → ℝ | ∑ i : ι, w i = 0} :=
          isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ => continuous_apply i)
            continuous_const
        have h2 : IsClosed (Set.pi Set.univ fun _ : ι => Set.Icc (-R) R) :=
          isClosed_set_pi fun _ _ => isClosed_Icc
        exact h1.inter h2
      have hKComp : IsCompact K :=
        (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKClosed (fun _ hw => hw.2)
      have h0K : (0 : ι → ℝ) ∈ K :=
        ⟨by simp, fun _ _ => ⟨by simp only [Pi.zero_apply]; linarith,
          by simp only [Pi.zero_apply]; linarith⟩⟩
      have hEqCont : Continuous E_q := by
        refine (continuous_const.mul (continuous_finset_sum' Finset.univ _ fun e _ =>
          continuous_const.mul
            (((continuous_apply (G.src e)).sub (continuous_apply (G.dst e))).pow 2))).sub ?_
        exact continuous_finset_sum' Finset.univ _ fun i _ =>
          continuous_const.mul (continuous_apply i)
      obtain ⟨wStar, hwStarK, hwStarMin⟩ := hKComp.exists_isMinOn ⟨0, h0K⟩ hEqCont.continuousOn
      have hEq0 : E_q 0 = 0 := by
        dsimp only [E_q]; unfold laplacianEnergy edgeGrad dot; simp
      have hGlobalMin : ∀ η : ι → ℝ, E_q wStar ≤ E_q η := by
        intro η
        let mean : ℝ := (∑ i : ι, η i) / (Fintype.card ι : ℝ)
        let w : ι → ℝ := fun i => η i - mean
        have hwSum : ∑ i : ι, w i = 0 := by
          dsimp only [w, mean]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [ne_of_gt hCardPos]; ring
        have hEqW : E_q η = E_q w := by
          have hsh : η = fun j => w j + mean := by funext j; dsimp only [w]; ring
          conv_lhs => rw [hsh]
          exact hEqShift w mean
        rw [hEqW]
        by_cases hwK : w ∈ K
        · exact hwStarMin hwK
        · have hOut : ∃ i : ι, R < |w i| := by
            by_contra hall
            push Not at hall
            refine hwK ⟨hwSum, fun i _ => ?_⟩
            exact abs_le.mp (hall i)
          obtain ⟨i0, hi0⟩ := hOut
          have hnsGt : R ^ 2 < normSq w := by
            have hsingle : w i0 * w i0 ≤ normSq w :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i0)
            have habs : R ^ 2 < w i0 * w i0 := by
              have h1 : R ^ 2 < |w i0| ^ 2 := by nlinarith
              rw [sq_abs] at h1
              nlinarith
            linarith
          have hF := hFiedler w hwSum
          have hDot := dot_le_quad_split b w hlamPos
          have hEqPos : 0 < E_q w := by
            dsimp only [E_q]
            have hlow : (lam / 2) * R ^ 2 - normSq b / (2 * lam) = lam / 2 := by
              rw [hRSq]; field_simp [ne_of_gt hlamPos]; ring
            nlinarith
          have hStarLe0 : E_q wStar ≤ 0 := by rw [← hEq0]; exact hwStarMin h0K
          linarith
      have hLapEq : ∀ i : ι, laplacian G wStar i = b i := by
        intro i
        have hLocMin : IsLocalMin (fun t : ℝ => E_q (Function.update wStar i t)) (wStar i) := by
          refine Filter.Eventually.of_forall fun t => ?_
          simpa [Function.update_eq_self] using hGlobalMin (Function.update wStar i t)
        have hDerivEq : HasDerivAt (fun t : ℝ => E_q (Function.update wStar i t))
            (laplacian G wStar i - b i) (wStar i) := by
          have h1 := hasDerivAt_casulliEnergy_update G (fun _ _ => 0) (fun _ _ => 0) b wStar
            (fun _ x => hasDerivAt_const x (0 : ℝ)) i
          have hfn : (fun t : ℝ => casulliEnergy G (fun _ _ => 0) b (Function.update wStar i t)) =
              fun t : ℝ => E_q (Function.update wStar i t) := by
            funext t; unfold casulliEnergy; dsimp only [E_q]; simp
          rw [hfn] at h1
          simpa using h1
        have hzero := hLocMin.hasDerivAt_eq_zero hDerivEq
        linarith
      let cShift : ℝ :=
        (Finset.univ.image (fun i : ι => wStar i - z₀ i)).max' (hNeUniv.image _)
      refine ⟨fun i => wStar i - cShift, fun i => ?_⟩
      have hleC : wStar i - z₀ i ≤ cShift :=
        Finset.le_max' (Finset.univ.image (fun j : ι => wStar j - z₀ j)) (wStar i - z₀ i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hsh : (fun j => wStar j - cShift) = fun j => wStar j + (-cShift) := by
        funext j; ring
      rw [h.hDry i (wStar i - cShift) (by linarith), zero_add, hsh, laplacian_shift_const,
          hLapEq i]
    obtain ⟨η₀, hη₀⟩ := hEx0
    refine ⟨⟨η₀, hη₀⟩, hRay, η₀, (fun i => η₀ i - 1), ?_, hη₀, (hRay η₀ hη₀).2 1 (by norm_num)⟩
    intro heq
    obtain ⟨i₀⟩ := h.hNonempty
    have hval := congrFun heq i₀
    linarith
  -- Branch 3: `0 < ∑ b_i` → existence AND uniqueness (`∃!`).
  · intro hbPos
    have hUniq : ∀ η₁ η₂ : ι → ℝ, IsCasulliRoot G V b η₁ → IsCasulliRoot G V b η₂ → η₁ = η₂ := by
      intro η₁ η₂ hR1 hR2
      have hDiffZero : ∀ i : ι,
          (V i (η₁ i) - V i (η₂ i)) + laplacian G (fun j => η₁ j - η₂ j) i = 0 := by
        intro i
        rw [← laplacian_sub]
        linarith [hR1 i, hR2 i]
      have hSumZero :
          (∑ i : ι, (V i (η₁ i) - V i (η₂ i)) * (η₁ i - η₂ i)) +
            laplacianEnergy G (fun j => η₁ j - η₂ j) = 0 := by
        rw [← dot_laplacian_self]
        unfold dot
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hd := hDiffZero i
        calc
          (V i (η₁ i) - V i (η₂ i)) * (η₁ i - η₂ i) +
              laplacian G (fun j => η₁ j - η₂ j) i * (η₁ i - η₂ i)
              = ((V i (η₁ i) - V i (η₂ i)) + laplacian G (fun j => η₁ j - η₂ j) i) *
                  (η₁ i - η₂ i) := by ring
          _ = 0 * (η₁ i - η₂ i) := by rw [hd]
          _ = 0 := zero_mul _
      have hTermNN : ∀ i : ι, 0 ≤ (V i (η₁ i) - V i (η₂ i)) * (η₁ i - η₂ i) := by
        intro i
        rcases le_total (η₂ i) (η₁ i) with hle | hle
        · exact mul_nonneg (sub_nonneg.mpr (hVMono i hle)) (sub_nonneg.mpr hle)
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hVMono i hle)) (sub_nonpos.mpr hle)
      have hLapNN := laplacianEnergy_nonneg G (fun e => le_of_lt (h.hCPos e)) (fun j => η₁ j - η₂ j)
      have hCellNN : 0 ≤ ∑ i : ι, (V i (η₁ i) - V i (η₂ i)) * (η₁ i - η₂ i) :=
        Finset.sum_nonneg fun i _ => hTermNN i
      have hLap0 : laplacianEnergy G (fun j => η₁ j - η₂ j) = 0 := by linarith
      have hConst := connected_ker_grad G h.hCPos h.hConn (fun j => η₁ j - η₂ j) hLap0
      have hWetEx : ∃ i₀ : ι, 0 < V i₀ (η₁ i₀) := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ i : ι, V i (η₁ i) ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith [hRootSum η₁ hR1]
      obtain ⟨i₀, hi₀Wet⟩ := hWetEx
      have hi₀Gt : z₀ i₀ < η₁ i₀ := by
        by_contra hle
        push Not at hle
        rw [h.hDry i₀ (η₁ i₀) hle] at hi₀Wet
        exact lt_irrefl 0 hi₀Wet
      have hEqAtI0 : η₁ i₀ = η₂ i₀ := by
        by_contra hne
        have hpos : 0 < (V i₀ (η₁ i₀) - V i₀ (η₂ i₀)) * (η₁ i₀ - η₂ i₀) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hvlt := h.hWetStrict i₀ (η₁ i₀) (η₂ i₀) (le_of_lt hi₀Gt) hlt
            exact mul_pos_of_neg_of_neg (sub_neg.mpr hvlt) (sub_neg.mpr hlt)
          · have hvgt : V i₀ (η₂ i₀) < V i₀ (η₁ i₀) := by
              by_cases h2 : η₂ i₀ ≤ z₀ i₀
              · rw [h.hDry i₀ (η₂ i₀) h2]; exact hi₀Wet
              · push Not at h2
                exact h.hWetStrict i₀ (η₂ i₀) (η₁ i₀) (le_of_lt h2) hgt
            exact mul_pos (sub_pos.mpr hvgt) (sub_pos.mpr hgt)
        have hleSum : (V i₀ (η₁ i₀) - V i₀ (η₂ i₀)) * (η₁ i₀ - η₂ i₀) ≤
            ∑ i : ι, (V i (η₁ i) - V i (η₂ i)) * (η₁ i - η₂ i) :=
          Finset.single_le_sum (fun i _ => hTermNN i) (Finset.mem_univ i₀)
        linarith
      funext j
      have hc := hConst j i₀
      linarith
    -- Existence via coercivity of `casulliEnergy G Ψ b` on a compact hypercube.
    have hExPos : ∃ η : ι → ℝ, IsCasulliRoot G V b η := by
      let Sb : ℝ := ∑ i : ι, b i
      have hMEx : ∀ i : ι, ∃ M : ℝ, ∀ x ≥ M, Sb + 1 ≤ V i x := by
        intro i
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
          ((Filter.tendsto_atTop.mp (h.hTop i)) (Sb + 1))
        exact ⟨M, hM⟩
      choose Mf hMf using hMEx
      let KM : ℝ := max 0 ((Finset.univ.image Mf).max' (hNeUniv.image _))
      have hKMNN : 0 ≤ KM := le_max_left _ _
      have hVK : ∀ i : ι, Sb + 1 ≤ V i KM := by
        intro i
        refine hMf i KM ?_
        exact le_trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
          (le_max_right _ _)
      have hPsiLow : ∀ (i : ι) (x : ℝ), Ψ i (z₀ i) ≤ Ψ i x := by
        intro i x
        have hb := bregman_nonneg (h.hDeriv i) (hVMono i) x (z₀ i)
        unfold bregman at hb
        rw [h.hDry i (z₀ i) le_rfl] at hb
        linarith
      have hPsiGrowth : ∀ (i : ι) (x : ℝ), KM ≤ x →
          Ψ i (z₀ i) + (Sb + 1) * (x - KM) ≤ Ψ i x := by
        intro i x hx
        have hb := bregman_nonneg (h.hDeriv i) (hVMono i) x KM
        unfold bregman at hb
        have h1 : (Sb + 1) * (x - KM) ≤ V i KM * (x - KM) :=
          mul_le_mul_of_nonneg_right (hVK i) (by linarith)
        linarith [hPsiLow i KM]
      let Cpsi : ℝ := ∑ i : ι, Ψ i (z₀ i)
      let α : ℝ := min Sb 1
      have hαPos : 0 < α := lt_min hbPos (by norm_num)
      let C0 : ℝ := Cpsi - (Sb + 1) * KM - normSq b / (2 * lam)
      have hCoerc : ∀ η : ι → ℝ,
          let mean : ℝ := (∑ i : ι, η i) / (Fintype.card ι : ℝ)
          let w : ι → ℝ := fun i => η i - mean
          α * |mean| + (lam / 2) * normSq w + C0 ≤ casulliEnergy G Ψ b η := by
        intro η mean w
        have hwSum : ∑ i : ι, w i = 0 := by
          dsimp only [w, mean]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [ne_of_gt hCardPos]; ring
        have hLapW : laplacianEnergy G η = laplacianEnergy G w := by
          have hsh : η = fun j => w j + mean := by funext j; dsimp only [w]; ring
          conv_lhs => rw [hsh]
          exact laplacianEnergy_shift_const G w mean
        have hDotDecomp : dot b η = mean * Sb + dot b w := by
          unfold dot
          dsimp only [Sb, w]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hF := hFiedler w hwSum
        have hDotBound := dot_le_quad_split b w hlamPos
        have hQuad : (lam / 2) * normSq w - normSq b / (2 * lam) ≤
            (1 / 2) * laplacianEnergy G η - dot b w := by
          rw [hLapW]; linarith
        -- Pick `i_max` with `mean ≤ η i_max`.
        obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ η hNeUniv
        have hMeanLeMax : mean ≤ η iMax := by
          have hsumLe : ∑ i : ι, η i ≤ (Fintype.card ι : ℝ) * η iMax := by
            calc
              ∑ i : ι, η i ≤ ∑ _ : ι, η iMax :=
                Finset.sum_le_sum fun i _ => hiMax i (Finset.mem_univ i)
              _ = (Fintype.card ι : ℝ) * η iMax := by simp
          dsimp only [mean]
          exact (div_le_iff₀ hCardPos).mpr (by linarith)
        have hPsiSumBase : Cpsi ≤ ∑ i : ι, Ψ i (η i) :=
          Finset.sum_le_sum fun i _ => hPsiLow i (η i)
        unfold casulliEnergy
        rw [hDotDecomp]
        by_cases hm0 : mean ≤ 0
        · have habs : |mean| = -mean := abs_of_nonpos hm0
          rw [habs]
          have hαLeSb : α ≤ Sb := min_le_left _ _
          have h1 : α * (-mean) ≤ Sb * (-mean) :=
            mul_le_mul_of_nonneg_right hαLeSb (by linarith)
          have h2 : 0 ≤ (Sb + 1) * KM := mul_nonneg (by linarith) hKMNN
          dsimp only [C0]
          linarith
        · push Not at hm0
          have habs : |mean| = mean := abs_of_pos hm0
          rw [habs]
          have hαLe1 : α ≤ 1 := min_le_right _ _
          by_cases hmK : mean ≤ KM
          · have h1 : α * mean ≤ 1 * mean := mul_le_mul_of_nonneg_right hαLe1 (le_of_lt hm0)
            have h2 : (Sb + 1) * mean ≤ (Sb + 1) * KM :=
              mul_le_mul_of_nonneg_left hmK (by linarith)
            dsimp only [C0]
            linarith
          · push Not at hmK
            have hMaxGeK : KM ≤ η iMax := le_trans (le_of_lt hmK) hMeanLeMax
            have hExtra : Cpsi + (Sb + 1) * (mean - KM) ≤ ∑ i : ι, Ψ i (η i) := by
              have hErase := Finset.add_sum_erase Finset.univ (fun i => Ψ i (η i))
                (Finset.mem_univ iMax)
              have hEraseZ := Finset.add_sum_erase Finset.univ (fun i => Ψ i (z₀ i))
                (Finset.mem_univ iMax)
              have hRest : ∑ i ∈ Finset.univ.erase iMax, Ψ i (z₀ i) ≤
                  ∑ i ∈ Finset.univ.erase iMax, Ψ i (η i) :=
                Finset.sum_le_sum fun i _ => hPsiLow i (η i)
              have hGrow := hPsiGrowth iMax (η iMax) hMaxGeK
              have hMonoM : (Sb + 1) * (mean - KM) ≤ (Sb + 1) * (η iMax - KM) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              dsimp only [Cpsi]
              linarith
            have h1 : α * mean ≤ 1 * mean := mul_le_mul_of_nonneg_right hαLe1 (le_of_lt hm0)
            dsimp only [C0]
            linarith
      -- Choose box radius `R > 0` so outside `[-R, R]^ι` the energy exceeds `Φ(0)`.
      let gap0 : ℝ := max 0 (casulliEnergy G Ψ b 0 - C0) + 1
      have hgap0Pos : 0 < gap0 := by positivity
      let R1 : ℝ := 2 * gap0 / α
      let R2 : ℝ := 2 * Real.sqrt (2 * gap0 / lam)
      let R : ℝ := max R1 R2 + 1
      have hRPos : 0 < R := by
        have hR1 : 0 < R1 := by positivity
        linarith [le_max_left R1 R2]
      let B : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι => Set.Icc (-R) R
      have hBComp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
      have h0B : (0 : ι → ℝ) ∈ B :=
        fun _ _ => ⟨by simp only [Pi.zero_apply]; linarith,
          by simp only [Pi.zero_apply]; linarith⟩
      have hPhiCont : Continuous (casulliEnergy G Ψ b) := by
        unfold casulliEnergy
        refine ((continuous_finset_sum' Finset.univ _ fun i _ =>
          (continuous_iff_continuousAt.mpr fun t => (h.hDeriv i t).continuousAt).comp
            (continuous_apply i)).add
          (continuous_const.mul (continuous_finset_sum' Finset.univ _ fun e _ =>
            continuous_const.mul
              (((continuous_apply (G.src e)).sub (continuous_apply (G.dst e))).pow 2)))).sub ?_
        exact continuous_finset_sum' Finset.univ _ fun i _ =>
          continuous_const.mul (continuous_apply i)
      obtain ⟨ηStar, hηStarB, hηStarMin⟩ := hBComp.exists_isMinOn ⟨0, h0B⟩ hPhiCont.continuousOn
      have hGlobalMin : ∀ η : ι → ℝ, casulliEnergy G Ψ b ηStar ≤ casulliEnergy G Ψ b η := by
        intro η
        by_cases hηB : η ∈ B
        · exact hηStarMin hηB
        · have hOut : ∃ i : ι, R < |η i| := by
            by_contra hall
            push Not at hall
            exact hηB fun i _ => abs_le.mp (hall i)
          obtain ⟨i0, hi0⟩ := hOut
          let mean : ℝ := (∑ i : ι, η i) / (Fintype.card ι : ℝ)
          let w : ι → ℝ := fun i => η i - mean
          have htri : |η i0| ≤ |mean| + |w i0| := by
            have hsplit : η i0 = mean + w i0 := by dsimp only [w]; ring
            conv_lhs => rw [hsplit]
            exact abs_add_le mean (w i0)
          have hLow := hCoerc η
          have hPhiStarLe0 : casulliEnergy G Ψ b ηStar ≤ casulliEnergy G Ψ b 0 := hηStarMin h0B
          have hGt0 : casulliEnergy G Ψ b 0 < casulliEnergy G Ψ b η := by
            by_cases hmBig : R / 2 < |mean|
            · have hRge : R1 < R := by linarith [le_max_left R1 R2]
              have hαm : gap0 < α * |mean| := by
                have h1 : α * (R1 / 2) = gap0 := by
                  dsimp only [R1]; field_simp [ne_of_gt hαPos]
                nlinarith
              have hnnW : 0 ≤ (lam / 2) * normSq w :=
                mul_nonneg (by linarith) (normSq_nonneg w)
              have hgapGe : casulliEnergy G Ψ b 0 - C0 < gap0 := by
                dsimp only [gap0]; linarith [le_max_right (0 : ℝ) (casulliEnergy G Ψ b 0 - C0)]
              dsimp only [mean, w] at hLow
              linarith
            · push Not at hmBig
              have hwBig : R / 2 < |w i0| := by linarith
              have hRge : R2 < R := by linarith [le_max_right R1 R2]
              have hR2nn : 0 ≤ R2 / 2 := by positivity
              have hsqW : (R2 / 2) ^ 2 < normSq w := by
                have h1 : R2 / 2 < |w i0| := by linarith
                have h2 : (R2 / 2) ^ 2 < |w i0| ^ 2 := by nlinarith
                have h3 : |w i0| ^ 2 = w i0 * w i0 := by rw [sq_abs]; ring
                have h4 : w i0 * w i0 ≤ normSq w :=
                  Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i0)
                linarith
              have hlamW : gap0 < (lam / 2) * normSq w := by
                have hsq2 : (R2 / 2) ^ 2 = 2 * gap0 / lam := by
                  dsimp only [R2]
                  rw [show 2 * Real.sqrt (2 * gap0 / lam) / 2 = Real.sqrt (2 * gap0 / lam) by ring]
                  exact Real.sq_sqrt (by positivity)
                have hmul : (lam / 2) * (2 * gap0 / lam) = gap0 := by
                  field_simp [ne_of_gt hlamPos]
                nlinarith
              have hnnM : 0 ≤ α * |mean| := mul_nonneg (le_of_lt hαPos) (abs_nonneg _)
              have hgapGe : casulliEnergy G Ψ b 0 - C0 < gap0 := by
                dsimp only [gap0]; linarith [le_max_right (0 : ℝ) (casulliEnergy G Ψ b 0 - C0)]
              dsimp only [mean, w] at hLow
              linarith
          linarith
      refine ⟨ηStar, fun i => ?_⟩
      have hLocMin : IsLocalMin (fun t : ℝ => casulliEnergy G Ψ b (Function.update ηStar i t))
          (ηStar i) := by
        refine Filter.Eventually.of_forall fun t => ?_
        simpa [Function.update_eq_self] using hGlobalMin (Function.update ηStar i t)
      have hDeriv0 := hasDerivAt_casulliEnergy_update G Ψ V b ηStar h.hDeriv i
      have hzero := hLocMin.hasDerivAt_eq_zero hDeriv0
      linarith
    obtain ⟨ηStar, hRoot⟩ := hExPos
    exact ⟨ηStar, hRoot, fun η hR => hUniq η ηStar hR hRoot⟩

/-! ### `FC.6` — Computable `Rat` Checker Soundness & Derived Multi-Cell Verification -/

private lemma ratCast_ratDiv {n m : Nat} (inst : RatSubgridInstance n m)
    (q : Fin m → Rat) (i : Fin n) :
    ((ratDiv inst q i : Rat) : ℝ) =
      edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i := by
  unfold ratDiv ratEdgeDiv edgeDiv realGraph
  rw [ratCast_finSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Rat.cast_sub]
  by_cases h1 : (inst.edges e).src = i <;> by_cases h2 : (inst.edges e).dst = i <;>
    simp [h1, h2]

private lemma ratCast_ratPsi (A z x : Rat) :
    ((ratPsi A z x : Rat) : ℝ) = subgridPsi (A : ℝ) (z : ℝ) (x : ℝ) := by
  unfold ratPsi subgridPsi
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
  ring

private lemma ratCast_ratPsiConj (A z s : Rat) :
    ((ratPsiConj A z s : Rat) : ℝ) =
      (s : ℝ) * (z : ℝ) + (s : ℝ) ^ 2 / (2 * (A : ℝ)) := by
  unfold ratPsiConj
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  ring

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
      (1 / 2) * ∑ i ∈ W, (inst.area i : ℝ) * ((etaHat i : ℝ) - ηStar i) ^ 2 ≤ (eps : ℝ)) := by
  have hPass := h.hPass
  unfold verifyZeroSolveGap at hPass
  simp only [Bool.and_eq_true, finAll_eq_true_iff, decide_eq_true_eq] at hPass
  rcases hPass with ⟨⟨⟨hAreaQ, hCondQ⟩, hDualNNQ⟩, hGapLeQ⟩
  have hAreaR : ∀ i : Fin n, (0 : ℝ) < (inst.area i : ℝ) :=
    fun i => by exact_mod_cast hAreaQ i
  have hCondR : ∀ e : Fin m, (0 : ℝ) < (realGraph inst).C e :=
    fun e => show (0 : ℝ) < ((inst.edges e).cond : ℝ) by exact_mod_cast hCondQ e
  have hDualNNR : ∀ i : Fin n,
      (0 : ℝ) ≤ realRhs inst i - edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i := by
    intro i
    have hq : (0 : ℝ) ≤ ((inst.rhs i - ratDiv inst q i : Rat) : ℝ) := by
      exact_mod_cast hDualNNQ i
    rw [Rat.cast_sub, ratCast_ratDiv] at hq
    exact hq
  have hConj : ∀ i : Fin n,
      BddAbove (Set.range fun u : ℝ =>
        (realRhs inst i - edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i) * u -
          realPsi inst i u) ∧
      fenchelConj (realPsi inst i)
          (realRhs inst i - edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i) =
        (realRhs inst i - edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i) * (inst.bed i : ℝ) +
          (realRhs inst i - edgeDiv (realGraph inst) (fun e => (q e : ℝ)) i) ^ 2 /
            (2 * (inst.area i : ℝ)) :=
    fun i => fenchelConj_subgridPsi (hAreaR i) (hDualNNR i)
  have hGapEq :
      ((ratDualGap inst etaHat q : Rat) : ℝ) =
        fenchelDualGap (realGraph inst) (realPsi inst) (realRhs inst)
          (fun i => (etaHat i : ℝ)) (fun e => (q e : ℝ)) := by
    unfold ratDualGap fenchelDualGap
    rw [Rat.cast_add, ratCast_finSum, ratCast_finSum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, ratCast_ratPsi, ratCast_ratPsiConj,
          Rat.cast_sub, ratCast_ratDiv, (hConj i).2]
      rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [realGraph, edgeGrad, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat]
      ring
  have hGapLeR :
      fenchelDualGap (realGraph inst) (realPsi inst) (realRhs inst)
        (fun i => (etaHat i : ℝ)) (fun e => (q e : ℝ)) ≤ (eps : ℝ) := by
    rw [← hGapEq]
    exact_mod_cast hGapLeQ
  have hEnergyValid : CasulliEnergyValid (realGraph inst) (realPsi inst) (realV inst) :=
    { hCNonneg := fun e => le_of_lt (hCondR e)
      hDeriv := fun i x => hasDerivAt_subgridPsi (inst.area i : ℝ) (inst.bed i : ℝ) x
      hMono := fun i x y hxy => by
        unfold realV subgridV
        exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (le_of_lt (hAreaR i)) }
  have hDualAdm : FenchelDualAdmissible (realGraph inst) (realPsi inst) (realRhs inst)
      (fun e => (q e : ℝ)) :=
    ⟨hCondR, fun i => (hConj i).1⟩
  have hCert : ∀ W : Finset (Fin n),
      ZeroSolveCertValid (realGraph inst) (realPsi inst) (realV inst) (realRhs inst)
        (fun i => (etaHat i : ℝ)) (fun e => (q e : ℝ)) (eps : ℝ)
        W (fun i => (inst.bed i : ℝ)) (fun i => (inst.area i : ℝ)) := by
    intro W
    refine ⟨hEnergyValid, hDualAdm, hGapLeR, fun i _ => hAreaR i, fun i _ x y hx hxy => ?_⟩
    unfold realV subgridV
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - (inst.bed i : ℝ)),
        max_eq_right (by linarith : (0 : ℝ) ≤ x - (inst.bed i : ℝ))]
    linarith
  have hSoundEmpty := zero_solve_skip_soundness (realGraph inst) (realPsi inst) (realV inst)
    (realRhs inst) (fun i => (etaHat i : ℝ)) ηStar (fun e => (q e : ℝ)) (eps : ℝ)
    ∅ (fun i => (inst.bed i : ℝ)) (fun i => (inst.area i : ℝ)) (hCert ∅) hRoot
  refine ⟨hGapLeR, hSoundEmpty.1, fun W hWet => ?_⟩
  exact (zero_solve_skip_soundness (realGraph inst) (realPsi inst) (realV inst)
    (realRhs inst) (fun i => (etaHat i : ℝ)) ηStar (fun e => (q e : ℝ)) (eps : ℝ)
    W (fun i => (inst.bed i : ℝ)) (fun i => (inst.area i : ℝ)) (hCert W) hRoot).2 hWet

end

theorem cascade5_checker_verified :
    verifyZeroSolveGap (mkCascadeNetwork 3) (mkCascadePred 3) (mkCascadeFlux 3) (1 / 250) = true := by
  simp only [verifyZeroSolveGap, finAll, ratDualGap, ratDiv, ratEdgeDiv, finSum,
    ratPsi, ratPsiConj, mkCascadeNetwork, mkCascadeEdges, mkCascadePred, mkCascadeRef,
    mkCascadeFlux, Bool.and_eq_true, decide_eq_true_eq, Fin.last, Fin.castSucc, Fin.castAdd,
    Fin.mk.injEq]
  norm_num

noncomputable section

theorem cascade5_zero_solve_error_bound (ηStar : Fin 5 → ℝ)
    (hRoot : IsCasulliRoot (realGraph (mkCascadeNetwork 3)) (realV (mkCascadeNetwork 3))
      (realRhs (mkCascadeNetwork 3)) ηStar) :
    (1 / 2) * laplacianEnergy (realGraph (mkCascadeNetwork 3))
      (fun i => (mkCascadePred 3 i : ℝ) - ηStar i) ≤ (1 / 250 : ℝ) := by
  have h := (verifyZeroSolveGap_sound (mkCascadeNetwork 3) (mkCascadePred 3) (mkCascadeFlux 3)
    (1 / 250) ⟨cascade5_checker_verified⟩ ηStar hRoot).2.1
  have hcast : (((1 / 250 : Rat) : ℝ)) = (1 / 250 : ℝ) := by norm_num
  rwa [hcast] at h

end

end FloodLeanFenchelZeroSolveCert
