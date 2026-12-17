module

public import FloodLeanCourantGpuMpAgmg.Spec.MixedPrecisionFcgPrecond

/-!
Proof plan — `MixedPrecisionFcgPrecond` (`MP.1`–`MP.6`)
Strategy: Prove finite-dimensional Cauchy-Schwarz to establish the outer true-residual error
bound with acceptance slack `cAcc ≥ 0`; prove general Galerkin preserves symmetry/SPD; prove
Boolean-aggregation Galerkin preserves symmetric SDD M-matrix structure with exact coarse
margin `D_c(I) = ∑_{agg i = I} D_i`; derive strict row-normalized bounds `-1 < A_c I J / A_c I I ≤ 0`
and `∑_{J ≠ I} |A_c I J / A_c I I| < 1` matching `D⁻¹ A` storage in the coarse-grid solver; and expand
`‖e + α d‖_A²` to prove exact single-step `A`-energy line-search descent.
Lemmas: `normSq_nonneg` · `cauchy_schwarz_sq` · `fp64_true_residual_error_bound` ·
  `galerkin_preserves_symmetry_spd` · `bool_galerkin_preserves_sdd_m_matrix` ·
  `sdd_m_matrix_row_norm_bounded` · `fcg_line_search_energy_identity` ·
  `fcg_line_search_strict_descent`
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Whether IEEE-754 `f32` rounding on coarse levels preserves practical
convergence without triggering `f32` singularity/stall, and whether single-step line-search
descent translates into bounded multi-step `FCG(m)` iteration counts on real 292k–980k meshes
(both PENDING-L2; coarsest Cholesky and all dot products remain FP64).
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond

private lemma normSq_nonneg {n : Type*} [Fintype n] (u : n → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma cauchy_schwarz_sq {n : Type*} [Fintype n] (u v : n → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  by_cases hv : normSq v = 0
  · have hv0 : ∀ i, v i = 0 := by
      have hsum : ∑ i : n, v i * v i = 0 := hv
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hsum
      intro i
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    have hdot0 : dot u v = 0 := by
      unfold dot
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hv0 i, mul_zero]
    rw [hdot0, hv]
    norm_num
  · have hvpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    let t : ℝ := dot u v / normSq v
    have h0 : 0 ≤ normSq (fun i => u i - t * v i) := normSq_nonneg _
    have hexpand :
        normSq (fun i => u i - t * v i) =
          normSq u - 2 * t * dot u v + t ^ 2 * normSq v := by
      unfold normSq dot
      have hterm : ∀ i : n,
          (u i - t * v i) * (u i - t * v i) =
            u i * u i - 2 * t * (u i * v i) + t ^ 2 * (v i * v i) := fun i => by ring
      calc
        ∑ i : n, (u i - t * v i) * (u i - t * v i)
            = ∑ i : n, (u i * u i - 2 * t * (u i * v i) + t ^ 2 * (v i * v i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : n, u i * u i) - (∑ i : n, 2 * t * (u i * v i)) +
              ∑ i : n, t ^ 2 * (v i * v i) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : n, u i * u i) - 2 * t * (∑ i : n, u i * v i) +
              t ^ 2 * (∑ i : n, v i * v i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand] at h0
    have hmul : 0 ≤ (normSq u - 2 * t * dot u v + t ^ 2 * normSq v) * normSq v :=
      mul_nonneg h0 (le_of_lt hvpos)
    have hsimp :
        (normSq u - 2 * t * dot u v + t ^ 2 * normSq v) * normSq v =
          normSq u * normSq v - (dot u v) ^ 2 := by
      dsimp only [t]
      field_simp [hv]
      ring
    linarith

private lemma quadForm_eq_dot_matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (e : n → ℝ) :
    quadForm A e = dot e (fun i => matVec A e i) := by
  unfold quadForm dot matVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matVec_sub {n : Type*} [Fintype n] (A : n → n → ℝ) (x y : n → ℝ) (i : n) :
    matVec A (fun j => x j - y j) i = matVec A x i - matVec A y i := by
  unfold matVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- MP.1 Outer true-residual root-distance bound with engine acceptance slack `cAcc ≥ 0`. -/
theorem fp64_true_residual_error_bound {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar : n → ℝ) (lam cAcc τ normB : ℝ)
    (hCoerc : Coercive A lam)
    (hAcc : 0 ≤ cAcc)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hRes : normSq (fun i => b i - matVec A x i) ≤ cAcc * (τ * normB) ^ 2) :
    lam ^ 2 * normSq (fun i => x i - xStar i) ≤ cAcc * (τ * normB) ^ 2 := by
  let e : n → ℝ := fun i => x i - xStar i
  let r : n → ℝ := fun i => b i - matVec A x i
  have hAe : ∀ i, matVec A e i = -r i := by
    intro i
    dsimp only [e, r]
    rw [matVec_sub, hSol i]
    ring
  have hq : quadForm A e = -(dot e r) := by
    rw [quadForm_eq_dot_matVec]
    unfold dot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show e i * matVec A e i = -(e i * r i)
    rw [hAe i]
    ring
  have hlow : lam * normSq e ≤ -(dot e r) := by
    rw [← hq]
    exact hCoerc.hBound e
  have hnonneg : 0 ≤ lam * normSq e := mul_nonneg (le_of_lt hCoerc.hLamPos) (normSq_nonneg e)
  have hsq : (lam * normSq e) ^ 2 ≤ (-(dot e r)) ^ 2 := by nlinarith
  have hcs : (dot e r) ^ 2 ≤ normSq e * normSq r := cauchy_schwarz_sq e r
  have hsq2 : lam ^ 2 * normSq e * normSq e ≤ normSq e * normSq r := by
    have hneg : (-(dot e r)) ^ 2 = (dot e r) ^ 2 := by ring
    nlinarith
  by_cases he : normSq e = 0
  · dsimp only [e] at he
    rw [he, mul_zero]
    exact mul_nonneg hAcc (sq_nonneg _)
  · have hepos : 0 < normSq e := lt_of_le_of_ne (normSq_nonneg e) (Ne.symm he)
    have hle_r : lam ^ 2 * normSq e ≤ normSq r := by
      have hcomm : normSq e * (lam ^ 2 * normSq e) ≤ normSq e * normSq r := by linarith
      exact le_of_mul_le_mul_left hcomm hepos
    exact le_trans hle_r hRes

/-- MP.2 Galerkin coarsening `A_c = Pᵀ A P` preserves symmetry and strict positive definiteness
for any full-column-rank prolongator `P`. -/
theorem galerkin_preserves_symmetry_spd {n m : Type*} [Fintype n] [Fintype m]
    (A : n → n → ℝ) (P : n → m → ℝ)
    (hSymm : IsSymmetric A) (hSPD : IsStrictPosDef A) (hRank : FullColRank P) :
    IsSymmetric (galerkinMat A P) ∧ IsStrictPosDef (galerkinMat A P) := by
  constructor
  · intro I J
    unfold galerkinMat
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hSymm i j]
    ring
  · intro y hy
    have hquad :
        quadForm (galerkinMat A P) y = quadForm A (fun i => ∑ I : m, P i I * y I) := by
      unfold quadForm galerkinMat
      have hL :
          ∑ I : m, ∑ J : m, y I * (∑ i : n, ∑ j : n, P i I * A i j * P j J) * y J =
            ∑ I : m, ∑ J : m, ∑ i : n, ∑ j : n, (P i I * y I) * A i j * (P j J * y J) := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hR :
          ∑ i : n, ∑ j : n, (∑ I : m, P i I * y I) * A i j * (∑ J : m, P j J * y J) =
            ∑ i : n, ∑ j : n, ∑ I : m, ∑ J : m, (P i I * y I) * A i j * (P j J * y J) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
      rw [hL, hR]
      calc
        ∑ I : m, ∑ J : m, ∑ i : n, ∑ j : n, (P i I * y I) * A i j * (P j J * y J)
            = ∑ I : m, ∑ i : n, ∑ J : m, ∑ j : n, (P i I * y I) * A i j * (P j J * y J) :=
            Finset.sum_congr rfl fun I _ => Finset.sum_comm
        _ = ∑ i : n, ∑ I : m, ∑ J : m, ∑ j : n, (P i I * y I) * A i j * (P j J * y J) :=
            Finset.sum_comm
        _ = ∑ i : n, ∑ I : m, ∑ j : n, ∑ J : m, (P i I * y I) * A i j * (P j J * y J) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => Finset.sum_comm
        _ = ∑ i : n, ∑ j : n, ∑ I : m, ∑ J : m, (P i I * y I) * A i j * (P j J * y J) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hquad]
    exact hSPD (fun i => ∑ I : m, P i I * y I) (hRank y hy)

/-- MP.3 Boolean-aggregation Galerkin preserves the symmetric SDD M-matrix structure with
exact coarse diagonal-dominance margin `D_c(I) = ∑_{agg i = I} D_i > 0` for any surjective
aggregation map `agg : n → m`. -/
theorem bool_galerkin_preserves_sdd_m_matrix {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : n → n → ℝ) (D : n → ℝ) (agg : n → m)
    (hSDD : SddMMatrix A D)
    (hSurj : Function.Surjective agg) :
    SddMMatrix (boolGalerkin A agg) (coarseMargin D agg) := by
  refine
    { hSymm := ?_
      hDPos := ?_
      hOffNonpos := ?_
      hDiagEq := ?_ }
  · intro I J
    unfold boolGalerkin
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : agg i = I ∧ agg j = J
    · have h' : agg j = J ∧ agg i = I := ⟨h.2, h.1⟩
      rw [ite_eq_left h, ite_eq_left h', hSDD.hSymm i j]
    · have h' : ¬(agg j = J ∧ agg i = I) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
      rw [ite_eq_right h, ite_eq_right h']
  · intro I
    rcases hSurj I with ⟨i0, hi0⟩
    unfold coarseMargin
    have hle : (if agg i0 = I then D i0 else 0) ≤ ∑ i : n, if agg i = I then D i else 0 :=
      Finset.single_le_sum (f := fun i => if agg i = I then D i else 0)
        (fun i _ => by split_ifs <;> linarith [hSDD.hDPos i]) (Finset.mem_univ i0)
    rw [ite_eq_left hi0] at hle
    exact lt_of_lt_of_le (hSDD.hDPos i0) hle
  · intro I J hIJ
    unfold boolGalerkin
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split_ifs with h
    · have hij : i ≠ j := by
        intro heq
        subst heq
        exact hIJ (h.1.symm.trans h.2)
      exact hSDD.hOffNonpos i j hij
    · exact le_rfl
  · intro I
    have hrow_sum : ∀ i : n, ∑ j : n, A i j = D i := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hSDD.hDiagEq i]
      have hcancel :
          (∑ j ∈ Finset.univ.erase i, -A i j) + ∑ j ∈ Finset.univ.erase i, A i j = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => by ring
      linarith
    have hcoarse_row_sum : ∑ J : m, boolGalerkin A agg I J = coarseMargin D agg I := by
      unfold boolGalerkin coarseMargin
      calc
        ∑ J : m, ∑ i : n, ∑ j : n, (if agg i = I ∧ agg j = J then A i j else 0)
            = ∑ i : n, ∑ J : m, ∑ j : n, (if agg i = I ∧ agg j = J then A i j else 0) :=
            Finset.sum_comm
        _ = ∑ i : n, ∑ j : n, ∑ J : m, (if agg i = I ∧ agg j = J then A i j else 0) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : n, ∑ j : n, (if agg i = I then A i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hi : agg i = I
            · have hinner :
                  ∑ J : m, (if agg i = I ∧ agg j = J then A i j else 0) =
                    ∑ J : m, (if J = agg j then A i j else 0) := by
                refine Finset.sum_congr rfl fun J _ => ?_
                by_cases hJ : J = agg j
                · rw [ite_eq_left ⟨hi, hJ.symm⟩, ite_eq_left hJ]
                · have hne : ¬(agg i = I ∧ agg j = J) := fun ⟨_, heq⟩ => hJ heq.symm
                  rw [ite_eq_right hne, ite_eq_right hJ]
              rw [hinner, Finset.sum_ite_eq' Finset.univ (agg j) (fun _ => A i j),
                  ite_eq_left (Finset.mem_univ _), ite_eq_left hi]
            · have hzero : ∑ J : m, (if agg i = I ∧ agg j = J then A i j else 0) = 0 := by
                refine Finset.sum_eq_zero fun J _ => ?_
                exact ite_eq_right (fun ⟨h1, _⟩ => hi h1)
              rw [hzero, ite_eq_right hi]
        _ = ∑ i : n, (if agg i = I then ∑ j : n, A i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : agg i = I
            · simp [hi]
            · simp [hi]
        _ = ∑ i : n, (if agg i = I then D i else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · exact hrow_sum i
            · rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)] at hcoarse_row_sum
    have hneg :
        ∑ J ∈ Finset.univ.erase I, (-boolGalerkin A agg I J) =
          -(∑ J ∈ Finset.univ.erase I, boolGalerkin A agg I J) :=
      Finset.sum_neg_distrib _
    linarith

/-- MP.4 Row-normalized coarse matrix bounds (matching `D⁻¹ A` storage in the coarse-grid solver). -/
theorem sdd_m_matrix_row_norm_bounded {m : Type*} [Fintype m] [DecidableEq m]
    (Ac : m → m → ℝ) (Dc : m → ℝ)
    (hSDD : SddMMatrix Ac Dc) :
    (∀ I, 0 < Ac I I) ∧
    (∀ I J, I ≠ J → -1 < Ac I J / Ac I I ∧ Ac I J / Ac I I ≤ 0) ∧
    (∀ I, ∑ J ∈ Finset.univ.erase I, |Ac I J / Ac I I| < 1) := by
  have hOffNegNonneg : ∀ I : m, ∀ J ∈ Finset.univ.erase I, 0 ≤ -Ac I J := by
    intro I J hJ
    have hIJ : I ≠ J := Ne.symm (Finset.ne_of_mem_erase hJ)
    linarith [hSDD.hOffNonpos I J hIJ]
  have hDiagPos : ∀ I : m, 0 < Ac I I := by
    intro I
    rw [hSDD.hDiagEq I]
    have hsum : 0 ≤ ∑ J ∈ Finset.univ.erase I, -Ac I J := Finset.sum_nonneg (hOffNegNonneg I)
    linarith [hSDD.hDPos I]
  refine ⟨hDiagPos, ?_, ?_⟩
  · intro I J hIJ
    have hJmem : J ∈ Finset.univ.erase I := Finset.mem_erase.mpr ⟨Ne.symm hIJ, Finset.mem_univ J⟩
    have hle_sum : -Ac I J ≤ ∑ K ∈ Finset.univ.erase I, -Ac I K :=
      Finset.single_le_sum (hOffNegNonneg I) hJmem
    have hlt_diag : -Ac I J < Ac I I := by
      linarith [hSDD.hDiagEq I, hSDD.hDPos I]
    have hneg_lt : -(Ac I I) < Ac I J := by linarith
    constructor
    · rw [lt_div_iff₀ (hDiagPos I)]
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg (hSDD.hOffNonpos I J hIJ) (le_of_lt (hDiagPos I))
  · intro I
    have hsum_abs :
        ∑ J ∈ Finset.univ.erase I, |Ac I J / Ac I I| =
          (∑ J ∈ Finset.univ.erase I, -Ac I J) / Ac I I := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hIJ : I ≠ J := Ne.symm (Finset.ne_of_mem_erase hJ)
      have hle0 : Ac I J / Ac I I ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hSDD.hOffNonpos I J hIJ) (le_of_lt (hDiagPos I))
      rw [abs_of_nonpos hle0, neg_div]
    rw [hsum_abs, div_lt_one (hDiagPos I)]
    linarith [hSDD.hDiagEq I, hSDD.hDPos I]

/-- MP.5 Exact single-step `A`-energy line-search identity along any direction `d` with
`dᵀ A d ≠ 0`. -/
theorem fcg_line_search_energy_identity {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar d : n → ℝ)
    (hSymm : IsSymmetric A)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hDen : quadForm A d ≠ 0) :
    quadForm A (fun i => fcgNext A x (fun k => b k - matVec A x k) d i - xStar i) =
      quadForm A (fun i => x i - xStar i) -
        (dot (fun k => b k - matVec A x k) d) ^ 2 / quadForm A d := by
  let r : n → ℝ := fun k => b k - matVec A x k
  let e : n → ℝ := fun i => x i - xStar i
  let α : ℝ := fcgAlpha A r d
  have hstep : (fun i => fcgNext A x r d i - xStar i) = (fun i => e i + α * d i) := by
    funext i
    unfold fcgNext
    dsimp only [e, α]
    ring
  rw [hstep]
  have hcross : ∑ i : n, ∑ j : n, e i * A i j * d j = -(dot r d) := by
    rw [Finset.sum_comm]
    unfold dot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ i : n, e i * A i j * d j = (matVec A e j) * d j := by
      unfold matVec
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSymm i j]
      ring
    rw [hinner]
    have hAej : matVec A e j = -r j := by
      dsimp only [e, r]
      rw [matVec_sub, hSol j]
      ring
    rw [hAej]
    ring
  have hcross2 : ∑ i : n, ∑ j : n, d i * A i j * e j = -(dot r d) := by
    rw [Finset.sum_comm]
    have hsym : ∑ j : n, ∑ i : n, d i * A i j * e j = ∑ i : n, ∑ j : n, e i * A i j * d j := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hSymm i j]
      ring
    rw [hsym, hcross]
  have hexpand :
      quadForm A (fun i => e i + α * d i) =
        quadForm A e + α * (∑ i : n, ∑ j : n, e i * A i j * d j) +
          α * (∑ i : n, ∑ j : n, d i * A i j * e j) + α ^ 2 * quadForm A d := by
    unfold quadForm
    have hterm : ∀ i j : n,
        (e i + α * d i) * A i j * (e j + α * d j) =
          e i * A i j * e j + α * (e i * A i j * d j) +
            α * (d i * A i j * e j) + α ^ 2 * (d i * A i j * d j) := fun i j => by ring
    calc
      ∑ i : n, ∑ j : n, (e i + α * d i) * A i j * (e j + α * d j)
          = ∑ i : n, ∑ j : n,
              (e i * A i j * e j + α * (e i * A i j * d j) +
                α * (d i * A i j * e j) + α ^ 2 * (d i * A i j * d j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = (∑ i : n, ∑ j : n, e i * A i j * e j) +
            (∑ i : n, ∑ j : n, α * (e i * A i j * d j)) +
            (∑ i : n, ∑ j : n, α * (d i * A i j * e j)) +
            (∑ i : n, ∑ j : n, α ^ 2 * (d i * A i j * d j)) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i : n, ∑ j : n, e i * A i j * e j) +
            α * (∑ i : n, ∑ j : n, e i * A i j * d j) +
            α * (∑ i : n, ∑ j : n, d i * A i j * e j) +
            α ^ 2 * (∑ i : n, ∑ j : n, d i * A i j * d j) := by
          simp only [← Finset.mul_sum]
  rw [hexpand, hcross, hcross2]
  dsimp only [α]
  unfold fcgAlpha
  field_simp [hDen]
  ring

/-- MP.6 Strict single-step `A`-energy descent along any nonzero direction `d` satisfying
`⟨r, d⟩ ≠ 0`. -/
theorem fcg_line_search_strict_descent {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b x xStar d : n → ℝ)
    (hSymm : IsSymmetric A) (hSPD : IsStrictPosDef A)
    (hSol : ∀ i, matVec A xStar i = b i)
    (hDNe : ∃ i, d i ≠ 0)
    (hDotNe : dot (fun k => b k - matVec A x k) d ≠ 0) :
    quadForm A (fun i => fcgNext A x (fun k => b k - matVec A x k) d i - xStar i) <
      quadForm A (fun i => x i - xStar i) := by
  have hQdPos : 0 < quadForm A d := hSPD d hDNe
  rw [fcg_line_search_energy_identity A b x xStar d hSymm hSol (ne_of_gt hQdPos)]
  have hdec : 0 < (dot (fun k => b k - matVec A x k) d) ^ 2 / quadForm A d :=
    div_pos (sq_pos_of_ne_zero hDotNe) hQdPos
  linarith

end FloodLeanCourantGpuMpAgmg.MixedPrecisionFcgPrecond
