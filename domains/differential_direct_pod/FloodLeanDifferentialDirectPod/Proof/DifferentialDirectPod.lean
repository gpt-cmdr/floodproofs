module

public import FloodLeanDifferentialDirectPod.Spec.DifferentialDirectPod
public import FloodLeanDifferentialDirectPod.Proof.Common

/-!
Proof plan — `DifferentialDirectPod` (`DD.1`--`DD.6`)
Strategy: `DD.1` splits both quadratic forms into a diagonal part plus the common
`xᵀ T x ≥ 0` term (`quadForm_addMat_diag`) and bounds each part separately, so no
quantity depending on the conditioning of `T` ever appears. `DD.2` restricts a
block-bordered Cholesky factorization to the leading subtree block (trailing-block
terms vanish by block lower-triangularity) and closes by `chol_unique`. `DD.3` is
matrix-vector linearity plus the definition of `projMat`. `DD.4` derives
`A`-orthogonality of the correction space against the remaining error from the Galerkin
condition, then expands energies with `quadForm_vadd`. `DD.5` is one exact field
cancellation per cell. `DD.6` is injectivity of a strictly positive-definite matrix
(`matVec_eq_of_strict`).
first_unjustified_step: exact real arithmetic omits floating-point rounding, pivot
breakdown, masking/clamp branches, and the proof that Galerkin coefficients exist from
full column rank alone; see the domain README scope table.
-/

@[expose] public section

noncomputable section

open Finset
open FloodLeanDifferentialDirectPod.Common

namespace FloodLeanDifferentialDirectPod.DifferentialDirectPod

/-- DD.1 Fixed-factor Rayleigh bound independent of the conditioning of `T`: for
`A0 = diag(d0) + T`, `Ak = diag(dk) + T` with `T ⪰ 0` and `d0, dk > 0`, every ratio
bound `lo ≤ 1`, `lo ≤ dk i / d0 i ≤ hi`, `1 ≤ hi` (in particular
`lo = min(1, min_i dk i / d0 i)`, `hi = max(1, max_i dk i / d0 i)`) bounds the Rayleigh
quotient `(xᵀ Ak x) / (xᵀ A0 x)` for every nonzero `x`. -/
theorem fixedLLT_rayleigh_bound {n : Type*} [Fintype n] [DecidableEq n]
    (T : n → n → ℝ) (d0 dk : n → ℝ) (h : FixedLLTValid T d0 dk)
    (lo hi : ℝ) (hlo1 : lo ≤ 1) (hlo : ∀ i, lo ≤ dk i / d0 i)
    (hhi1 : 1 ≤ hi) (hhi : ∀ i, dk i / d0 i ≤ hi)
    (x : n → ℝ) (hx : ∃ i, x i ≠ 0) :
    lo ≤ quadForm (fixedMat dk T) x / quadForm (fixedMat d0 T) x ∧
      quadForm (fixedMat dk T) x / quadForm (fixedMat d0 T) x ≤ hi := by
  have hquad0 : quadForm (fixedMat d0 T) x = diagQuad d0 x + quadForm T x := by
    unfold fixedMat
    exact quadForm_addMat_diag d0 T x
  have hquadk : quadForm (fixedMat dk T) x = diagQuad dk x + quadForm T x := by
    unfold fixedMat
    exact quadForm_addMat_diag dk T x
  have hQT : 0 ≤ quadForm T x := h.hTpsd x
  have hdiag0pos : 0 < diagQuad d0 x := by
    obtain ⟨i, hi⟩ := hx
    unfold diagQuad
    calc (0 : ℝ) < d0 i * (x i * x i) := mul_pos (h.hd0 i) (mul_self_pos.mpr hi)
      _ ≤ ∑ j, d0 j * (x j * x j) :=
          Finset.single_le_sum
            (fun j _ => mul_nonneg (le_of_lt (h.hd0 j)) (mul_self_nonneg _))
            (Finset.mem_univ i)
  have hden : 0 < quadForm (fixedMat d0 T) x := by
    rw [hquad0]
    linarith
  have hterm : ∀ i, lo * (d0 i * (x i * x i)) ≤ dk i * (x i * x i) ∧
      dk i * (x i * x i) ≤ hi * (d0 i * (x i * x i)) := by
    intro i
    have hd : 0 < d0 i := h.hd0 i
    have hnn : 0 ≤ x i * x i := mul_self_nonneg _
    have h1 : lo * d0 i ≤ dk i := (le_div_iff₀ hd).mp (hlo i)
    have h2 : dk i ≤ hi * d0 i := (div_le_iff₀ hd).mp (hhi i)
    constructor
    · calc lo * (d0 i * (x i * x i)) = (lo * d0 i) * (x i * x i) := by ring
        _ ≤ dk i * (x i * x i) := mul_le_mul_of_nonneg_right h1 hnn
    · calc dk i * (x i * x i) ≤ (hi * d0 i) * (x i * x i) :=
          mul_le_mul_of_nonneg_right h2 hnn
        _ = hi * (d0 i * (x i * x i)) := by ring
  have hlo_diag : lo * diagQuad d0 x ≤ diagQuad dk x := by
    unfold diagQuad
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hterm i).1
  have hhi_diag : diagQuad dk x ≤ hi * diagQuad d0 x := by
    unfold diagQuad
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hloT : lo * quadForm T x ≤ quadForm T x := by
    have h1 := mul_le_mul_of_nonneg_right hlo1 hQT
    simpa using h1
  have hhiT : quadForm T x ≤ hi * quadForm T x := by
    have h1 := mul_le_mul_of_nonneg_right hhi1 hQT
    simpa using h1
  have hlower : lo * quadForm (fixedMat d0 T) x ≤ quadForm (fixedMat dk T) x := by
    rw [hquad0, hquadk, mul_add]
    linarith
  have hupper : quadForm (fixedMat dk T) x ≤ hi * quadForm (fixedMat d0 T) x := by
    rw [hquad0, hquadk, mul_add]
    linarith
  constructor
  · exact (le_div_iff₀ hden).mpr hlower
  · exact (div_le_iff₀ hden).mpr hupper

/-- DD.2 Untouched elimination-tree subtree Cholesky invariance: a diagonal update
supported outside the `inl` subtree block leaves its exact lower-triangular Cholesky
factor block identically unchanged. -/
theorem untouched_subtree_chol_invariance {a b : ℕ}
    (A A' L L' : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ) (Δ : (Fin a ⊕ Fin b) → ℝ)
    (h : UntouchedSubtreeValid A A' L L' Δ) :
    ∀ i j : Fin a, L' (Sum.inl i) (Sum.inl j) = L (Sum.inl i) (Sum.inl j) := by
  have facBlock : ∀ (Mtx Fac : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ),
      CholFactorSum Mtx Fac → ∀ i j : Fin a,
        matMul (fun p q => Fac (Sum.inl p) (Sum.inl q))
            (transposeMat (fun p q => Fac (Sum.inl p) (Sum.inl q))) i j =
          Mtx (Sum.inl i) (Sum.inl j) := by
    intro Mtx Fac hF i j
    have hz : ∀ k : Fin b, Fac (Sum.inl i) (Sum.inr k) = 0 := by
      intro k
      exact hF.hLower (Sum.inl i) (Sum.inr k) (by intro hf; exact hf)
    calc matMul (fun p q => Fac (Sum.inl p) (Sum.inl q))
            (transposeMat (fun p q => Fac (Sum.inl p) (Sum.inl q))) i j
        = ∑ k : Fin a, Fac (Sum.inl i) (Sum.inl k) * Fac (Sum.inl j) (Sum.inl k) := rfl
      _ = ∑ k : (Fin a ⊕ Fin b), Fac (Sum.inl i) k * Fac (Sum.inl j) k := by
          rw [Fintype.sum_sum_type]
          have hzb : (∑ k : Fin b, Fac (Sum.inl i) (Sum.inr k) *
              Fac (Sum.inl j) (Sum.inr k)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [hz k, zero_mul]
          rw [hzb, add_zero]
      _ = matMul Fac (transposeMat Fac) (Sum.inl i) (Sum.inl j) := rfl
      _ = Mtx (Sum.inl i) (Sum.inl j) := (hF.hFac (Sum.inl i) (Sum.inl j)).symm
  have hblock : ∀ i j : Fin a, A' (Sum.inl i) (Sum.inl j) = A (Sum.inl i) (Sum.inl j) := by
    intro i j
    rw [h.hUpdate]
    unfold diagUpdate
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, h.hSupport i, add_zero]
    · rw [ite_eq_right (fun hh => hij (Sum.inl.inj hh))]
  have hlower : ∀ (Mtx Fac : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ),
      CholFactorSum Mtx Fac → IsLowerTri (fun p q => Fac (Sum.inl p) (Sum.inl q)) := by
    intro Mtx Fac hF i j hij
    refine hF.hLower (Sum.inl i) (Sum.inl j) ?_
    intro hle
    have hle' : j ≤ i := hle
    exact not_le.mpr hij hle'
  have hdiag : ∀ (Mtx Fac : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ),
      CholFactorSum Mtx Fac → ∀ i : Fin a, 0 < Fac (Sum.inl i) (Sum.inl i) := by
    intro Mtx Fac hF i
    exact hF.hDiagPos (Sum.inl i)
  have hEq : ∀ i j : Fin a,
      matMul (fun p q => L' (Sum.inl p) (Sum.inl q))
          (transposeMat (fun p q => L' (Sum.inl p) (Sum.inl q))) i j =
        matMul (fun p q => L (Sum.inl p) (Sum.inl q))
          (transposeMat (fun p q => L (Sum.inl p) (Sum.inl q))) i j := by
    intro i j
    rw [facBlock A' L' h.hFac' i j, hblock i j, ← facBlock A L h.hFac i j]
  intro i j
  exact chol_unique (fun p q => L' (Sum.inl p) (Sum.inl q))
    (fun p q => L (Sum.inl p) (Sum.inl q)) (hlower A' L' h.hFac') (hlower A L h.hFac)
    (hdiag A' L' h.hFac') (hdiag A L h.hFac) hEq i j

/-- DD.3 Exact congruence timestep-shift invariance and affine Ritz--Gram update:
generalized eigenvectors satisfy `A(α) u = (1 + α λ) • (D_V ⊙ u)` for every `α > 0`,
and every projected matrix satisfies `Uᵀ A(α₂) U = Uᵀ diag(D_V) U + α₂ • (Uᵀ L_C U)`
exactly, with no fine-grid products at the new timestep. -/
theorem dt_shift_congruence_invariance {n : Type*} [Fintype n] [DecidableEq n]
    (DV : n → ℝ) (LC : n → n → ℝ) (u : n → ℝ) (lam : ℝ) (h : DtShiftValid DV LC u lam) :
    (∀ α : ℝ, 0 < α → ∀ i, matVec (alphaMat DV LC α) u i = (1 + α * lam) * (DV i * u i)) ∧
      (∀ (r : Type*) [Fintype r] (U : r → n → ℝ) (α₂ : ℝ),
        projMat U (alphaMat DV LC α₂) =
          fun p q => projMat U (diagMat DV) p q + α₂ * projMat U LC p q) := by
  constructor
  · intro α _ i
    unfold alphaMat
    rw [matVec_addMat, matVec_diagMat, matVec_smulMat, h.hEig i]
    ring
  · intro r _ U α₂
    funext p q
    unfold projMat alphaMat
    have hm : matVec (addMat (diagMat DV) (smulMat α₂ LC)) (U q) =
        vadd (matVec (diagMat DV) (U q)) (vsmul α₂ (matVec LC (U q))) := by
      funext i
      rw [matVec_addMat, matVec_smulMat]
      rfl
    rw [hm, dot_vadd_right]
    congr 1
    unfold dot vsmul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- DD.4 Energy-optimal Galerkin subspace predictor: `x_pod = x0 + U c` with
`(Uᵀ A U) c = Uᵀ r` satisfies the exact `A`-Pythagorean identity
`‖x_pod - x*‖²_A = ‖x0 - x*‖²_A - ‖x_pod - x0‖²_A ≤ ‖x0 - x*‖²_A` and minimizes the
`A`-energy error over the whole affine subspace `x0 + range(U)`. -/
theorem pod_galerkin_pythagorean {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (b x0 xstar : n → ℝ) (U : r → n → ℝ) (c : r → ℝ)
    (h : PodValid A b x0 xstar U c) :
    energySq A (vsub (podVec x0 U c) xstar) =
        energySq A (vsub x0 xstar) - energySq A (vsub (podVec x0 U c) x0) ∧
      energySq A (vsub (podVec x0 U c) xstar) ≤ energySq A (vsub x0 xstar) ∧
      (∀ d : r → ℝ,
        energySq A (vsub (podVec x0 U c) xstar) ≤
          energySq A (vsub (podVec x0 U d) xstar)) := by
  have horth_basis : ∀ p, bilin A (U p) (vsub xstar (podVec x0 U c)) = 0 := by
    intro p
    unfold bilin
    have hmv : ∀ i, matVec A (vsub xstar (podVec x0 U c)) i =
        residualVec A b x0 i - matVec A (corrVec U c) i := by
      intro i
      rw [matVec_vsub, h.hStar i]
      unfold podVec residualVec
      rw [matVec_vadd]
      ring
    have hfun : matVec A (vsub xstar (podVec x0 U c)) =
        vsub (residualVec A b x0) (matVec A (corrVec U c)) :=
      funext hmv
    rw [hfun, dot_vsub_right, h.hGram p, sub_self]
  have horth : ∀ d, bilin A (corrVec U d) (vsub xstar (podVec x0 U c)) = 0 := by
    intro d
    rw [bilin_corrVec_left]
    simp [horth_basis]
  have hxp_sub : vsub (podVec x0 U c) x0 = corrVec U c := by
    funext i
    simp only [podVec, vadd, vsub]
    simp
  have hdecomp : vsub (podVec x0 U c) xstar =
      vadd (vsub x0 xstar) (corrVec U c) := by
    funext i
    simp only [podVec, vadd, vsub]
    ring
  have hbil : bilin A (vsub x0 xstar) (corrVec U c) = -quadForm A (corrVec U c) := by
    have ho := horth c
    rw [bilin_vsub_right] at ho
    have h2 : bilin A (corrVec U c) (vsub (podVec x0 U c) xstar) = 0 := by
      rw [bilin_vsub_right]
      linarith
    have h3 : vsub x0 xstar =
        vsub (vsub (podVec x0 U c) xstar) (corrVec U c) := by
      funext i
      simp only [podVec, vadd, vsub]
      ring
    calc bilin A (vsub x0 xstar) (corrVec U c)
        = bilin A (corrVec U c) (vsub x0 xstar) := bilin_symm A h.hSymm _ _
      _ = bilin A (corrVec U c) (vsub (vsub (podVec x0 U c) xstar) (corrVec U c)) := by
          rw [h3]
      _ = bilin A (corrVec U c) (vsub (podVec x0 U c) xstar) -
            bilin A (corrVec U c) (corrVec U c) := bilin_vsub_right A _ _ _
      _ = -quadForm A (corrVec U c) := by
          rw [h2]
          simp [quadForm]
  have hpyth : energySq A (vsub (podVec x0 U c) xstar) =
      energySq A (vsub x0 xstar) - energySq A (vsub (podVec x0 U c) x0) := by
    unfold energySq
    rw [hdecomp, quadForm_vadd A h.hSymm, hbil, hxp_sub]
    ring
  refine ⟨hpyth, ?_, ?_⟩
  · have hnn : 0 ≤ energySq A (vsub (podVec x0 U c) x0) :=
      quadForm_nonneg_of_strict A h.hSPD _
    linarith
  · intro d
    have hdecompd : vsub (podVec x0 U d) xstar =
        vadd (vsub (podVec x0 U c) xstar) (corrVec U (vsub d c)) := by
      rw [corrVec_vsub]
      funext i
      simp only [podVec, vadd, vsub]
      ring
    have horthd : bilin A (vsub (podVec x0 U c) xstar) (corrVec U (vsub d c)) = 0 := by
      have ho := horth (vsub d c)
      rw [bilin_vsub_right] at ho
      rw [bilin_symm A h.hSymm (vsub (podVec x0 U c) xstar) (corrVec U (vsub d c)),
        bilin_vsub_right]
      linarith
    have hnn : 0 ≤ energySq A (corrVec U (vsub d c)) :=
      quadForm_nonneg_of_strict A h.hSPD _
    have hexp : energySq A (vsub (podVec x0 U d) xstar) =
        energySq A (vsub (podVec x0 U c) xstar) + energySq A (corrVec U (vsub d c)) := by
      unfold energySq
      rw [hdecompd, quadForm_vadd A h.hSymm, horthd]
      ring
    rw [hexp]
    linarith

/-- DD.5 Exact one-step piecewise-linear Newton termination: if the predictor lies on
the active affine storage segment of the exact solution in every cell, one diagonal
Newton step recovers the exact solution identically. -/
theorem piecewise_newton_one_step_exact {n : Type*}
    (V : (n → ℝ) → (n → ℝ)) (D ηhat ηstar rhs : n → ℝ)
    (h : PiecewiseNewtonValid V D ηhat ηstar rhs) :
    newtonStep ηhat (V ηhat) D rhs = ηstar := by
  funext i
  have hDi : D i ≠ 0 := ne_of_gt (h.hDpos i)
  unfold newtonStep
  have h1 : rhs i - V ηhat i = D i * (ηstar i - ηhat i) := by
    rw [← h.hSol i, h.hAffine i]
    ring
  rw [h1, mul_div_cancel_left₀ _ hDi]
  ring

/-- DD.6 Unmasked second-outer-pass skip exactness: if the converged stage has zero
unmasked residual under the recomputed-coefficient matrix, or the recomputed matrix
equals a previous matrix that the stage already solves exactly, then the second outer
pass is the identity map. -/
theorem outer2_skip_exact {n : Type*} [Fintype n]
    (A1 : n → n → ℝ) (b1 η1 η2 : n → ℝ) (h : OuterSkipValid A1 b1 η1 η2)
    (hskip : (∀ i, b1 i - matVec A1 η1 i = 0) ∨
      (∃ A0 : n → n → ℝ, A1 = A0 ∧ ∀ i, matVec A0 η1 i = b1 i)) :
    η2 = η1 := by
  have h1 : ∀ i, matVec A1 η1 i = b1 i := by
    rcases hskip with hr | ⟨A0, hA0, hsol⟩
    · intro i
      have hi := hr i
      linarith
    · intro i
      rw [hA0]
      exact hsol i
  exact matVec_eq_of_strict A1 h.hSPD η2 η1 fun i => by rw [h.hStep i, h1 i]

end FloodLeanDifferentialDirectPod.DifferentialDirectPod
