module

public import FloodLeanDifferentialDirectPod.Spec.DifferentialDirectPod

/-! Frozen challenge statements for `DifferentialDirectPod` (`DD.1`--`DD.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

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
      quadForm (fixedMat dk T) x / quadForm (fixedMat d0 T) x ≤ hi := sorry

/-- DD.2 Untouched elimination-tree subtree Cholesky invariance: a diagonal update
supported outside the `inl` subtree block leaves its exact lower-triangular Cholesky
factor block identically unchanged. -/
theorem untouched_subtree_chol_invariance {a b : ℕ}
    (A A' L L' : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → ℝ) (Δ : (Fin a ⊕ Fin b) → ℝ)
    (h : UntouchedSubtreeValid A A' L L' Δ) :
    ∀ i j : Fin a, L' (Sum.inl i) (Sum.inl j) = L (Sum.inl i) (Sum.inl j) := sorry

/-- DD.3 Exact congruence timestep-shift invariance and affine Ritz--Gram update:
generalized eigenvectors satisfy `A(α) u = (1 + α λ) • (D_V ⊙ u)` for every `α > 0`,
and every projected matrix satisfies `Uᵀ A(α₂) U = Uᵀ diag(D_V) U + α₂ • (Uᵀ L_C U)`
exactly, with no fine-grid products at the new timestep. -/
theorem dt_shift_congruence_invariance {n : Type*} [Fintype n] [DecidableEq n]
    (DV : n → ℝ) (LC : n → n → ℝ) (u : n → ℝ) (lam : ℝ) (h : DtShiftValid DV LC u lam) :
    (∀ α : ℝ, 0 < α → ∀ i, matVec (alphaMat DV LC α) u i = (1 + α * lam) * (DV i * u i)) ∧
      (∀ (r : Type*) [Fintype r] (U : r → n → ℝ) (α₂ : ℝ),
        projMat U (alphaMat DV LC α₂) =
          fun p q => projMat U (diagMat DV) p q + α₂ * projMat U LC p q) := sorry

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
          energySq A (vsub (podVec x0 U d) xstar)) := sorry

/-- DD.5 Exact one-step piecewise-linear Newton termination: if the predictor lies on
the active affine storage segment of the exact solution in every cell, one diagonal
Newton step recovers the exact solution identically. -/
theorem piecewise_newton_one_step_exact {n : Type*}
    (V : (n → ℝ) → (n → ℝ)) (D ηhat ηstar rhs : n → ℝ)
    (h : PiecewiseNewtonValid V D ηhat ηstar rhs) :
    newtonStep ηhat (V ηhat) D rhs = ηstar := sorry

/-- DD.6 Unmasked second-outer-pass skip exactness: if the converged stage has zero
unmasked residual under the recomputed-coefficient matrix, or the recomputed matrix
equals a previous matrix that the stage already solves exactly, then the second outer
pass is the identity map. -/
theorem outer2_skip_exact {n : Type*} [Fintype n]
    (A1 : n → n → ℝ) (b1 η1 η2 : n → ℝ) (h : OuterSkipValid A1 b1 η1 η2)
    (hskip : (∀ i, b1 i - matVec A1 η1 i = 0) ∨
      (∃ A0 : n → n → ℝ, A1 = A0 ∧ ∀ i, matVec A0 η1 i = b1 i)) :
    η2 = η1 := sorry

end FloodLeanDifferentialDirectPod.DifferentialDirectPod
