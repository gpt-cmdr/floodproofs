module

public import FloodLeanDifferentialDirectPod.Spec.Common

/-!
Proof plan — `Common` shared lemmas for `DD.1`--`DD.6`
Strategy: prove every repeated algebraic step exactly once here (matrix-vector
linearity, bilinear-form linearity and symmetry, diagonal quadratic-form splitting,
strict-positive-definiteness injectivity, subspace-correction linearity, the projected
Gram-system identity, uniqueness of positive-diagonal Cholesky factors on `Fin n` by
strong column induction, and soundness of the two rational checkers), then reuse these
lemmas in every headline proof with no duplicated argument.
first_unjustified_step: exact real arithmetic omits floating-point rounding in
factorization and Gram assembly; see the domain README scope table.
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanDifferentialDirectPod.Common

theorem matVec_addMat {n : Type*} [Fintype n] (A B : n → n → ℝ) (x : n → ℝ) (i : n) :
    matVec (addMat A B) x i = matVec A x i + matVec B x i := by
  unfold matVec addMat
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_smulMat {n : Type*} [Fintype n] (s : ℝ) (A : n → n → ℝ) (x : n → ℝ) (i : n) :
    matVec (smulMat s A) x i = s * matVec A x i := by
  unfold matVec smulMat
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_diagMat {n : Type*} [Fintype n] [DecidableEq n] (d x : n → ℝ) (i : n) :
    matVec (diagMat d) x i = d i * x i := by
  unfold matVec diagMat
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hji
    rw [ite_eq_right (fun h => hji h.symm)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem matVec_vadd {n : Type*} [Fintype n] (A : n → n → ℝ) (x y : n → ℝ) (i : n) :
    matVec A (vadd x y) i = matVec A x i + matVec A y i := by
  unfold matVec vadd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_vsub {n : Type*} [Fintype n] (A : n → n → ℝ) (x y : n → ℝ) (i : n) :
    matVec A (vsub x y) i = matVec A x i - matVec A y i := by
  unfold matVec vsub
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_vsmul {n : Type*} [Fintype n] (A : n → n → ℝ) (s : ℝ) (x : n → ℝ) (i : n) :
    matVec A (vsmul s x) i = s * matVec A x i := by
  unfold matVec vsmul
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dot_vadd_left {n : Type*} [Fintype n] (u v w : n → ℝ) :
    dot (vadd u v) w = dot u w + dot v w := by
  unfold dot vadd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_vadd_right {n : Type*} [Fintype n] (u v w : n → ℝ) :
    dot u (vadd v w) = dot u v + dot u w := by
  unfold dot vadd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_vsub_left {n : Type*} [Fintype n] (u v w : n → ℝ) :
    dot (vsub u v) w = dot u w - dot v w := by
  unfold dot vsub
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_vsub_right {n : Type*} [Fintype n] (u v w : n → ℝ) :
    dot u (vsub v w) = dot u v - dot u w := by
  unfold dot vsub
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bilin_vadd_left {n : Type*} [Fintype n] (A : n → n → ℝ) (u v w : n → ℝ) :
    bilin A (vadd u v) w = bilin A u w + bilin A v w :=
  dot_vadd_left u v (matVec A w)

theorem bilin_vadd_right {n : Type*} [Fintype n] (A : n → n → ℝ) (u v w : n → ℝ) :
    bilin A u (vadd v w) = bilin A u v + bilin A u w := by
  unfold bilin
  have h : matVec A (vadd v w) = vadd (matVec A v) (matVec A w) :=
    funext fun i => matVec_vadd A v w i
  rw [h, dot_vadd_right]

theorem bilin_vsub_left {n : Type*} [Fintype n] (A : n → n → ℝ) (u v w : n → ℝ) :
    bilin A (vsub u v) w = bilin A u w - bilin A v w :=
  dot_vsub_left u v (matVec A w)

theorem bilin_vsub_right {n : Type*} [Fintype n] (A : n → n → ℝ) (u v w : n → ℝ) :
    bilin A u (vsub v w) = bilin A u v - bilin A u w := by
  unfold bilin
  have h : matVec A (vsub v w) = vsub (matVec A v) (matVec A w) :=
    funext fun i => matVec_vsub A v w i
  rw [h, dot_vsub_right]

theorem bilin_symm {n : Type*} [Fintype n] (A : n → n → ℝ) (hA : IsSymmetric A)
    (u v : n → ℝ) :
    bilin A u v = bilin A v u := by
  have e1 : ∀ p q : n → ℝ,
      (∑ i, p i * ∑ j, A i j * q j) = ∑ i, ∑ j, (p i * q j) * A i j := by
    intro p q
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold bilin dot matVec
  calc (∑ i, u i * ∑ j, A i j * v j)
      = ∑ i, ∑ j, (u i * v j) * A i j := e1 u v
    _ = ∑ j, ∑ i, (u i * v j) * A i j := Finset.sum_comm
    _ = ∑ j, ∑ i, (v j * u i) * A j i := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hA i j]
        ring
    _ = (∑ i, v i * ∑ j, A i j * u j) := (e1 v u).symm

theorem quadForm_vadd {n : Type*} [Fintype n] (A : n → n → ℝ) (hA : IsSymmetric A)
    (a b : n → ℝ) :
    quadForm A (vadd a b) = quadForm A a + 2 * bilin A a b + quadForm A b := by
  unfold quadForm
  rw [bilin_vadd_left, bilin_vadd_right, bilin_vadd_right, bilin_symm A hA b a]
  ring

theorem quadForm_addMat_diag {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (T : n → n → ℝ) (x : n → ℝ) :
    quadForm (addMat (diagMat d) T) x = diagQuad d x + quadForm T x := by
  unfold quadForm bilin
  have h : matVec (addMat (diagMat d) T) x = vadd (matVec (diagMat d) x) (matVec T x) :=
    funext fun i => matVec_addMat (diagMat d) T x i
  rw [h, dot_vadd_right]
  congr 1
  unfold dot diagQuad
  exact Finset.sum_congr rfl fun i _ => by rw [matVec_diagMat]; ring

theorem quadForm_nonneg_of_strict {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hA : IsStrictPosDef A) (x : n → ℝ) :
    0 ≤ quadForm A x := by
  by_cases hx : ∃ i, x i ≠ 0
  · exact le_of_lt (hA x hx)
  · have hz : ∀ i, x i = 0 := fun i => by
      by_contra hi
      exact hx ⟨i, hi⟩
    have h0 : quadForm A x = 0 := by
      unfold quadForm bilin dot matVec
      simp [hz]
    rw [h0]

theorem matVec_eq_of_strict {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hA : IsStrictPosDef A) (x y : n → ℝ)
    (h : ∀ i, matVec A x i = matVec A y i) :
    x = y := by
  by_contra hne
  have hv : ∀ i, matVec A (vsub x y) i = 0 := by
    intro i
    rw [matVec_vsub, h i, sub_self]
  have hex : ∃ i, vsub x y i ≠ 0 := by
    by_contra hc
    apply hne
    funext i
    have hi : vsub x y i = 0 := by
      by_contra h0
      exact hc ⟨i, h0⟩
    unfold vsub at hi
    exact sub_eq_zero.mp hi
  have hpos : 0 < quadForm A (vsub x y) := hA (vsub x y) hex
  have hzero : quadForm A (vsub x y) = 0 := by
    unfold quadForm bilin dot
    simp [hv]
  linarith

theorem corrVec_vadd {n r : Type*} [Fintype r] (U : r → n → ℝ) (c d : r → ℝ) :
    corrVec U (vadd c d) = vadd (corrVec U c) (corrVec U d) := by
  funext i
  unfold corrVec vadd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem corrVec_vsub {n r : Type*} [Fintype r] (U : r → n → ℝ) (c d : r → ℝ) :
    corrVec U (vsub c d) = vsub (corrVec U c) (corrVec U d) := by
  funext i
  unfold corrVec vsub
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem bilin_corrVec_left {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (U : r → n → ℝ) (d : r → ℝ) (v : n → ℝ) :
    bilin A (corrVec U d) v = ∑ p, d p * bilin A (U p) v := by
  unfold bilin dot corrVec
  calc (∑ i, (∑ p, d p * U p i) * matVec A v i)
      = ∑ i, ∑ p, (d p * U p i) * matVec A v i := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ p, ∑ i, (d p * U p i) * matVec A v i := Finset.sum_comm
    _ = ∑ p, d p * (∑ i, U p i * matVec A v i) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem matVec_corrVec {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (U : r → n → ℝ) (c : r → ℝ) (i : n) :
    matVec A (corrVec U c) i = ∑ q, c q * matVec A (U q) i := by
  unfold matVec corrVec
  calc (∑ j, A i j * ∑ q, c q * U q j)
      = ∑ j, ∑ q, A i j * (c q * U q j) := by
        exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ q, ∑ j, A i j * (c q * U q j) := Finset.sum_comm
    _ = ∑ q, c q * (∑ j, A i j * U q j) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem bilin_corrVec_right {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (U : r → n → ℝ) (c : r → ℝ) (w : n → ℝ) :
    bilin A w (corrVec U c) = ∑ q, c q * bilin A w (U q) := by
  unfold bilin dot
  have h : matVec A (corrVec U c) = fun i => ∑ q, c q * matVec A (U q) i :=
    funext fun i => matVec_corrVec A U c i
  rw [h]
  calc (∑ i, w i * ∑ q, c q * matVec A (U q) i)
      = ∑ i, ∑ q, w i * (c q * matVec A (U q) i) := by
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ q, ∑ i, w i * (c q * matVec A (U q) i) := Finset.sum_comm
    _ = ∑ q, c q * (∑ i, w i * matVec A (U q) i) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- The Galerkin condition in `PodValid` is exactly the projected Gram system
`(Uᵀ A U) c = Uᵀ r` componentwise. -/
theorem gram_system_eq {n r : Type*} [Fintype n] [Fintype r]
    (A : n → n → ℝ) (U : r → n → ℝ) (c : r → ℝ) (p : r) :
    dot (U p) (matVec A (corrVec U c)) = ∑ q, projMat U A p q * c q := by
  have h := bilin_corrVec_right A U c (U p)
  unfold bilin at h
  rw [h]
  exact Finset.sum_congr rfl fun q _ => by unfold projMat; ring

/-- Uniqueness of Cholesky factors on `Fin n`: two lower-triangular factors with
strictly positive diagonal and the same product `L Lᵀ` are entrywise equal.
Proved by strong induction on the column index. -/
theorem chol_unique {n : ℕ} (L M : Fin n → Fin n → ℝ)
    (hL : IsLowerTri L) (hM : IsLowerTri M)
    (hLd : ∀ i, 0 < L i i) (hMd : ∀ i, 0 < M i i)
    (hEq : ∀ i j, matMul L (transposeMat L) i j = matMul M (transposeMat M) i j) :
    ∀ i j, L i j = M i j := by
  have hsum : ∀ i j, (∑ k, L i k * L j k) = ∑ k, M i k * M j k := by
    intro i j
    have h := hEq i j
    unfold matMul transposeMat at h
    exact h
  have hsplit : ∀ (P : Fin n → Fin n → ℝ), IsLowerTri P → ∀ i j,
      (∑ k, P i k * P j k) =
        (∑ k ∈ Finset.univ.filter (fun k => k < j), P i k * P j k) + P i j * P j j := by
    intro P hP i j
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k < j)
      (fun k => P i k * P j k)]
    congr 1
    refine Finset.sum_eq_single j ?_ ?_
    · intro k hk hkj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hjk : j < k := by
        by_contra hc
        have hle : k ≤ j := le_of_not_gt hc
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hk hlt
        · exact hkj heq
      rw [hP j k hjk, mul_zero]
    · intro hjnot
      have hmem : j ∈ Finset.univ.filter (fun k => ¬ k < j) := by
        simp
      exact False.elim (hjnot hmem)
  have key : ∀ m : ℕ, ∀ j : Fin n, j.val = m → ∀ i, L i j = M i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      intro j hj i
      have hlt : ∀ i',
          (∑ k ∈ Finset.univ.filter (fun k => k < j), L i' k * L j k) =
            ∑ k ∈ Finset.univ.filter (fun k => k < j), M i' k * M j k := by
        intro i'
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkm : k.val < m := by
          rw [← hj]
          exact hk
        rw [IH k.val hkm k rfl i', IH k.val hkm k rfl j]
      have hEqA : ∀ i', L i' j * L j j = M i' j * M j j := by
        intro i'
        have h1 := hsum i' j
        rw [hsplit L hL i' j, hsplit M hM i' j, hlt i'] at h1
        linarith
      have hdiag : L j j = M j j := by
        have hd := hEqA j
        have hfact : (L j j - M j j) * (L j j + M j j) = 0 := by
          have hr : (L j j - M j j) * (L j j + M j j) = L j j * L j j - M j j * M j j := by
            ring
          rw [hr, hd, sub_self]
        rcases mul_eq_zero.mp hfact with hsub | hadd
        · exact sub_eq_zero.mp hsub
        · have hpos : 0 < L j j + M j j := add_pos (hLd j) (hMd j)
          linarith
      have hne : M j j ≠ 0 := ne_of_gt (hMd j)
      have hi := hEqA i
      rw [hdiag] at hi
      exact mul_right_cancel₀ hne hi
  intro i j
  exact key j.val j rfl i

theorem ratRayleighCheck_sound {n : ℕ} (d0 dk : Fin n → ℚ) (lo hi : ℚ)
    (h : ratRayleighCheck d0 dk lo hi = true) :
    ∀ i, lo ≤ dk i / d0 i ∧ dk i / d0 i ≤ hi := by
  unfold ratRayleighCheck at h
  exact of_decide_eq_true h

theorem ratEnergyLeCheck_sound {n : ℕ} (d x y : Fin n → ℚ)
    (h : ratEnergyLeCheck d x y = true) :
    ratDiagQuad d x ≤ ratDiagQuad d y := by
  unfold ratEnergyLeCheck at h
  exact of_decide_eq_true h

end FloodLeanDifferentialDirectPod.Common
