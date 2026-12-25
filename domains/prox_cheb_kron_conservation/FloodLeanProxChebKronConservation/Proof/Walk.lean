module

public import FloodLeanProxChebKronConservation.Spec.Graph

/-!
Proof plan
* Apply a maximum principle to the interior block to get an order-preserving inverse.
* Compare the exact interior extension with each full survival vector, then induct.
Lemmas: mvOrder, reflectOrder, splitWalk and the return comparison (proved).
Control: walk includes near-unit holding weights and exponent zero.
first_unjustified_step: replacing the exact interior solve by an approximate one.
-/

@[expose] public section
noncomputable section

namespace FloodLeanProxChebKronConservation

open Matrix

private theorem mvOrder {I J : Type} [Fintype J] (A : Matrix I J ℝ)
    (nn : ∀ i j, 0 ≤ A i j) {x y : J → ℝ} (le : x ≤ y) :
    A.mulVec x ≤ A.mulVec y := by
  intro i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nn i j)

private theorem reflectOrder {K : Type} [Fintype K] [DecidableEq K] (A : Matrix K K ℝ)
    (h : Killed A) {x y : K → ℝ} (le : (1 - A).mulVec x ≤ (1 - A).mulVec y) : x ≤ y := by
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at le
  intro i
  by_contra! bad
  obtain ⟨k, _, hi⟩ := Finset.univ.exists_max_image (fun j => x j - y j)
    ⟨i, Finset.mem_univ i⟩
  have pos := (sub_pos.mpr bad).trans_le (hi i (Finset.mem_univ _))
  have lt : (A.mulVec x) k - (A.mulVec y) k < x k - y k := by
    calc
      _ = ∑ j, A k j * (x j - y j) := congrFun (mulVec_sub A x y).symm k
      _ ≤ ∑ j, A k j * (x k - y k) := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (h.1 k j)
      _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_of_lt_one_left pos (h.2 k)
  have row := le k
  simp only [Pi.sub_apply] at row
  linarith

private theorem splitWalk {R K : Type} [Fintype R] [Fintype K]
    (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) (v : R ⊕ K → ℝ) (i : R ⊕ K) :
    P.mulVec v i = (∑ j, P i (.inl j) * v (.inl j)) +
      ∑ j, P i (.inr j) * v (.inr j) :=
  Fintype.sum_sum_type (fun j => P i j * v j)

theorem walk_survival_schur_bound {R K : Type} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (P : Matrix (R ⊕ K) (R ⊕ K) ℝ) (h : Killed P) :
    IsUnit (interior P) ∧ Killed (returnWalk P) ∧ ∀ (ℓ : ℕ) (i : R),
      ((returnWalk P ^ ℓ).mulVec (fun _ => 1)) i ≤
        ((P ^ ℓ).mulVec (fun _ => 1)) (Sum.inl i) := by
  let A := P.submatrix Sum.inr Sum.inr
  let B := P.submatrix Sum.inr Sum.inl
  let C := P.submatrix Sum.inl Sum.inr
  let D := P.submatrix Sum.inl Sum.inl
  let T := returnWalk P
  have ha : Killed A := by
    refine ⟨fun i j => h.1 _ _, fun i => ?_⟩
    have row := h.2 (.inr i)
    rw [Fintype.sum_sum_type] at row
    exact lt_of_le_of_lt (le_add_of_nonneg_left (Finset.sum_nonneg
      (fun j _ => h.1 (.inr i) (.inl j)))) row
  have unit : IsUnit (interior P) := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y eq
    exact le_antisymm (reflectOrder A ha eq.le) (reflectOrder A ha eq.ge)
  let extK := fun x : R → ℝ => ((interior P)⁻¹).mulVec (B.mulVec x)
  have solve (x : R → ℝ) : (1 - A).mulVec (extK x) = B.mulVec x := by
    change (interior P).mulVec (((interior P)⁻¹).mulVec (B.mulVec x)) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit), one_mulVec]
  have formula (x : R → ℝ) : T.mulVec x = D.mulVec x + C.mulVec (extK x) := by
    dsimp only [T, returnWalk, extK]
    rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have mono : Monotone T.mulVec := by
    intro x y xy
    have intLe : extK x ≤ extK y := by
      apply reflectOrder A ha
      rw [solve, solve]
      exact mvOrder B (fun _ _ => h.1 _ _) xy
    rw [formula, formula]
    exact add_le_add (mvOrder D (fun _ _ => h.1 _ _) xy) (mvOrder C (fun _ _ => h.1 _ _) intLe)
  have compare (v : R ⊕ K → ℝ) (dec : P.mulVec v ≤ v) (i : R) :
      T.mulVec (v ∘ Sum.inl) i ≤ P.mulVec v (.inl i) := by
    have bound : extK (v ∘ Sum.inl) ≤ v ∘ Sum.inr := by
      apply reflectOrder A ha
      rw [solve, sub_mulVec, one_mulVec]
      intro k
      apply le_sub_iff_add_le.mpr
      have step := dec (.inr k)
      rw [splitWalk] at step
      exact step
    rw [formula, Pi.add_apply, splitWalk]
    exact add_le_add le_rfl (mvOrder C (fun _ _ => h.1 _ _) bound i)
  let alive := fun n : ℕ => (P ^ n).mulVec (fun _ => 1)
  have first (i : R ⊕ K) : P.mulVec (fun _ => 1) i < 1 := by
    simpa only [mulVec, dotProduct, mul_one] using h.2 i
  have step (n : ℕ) : alive (n + 1) = P.mulVec (alive n) := by
    dsimp only [alive]
    rw [pow_succ', mulVec_mulVec]
  have dec (n : ℕ) : P.mulVec (alive n) ≤ alive n := by
    induction n with
    | zero =>
      simp only [alive, pow_zero, one_mulVec]
      exact fun i => (first i).le
    | succ n ih =>
      rw [step]
      exact mvOrder P h.1 ih
  refine ⟨unit, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    have nn : (0 : R → ℝ) ≤ Pi.single j 1 := by
      intro k
      by_cases eq : k = j <;> simp [eq]
    have val := mono nn
    rw [mulVec_zero, mulVec_single_one] at val
    exact val i
  · intro i
    have row := (compare (fun _ => 1) (fun j => (first j).le) i).trans_lt (first (.inl i))
    simpa only [T, Function.comp_def, mulVec, dotProduct, mul_one] using row
  · intro ℓ
    change (T ^ ℓ).mulVec (fun _ => 1) ≤ alive ℓ ∘ Sum.inl
    induction ℓ with
    | zero => simp [alive, Function.comp_def]
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, step]
      exact fun i => (mono ih i).trans (compare _ (dec n) i)

end FloodLeanProxChebKronConservation
