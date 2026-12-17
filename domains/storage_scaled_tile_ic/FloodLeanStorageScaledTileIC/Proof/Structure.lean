module

public import FloodLeanStorageScaledTileIC.Spec.Model

/-! Proof plan — IC.1, IC.2 and IC.5
Split sums over disconnected cells and use row margins for signed energies.
Lemmas: pair_sum, positive_mass, strict_pd, drop_pd, pivot_safe, diagonal_pos and trace_safe (proved).
first_unjustified_step: PENDING-L2 comparison with a compiled solver. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanStorageScaledTileIC

variable {ι : Type} [Fintype ι]

/-- Symmetry lets us charge both halves of Young's inequality to row sums. -/
lemma pair_sum (A : Mat ι) (h : Sym A) (x : ι → ℝ) :
    (∑ i, ∑ j, A i j * (x i ^ 2 + x j ^ 2)) =
      2 * ∑ i, margin A i * x i ^ 2 := by
  have swap : (∑ i, ∑ j, A i j * x j ^ 2) = ∑ i, ∑ j, A i j * x i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]
  simp only [mul_add, sum_add_distrib, swap, margin, sum_mul, two_mul]

lemma positive_mass (d x : ι → ℝ) (hd : ∀ i, 0 < d i) (hx : ∃ i, x i ≠ 0) :
    0 < ∑ i, d i * x i ^ 2 := by
  obtain ⟨i, hi⟩ := hx
  exact sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩

lemma strict_pd (A : Mat ι) (hz : Z A) (hs : Strict A) : PD A := by
  intro x hx
  have bound : (∑ i, ∑ j, A i j * (x i ^ 2 + x j ^ 2)) ≤ 2 * energy A x := by
    unfold energy
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases e : i = j
    · subst j
      exact le_of_eq (by ring)
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (hz.2 i j e) (sq_nonneg (x i - x j))]
  rw [pair_sum A hz.1 x] at bound
  linarith only [bound, positive_mass (margin A) x hs hx]

/-- Comparison at the absolute value of the test vector also handles weakly
dominant inputs that are already positive definite. -/
lemma drop_pd (A B : Mat ι) (h : Drop A B) (ha : PD A) : PD B := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  refine (ha (fun j => |x j|) ⟨i, abs_ne_zero.mpr hi⟩).trans_le ?_
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  rw [mul_assoc, mul_assoc, ← abs_mul]
  by_cases e : j = k
  · subst k
    rw [h.2.2.2.2.1 j, abs_of_nonneg (mul_self_nonneg _)]
  · exact (mul_le_mul_of_nonneg_right (h.2.2.2.2.2.1 j k) (abs_nonneg _)).trans
      (mul_le_mul_of_nonpos_left (le_abs_self _) (h.2.2.2.2.2.2 j k e))

lemma pivot_safe [DecidableEq ι] (B : Mat ι) (hz : Z B) (hs : Strict B)
    (p : ι) (hp : 0 < B p p) : Z (pivot B p) ∧ Strict (pivot B p) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    by_cases hi : i = p
    · subst i
      by_cases hj : j = p
      · subst j; rfl
      · simp [pivot, hj, div_mul_cancel₀ _ hp.ne']
    by_cases hj : j = p
    · subst j
      simp [pivot, hi, div_mul_cancel₀ _ hp.ne']
    simp only [pivot, ite_eq_right hi, ite_eq_right hj]
    rw [hz.1 j i, hz.1 j p, hz.1 p i]
    ring
  · intro i j hij
    by_cases hi : i = p
    · subst i
      simp [pivot, Ne.symm hij]
    by_cases hj : j = p
    · subst j
      simp [pivot, hi, div_mul_cancel₀ _ hp.ne']
    simp only [pivot, ite_eq_right hi]
    exact sub_nonpos.mpr ((hz.2 i j hij).trans
      (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (hz.2 i p hi) hp.le)
        (hz.2 p j (Ne.symm hj))))
  · intro i
    by_cases hi : i = p
    · subst i
      simpa [margin, pivot] using hp
    simp only [margin, pivot, ite_eq_right hi, sum_sub_distrib, ← mul_sum]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (hz.2 i p hi) hp.le) (hs p).le).trans_lt (hs i))

lemma diagonal_pos [DecidableEq ι] (A : Mat ι) (hz : Z A) (hs : Strict A) (i : ι) :
    0 < A i i := by
  refine (hs i).trans_le ?_
  calc
    margin A i ≤ ∑ j, if i = j then A i i else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases e : i = j
      · subst j; simp
      · simpa only [ite_eq_right e] using hz.2 i j e
    _ = A i i := by simp

lemma trace_safe [DecidableEq ι] (A : Mat ι) (hz : Z A) (hs : Strict A)
    (C : Mat ι) (path : Relation.ReflTransGen Step A C) : Z C ∧ Strict C := by
  induction path with
  | refl => exact ⟨hz, hs⟩
  | @tail B C _ step ih =>
    rcases step with ⟨sym, _, le, off⟩ | ⟨p, rfl⟩
    · exact ⟨⟨sym, off⟩, fun i => (ih.2 i).trans_le (sum_le_sum fun j _ => le i j)⟩
    · exact pivot_safe B ih.1 ih.2 p (diagonal_pos B ih.1 ih.2 p)

/-- IC.2 Weak margins cannot decrease. Strict margins survive both dropping and elimination. -/
theorem drop_safe {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (h : Drop A B) :
    Z B ∧ (∀ i, 0 < B i i) ∧ (∀ i, margin A i ≤ margin B i) ∧
    (PD A → PD B) ∧ (Strict A → Strict B ∧ PD B ∧
      ∀ C, Relation.ReflTransGen Step B C →
        Z C ∧ Strict C ∧ PD C ∧ ∀ p, 0 < C p p) := by
  have preserve := drop_pd A B h
  obtain ⟨_, hd, _, hsym, heq, hle, hoff⟩ := h
  have hz : Z B := ⟨hsym, hoff⟩
  have diag : ∀ i, 0 < B i i := fun i => by rw [heq i]; exact hd i
  have hm : ∀ i, margin A i ≤ margin B i := fun i => sum_le_sum fun j _ => hle i j
  refine ⟨hz, diag, hm, preserve, fun hs => ?_⟩
  have s : Strict B := fun i => (hs i).trans_le (hm i)
  refine ⟨s, strict_pd B hz s, fun C path => ?_⟩
  obtain ⟨z, t⟩ := trace_safe B hz s C path
  exact ⟨z, t, strict_pd _ z t, diagonal_pos _ z t⟩

/-- IC.1 Exact factor assembly, solve equivalence and dense work saved. -/
theorem wet_components {a b : ℕ} (A L : Mat (Fin a)) (B R : Mat (Fin b))
    (h : Components A L B R) (x f : Fin a ⊕ Fin b → ℝ) :
    Chol (Sum.elim Fin.val (fun i => a + i.val)) (block A B) (block L R) ∧
    (mv (block A B) x = f ↔
      mv A (x ∘ Sum.inl) = f ∘ Sum.inl ∧ mv B (x ∘ Sum.inr) = f ∘ Sum.inr) ∧
    work6 (a + b) = work6 a + work6 b + 6 * a * b * (a + b + 1) := by
  obtain ⟨⟨dl, ll, gl⟩, ⟨dr, lr, gr⟩⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by unfold work6; ring⟩
  · rintro (i | i)
    · exact dl i
    · exact dr i
  · rintro (i | i) (j | j) hij
    · exact ll i j hij
    · rfl
    · rfl
    · exact lr i j (Nat.lt_of_add_lt_add_left hij)
  · rintro (i | i) (j | j) <;>
      simp [block, Fintype.sum_sum_type, gl, gr]
  · constructor
    · intro he
      constructor
      · funext i
        simpa [mv, Fintype.sum_sum_type, block] using congrFun he (.inl i)
      · funext i
        simpa [mv, Fintype.sum_sum_type, block] using congrFun he (.inr i)
    · rintro ⟨ha, hb⟩
      funext i
      cases i with
      | inl j => simpa [mv, Fintype.sum_sum_type, block] using congrFun ha j
      | inr j => simpa [mv, Fintype.sum_sum_type, block] using congrFun hb j

/-- IC.5 The pointwise and peak prediction errors on any nonempty new front. -/
theorem front_obstruction {ι : Type} {k : ℕ} (W : Set ι) (u : Fin k → ι → ℝ)
    (h : History W u) (c : Fin k → ℝ) (f : ι → ℝ) (F : Finset ι)
    (hne : F.Nonempty) (hf : ∀ i ∈ F, i ∉ W) :
    (∀ i, i ∉ W → predict u c i = 0) ∧
    peak F hne (fun i => f i - predict u c i) = peak F hne f := by
  have zero : ∀ i, i ∉ W → predict u c i = 0 := by
    intro i hi
    exact sum_eq_zero fun j _ => by rw [h j i hi, mul_zero]
  refine ⟨zero, ?_⟩
  unfold peak
  refine sup'_congr hne rfl ?_
  intro i hi
  dsimp
  rw [zero i (hf i hi), sub_zero]

end FloodLeanStorageScaledTileIC
