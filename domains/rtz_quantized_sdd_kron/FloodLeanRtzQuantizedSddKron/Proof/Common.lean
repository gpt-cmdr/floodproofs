module

public import FloodLeanRtzQuantizedSddKron.Spec.Common

/-!
Shared core lemmas — reused by every proof and witness module (no duplicated derivations).

first_unjustified_step: Bound each cross term using the two square inequalities, then use
symmetry to identify the column contribution with the row contribution in `cross_sum_bounds`.

* `cross_sum_bounds`: for symmetric nonnegative `o`,
  `|∑ᵢ ∑ⱼ xᵢ oᵢⱼ xⱼ| ≤ ∑ᵢ (∑ⱼ oᵢⱼ) xᵢ²` (the Gershgorin / graph-Laplacian energy bound).
* `quadForm_diag_sub`: quadratic form of `diag(d) - o`.
* `sum_ite_diag`, `sum_offDiag`, `offDiag_symm`, `offDiag_nonneg`: off-diagonal bookkeeping.
* `matVec_sub_vec`, `matVec_sub_fun`, `matVec_sub_mat`, `matVec_matVec`, `matVec_delta`:
  exact block linear algebra.
* `sddOn_split`, `sddOn_diag_pos`, `foldl_erase_subset`: SDD M-matrix bookkeeping.
* `fin2_cases`, `offRowSum_fin2`: small-witness helpers.
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

theorem offRowSum_fin2 (v : Fin 2 → Fin 2 → ℝ) : offRowSum v 0 = v 0 1 ∧ offRowSum v 1 = v 1 0 := by
  have h0 := Finset.add_sum_erase Finset.univ (v 0) (Finset.mem_univ 0)
  have h1 := Finset.add_sum_erase Finset.univ (v 1) (Finset.mem_univ 1)
  rw [Fin.sum_univ_two] at h0 h1
  unfold offRowSum
  constructor <;> linarith

/-- Shared Gershgorin / Laplacian energy bound for a symmetric nonnegative weight matrix. -/
theorem cross_sum_bounds {n : Type*} [Fintype n] (o : n → n → ℝ) (x : n → ℝ)
    (hSymm : IsSymmetric o) (hNonneg : ∀ i j, 0 ≤ o i j) :
    -(∑ i, (∑ j, o i j) * x i ^ 2) ≤ ∑ i, ∑ j, x i * o i j * x j ∧
      ∑ i, ∑ j, x i * o i j * x j ≤ ∑ i, (∑ j, o i j) * x i ^ 2 := by
  have hA : ∑ i, ∑ j, o i j * x i ^ 2 = ∑ i, (∑ j, o i j) * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have hB : ∑ i, ∑ j, o i j * x j ^ 2 = ∑ i, ∑ j, o i j * x i ^ 2 := by
    calc ∑ i, ∑ j, o i j * x j ^ 2 = ∑ j, ∑ i, o i j * x j ^ 2 := Finset.sum_comm
      _ = ∑ j, ∑ i, o j i * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hSymm i j]
  have hTot : ∑ i, ∑ j, o i j * (x i ^ 2 + x j ^ 2) =
      ∑ i, ∑ j, o i j * x i ^ 2 + ∑ i, ∑ j, o i j * x j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hUp : 2 * ∑ i, ∑ j, x i * o i j * x j ≤ ∑ i, ∑ j, o i j * (x i ^ 2 + x j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hNonneg i j) (sq_nonneg (x i - x j))]
  have hLo : -(∑ i, ∑ j, o i j * (x i ^ 2 + x j ^ 2)) ≤ 2 * ∑ i, ∑ j, x i * o i j * x j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hNonneg i j) (sq_nonneg (x i + x j))]
  constructor <;> linarith

theorem sum_ite_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (i : n) :
    ∑ j, (if i = j then d i else 0) = d i := by
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left rfl
  · intro j _ hji
    exact ite_eq_right (Ne.symm hji)
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Quadratic form of `diag(d) - o`. -/
theorem quadForm_diag_sub {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (o : n → n → ℝ) (x : n → ℝ) :
    quadForm (fun i j => (if i = j then d i else 0) - o i j) x =
      ∑ i, d i * x i ^ 2 - ∑ i, ∑ j, x i * o i j * x j := by
  show ∑ i, ∑ j, x i * ((if i = j then d i else 0) - o i j) * x j =
    ∑ i, d i * x i ^ 2 - ∑ i, ∑ j, x i * o i j * x j
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : ∑ j, x i * (if i = j then d i else 0) * x j = d i * x i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      ring
    · intro j _ hji
      rw [ite_eq_right (Ne.symm hji)]
      ring
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [← hdiag, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem offDiag_symm {n : Type*} [DecidableEq n] (v : n → n → ℝ) (h : IsSymmetric v) :
    IsSymmetric (offDiag v) := by
  intro i j
  unfold offDiag
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij.symm]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), h i j]

theorem offDiag_nonneg {n : Type*} [DecidableEq n] (v : n → n → ℝ) (h : ∀ i j, 0 ≤ v i j) :
    ∀ i j, 0 ≤ offDiag v i j := by
  intro i j
  unfold offDiag
  split_ifs
  · exact le_rfl
  · exact h i j

theorem sum_offDiag {n : Type*} [Fintype n] [DecidableEq n] (v : n → n → ℝ) (i : n) :
    ∑ j, offDiag v i j = offRowSum v i := by
  unfold offDiag offRowSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))]

theorem matVec_sub_vec {m n : Type*} [Fintype n] (A : m → n → ℝ) (u v : n → ℝ) (i : m) :
    matVec A (fun j => u j - v j) i = matVec A u i - matVec A v i := by
  unfold matVec
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_sub_fun {m n : Type*} [Fintype n] (A : m → n → ℝ) (u v : n → ℝ) :
    matVec A (fun j => u j - v j) = fun i => matVec A u i - matVec A v i :=
  funext fun i => matVec_sub_vec A u v i

theorem matVec_sub_mat {m n : Type*} [Fintype n] (A B : m → n → ℝ) (x : n → ℝ) (i : m) :
    matVec (fun i j => A i j - B i j) x i = matVec A x i - matVec B x i := by
  unfold matVec
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matVec_matVec {l m n : Type*} [Fintype m] [Fintype n]
    (A : l → m → ℝ) (B : m → n → ℝ) (x : n → ℝ) :
    matVec A (matVec B x) = matVec (matMul A B) x := by
  funext i
  unfold matVec matMul
  calc ∑ k, A i k * ∑ j, B k j * x j = ∑ k, ∑ j, A i k * (B k j * x j) :=
        Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ j, ∑ k, A i k * (B k j * x j) := Finset.sum_comm
    _ = ∑ j, (∑ k, A i k * B k j) * x j :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring

theorem matVec_delta {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) (i : n) :
    matVec (fun i j => if i = j then (1 : ℝ) else 0) x i = x i := by
  show ∑ j, (if i = j then (1 : ℝ) else 0) * x j = x i
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, one_mul]
  · intro j _ hji
    rw [ite_eq_right (Ne.symm hji), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sddOn_split {n : Type*} [DecidableEq n] (F : Finset n) (A : n → n → ℝ) (i : n)
    (hi : i ∈ F) : rowMargin F A i = A i i + ∑ j ∈ F.erase i, A i j :=
  (Finset.add_sum_erase F (A i) hi).symm

theorem sddOn_diag_pos {n : Type*} [DecidableEq n] {F : Finset n} {A : n → n → ℝ}
    (hA : SddMMatrixOn F A) {i : n} (hi : i ∈ F) : 0 < A i i := by
  have hsplit := sddOn_split F A i hi
  have hoff : ∑ j ∈ F.erase i, A i j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      hA.hOffNonpos i hi j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))
  have hpos := hA.hMarginPos i hi
  linarith

theorem foldl_erase_subset {n : Type*} [DecidableEq n] (ps : List n) :
    ∀ (G : Finset n) (i : n), i ∈ ps.foldl Finset.erase G → i ∈ G := by
  induction ps with
  | nil => exact fun _ _ hi => hi
  | cons q qs ih => exact fun G i hi => Finset.mem_of_mem_erase (ih (G.erase q) i hi)

end FloodLeanRtzQuantizedSddKron
