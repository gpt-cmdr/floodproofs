module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import FloodLeanChebEftDelestreBarriers.Spec.Operator
public import FloodLeanChebEftDelestreBarriers.Spec.Rounding
public import FloodLeanChebEftDelestreBarriers.Spec.Reconstruction
public import FloodLeanChebEftDelestreBarriers.Spec.RareEvent
public import FloodLeanChebEftDelestreBarriers.Spec.Volume

/-!
# Reference derivation for five discrete numerical models

This root imports only the specification modules.

Strategy: Diagonalize the operator in its diagonal weight and damp each mode by the scalar
polynomial. Carry a size bound and an error bound through the rounded sum, then compare with a
positive vector. Evaluate one bed step, expand indicator variances and sum over negative cells.
Blueprint (proved): chebSin, sinBound → chebBound. bilinear → energy → modes. smootherSum,
modes → dotSmoother → T1. oneTerm → running → compensated. inflated, applyNonneg, solveOnce →
enclosed → T2. reconSteep → T3. varianceEq, unweight → varianceGap, mixtureLaw → T4.
stepNonneg, solveOnce → T5.
first_unjustified_step: mapping any compiled solver, number format or sampler to these inputs.
Extreme inputs in falsify/controls.py exercise the models only.
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

section Chebyshev

private theorem chebSin (φ : ℝ) (k : ℕ) :
    (2 * (k : ℝ) + 1) * Real.sin φ * cheb (Real.sin φ ^ 2) k =
      Real.sin ((2 * (k : ℝ) + 1) * φ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one =>
    have e : (2 * ((1 : ℕ) : ℝ) + 1) * φ = 3 * φ := by norm_num
    rw [e, Real.sin_three_mul]
    simp only [cheb]
    push_cast
    ring
  | more k h₀ h₁ =>
    have a : (2 * ((k + 2 : ℕ) : ℝ) + 1) * φ =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * φ + 2 * φ := by push_cast; ring
    have b : (2 * (k : ℝ) + 1) * φ =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * φ - 2 * φ := by push_cast; ring
    have c : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq φ]
    have p : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
    have q : (2 * (k : ℝ) + 5) * cheb (Real.sin φ ^ 2) (k + 2) =
        2 * (2 * (k : ℝ) + 3) * (1 - 2 * Real.sin φ ^ 2) * cheb (Real.sin φ ^ 2) (k + 1)
          - (2 * (k : ℝ) + 1) * cheb (Real.sin φ ^ 2) k := by
      rw [cheb, mul_div_cancel₀ _ p]
    rw [b, Real.sin_sub] at h₀
    rw [a, Real.sin_add]
    generalize (2 * ((k + 1 : ℕ) : ℝ) + 1) * φ = θ at h₀ h₁ ⊢
    push_cast at h₁ ⊢
    linear_combination Real.sin φ * q + 2 * (1 - 2 * Real.sin φ ^ 2) * h₁ - h₀
      - 2 * Real.sin θ * c

private theorem sinBound {φ : ℝ} (h : 0 < Real.sin φ) (n : ℕ) :
    |Real.sin (((n : ℝ) + 2) * φ)| < ((n : ℝ) + 2) * Real.sin φ := by
  induction n with
  | zero =>
    have c : |Real.cos φ| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith [Real.sin_sq_add_cos_sq φ, pow_pos h 2]
    have e : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
    rw [e, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos h, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  | succ n ih =>
    have e : (((n + 1 : ℕ) : ℝ) + 2) * φ = ((n : ℝ) + 2) * φ + φ := by push_cast; ring
    rw [e, Real.sin_add]
    have a := abs_add_le (Real.sin (((n : ℝ) + 2) * φ) * Real.cos φ)
      (Real.cos (((n : ℝ) + 2) * φ) * Real.sin φ)
    rw [abs_mul, abs_mul, abs_of_pos h] at a
    have b := mul_le_of_le_one_right (abs_nonneg (Real.sin (((n : ℝ) + 2) * φ)))
      (Real.abs_cos_le_one φ)
    have c := mul_le_of_le_one_left h.le (Real.abs_cos_le_one (((n : ℝ) + 2) * φ))
    push_cast
    linarith

private theorem chebBound {k : ℕ} {s : ℝ} (hk : 1 ≤ k) (h₀ : 0 < s) (h₁ : s ≤ 1) :
    |cheb s k| < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have r₀ : 0 < √s := Real.sqrt_pos.mpr h₀
  have r₁ : √s ≤ 1 := Real.sqrt_le_one.mpr h₁
  have e : Real.sin (Real.arcsin (√s)) = √s := Real.sin_arcsin (by linarith) r₁
  have t := chebSin (Real.arcsin (√s)) (m + 1)
  have b := sinBound (φ := Real.arcsin (√s)) (by rw [e]; exact r₀) (2 * m + 1)
  have f : (((2 * m + 1 : ℕ) : ℝ) + 2) = 2 * ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [f, ← t, e, Real.sq_sqrt h₀.le, abs_mul] at b
  have p : 0 < (2 * ((m + 1 : ℕ) : ℝ) + 1) * √s := by positivity
  rw [abs_of_pos p] at b
  exact lt_of_mul_lt_mul_left (by simpa using b) p.le

variable {ι : Type} [Fintype ι] {S : ι → ℝ} {W : ι → ι → ℝ}

private theorem diagPos (h : Sddm S W) (i : ι) : 0 < diagA S W i :=
  add_pos_of_pos_of_nonneg (h.1 i) (Finset.sum_nonneg fun j _ => h.2.2.1 i j)

private theorem bilinear (h : Sddm S W) (u v : ι → ℝ) :
    2 * dot u (applyA S W v) = 2 * ∑ i, S i * (u i * v i) +
      ∑ i, ∑ j, W i j * ((u i - u j) * (v i - v j)) := by
  have swap : ∑ i, ∑ j, W i j * (u i * (v i - v j)) =
      ∑ i, ∑ j, W i j * (u j * (v j - v i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.2.1 j i]
  have e : dot u (applyA S W v) =
      ∑ i, S i * (u i * v i) + ∑ i, ∑ j, W i j * (u i * (v i - v j)) := by
    unfold dot applyA
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have t : ∑ i, ∑ j, W i j * ((u i - u j) * (v i - v j)) =
      ∑ i, ∑ j, W i j * (u i * (v i - v j)) + ∑ i, ∑ j, W i j * (u j * (v j - v i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [t, ← swap, e]
  ring

private theorem dotComm (x y : ι → ℝ) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem applySymm (h : Sddm S W) (u v : ι → ℝ) :
    dot u (applyA S W v) = dot (applyA S W u) v := by
  have a := bilinear h u v
  have b := bilinear h v u
  have c : ∑ i, S i * (u i * v i) = ∑ i, S i * (v i * u i) :=
    Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i, ∑ j, W i j * ((u i - u j) * (v i - v j)) =
      ∑ i, ∑ j, W i j * ((v i - v j) * (u i - u j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [dotComm (applyA S W u)]
  linarith

private theorem energy (h : Sddm S W) (v : ι → ℝ) (hv : v ≠ 0) :
    0 < dot v (applyA S W v) ∧
      dot v (applyA S W v) < 2 * ∑ i, diagA S W i * v i ^ 2 := by
  have b := bilinear h v v
  have sp : 0 < ∑ i, S i * (v i * v i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h.1 j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (h.1 i) (mul_self_pos.mpr hi)⟩
  have lo : 0 ≤ ∑ i, ∑ j, W i j * ((v i - v j) * (v i - v j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (h.2.2.1 i j) (mul_self_nonneg _)
  have swap : ∑ i, ∑ j, W i j * v j ^ 2 = ∑ i, ∑ j, W i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.2.1 j i]
  have up : ∑ i, ∑ j, W i j * ((v i - v j) * (v i - v j)) ≤
      4 * ∑ i, ∑ j, W i j * v i ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ j, (2 * (W i j * v i ^ 2) + 2 * (W i j * v j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (h.2.2.1 i j) (sq_nonneg (v i + v j))]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [swap]
        ring
  have dg : ∑ i, diagA S W i * v i ^ 2 =
      ∑ i, S i * (v i * v i) + ∑ i, ∑ j, W i j * v i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagA, add_mul, Finset.sum_mul]
    ring
  constructor <;> linarith

private theorem applySum {κ : Type} [Fintype κ] (a : κ → ℝ) (w : κ → ι → ℝ) (i : ι) :
    applyA S W (fun l => ∑ j, a j * w j l) i = ∑ j, a j * applyA S W (w j) i := by
  unfold applyA
  have e : ∀ l, W i l * (∑ j, a j * w j i - ∑ j, a j * w j l) =
      ∑ j, a j * (W i l * (w j i - w j l)) := by
    intro l
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, Finset.mul_sum]
  ring

/-- On a sum of generalized eigenvectors the smoother damps each term separately. -/
private theorem smootherSum {κ : Type} [Fintype κ] (hD : ∀ i, diagA S W i ≠ 0)
    (w : κ → ι → ℝ) (s a : κ → ℝ)
    (hw : ∀ j i, applyA S W (w j) i = 2 * s j * diagA S W i * w j i) (r : ι → ℝ)
    (hr : ∀ i, r i = ∑ j, a j * (2 * s j * diagA S W i * w j i)) (k : ℕ) :
    ∀ i, smoother S W r k i = ∑ j, a j * (1 - cheb (s j) k) * w j i := by
  induction k using Nat.twoStepInduction with
  | zero => simp [smoother, cheb]
  | one =>
    intro i
    have d := hD i
    simp only [smoother, cheb]
    rw [hr, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  | more k h₀ h₁ =>
    intro i
    have d := hD i
    have p : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
    have z : smoother S W r (k + 1) =
        fun l => ∑ j, a j * (1 - cheb (s j) (k + 1)) * w j l := funext h₁
    have res : (r i - applyA S W (smoother S W r (k + 1)) i) / diagA S W i =
        ∑ j, a j * cheb (s j) (k + 1) * (2 * s j) * w j i := by
      rw [z, applySum, hr, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw]
      field_simp
      ring
    rw [smoother]
    beta_reduce
    rw [res, h₀, h₁, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cheb]
    field_simp
    ring

private theorem applyEntries [DecidableEq ι] (h : Sddm S W) (v : ι → ℝ) (i : ι) :
    applyA S W v i = ∑ l, (if i = l then diagA S W i else -W i l) * v l := by
  have e : ∀ l, (if i = l then diagA S W i else -W i l) * v l =
      (if i = l then diagA S W i * v l else 0) - W i l * v l := by
    intro l
    by_cases q : i = l
    · subst q
      simp [h.2.2.2 i]
    · simp [q]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold applyA diagA
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- A full family of generalized eigenvectors, orthonormal in the diagonal weight. -/
private theorem modes [DecidableEq ι] (h : Sddm S W) :
    ∃ (w : ι → ι → ℝ) (s : ι → ℝ),
      (∀ j, 0 < s j ∧ s j < 1) ∧
      (∀ j i, applyA S W (w j) i = 2 * s j * diagA S W i * w j i) ∧
      ∀ (r : ι → ℝ) (i : ι), r i = ∑ j, dot (w j) r * (diagA S W i * w j i) := by
  let d : ι → ℝ := fun i => √(diagA S W i)
  have dpos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (diagPos h i)
  have dne : ∀ i, d i ≠ 0 := fun i => (dpos i).ne'
  have dsq : ∀ i, d i * d i = diagA S W i := fun i => Real.mul_self_sqrt (diagPos h i).le
  let B : Matrix ι ι ℝ := fun i l => (if i = l then diagA S W i else -W i l) / (d i * d l)
  have hB : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i l => ?_
    rw [star_trivial]
    change (if l = i then diagA S W l else -W l i) / (d l * d i) =
      (if i = l then diagA S W i else -W i l) / (d i * d l)
    by_cases q : i = l
    · subst q
      rfl
    · simp only [q, Ne.symm q, ite_false, h.2.1 l i, mul_comm (d l)]
  let u := hB.eigenvectorBasis
  have act : ∀ (v : ι → ℝ) (i : ι),
      applyA S W (fun l => v l / d l) i = d i * ∑ l, B i l * v l := by
    intro v i
    rw [applyEntries h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := dne i
    have := dne l
    change _ = d i * ((if i = l then diagA S W i else -W i l) / (d i * d l) * v l)
    field_simp
  have eig : ∀ j i, applyA S W (fun l => u j l / d l) i =
      2 * (hB.eigenvalues j / 2) * diagA S W i * (u j i / d i) := by
    intro j i
    have m : ∑ l, B i l * u j l = hB.eigenvalues j * u j i := by
      have := congrFun (hB.mulVec_eigenvectorBasis j) i
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
    have := dne i
    rw [act, m, ← dsq]
    field_simp
  refine ⟨fun j i => u j i / d i, fun j => hB.eigenvalues j / 2, ?_, eig, ?_⟩
  · intro j
    have nz : (fun i => u j i / d i) ≠ 0 := by
      intro z
      apply u.orthonormal.ne_zero j
      ext i
      have := congrFun z i
      simpa [dne i] using this
    have q := energy h _ nz
    have e : dot (fun i => u j i / d i) (applyA S W fun i => u j i / d i) =
        2 * (hB.eigenvalues j / 2) * ∑ i, diagA S W i * (u j i / d i) ^ 2 := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eig]
      ring
    have p : 0 < ∑ i, diagA S W i * (u j i / d i) ^ 2 := by linarith [q.1, q.2]
    rw [e] at q
    constructor
    · have := (mul_pos_iff_of_pos_right p).mp q.1
      linarith
    · have := lt_of_mul_lt_mul_right q.2 p.le
      linarith
  · intro r i
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun l => r l / d l
    have c : r i / d i = ∑ j, (∑ l, u j l * (r l / d l)) * u j i := by
      have := congrArg (fun z : EuclideanSpace ℝ ι => z i) (u.sum_repr y)
      simp only [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at this
      rw [show r i / d i = y i from rfl, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun l _ => by simp [y, mul_comm]
    have e : r i = d i * (r i / d i) := by
      have := dne i
      field_simp
    rw [e, c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have f : dot (fun l => u j l / d l) r = ∑ l, u j l * (r l / d l) :=
      Finset.sum_congr rfl fun l _ => by ring
    have := dne i
    rw [f, ← dsq]
    field_simp

private theorem dotSmoother (h : Sddm S W) (w : ι → ι → ℝ) (s : ι → ℝ)
    (hs : ∀ j, 0 < s j ∧ s j < 1)
    (hw : ∀ j i, applyA S W (w j) i = 2 * s j * diagA S W i * w j i)
    (hr : ∀ (r : ι → ℝ) (i : ι), r i = ∑ j, dot (w j) r * (diagA S W i * w j i))
    (k : ℕ) (r t : ι → ℝ) :
    dot t (smoother S W r k) =
      ∑ j, (1 - cheb (s j) k) / (2 * s j) * (dot (w j) t * dot (w j) r) := by
  have z := smootherSum (fun i => (diagPos h i).ne') w s (fun j => dot (w j) r / (2 * s j)) hw r
    (fun i => by
      rw [hr r i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (hs j).1.ne'
      field_simp) k
  calc
    _ = ∑ i, ∑ j, (1 - cheb (s j) k) / (2 * s j) * dot (w j) r * (w j i * t i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      change _ * dot (w j) t = _
      ring

end Chebyshev

theorem lottes_fourth_kind_chebyshev_spd_and_gershgorin_bound :
    (∀ (k : ℕ) (φ : ℝ),
      (2 * (k : ℝ) + 1) * Real.sin φ * cheb (Real.sin φ ^ 2) k =
        Real.sin ((2 * (k : ℝ) + 1) * φ)) ∧
    (∀ (k : ℕ) (s : ℝ), 1 ≤ k → 0 < s → s ≤ 1 →
      |cheb s k| < 1 ∧ 0 < 1 - cheb s k ∧ 1 - cheb s k < 2) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ),
      Sddm S W →
      (∀ [DecidableEq ι] (i : ι),
        0 < diagA S W i ∧ applyA S W (Pi.single i 1) i = diagA S W i) ∧
      (∀ v : ι → ℝ, v ≠ 0 →
        0 < dot v (applyA S W v) ∧
        dot v (applyA S W v) < 2 * ∑ i, diagA S W i * v i ^ 2) ∧
      (∀ (k : ℕ) (s : ℝ) (x : ι → ℝ),
        (∀ i, applyA S W x i = 2 * s * diagA S W i * x i) →
        ∀ i, x i - smoother S W (applyA S W x) k i = cheb s k * x i) ∧
      (∀ (k : ℕ) (r t : ι → ℝ),
        dot t (smoother S W r k) = dot (smoother S W t k) r) ∧
      (∀ (k : ℕ) (r : ι → ℝ), 1 ≤ k → r ≠ 0 → 0 < dot r (smoother S W r k)) ∧
      (∀ (k : ℕ) (x : ι → ℝ), 1 ≤ k → x ≠ 0 →
        dot (applyA S W x) (smoother S W (applyA S W x) k) < 2 * dot x (applyA S W x))) := by
  refine ⟨fun k φ => chebSin φ k, ?_, ?_⟩
  · intro k s hk h₀ h₁
    have b := chebBound hk h₀ h₁
    have c := abs_lt.mp b
    exact ⟨b, by linarith, by linarith⟩
  intro ι _ S W h
  classical
  obtain ⟨w, s, hs, hw, hr⟩ := modes h
  have ds := dotSmoother h w s hs hw hr
  have some : ∀ r : ι → ℝ, r ≠ 0 → ∃ j, dot (w j) r ≠ 0 := by
    intro r nz
    by_contra q
    push Not at q
    apply nz
    funext i
    rw [hr r i]
    simp [q]
  refine ⟨?_, energy h, ?_, ?_, ?_, ?_⟩
  · intro _ i
    refine ⟨diagPos h i, ?_⟩
    unfold applyA diagA
    rw [Pi.single_eq_same, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases q : j = i
    · subst q
      simp [h.2.2.2 j]
    · simp [q]
  · intro k s x hx i
    have z := smootherSum (κ := Unit) (fun i => (diagPos h i).ne') (fun _ => x) (fun _ => s)
      (fun _ => 1) (fun _ => hx) (applyA S W x) (fun i => by simp [hx i]) k i
    simp only [Finset.univ_unique, Finset.sum_singleton] at z
    rw [z]
    ring
  · intro k r t
    rw [dotComm (smoother S W t k), ds, ds]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro k r hk nz
    obtain ⟨j, hj⟩ := some r nz
    have pos : ∀ j, 0 < (1 - cheb (s j) k) / (2 * s j) := by
      intro j
      have b := abs_lt.mp (chebBound hk (hs j).1 (hs j).2.le)
      exact div_pos (by linarith) (by linarith [(hs j).1])
    rw [ds]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (pos j).le (mul_self_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (pos j) (mul_self_pos.mpr hj)⟩
  · intro k x hk nz
    have en := (energy h x nz).1
    have rz : applyA S W x ≠ 0 := by
      intro z
      rw [z] at en
      simp [dot] at en
    obtain ⟨j, hj⟩ := some _ rz
    have e : dot x (applyA S W x) =
        ∑ j, 1 / (2 * s j) * (dot (w j) (applyA S W x) * dot (w j) (applyA S W x)) := by
      have c : ∀ j, dot (w j) (applyA S W x) =
          2 * s j * ∑ i, x i * (diagA S W i * w j i) := by
        intro j
        rw [applySymm h, dotComm, dot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hw]
        ring
      conv_lhs => rw [dot]
      calc
        _ = ∑ i, x i * ∑ j, dot (w j) (applyA S W x) * (diagA S W i * w j i) :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
        _ = ∑ j, dot (w j) (applyA S W x) * ∑ i, x i * (diagA S W i * w j i) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have := (hs j).1.ne'
          rw [c]
          field_simp
    rw [ds, e, Finset.mul_sum]
    have lt : ∀ j, (1 - cheb (s j) k) / (2 * s j) < 2 * (1 / (2 * s j)) := by
      intro j
      have b := abs_lt.mp (chebBound hk (hs j).1 (hs j).2.le)
      have p : 0 < 2 * s j := by linarith [(hs j).1]
      rw [mul_one_div]
      exact div_lt_div_of_pos_right (by linarith) p
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have := mul_le_mul_of_nonneg_right (lt j).le (mul_self_nonneg (dot (w j) (applyA S W x)))
      linarith
    · have := mul_lt_mul_of_pos_right (lt j) (mul_self_pos.mpr hj)
      linarith

section Enclosure

private theorem errEq (a b s : ℝ) : err a b s = a + b - s := by
  unfold err
  ring

private theorem sumBoundMono {u η : ℝ} (hu : 0 ≤ u) (n : ℕ) {M N : ℝ} (h : M ≤ N) :
    sumBound u η n M ≤ sumBound u η n N := by
  unfold sumBound
  have : 0 ≤ (n : ℝ) * u * (1 + u) ^ n := by positivity
  nlinarith

/-- One rounded addition extends the size bound and the error bound by one term. -/
private theorem oneTerm {u η : ℝ} {fl : ℝ → ℝ} (h : Rounding u η fl) (n : ℕ)
    {M s p : ℝ} (hM : 0 ≤ M) (hs : |s| ≤ (1 + u) ^ n * (M + n * η)) :
    |fl (s + p)| ≤ (1 + u) ^ (n + 1) * (M + |p| + ((n + 1 : ℕ) : ℝ) * η) ∧
      sumBound u η n M + (u * |s + p| + η) ≤ sumBound u η (n + 1) (M + |p|) := by
  obtain ⟨hu, -, hη, hf⟩ := h
  have g : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
  have p₀ := abs_nonneg p
  have n₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a : |s + p| ≤ (1 + u) ^ n * (M + |p| + n * η) := by
    have := abs_add_le s p
    nlinarith
  have q₀ : 0 ≤ M + |p| + n * η := by positivity
  have f := hf (s + p)
  have t : |fl (s + p)| ≤ |s + p| + (u * |s + p| + η) := by
    have := abs_add_le (s + p) (fl (s + p) - (s + p))
    rw [add_sub_cancel] at this
    linarith
  have G : 1 ≤ (1 + u) ^ (n + 1) := one_le_pow₀ (by linarith)
  have e : (1 + u) ^ (n + 1) = (1 + u) ^ n * (1 + u) := pow_succ _ _
  have b := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 + u)
  constructor
  · push_cast
    have : (1 + u) ^ (n + 1) * (M + |p| + (n + 1) * η) =
        (1 + u) * ((1 + u) ^ n * (M + |p| + n * η)) + (1 + u) ^ (n + 1) * η := by
      rw [e]
      ring
    rw [this]
    nlinarith
  · unfold sumBound
    push_cast
    have x : (1 + u) ^ n * (M + |p| + n * η) ≤
        (1 + u) ^ (n + 1) * (M + |p| + (n + 1) * η) := by
      apply mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_succ n)) (by linarith) q₀
        (by positivity)
    have y : (1 + u) ^ n * (M + n * η) ≤ (1 + u) ^ n * (M + |p| + n * η) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have c := mul_le_mul_of_nonneg_left a hu
    have x' := mul_le_mul_of_nonneg_left x hu
    have xy := mul_le_mul_of_nonneg_left (y.trans x) (mul_nonneg n₀ hu)
    nlinarith

/-- The running state after a list, with E the exact sum of the corrections and
G the sum of their absolute values. -/
private theorem running {u η : ℝ} {fl : ℝ → ℝ} (h : Rounding u η fl) (l : List ℝ) :
    ∃ E G : ℝ,
      l.sum = (l.foldl (compStep fl) (0, 0)).1 + E ∧
      |(l.foldl (compStep fl) (0, 0)).1| ≤
        (1 + u) ^ l.length * (absSum l + l.length * η) ∧
      0 ≤ G ∧ G ≤ sumBound u η l.length (absSum l) ∧
      |(l.foldl (compStep fl) (0, 0)).2| ≤ (1 + u) ^ l.length * (G + l.length * η) ∧
      |(l.foldl (compStep fl) (0, 0)).2 - E| ≤ sumBound u η l.length G := by
  have hη := h.2.2.1
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, 0, by simp [absSum, sumBound]⟩
  | append_singleton l p ih =>
    obtain ⟨E, G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    have M₀ : 0 ≤ absSum l := by
      unfold absSum
      refine List.sum_nonneg ?_
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg y
    have eM : absSum (l ++ [p]) = absSum l + |p| := by simp [absSum]
    have en : (l ++ [p]).length = l.length + 1 := by simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.sum_append, List.sum_singleton,
      eM, en]
    generalize l.foldl (compStep fl) (0, 0) = st at *
    obtain ⟨s, c⟩ := st
    simp only [compStep, errEq] at *
    have a := oneTerm h l.length M₀ (p := p) h₂
    have b := oneTerm h l.length h₃ (p := s + p - fl (s + p)) h₅
    have e₁ : |s + p - fl (s + p)| ≤ u * |s + p| + η := by
      rw [abs_sub_comm]
      exact h.2.2.2 _
    have e₂ := h.2.2.2 (c + (s + p - fl (s + p)))
    refine ⟨E + (s + p - fl (s + p)), G + |s + p - fl (s + p)|, by rw [h₁]; ring, a.1,
      by positivity, by linarith [a.2], b.1, ?_⟩
    have t := abs_add_le (c - E)
      (fl (c + (s + p - fl (s + p))) - (c + (s + p - fl (s + p))))
    have r : c - E + (fl (c + (s + p - fl (s + p))) - (c + (s + p - fl (s + p)))) =
        fl (c + (s + p - fl (s + p))) - (E + (s + p - fl (s + p))) := by ring
    rw [r] at t
    linarith [b.2]

private theorem compensated {u η : ℝ} {fl : ℝ → ℝ} (h : Rounding u η fl) (l : List ℝ) :
    |compSum fl l - l.sum| ≤ u * |l.sum| + (1 + u) * compBound u η l + η ∧
      |l.sum| ≤ radius u η fl l := by
  obtain ⟨E, G, h₁, -, -, h₄, -, h₆⟩ := running h l
  obtain ⟨hu, hu', hη, hf⟩ := h
  have b := h₆.trans (sumBoundMono (η := η) hu l.length h₄)
  change _ ≤ compBound u η l at b
  unfold radius compSum
  generalize l.foldl (compStep fl) (0, 0) = st at *
  obtain ⟨s, c⟩ := st
  dsimp only at *
  have d : |s + c - l.sum| ≤ compBound u η l := by
    rw [h₁]
    convert b using 2
    ring
  have f := hf (s + c)
  have x : |s + c| ≤ |l.sum| + |s + c - l.sum| := by
    have := abs_add_le l.sum (s + c - l.sum)
    rwa [add_sub_cancel] at this
  constructor
  · have t := abs_add_le (fl (s + c) - (s + c)) (s + c - l.sum)
    rw [sub_add_sub_cancel] at t
    nlinarith
  · have y : |l.sum| ≤ |s + c| + |s + c - l.sum| := by
      have := abs_sub_abs_le_abs_sub l.sum (s + c)
      rw [abs_sub_comm l.sum] at this
      linarith
    have z : |s + c| ≤ |fl (s + c)| + |fl (s + c) - (s + c)| := by
      have := abs_sub_abs_le_abs_sub (s + c) (fl (s + c))
      rw [abs_sub_comm (s + c)] at this
      linarith
    have v : |s + c| ≤ (|fl (s + c)| + η) / (1 - u) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith

private theorem inflated {u η κ τ x : ℝ} {fl : ℝ → ℝ} (h : Rounding u η fl)
    (m : Margin u η κ τ) (hx : 0 ≤ x) : x ≤ inflate fl κ τ x := by
  obtain ⟨hu, hu', hη, hf⟩ := h
  obtain ⟨m₁, m₂⟩ := m
  have v : 0 < 1 - u := by linarith
  have κ₀ : 0 < κ := by
    by_contra q
    have := mul_nonneg (sq_nonneg (1 - u)) (by linarith : 0 ≤ -κ)
    linarith
  have a : (1 - u) * x - η ≤ fl x := by
    have := neg_abs_le (fl x - x)
    have := hf x
    rw [abs_of_nonneg hx] at this
    linarith
  have τ₀ : 0 ≤ τ - κ * η := by
    by_contra q
    have := mul_pos v (by linarith : 0 < -(τ - κ * η))
    nlinarith
  have b := mul_le_mul_of_nonneg_left a κ₀.le
  have y₀ : 0 ≤ κ * fl x + τ := by
    have := mul_nonneg κ₀.le (mul_nonneg v.le hx)
    linarith
  have c : (1 - u) * (κ * fl x + τ) - η ≤ fl (κ * fl x + τ) := by
    have := neg_abs_le (fl (κ * fl x + τ) - (κ * fl x + τ))
    have := hf (κ * fl x + τ)
    rw [abs_of_nonneg y₀] at this
    linarith
  have d := mul_le_mul_of_nonneg_left b v.le
  have e := mul_le_mul_of_nonneg_right m₁ hx
  unfold inflate
  nlinarith

variable {ι : Type} [Fintype ι] {S : ι → ℝ} {W : ι → ι → ℝ}

private theorem applyNonneg (h : Sddm S W) {z : ι → ℝ} (hz : ∀ i, 0 ≤ applyA S W z i) (i : ι) :
    0 ≤ z i := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_min z
  refine le_trans ?_ (hm i)
  have a := hz m
  have b : ∑ j, W m j * (z m - z j) ≤ 0 :=
    Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (h.2.2.1 m j) (by linarith [hm j])
  unfold applyA at a
  exact nonneg_of_mul_nonneg_right (by linarith) (h.1 m)

private theorem applyLinear (c d : ℝ) (x y : ι → ℝ) (i : ι) :
    applyA S W (fun j => c * x j + d * y j) i = c * applyA S W x i + d * applyA S W y i := by
  unfold applyA
  have : ∑ j, W i j * (c * x i + d * y i - (c * x j + d * y j)) =
      c * ∑ j, W i j * (x i - x j) + d * ∑ j, W i j * (y i - y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-- A linear map on a finite real space with trivial kernel solves every system once. -/
private theorem solveOnce (f : (ι → ℝ) → ι → ℝ)
    (lin : ∀ (c d : ℝ) (x y : ι → ℝ) (i : ι),
      f (fun j => c * x j + d * y j) i = c * f x i + d * f y i)
    (ker : ∀ x, (∀ i, f x i = 0) → ∀ i, x i = 0) (b : ι → ℝ) :
    ∃ x : ι → ℝ, (∀ i, f x i = b i) ∧ ∀ y : ι → ℝ, (∀ i, f y i = b i) → y = x := by
  let F : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
    { toFun := f
      map_add' := fun x y => by
        funext i
        simpa using! lin 1 1 x y i
      map_smul' := fun c x => by
        funext i
        simpa using! lin c 0 x 0 i }
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => funext (ker x fun i => congrFun hx i)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj b
  exact ⟨x, fun i => congrFun hx i, fun y hy => inj ((funext hy).trans hx.symm)⟩

private theorem enclosed (h : Sddm S W) (b approx v ρ : ι → ℝ) (ε : ℝ)
    (h₁ : ∀ i, |b i - applyA S W approx i| ≤ ρ i) (h₂ : ∀ i, ρ i ≤ ε * applyA S W v i) :
    ∃ x : ι → ℝ, (∀ i, applyA S W x i = b i) ∧
      (∀ y : ι → ℝ, (∀ i, applyA S W y i = b i) → y = x) ∧
      ∀ i, |approx i - x i| ≤ ε * v i := by
  have ker : ∀ x : ι → ℝ, (∀ i, applyA S W x i = 0) → ∀ i, x i = 0 := by
    intro x hx i
    have a := applyNonneg h (fun i => (hx i).ge) i
    have c := applyNonneg h (z := fun j => (-1) * x j + 0 * x j)
      (fun i => by rw [applyLinear, hx]; simp) i
    linarith
  obtain ⟨x, hx, un⟩ := solveOnce (applyA S W) applyLinear ker b
  refine ⟨x, hx, un, fun i => ?_⟩
  have shift : ∀ c : ℝ, |c| = 1 → 0 ≤ ε * v i + c * (approx i - x i) := by
    intro c hc
    have q := applyNonneg h
      (z := fun j => 1 * (ε * v j + 0 * v j) + 1 * (c * approx j + (-c) * x j)) (fun i => by
        rw [applyLinear, applyLinear, applyLinear, hx]
        have a := neg_abs_le (c * (applyA S W approx i - b i))
        rw [abs_mul, hc, one_mul, abs_sub_comm] at a
        linarith [h₁ i, h₂ i]) i
    linarith
  rw [abs_le]
  constructor
  · linarith [shift 1 (by norm_num)]
  · linarith [shift (-1) (by norm_num)]

/-- Odd and idempotent, and exact away from 1 and 6 in absolute value. -/
private def skewed (x : ℝ) : ℝ :=
  if |x| = 6 then 7 / 6 * x else if |x| = 1 then 5 / 4 * x else x

private theorem skewedRounding : Rounding (1 / 4) 0 skewed := by
  refine ⟨by norm_num, by norm_num, le_rfl, fun x => ?_⟩
  unfold skewed
  split_ifs with a b
  · rw [show 7 / 6 * x - x = 1 / 6 * x by ring, abs_mul, a]
    norm_num
  · rw [show 5 / 4 * x - x = 1 / 4 * x by ring, abs_mul, b]
    norm_num
  · rw [sub_self, abs_zero]
    positivity

private theorem skewedTwice (x : ℝ) : skewed (skewed x) = skewed x := by
  by_cases a : |x| = 6
  · have e : skewed x = 7 / 6 * x := by simp [skewed, a]
    have n : |7 / 6 * x| = 7 := by rw [abs_mul, a]; norm_num
    rw [e, skewed, n]
    norm_num
  · by_cases b : |x| = 1
    · have e : skewed x = 5 / 4 * x := by simp [skewed, b]
      have n : |5 / 4 * x| = 5 / 4 := by rw [abs_mul, b]; norm_num
      rw [e, skewed, n]
      norm_num
    · have e : skewed x = x := by simp [skewed, a, b]
      rw [e, e]

end Enclosure

theorem eft_twosum_exact_and_portable_mmatrix_enclosure :
    (∀ (fl : ℝ → ℝ) (a b : ℝ),
      let s := fl (a + b)
      let b' := fl (s - a)
      fl (s - b') = s - b' → fl (b - b') = b - b' →
      fl (a - (s - b')) = a - (s - b') → fl (a + b - s) = a + b - s →
      twoSum fl a b = (s, a + b - s) ∧
        (twoSum fl a b).1 + (twoSum fl a b).2 = a + b) ∧
    (∀ (u η : ℝ) (fl : ℝ → ℝ), Rounding u η fl →
      (∀ a b : ℝ,
        fl (a + b) + err a b (fl (a + b)) = a + b ∧
        |err a b (fl (a + b))| ≤ u * |a + b| + η) ∧
      (∀ l : List ℝ,
        |compSum fl l - l.sum| ≤ u * |l.sum| + (1 + u) * compBound u η l + η ∧
        |l.sum| ≤ radius u η fl l) ∧
      (∀ κ τ x : ℝ, Margin u η κ τ → 0 ≤ x → x ≤ inflate fl κ τ x) ∧
      (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ)
          (b approx v : ι → ℝ) (ε κ τ : ℝ) (terms : ι → List ℝ),
        Sddm S W → Margin u η κ τ →
        (∀ i, (terms i).sum = b i - applyA S W approx i) →
        (∀ i, inflate fl κ τ (radius u η fl (terms i)) ≤ ε * applyA S W v i) →
        ∃ x : ι → ℝ, (∀ i, applyA S W x i = b i) ∧
          (∀ y : ι → ℝ, (∀ i, applyA S W y i = b i) → y = x) ∧
          ∀ i, |approx i - x i| ≤ ε * v i)) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ)
        (b approx ρ : ι → ℝ) (ε : ℝ),
      Sddm S W → (∀ i, |b i - applyA S W approx i| ≤ ρ i) → (∀ i, ρ i ≤ ε * S i) →
      ∃ x : ι → ℝ, (∀ i, applyA S W x i = b i) ∧
        (∀ y : ι → ℝ, (∀ i, applyA S W y i = b i) → y = x) ∧
        ∀ i, |approx i - x i| ≤ ε) ∧
    (∃ (fl : ℝ → ℝ) (a b : ℝ), Rounding (1 / 4) 0 fl ∧
      (∀ x, fl (-x) = -fl x) ∧ (∀ x, fl (fl x) = fl x) ∧
      fl 0 = 0 ∧ fl a = a ∧ fl b = b ∧
      (twoSum fl a b).1 + (twoSum fl a b).2 ≠ a + b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fl a b s b' h₁ h₂ h₃ h₄
    have e : a - (s - b') + (b - b') = a + b - s := by ring
    have t : twoSum fl a b = (s, a + b - s) := by
      change (s, fl (fl (a - fl (s - b')) + fl (b - b'))) = _
      rw [h₁, h₂, h₃, e, h₄]
    refine ⟨t, ?_⟩
    rw [t]
    ring
  · intro u η fl h
    refine ⟨?_, compensated h, fun κ τ x m hx => inflated h m hx, ?_⟩
    · intro a b
      rw [errEq]
      refine ⟨by ring, ?_⟩
      rw [abs_sub_comm]
      exact h.2.2.2 _
    · intro ι _ S W b approx v ε κ τ terms hA m ht hi
      refine enclosed hA b approx v
        (fun i => inflate fl κ τ (radius u η fl (terms i))) ε (fun i => ?_) hi
      rw [← ht i]
      have r := (compensated h (terms i)).2
      exact r.trans (inflated h m ((abs_nonneg _).trans r))
  · intro ι _ S W b approx ρ ε hA h₁ h₂
    have one : ∀ i, applyA S W (fun _ => 1) i = S i := fun i => by simp [applyA]
    obtain ⟨x, hx, un, bd⟩ := enclosed hA b approx (fun _ => 1) ρ ε h₁
      (fun i => by rw [one]; exact h₂ i)
    exact ⟨x, hx, un, fun i => by simpa using bd i⟩
  · refine ⟨skewed, 4, 2, skewedRounding, ?_, skewedTwice, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [skewed, abs_neg]
      split_ifs <;> ring
    · norm_num [skewed]
    · norm_num [skewed]
    · norm_num [skewed]
    · have e₆ : skewed 6 = 7 := by norm_num [skewed]
      have e₃ : skewed 3 = 3 := by norm_num [skewed]
      have e₄ : skewed 4 = 4 := by norm_num [skewed]
      have e₁ : skewed (-1) = -(5 / 4) := by norm_num [skewed]
      have e₀ : skewed 0 = 0 := by norm_num [skewed]
      have e₅ : skewed (-(5 / 4)) = -(5 / 4) := by norm_num [skewed, abs_of_pos]
      have t : twoSum skewed 4 2 = (7, -(5 / 4)) := by
        unfold twoSum
        norm_num [e₆, e₃, e₄, e₁, e₀, e₅]
      rw [t]
      norm_num

section Reconstruction

private theorem reconSteep {g dx zL hL zR hR : ℝ} (h : SteepSheet g dx zL hL zR hR) :
    recon zL hL (max zL zR) = hL ∧ recon zR hR (max zL zR) = 0 ∧
      hydroSource g dx zL hL zR hR = g * hL ^ 2 / (2 * dx) := by
  obtain ⟨-, -, l, r, s⟩ := h
  have m : max zL zR = zL := max_eq_left (by linarith)
  have a : recon zL hL (max zL zR) = hL := by
    rw [m, recon, max_eq_right (by linarith)]
    ring
  have b : recon zR hR (max zL zR) = 0 := by
    rw [m, recon, max_eq_left (by linarith)]
  refine ⟨a, b, ?_⟩
  rw [hydroSource, a, b]
  ring

end Reconstruction

theorem delestre_steep_slope_hydrostatic_stall_vs_tilted_drive :
    (∀ g dx zL hL zR hR : ℝ, SteepSheet g dx zL hL zR hR →
      recon zL hL (max zL zR) = hL ∧ recon zR hR (max zL zR) = 0 ∧
      hydroSource g dx zL hL zR hR = g * hL ^ 2 / (2 * dx)) ∧
    (∀ g dx zL zR h : ℝ, SteepSheet g dx zL h zR h →
      0 < hydroSource g dx zL h zR h ∧
      slopeSource g dx h (zL - zR) =
        2 * (zL - zR) / h * hydroSource g dx zL h zR h ∧
      (∀ K : ℝ, K * h < 2 * (zL - zR) →
        K * hydroSource g dx zL h zR h < slopeSource g dx h (zL - zR)) ∧
      (∀ c velH velS : ℝ, 0 < c → 0 ≤ velH → 0 ≤ velS →
        c * velH ^ 2 = hydroSource g dx zL h zR h →
        c * velS ^ 2 = slopeSource g dx h (zL - zR) →
        ∀ K : ℝ, 0 ≤ K → K ^ 2 * h ≤ 2 * (zL - zR) → K * velH ≤ velS) ∧
      tiltedSource g dx h zL h zR h = slopeSource g dx h (zL - zR)) ∧
    (∀ g dx zL zR h : ℝ, 0 < dx → 0 < h → 0 ≤ zL - zR → zL - zR ≤ h →
      hydroSource g dx zL h zR h =
        slopeSource g dx h (zL - zR) - g * (zL - zR) ^ 2 / (2 * dx)) ∧
    (∀ g dx hf zL hL zR hR : ℝ, 0 < dx → 0 < hL → 0 < hR → zL + hL = zR + hR →
      tiltedSource g dx hf zL hL zR hR = 0 ∧ hydroSource g dx zL hL zR hR = 0) ∧
    (∀ g dx hf zL zR h : ℝ, 0 < g → 0 < dx → 0 < hf → 0 < h → zR < zL →
      0 < tiltedSource g dx hf zL h zR h) := by
  refine ⟨fun g dx zL hL zR hR h => reconSteep h, ?_, ?_, ?_, ?_⟩
  · intro g dx zL zR h st
    have hy := (reconSteep st).2.2
    obtain ⟨hg, hd, hh, -, hs⟩ := st
    have pos : 0 < hydroSource g dx zL h zR h := by
      rw [hy]
      positivity
    have rat : slopeSource g dx h (zL - zR) =
        2 * (zL - zR) / h * hydroSource g dx zL h zR h := by
      rw [hy, slopeSource]
      field_simp
    refine ⟨pos, rat, ?_, ?_, ?_⟩
    · intro K hK
      rw [rat]
      exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hh).mpr hK) pos
    · intro c velH velS hc hH hS eH eS K hK hKh
      have k : K ^ 2 ≤ 2 * (zL - zR) / h := (le_div_iff₀ hh).mpr hKh
      have q : c * (K * velH) ^ 2 ≤ c * velS ^ 2 := by
        rw [eS, rat, ← eH]
        nlinarith [mul_le_mul_of_nonneg_right k (mul_nonneg hc.le (sq_nonneg velH))]
      exact (sq_le_sq₀ (mul_nonneg hK hH) hS).mp (le_of_mul_le_mul_left q hc)
    · rw [tiltedSource, slopeSource]
      ring
  · intro g dx zL zR h hd hh h₀ h₁
    have m : max zL zR = zL := max_eq_left (by linarith)
    rw [hydroSource, slopeSource, m, recon, recon, max_eq_right (by linarith),
      max_eq_right (by linarith)]
    field_simp
    ring
  · intro g dx hf zL hL zR hR hd hl hr e
    constructor
    · rw [tiltedSource, e]
      ring
    · rw [hydroSource, recon, recon, e]
      ring
  · intro g dx hf zL zR h hg hd hf₀ hh hz
    have : 0 < zL + h - (zR + h) := by linarith
    unfold tiltedSource
    positivity

section Sampling

variable {Ω : Type} [Fintype Ω]

private theorem varianceEq {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (f : Ω → ℝ) :
    variance p f = mean p (fun ω => f ω ^ 2) - mean p f ^ 2 := by
  have e : ∀ ω, p ω * (f ω - mean p f) ^ 2 =
      p ω * f ω ^ 2 - 2 * mean p f * (p ω * f ω) + mean p f ^ 2 * p ω := fun ω => by ring
  unfold variance
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  change mean p (fun ω => f ω ^ 2) - 2 * mean p f * mean p f + _ = _
  ring

private theorem unweight {p q : Ω → ℝ} (hq : ∀ ω, 0 < q ω) (f : Ω → ℝ) :
    mean q (weighted p q f) = mean p f := by
  refine Finset.sum_congr rfl fun ω => ?_
  intro _
  have := (hq ω).ne'
  unfold weighted
  field_simp

private theorem varianceGap {p q Y : Ω → ℝ} (hp : Law p) (hq : Law q) (hY : Binary Y) :
    variance p Y - variance q (weighted p q Y) = ∑ ω, p ω * (1 - p ω / q ω) * Y ω := by
  rw [varianceEq hp.2, varianceEq hq.2, unweight hq.1]
  have e : mean p (fun ω => Y ω ^ 2) - mean q (fun ω => weighted p q Y ω ^ 2) =
      ∑ ω, p ω * (1 - p ω / q ω) * Y ω := by
    unfold mean
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have := (hq.1 ω).ne'
    simp only [weighted]
    rcases hY ω with y | y
    · simp [y]
    · rw [y]
      field_simp
  linarith

private theorem mixtureLaw {p X : Ω → ℝ} (hp : Law p) (hX : Binary X) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε ≤ 1) (m : 0 < mean p X) : Law (mixture p X ε) := by
  constructor
  · intro ω
    have a := mul_pos h₀ (hp.1 ω)
    have b : 0 ≤ p ω * X ω / mean p X := by
      refine div_nonneg (mul_nonneg (hp.1 ω).le ?_) m.le
      rcases hX ω with x | x <;> simp [x]
    have c := mul_nonneg (sub_nonneg.mpr h₁) b
    unfold mixture
    linarith
  · unfold mixture
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hp.2]
    change (1 - ε) * (mean p X / mean p X) + ε * 1 = 1
    rw [div_self m.ne']
    ring

end Sampling

theorem cvis_rare_event_unbiased_and_linear_cv_collapse :
    (∀ {Ω : Type} [Fintype Ω] (p q Y X : Ω → ℝ), RareEvent p q Y X →
      mean q (weighted p q Y) = mean p Y ∧
      (∀ α : ℝ, mean q (weighted p q fun ω => Y ω - α * X ω) + α * mean p X = mean p Y) ∧
      0 ≤ variance q (weighted p q Y) ∧
      variance p Y - variance q (weighted p q Y) =
        ∑ ω, p ω * (1 - p ω / q ω) * Y ω ∧
      ((∀ ω, Y ω = 1 → p ω ≤ q ω) →
        variance q (weighted p q Y) ≤ variance p Y ∧
        ((∃ ω, Y ω = 1 ∧ p ω < q ω) → variance q (weighted p q Y) < variance p Y)) ∧
      (mean p X = mean p Y →
        (variance p Y < variance p (fun ω => Y ω - X ω) ↔
          2 * mean p (fun ω => Y ω * X ω) < mean p Y * (1 + mean p Y))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < mean p X →
        Law (mixture p X ε) ∧
        mean (mixture p X ε) (fun ω => weighted p (mixture p X ε) Y ω ^ 2) =
          mean p (fun ω => Y ω * X ω) / ((1 - ε) / mean p X + ε) +
          mean p (fun ω => Y ω * (1 - X ω)) / ε)) ∧
    (let p : Fin 4 → ℝ := ![1 / 400, 3 / 400, 3 / 400, 393 / 400]
     let q : Fin 4 → ℝ := fun _ => 1 / 4
     let Y := exceed (![3 / 2, 5 / 4, 3 / 4, 0] : Fin 4 → ℝ) 1
     let X := exceed (![5 / 4, 3 / 4, 3 / 2, 0] : Fin 4 → ℝ) 1
     RareEvent p q Y X ∧ mean p Y = 1 / 100 ∧ mean p X = 1 / 100 ∧
       variance p Y = 99 / 10000 ∧
       variance p (fun ω => Y ω - X ω) = 3 / 200 ∧
       variance p Y < variance p (fun ω => Y ω - X ω) ∧
       variance q (weighted p q Y) = 3 / 20000 ∧
       variance p Y < variance (mixture p X (1 / 2)) (weighted p (mixture p X (1 / 2)) Y)) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ p q Y X ⟨hp, hq, hY, hX⟩
    have gap := varianceGap hp hq hY
    refine ⟨unweight hq.1 Y, ?_, ?_, gap, ?_, ?_, ?_⟩
    · intro α
      rw [unweight hq.1]
      unfold mean
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq.1 ω).le (sq_nonneg _)
    · intro dom
      have nn : ∀ ω, 0 ≤ p ω * (1 - p ω / q ω) * Y ω := by
        intro ω
        rcases hY ω with y | y
        · simp [y]
        · have := (div_le_one (hq.1 ω)).mpr (dom ω y)
          rw [y, mul_one]
          exact mul_nonneg (hp.1 ω).le (by linarith)
      constructor
      · have := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => nn ω
        linarith
      · rintro ⟨ω, y, lt⟩
        have := (div_lt_one (hq.1 ω)).mpr lt
        have := Finset.sum_pos' (fun ω (_ : ω ∈ Finset.univ) => nn ω)
          ⟨ω, Finset.mem_univ ω, by
            rw [y, mul_one]
            exact mul_pos (hp.1 ω) (by linarith)⟩
        linarith
    · intro me
      have e₁ : mean p (fun ω => Y ω ^ 2) = mean p Y := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rcases hY ω with y | y <;> simp [y]
      have e₂ : mean p (fun ω => Y ω - X ω) = mean p Y - mean p X := by
        unfold mean
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      have e₃ : mean p (fun ω => (Y ω - X ω) ^ 2) =
          mean p Y + mean p X - 2 * mean p (fun ω => Y ω * X ω) := by
        unfold mean
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rcases hY ω with y | y <;> rcases hX ω with x | x <;> simp only [y, x] <;> ring
      rw [varianceEq hp.2, varianceEq hp.2, e₁, e₂, e₃, me]
      constructor <;> intro h <;> nlinarith
    · intro ε h₀ h₁ m
      refine ⟨mixtureLaw hp hX h₀ h₁ m, ?_⟩
      have c : 0 < (1 - ε) / mean p X + ε :=
        add_pos_of_nonneg_of_pos (div_nonneg (by linarith) m.le) h₀
      conv_rhs => unfold mean
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      conv_lhs => unfold mean
      refine Finset.sum_congr rfl fun ω _ => ?_
      have pn := (hp.1 ω).ne'
      have en := h₀.ne'
      have M : ∑ x, p x * X x = mean p X := rfl
      rcases hY ω with y | y
      · simp [weighted, y]
      · rcases hX ω with x | x
        · have k : mixture p X ε ω = ε * p ω := by simp [mixture, x]
          simp only [weighted, k, y, x]
          field_simp
          ring
        · have k : mixture p X ε ω = p ω * ((1 - ε) / mean p X + ε) := by
            rw [mixture, x]
            ring
          have cn := c.ne'
          simp only [weighted, k, y, x, M]
          generalize (1 - ε) / mean p X + ε = d at cn ⊢
          field_simp
          ring
  · intro p q Y X
    have eY : Y = ![1, 1, 0, 0] := by
      funext i
      fin_cases i <;> norm_num [Y, exceed]
    have eX : X = ![1, 0, 1, 0] := by
      funext i
      fin_cases i <;> norm_num [X, exceed]
    rw [eY, eX]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [p]
    · norm_num [p, Fin.sum_univ_four]
    · intro i; norm_num [q]
    · norm_num [q, Fin.sum_univ_four]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [p, mean, Fin.sum_univ_four]
    · norm_num [p, mean, Fin.sum_univ_four]
    · norm_num [p, variance, mean, Fin.sum_univ_four]
    · norm_num [p, variance, mean, Fin.sum_univ_four]
    · norm_num [p, variance, mean, Fin.sum_univ_four]
    · norm_num [p, q, variance, mean, weighted, Fin.sum_univ_four]
    · norm_num [p, variance, mean, weighted, mixture, Fin.sum_univ_four]

section Volume

variable {C : Type} [Fintype C]

private theorem exchangeLinear (k : C → C → ℝ) (c d : ℝ) (x y : C → ℝ) (i : C) :
    exchange k (fun j => c * x j + d * y j) i = c * exchange k x i + d * exchange k y i := by
  unfold exchange
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem exchangeTotal (k : C → C → ℝ) (V : C → ℝ) : ∑ i, exchange k V i = 0 := by
  unfold exchange
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => k j i * V j), sub_self]

/-- Sum the balance over the cells with negative volume. Exchanges inside that
set cancel and every exchange across its edge has the wrong sign. -/
private theorem stepNonneg {k : C → C → ℝ} (hk : ∀ i j, 0 ≤ k i j) {dt : ℝ} (hd : 0 < dt)
    {V : C → ℝ} (h : ∀ i, 0 ≤ V i + dt * exchange k V i) (i : C) : 0 ≤ V i := by
  classical
  by_contra neg
  let N := Finset.univ.filter fun j => V j < 0
  have mem : ∀ j, j ∈ N ↔ V j < 0 := fun j => by simp [N]
  have a : ∑ j ∈ N, V j < 0 :=
    Finset.sum_neg (fun j hj => (mem j).mp hj) ⟨i, (mem i).mpr (not_le.mp neg)⟩
  have inner : ∑ i ∈ N, ∑ j ∈ N, (k i j * V i - k j i * V j) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => k j i * V j), sub_self]
  have outer : ∑ i ∈ N, ∑ j ∈ Finset.univ \ N, (k i j * V i - k j i * V j) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    have vi := (mem i).mp hi
    have vj : 0 ≤ V j := by
      have := (Finset.mem_sdiff.mp hj).2
      rw [mem] at this
      exact not_lt.mp this
    have := mul_nonneg (hk j i) vj
    have := mul_nonpos_of_nonneg_of_nonpos (hk i j) vi.le
    linarith
  have total : ∑ i ∈ N, exchange k V i ≤ 0 := by
    have e : ∀ i, exchange k V i =
        ∑ j ∈ Finset.univ \ N, (k i j * V i - k j i * V j) +
          ∑ j ∈ N, (k i j * V i - k j i * V j) :=
      fun i => (Finset.sum_sdiff (Finset.subset_univ N)).symm
    simp only [e, Finset.sum_add_distrib]
    linarith
  have b : 0 ≤ ∑ i ∈ N, (V i + dt * exchange k V i) := Finset.sum_nonneg fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  have := mul_nonpos_of_nonneg_of_nonpos hd.le total
  linarith

end Volume

theorem stelling_vce_single_solve_positivity_and_conservation :
    (∀ {C : Type} [Fintype C] (k : C → C → ℝ) (dt : ℝ) (Vold qin : C → ℝ),
      VolumeData k dt Vold qin →
      ∃ V : C → ℝ, Step k dt Vold qin V ∧
        (∀ V' : C → ℝ, Step k dt Vold qin V' → V' = V) ∧
        (∑ i, V i) = ∑ i, (Vold i + dt * qin i) ∧
        ∀ i, 0 ≤ V i) ∧
    (∀ {C : Type} [Fintype C] (c : C → C → ℝ) (V : C → ℝ), (∀ i j, c i j = c j i) →
      ∀ i, exchange c V i = ∑ j, c i j * (V i - V j)) ∧
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (w : C → C → ℝ) (V : C → ℝ),
      (∀ i, 0 < S i) → (∀ i j, w i j = w j i) →
      ∀ i, exchange (fun i j => w i j / S i) V i = ∑ j, w i j * (V i / S i - V j / S j)) ∧
    (let c : Bool → Bool → ℝ := fun i j => if i = j then 0 else 1
     let Vold : Bool → ℝ := fun i => if i then 0 else 1
     let V : Bool → ℝ := fun i => if i then 2 / 5 else 3 / 5
     VolumeData c 2 Vold (fun _ => 0) ∧ Step c 2 Vold (fun _ => 0) V ∧
       explicitStep c 2 Vold (fun _ => 0) false = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ k dt Vold qin ⟨hk, hd, hV, hq⟩
    have lin : ∀ (c d : ℝ) (x y : C → ℝ) (i : C),
        (c * x i + d * y i) + dt * exchange k (fun j => c * x j + d * y j) i =
          c * (x i + dt * exchange k x i) + d * (y i + dt * exchange k y i) := by
      intro c d x y i
      rw [exchangeLinear]
      ring
    have ker : ∀ x : C → ℝ, (∀ i, x i + dt * exchange k x i = 0) → ∀ i, x i = 0 := by
      intro x hx i
      have a := stepNonneg hk hd (fun i => (hx i).ge) i
      have b := stepNonneg hk hd (V := fun j => (-1) * x j + 0 * x j)
        (fun i => by rw [lin, hx]; simp) i
      linarith
    obtain ⟨V, sol, un⟩ := solveOnce (fun V i => V i + dt * exchange k V i) lin ker
      (fun i => Vold i + dt * qin i)
    refine ⟨V, sol, un, ?_, ?_⟩
    · have e : ∑ i, (V i + dt * exchange k V i) = ∑ i, (Vold i + dt * qin i) :=
        Finset.sum_congr rfl fun i _ => sol i
      rwa [Finset.sum_add_distrib, ← Finset.mul_sum, exchangeTotal, mul_zero, add_zero] at e
    · refine stepNonneg hk hd fun i => ?_
      have e : V i + dt * exchange k V i = Vold i + dt * qin i := sol i
      rw [e]
      exact add_nonneg (hV i) (mul_nonneg hd.le (hq i))
  · intro C _ c V sym i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sym j i]
    ring
  · intro C _ S w V _ sym i
    refine Finset.sum_congr rfl fun j _ => ?_
    change w i j / S i * V i - w j i / S j * V j = _
    rw [sym j i]
    ring
  · intro c Vold V
    refine ⟨⟨?_, by norm_num, ?_, fun _ => le_rfl⟩, ?_, ?_⟩
    · intro i j; cases i <;> cases j <;> norm_num [c]
    · intro i; cases i <;> norm_num [Vold]
    · intro i; cases i <;> norm_num [exchange, c, Vold, V]
    · norm_num [explicitStep, exchange, c, Vold]

end FloodLeanChebEftDelestreBarriers
