module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.Common

/-!
# Proof `Common` — Shared Reusable Lemmas (Modularize, Memoize, Program)

Proof plan — `Common`
Strategy: Factor all recurring convex-energy quadratic identities, skew-symmetric double-sum
cancellations, Bernoulli / exponential / Padé bounds, and computable `Rat` checker soundness
lemmas into one compact module reused across `AlgebraicTnnmgDescent`, `MultirateFluxRegister`,
and `LStableParareal` with zero duplicated proofs.
Lemmas: `expGridStepOk` · `expGridCheck` · `graphLaplacian_symm` (proved) · `matVec_graphLaplacian` (proved) ·
  `quadForm_graphLaplacian_eq_edge_sum` (proved) · `quadForm_graphLaplacian_nonneg` (proved) ·
  `quadForm_add_symm` (proved) · `casulliEnergy_diff` (proved) · `skew_sum_zero` (proved) ·
  `bernoulli_one_add` (proved) · `bernoulli_one_sub` (proved) · `exp_neg_lower_third` (proved) ·
  `theta35_ge_exp_neg_six_fifths` (proved) · `exp_neg_six_fifths_bound` (proved) ·
  `thetaAmp_eq_one_sub` (proved) · `thetaAmp_one` (proved) · `thetaAmp_le_backwardEuler` (proved) ·
  `thetaAmp_cast_rat` (proved) · `stiffLimitAmp_cast_rat` (proved) · `pararealRho_cast_rat` (proved) ·
  `checkStiffDivergenceRat_sound` (proved) · `checkFinitePararealDivergenceRat_sound` (proved) ·
  `checkMultirateBalanceRat_sound` (proved)
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: All lemmas in this module are pure exact-arithmetic identities over `ℝ`/`ℚ`;
floating-point rounding and compiled-engine parity remain PENDING-L2.
-/

@[expose] public section

namespace FloodLeanAlgebraicTnnmgMultirate.Common

/-- Computable pure-`Nat` dyadic grid step check on `[k/16, (k+1)/16]` witnessing
`(48 - k) * 512^32 ≤ 3 * (16 + k) * (511 - k)^32`, equivalent to
`1 - a/3 ≤ (1 + a) * (1 - b/32)^32` (for `TM.6` Gander–Vandewalle bound without calculus). -/
def expGridStepOk (k : ℕ) : Bool :=
  decide ((48 - k) * 512 ^ 32 ≤ 3 * (16 + k) * (511 - k) ^ 32)

/-- Computable check across all 40 dyadic subintervals covering `[1/2, 3]`. -/
def expGridCheck : Bool :=
  (List.range 40).all (fun i => expGridStepOk (i + 8))

private lemma expGridCheck_ok : expGridCheck = true := by decide

noncomputable section

open Finset
open FloodLeanAlgebraicTnnmgMultirate.Common

/-! ### 1. Graph Laplacian & Casulli Convex Energy Identities -/

theorem graphLaplacian_symm {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → n → ℝ) (hSymm : ∀ i j, C i j = C j i) (i j : n) :
    graphLaplacian C i j = graphLaplacian C j i := by
  unfold graphLaplacian
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hSymm i j]

theorem matVec_graphLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → n → ℝ) (x : n → ℝ) (i : n) :
    matVec (graphLaplacian C) x i =
      graphLaplacian C i i * x i - ∑ j ∈ Finset.univ.erase i, C i j * x j := by
  unfold matVec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff :
      ∑ j ∈ Finset.univ.erase i, graphLaplacian C i j * x j =
        -(∑ j ∈ Finset.univ.erase i, C i j * x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    unfold graphLaplacian
    rw [ite_eq_right hij]
    ring
  rw [hoff]
  ring

theorem quadForm_graphLaplacian_eq_edge_sum {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → n → ℝ) (hSymm : ∀ i j, C i j = C j i) (x : n → ℝ) :
    quadForm (graphLaplacian C) x =
      (1 / 2) * ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i - x j) ^ 2 := by
  have h1 : quadForm (graphLaplacian C) x =
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i ^ 2 - x i * x j) := by
    unfold quadForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : x i * graphLaplacian C i i * x i =
        ∑ j ∈ Finset.univ.erase i, C i j * x i ^ 2 := by
      unfold graphLaplacian
      rw [ite_eq_left rfl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hoff : ∑ j ∈ Finset.univ.erase i, x i * graphLaplacian C i j * x j =
        ∑ j ∈ Finset.univ.erase i, -(C i j * (x i * x j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      unfold graphLaplacian
      rw [ite_eq_right hij]
      ring
    rw [hdiag, hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hswap :
      (∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i ^ 2 - x i * x j)) =
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x j ^ 2 - x i * x j) := by
    have hpad : ∀ f : n → n → ℝ,
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : n, ∑ j : n, if i = j then 0 else f i j := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))]
    rw [hpad, hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, hSymm j i]
      ring
  have hdouble :
      2 * quadForm (graphLaplacian C) x =
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i - x j) ^ 2 := by
    calc
      2 * quadForm (graphLaplacian C) x
          = quadForm (graphLaplacian C) x + quadForm (graphLaplacian C) x := by ring
      _ = (∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i ^ 2 - x i * x j)) +
            (∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x j ^ 2 - x i * x j)) := by
            rw [h1]
            exact congrArg (_ + ·) hswap
      _ = ∑ i : n, ∑ j ∈ Finset.univ.erase i, C i j * (x i - x j) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem quadForm_graphLaplacian_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (C : n → n → ℝ) (hSymm : ∀ i j, C i j = C j i) (hNonneg : ∀ i j, 0 ≤ C i j) (x : n → ℝ) :
    0 ≤ quadForm (graphLaplacian C) x := by
  rw [quadForm_graphLaplacian_eq_edge_sum C hSymm x]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (hNonneg i j) (sq_nonneg _)

theorem quadForm_add_symm {n : Type*} [Fintype n]
    (A : n → n → ℝ) (hSymm : ∀ i j, A i j = A j i) (x d : n → ℝ) :
    quadForm A (fun i => x i + d i) =
      quadForm A x + 2 * dot d (matVec A x) + quadForm A d := by
  have hcross1 : ∑ i : n, ∑ j : n, d i * A i j * x j = dot d (matVec A x) := by
    unfold dot matVec
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcross2 : ∑ i : n, ∑ j : n, x i * A i j * d j = dot d (matVec A x) := by
    rw [Finset.sum_comm]
    have hsym : ∑ j : n, ∑ i : n, x i * A i j * d j = ∑ i : n, ∑ j : n, d i * A i j * x j := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hSymm i j]
      ring
    rw [hsym, hcross1]
  unfold quadForm
  have hexp :
      ∑ i : n, ∑ j : n, (x i + d i) * A i j * (x j + d j) =
        (∑ i : n, ∑ j : n, x i * A i j * x j) +
        (∑ i : n, ∑ j : n, x i * A i j * d j) +
        (∑ i : n, ∑ j : n, d i * A i j * x j) +
        (∑ i : n, ∑ j : n, d i * A i j * d j) := by
    have hterm : ∀ i j : n,
        (x i + d i) * A i j * (x j + d j) =
          x i * A i j * x j + x i * A i j * d j + d i * A i j * x j + d i * A i j * d j :=
      fun _ _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hexp, hcross1, hcross2]
  ring

theorem casulliEnergy_diff {n : Type*} [Fintype n] [DecidableEq n]
    (Ψ : n → ℝ → ℝ) (C : n → n → ℝ) (hSymm : ∀ i j, C i j = C j i) (b η d : n → ℝ) :
    casulliEnergy Ψ C b (fun i => η i + d i) - casulliEnergy Ψ C b η =
      (∑ i : n, (Ψ i (η i + d i) - Ψ i (η i))) +
      dot d (fun i => matVec (graphLaplacian C) η i - b i) +
      (1 / 2) * quadForm (graphLaplacian C) d := by
  unfold casulliEnergy
  rw [quadForm_add_symm (graphLaplacian C) (graphLaplacian_symm C hSymm) η d]
  have hdot : dot b (fun i => η i + d i) - dot b η = dot d b := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpsi : (∑ i : n, Ψ i (η i + d i)) - ∑ i : n, Ψ i (η i) =
      ∑ i : n, (Ψ i (η i + d i) - Ψ i (η i)) := by
    rw [Finset.sum_sub_distrib]
  have hdot_sub : dot d (fun i => matVec (graphLaplacian C) η i - b i) =
      dot d (matVec (graphLaplacian C) η) - dot d b := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-! ### 2. Skew-Symmetric Flux Cancellation -/

theorem skew_sum_zero {n : Type*} (S : Finset n) (q : n → n → ℝ) (hSkew : IsSkewOn S q) :
    ∑ i ∈ S, ∑ j ∈ S, q i j = 0 := by
  have hneg : ∑ i ∈ S, ∑ j ∈ S, q i j = -(∑ i ∈ S, ∑ j ∈ S, q i j) := by
    calc
      ∑ i ∈ S, ∑ j ∈ S, q i j
          = ∑ i ∈ S, ∑ j ∈ S, -q j i :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hSkew i hi j hj
      _ = -(∑ i ∈ S, ∑ j ∈ S, q j i) := by simp only [Finset.sum_neg_distrib]
      _ = -(∑ i ∈ S, ∑ j ∈ S, q i j) := by rw [Finset.sum_comm]
  linarith

/-! ### 3. Bernoulli, Exponential, and `θ`-Method Amplification Bounds -/

theorem bernoulli_one_add (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hkx : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
    nlinarith

theorem bernoulli_one_sub (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hkx : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx0
    nlinarith

/-- Elementary Gander–Vandewalle exponential lower bound `1 - u/3 ≤ (1 + u) * e^{-u}`
for all `0 < u < 3`, proved purely from `Real.add_one_le_exp` and the computable dyadic
grid checker `expGridCheck` (`decide`). -/
theorem exp_neg_lower_third {u : ℝ} (hu0 : 0 < u) (hu3 : u < 3) :
    1 - u / 3 ≤ (1 + u) * Real.exp (-u) := by
  by_cases hhalf : u ≤ 1 / 2
  · have h1 : 1 - u / 2 ≤ Real.exp (-u / 2) := by linarith [Real.add_one_le_exp (-u / 2)]
    have hsq : (1 - u / 2) ^ 2 ≤ Real.exp (-u) := by
      have hp := pow_le_pow_left₀ (by linarith) h1 2
      have heq : (Real.exp (-u / 2)) ^ 2 = Real.exp (-u) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      linarith
    have hpoly : 1 - u / 3 ≤ (1 + u) * (1 - u / 2) ^ 2 := by
      have hfact : (1 + u) * (1 - u / 2) ^ 2 - (1 - u / 3) =
          u * ((u - 1 / 2) ^ 2 / 4 + (1 / 2 - u) / 2 + 1 / 48) := by ring
      have hpos : 0 ≤ (u - 1 / 2) ^ 2 / 4 + (1 / 2 - u) / 2 + 1 / 48 := by
        nlinarith [sq_nonneg (u - 1 / 2)]
      have hmul : 0 ≤ u * ((u - 1 / 2) ^ 2 / 4 + (1 / 2 - u) / 2 + 1 / 48) :=
        mul_nonneg (le_of_lt hu0) hpos
      linarith
    have hmul : (1 + u) * (1 - u / 2) ^ 2 ≤ (1 + u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  · have hhalf' : 1 / 2 < u := not_le.mp hhalf
    let k : ℕ := Nat.floor (16 * u)
    have hk_ge : 8 ≤ k := Nat.le_floor (by push_cast; linarith)
    have hk_lt : k < 48 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
    have hku_le : (k : ℝ) ≤ 16 * u := Nat.floor_le (by linarith)
    have hku_lt : 16 * u < (k : ℝ) + 1 := Nat.lt_floor_add_one (16 * u)
    have hstep : expGridStepOk k = true := by
      have hall := List.all_eq_true.mp expGridCheck_ok
      have hmem : k - 8 ∈ List.range 40 := List.mem_range.mpr (by omega)
      have hres := hall (k - 8) hmem
      have hk_eq : k - 8 + 8 = k := by omega
      rw [hk_eq] at hres
      exact hres
    unfold expGridStepOk at hstep
    simp only [decide_eq_true_eq] at hstep
    have hreal :
        (((48 - k) * 512 ^ 32 : ℕ) : ℝ) ≤ ((3 * (16 + k) * (511 - k) ^ 32 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hstep
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub (by omega : k ≤ 48),
      Nat.cast_sub (by omega : k ≤ 511), Nat.cast_ofNat] at hreal
    let a : ℝ := (k : ℝ) / 16
    let b : ℝ := ((k : ℝ) + 1) / 16
    have hau : a ≤ u := by dsimp only [a]; linarith
    have hub : u < b := by dsimp only [b]; linarith
    have hb3 : b ≤ 3 := by
      dsimp only [b]
      have hk47 : (k : ℝ) ≤ 47 := by exact_mod_cast (by omega : k ≤ 47)
      linarith
    have hexp_b : (1 - b / 32) ^ 32 ≤ Real.exp (-b) := by
      have h1 : 1 - b / 32 ≤ Real.exp (-b / 32) := by linarith [Real.add_one_le_exp (-b / 32)]
      have hp := pow_le_pow_left₀ (by linarith) h1 32
      have heq : (Real.exp (-b / 32)) ^ 32 = Real.exp (-b) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      linarith
    have hexp_bu : Real.exp (-b) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    have hexp_u : (1 - b / 32) ^ 32 ≤ Real.exp (-u) := le_trans hexp_b hexp_bu
    have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have h1a : 0 ≤ 1 + a := by linarith
    have hstep1 : 1 - u / 3 ≤ 1 - a / 3 := by linarith
    have hstep2 : 1 - a / 3 ≤ (1 + a) * (1 - b / 32) ^ 32 := by
      have hscale : (0 : ℝ) < 48 * (512 : ℝ) ^ 32 := by positivity
      refine le_of_mul_le_mul_left ?_ hscale
      have hL : 48 * (512 : ℝ) ^ 32 * (1 - a / 3) = (48 - (k : ℝ)) * (512 : ℝ) ^ 32 := by
        dsimp only [a]; ring
      have hR : 48 * (512 : ℝ) ^ 32 * ((1 + a) * (1 - b / 32) ^ 32) =
          3 * (16 + (k : ℝ)) * (511 - (k : ℝ)) ^ 32 := by
        dsimp only [a, b]; ring
      rw [hL, hR]
      exact hreal
    have hstep3 : (1 + a) * (1 - b / 32) ^ 32 ≤ (1 + a) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hexp_u h1a
    have hstep4 : (1 + a) * Real.exp (-u) ≤ (1 + u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos (-u)))
    linarith

/-- Elementary lower bound `e^{-(6/5) z} ≤ R_{3/5}(z)` for `0 < z ≤ 1`, proved purely from
`Real.add_one_le_exp ((3/10) * z)` raised to the 4th power. -/
theorem theta35_ge_exp_neg_six_fifths {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    Real.exp (-(6 / 5 : ℝ) * z) ≤ thetaAmp (3 / 5) z := by
  unfold thetaAmp
  have hd35 : 0 < 1 + (3 / 5 : ℝ) * z := by linarith
  have hnum35 : 0 < 1 - (1 - (3 / 5 : ℝ)) * z := by linarith
  have hpow : (1 + (3 / 10 : ℝ) * z) ^ 4 ≤ Real.exp ((6 / 5 : ℝ) * z) := by
    have h1 : 1 + (3 / 10 : ℝ) * z ≤ Real.exp ((3 / 10 : ℝ) * z) := by
      linarith [Real.add_one_le_exp ((3 / 10 : ℝ) * z)]
    have hp := pow_le_pow_left₀ (by linarith) h1 4
    have heq : (Real.exp ((3 / 10 : ℝ) * z)) ^ 4 = Real.exp ((6 / 5 : ℝ) * z) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linarith
  have hpoly : 1 + (3 / 5 : ℝ) * z ≤
      (1 - (1 - (3 / 5 : ℝ)) * z) * (1 + (3 / 10 : ℝ) * z) ^ 4 := by
    have hfact :
        (1 - (1 - (3 / 5 : ℝ)) * z) * (1 + (3 / 10 : ℝ) * z) ^ 4 - (1 + (3 / 5 : ℝ) * z) =
          z * (1 / 5 + 3 / 50 * z - 27 / 250 * z ^ 2 - 351 / 10000 * z ^ 3 - 81 / 25000 * z ^ 4) := by
      ring
    have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hz0) hz1
    have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hz0) hz1
    have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hz0) hz1
    have hinner : 0 ≤ 1 / 5 + 3 / 50 * z - 27 / 250 * z ^ 2 - 351 / 10000 * z ^ 3 -
        81 / 25000 * z ^ 4 := by linarith
    have hprod := mul_nonneg (le_of_lt hz0) hinner
    linarith
  have hexp_mul : 1 + (3 / 5 : ℝ) * z ≤
      (1 - (1 - (3 / 5 : ℝ)) * z) * Real.exp ((6 / 5 : ℝ) * z) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hpow (le_of_lt hnum35))
  have hneg : -(6 / 5 : ℝ) * z = -((6 / 5 : ℝ) * z) := by ring
  rw [hneg, Real.exp_neg, le_div_iff₀ hd35]
  have hexp_pos : 0 < Real.exp ((6 / 5 : ℝ) * z) := Real.exp_pos _
  refine le_of_mul_le_mul_right ?_ hexp_pos
  calc
    (Real.exp ((6 / 5 : ℝ) * z))⁻¹ * (1 + (3 / 5 : ℝ) * z) * Real.exp ((6 / 5 : ℝ) * z) =
        1 + (3 / 5 : ℝ) * z := by field_simp [ne_of_gt hexp_pos]
    _ ≤ (1 - (1 - (3 / 5 : ℝ)) * z) * Real.exp ((6 / 5 : ℝ) * z) := hexp_mul

/-- Elementary sum-of-squares bound for `0 < u ≤ 2`:
`(1 + u)⁻¹ - e^{-(6/5) u} ≤ 1/2` and `((1 + u)⁻¹ - e^{-(6/5) u}) / (u / (1 + u)) ≤ 8/15`. -/
theorem exp_neg_six_fifths_bound {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    (1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u) ≤ 1 / 2 ∧
    ((1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u)) / (u / (1 + u)) ≤ 8 / 15 := by
  have h1u : 0 < 1 + u := by linarith
  have hden_pos : 0 < u / (1 + u) := div_pos hu0 h1u
  have hpow : (1 - (3 / 10 : ℝ) * u) ^ 4 ≤ Real.exp (-(6 / 5 : ℝ) * u) := by
    have h1 : 1 - (3 / 10 : ℝ) * u ≤ Real.exp (-(3 / 10 : ℝ) * u) := by
      linarith [Real.add_one_le_exp (-(3 / 10 : ℝ) * u)]
    have hp := pow_le_pow_left₀ (by linarith) h1 4
    have heq : (Real.exp (-(3 / 10 : ℝ) * u)) ^ 4 = Real.exp (-(6 / 5 : ℝ) * u) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linarith
  have hsos : 1 - (8 / 15 : ℝ) * u ≤ (1 + u) * (1 - (3 / 10 : ℝ) * u) ^ 4 := by
    let s : ℝ := u - 1
    have hfact :
        30000 * ((1 + u) * (1 - (3 / 10 : ℝ) * u) ^ 4 - (1 - (8 / 15 : ℝ) * u)) =
          u * (243 * (s ^ 2 - 25 / 6 * s + 1) ^ 2 +
               720 * (s + 7 / 80) ^ 2 +
               (9 / 4 : ℝ) * s ^ 2 + 12599 / 80) := by
      dsimp only [s]; ring
    have hinner : 0 ≤ 243 * (s ^ 2 - 25 / 6 * s + 1) ^ 2 +
        720 * (s + 7 / 80) ^ 2 + (9 / 4 : ℝ) * s ^ 2 + 12599 / 80 := by
      positivity
    have hprod := mul_nonneg (le_of_lt hu0) hinner
    linarith
  have hmain : 1 - (8 / 15 : ℝ) * u ≤ (1 + u) * Real.exp (-(6 / 5 : ℝ) * u) :=
    le_trans hsos (mul_le_mul_of_nonneg_left hpow (le_of_lt h1u))
  have hdiv : ((1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u)) / (u / (1 + u)) ≤ 8 / 15 := by
    rw [div_le_iff₀ hden_pos]
    have hmul : (1 + u) * ((1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u)) ≤
        (1 + u) * ((8 / 15 : ℝ) * (u / (1 + u))) := by
      have hL : (1 + u) * ((1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u)) =
          1 - (1 + u) * Real.exp (-(6 / 5 : ℝ) * u) := by
        field_simp [ne_of_gt h1u]
      have hR : (1 + u) * ((8 / 15 : ℝ) * (u / (1 + u))) = (8 / 15 : ℝ) * u := by
        field_simp [ne_of_gt h1u]
      rw [hL, hR]
      linarith
    exact le_of_mul_le_mul_left hmul h1u
  refine ⟨?_, hdiv⟩
  have hbound := (div_le_iff₀ hden_pos).mp hdiv
  have hfrac : u / (1 + u) ≤ 2 / 3 := by
    rw [div_le_iff₀ h1u]; linarith
  linarith

theorem thetaAmp_eq_one_sub {θ z : ℝ} (hden : 1 + θ * z ≠ 0) :
    thetaAmp θ z = 1 - z / (1 + θ * z) := by
  unfold thetaAmp
  field_simp [hden]
  ring

theorem thetaAmp_one (z : ℝ) : thetaAmp 1 z = (1 + z)⁻¹ := by
  unfold thetaAmp
  simp

theorem thetaAmp_le_backwardEuler {θ z : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hz : 0 ≤ z) :
    thetaAmp θ z ≤ thetaAmp 1 z := by
  have hd1 : 0 < 1 + θ * z := by nlinarith
  have hd2 : 0 < 1 + z := by linarith
  rw [thetaAmp_one]
  unfold thetaAmp
  rw [div_le_iff₀ hd1, inv_mul_eq_div, le_div_iff₀ hd2]
  nlinarith [sq_nonneg z]

/-! ### 4. Computable `Rat` Checker Soundness (Prove Once, Discharge via `decide`) -/

theorem thetaAmp_cast_rat (θ z : ℚ) :
    (thetaAmpRat θ z : ℝ) = thetaAmp (θ : ℝ) (z : ℝ) := by
  unfold thetaAmpRat thetaAmp
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_one]

theorem stiffLimitAmp_cast_rat (θ : ℚ) (m : ℕ) :
    (stiffLimitAmpRat θ m : ℝ) = stiffLimitAmp (θ : ℝ) m := by
  unfold stiffLimitAmpRat stiffLimitAmp
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_one]

theorem pararealRho_cast_rat (θF θG : ℚ) (m : ℕ) (z : ℚ) :
    (pararealRhoRat θF θG m z : ℝ) = pararealRho (θF : ℝ) (θG : ℝ) m (z : ℝ) := by
  unfold pararealRhoRat pararealRho
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_abs, Rat.cast_pow, Rat.cast_one,
    thetaAmp_cast_rat, Rat.cast_mul, Rat.cast_natCast]

theorem checkStiffDivergenceRat_sound {θ : ℚ} {m : ℕ}
    (h : checkStiffDivergenceRat θ m = true) :
    (1 / 2 : ℝ) < (θ : ℝ) ∧ (θ : ℝ) < 1 ∧ 1 < stiffLimitAmp (θ : ℝ) m := by
  unfold checkStiffDivergenceRat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ((1 / 2 : ℚ) : ℝ) < (θ : ℝ) := Rat.cast_lt.mpr h.1.1
    push_cast at h1
    exact h1
  · have h2 : (θ : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr h.1.2
    push_cast at h2
    exact h2
  · rw [← stiffLimitAmp_cast_rat]
    have h3 : ((1 : ℚ) : ℝ) < (stiffLimitAmpRat θ m : ℝ) := Rat.cast_lt.mpr h.2
    push_cast at h3
    exact h3

theorem checkFinitePararealDivergenceRat_sound {θ : ℚ} {m : ℕ} {z : ℚ}
    (h : checkFinitePararealDivergenceRat θ m z = true) :
    (0 : ℝ) < (θ : ℝ) ∧ (0 : ℝ) < (z : ℝ) ∧
    |thetaAmp (θ : ℝ) ((m : ℝ) * (z : ℝ))| < 1 ∧
    1 < pararealRho (θ : ℝ) (θ : ℝ) m (z : ℝ) := by
  unfold checkFinitePararealDivergenceRat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ((0 : ℚ) : ℝ) < (θ : ℝ) := Rat.cast_lt.mpr h.1.1.1
    push_cast at h1; exact h1
  · have h2 : ((0 : ℚ) : ℝ) < (z : ℝ) := Rat.cast_lt.mpr h.1.1.2
    push_cast at h2; exact h2
  · have h3 : ((|thetaAmpRat θ ((m : ℚ) * z)| : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr h.1.2
    simp only [Rat.cast_abs, thetaAmp_cast_rat, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] at h3
    exact h3
  · rw [← pararealRho_cast_rat]
    have h4 : ((1 : ℚ) : ℝ) < (pararealRhoRat θ θ m z : ℝ) := Rat.cast_lt.mpr h.2
    push_cast at h4; exact h4

theorem checkMultirateBalanceRat_sound {m : ℕ} {dt vInitF vInitC srcC : ℚ}
    {srcF qIf : List ℚ} (h : checkMultirateBalanceRat m dt vInitF vInitC srcC srcF qIf = true) :
    multirateBalanceDefectRat m dt vInitF vInitC srcC srcF qIf = 0 := by
  unfold checkMultirateBalanceRat at h
  simpa [decide_eq_true_eq] using h

end

end FloodLeanAlgebraicTnnmgMultirate.Common
