module

public import FloodLeanFenchelZeroSolveCert.Spec.SchurCollatzSliverBound

/-!
Proof plan — `SchurCollatzSliverBound`
Strategy: if `|r| ≤ A b` componentwise and `A` is inverse-positive then `|e| ≤ b`
(`barrier_bound`). The three error certificates evaluate `A b` on `b = ρ + δ · 1_S`
(`matVec_barrier`). The truncation theorem compares row margins term by term.
Lemmas: `le_iSup_fin` (proved) · `barrier_bound` (proved) · `matVec_barrier` (proved) ·
  `two_level_bound` (proved) · `row_sum_slack_bound` (proved) · `schur_collatz_sliver_bound`
  (proved) · `schur_collatz_cluster_bound` (proved) · `rtz_entrywise_sdd_preservation` (proved)
Paired L2 probes: PENDING-L2 (see `Spec/SchurCollatzSliverBound.lean` Abstraction & Placeholder
Ledger).
first_unjustified_step: `InvPos A` is assumed, not derived, when `S` has cells with `s_j = 0`
(`sdd_zmatrix_invPos` needs `s > 0` everywhere), and exact arithmetic does not bound the rounding of
a computed residual or certificate.
-/

@[expose] public section

open Finset

namespace FloodLeanFenchelZeroSolveCert

/-! ### Shared barrier argument -/

private lemma le_iSup_fin {κ : Type*} [Finite κ] (f : κ → ℝ) (k : κ) : f k ≤ ⨆ j, f j :=
  le_ciSup (Set.finite_range f).bddAbove k

/-- Comparison principle: a barrier `b` with `|r| ≤ A b` dominates the error of `A e = r`. -/
theorem barrier_bound {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (e r b : ι → ℝ)
    (hInv : InvPos A) (hRes : ∀ i, matVec A e i = r i) (hb : ∀ i, |r i| ≤ matVec A b i) :
    ∀ i, |e i| ≤ b i := by
  intro i
  have hSub : 0 ≤ b i - e i := by
    refine hInv (fun j => b j - e j) (fun k => ?_) i
    have h : matVec A (fun j => b j - e j) k = matVec A b k - matVec A e k := by
      simp only [matVec, mul_sub, sum_sub_distrib]
    rw [h, hRes k]
    linarith [hb k, le_abs_self (r k)]
  have hAdd : 0 ≤ b i + e i := by
    refine hInv (fun j => b j + e j) (fun k => ?_) i
    have h : matVec A (fun j => b j + e j) k = matVec A b k + matVec A e k := by
      simp only [matVec, mul_add, sum_add_distrib]
    rw [h, hRes k]
    linarith [hb k, neg_abs_le (r k)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma matVec_barrier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (S : Finset ι) (ρ : ℝ) (δ : ι → ℝ) (i : ι) :
    matVec A (fun j => ρ + if j ∈ S then δ j else 0) i =
      ρ * rowSum A i + ∑ j ∈ S, A i j * δ j := by
  simp only [matVec, rowSum, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_sum]
  congr 1
  · exact sum_congr rfl fun j _ => mul_comm _ _
  · simp

/-- Two-level certificate behind items 2 and 3: any non-negative increment `δ ≤ d` on `S` whose
within-`S` action covers `|r|` gives `|e_i| ≤ ρ_wet(δ) + d`. -/
private lemma two_level_bound {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (S : Finset ι) (e r δ : ι → ℝ) (d : ℝ)
    (hInv : InvPos A) (hOff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hSlack : ∀ j ∈ S, 0 ≤ rowSum A j) (hWet : ∀ k, k ∉ S → 0 < rowSum A k)
    (hRes : ∀ i, matVec A e i = r i)
    (hδ : ∀ j ∈ S, 0 ≤ δ j) (hd : 0 ≤ d) (hδd : ∀ j ∈ S, δ j ≤ d)
    (hCover : ∀ j ∈ S, |r j| ≤ ∑ m ∈ S, A j m * δ m) :
    ∀ i, |e i| ≤ rhoWetOf A S r δ + d := by
  classical
  have hρ : 0 ≤ rhoWetOf A S r δ := by
    refine Real.iSup_nonneg fun k => div_nonneg (add_nonneg (abs_nonneg _) ?_) (hWet k k.2).le
    refine sum_nonneg fun j hj => mul_nonneg (neg_nonneg.mpr (hOff k j ?_)) (hδ j hj)
    rintro h
    exact k.2 (h ▸ hj)
  intro i
  have hBarrier : |e i| ≤ rhoWetOf A S r δ + if i ∈ S then δ i else 0 := by
    refine barrier_bound A e r (fun j => rhoWetOf A S r δ + if j ∈ S then δ j else 0)
      hInv hRes (fun k => ?_) i
    rw [matVec_barrier]
    by_cases hk : k ∈ S
    · linarith [hCover k hk, mul_nonneg hρ (hSlack k hk)]
    · have h : (|r k| + ∑ j ∈ S, -A k j * δ j) / rowSum A k ≤ rhoWetOf A S r δ := le_iSup_fin
        (fun k : {k : ι // k ∉ S} => (|r k| + ∑ j ∈ S, -A k j * δ j) / rowSum A k) ⟨k, hk⟩
      have hNeg : ∑ j ∈ S, -A k j * δ j = -∑ j ∈ S, A k j * δ j := by
        simp only [neg_mul, sum_neg_distrib]
      rw [div_le_iff₀ (hWet k hk), hNeg] at h
      linarith
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at hBarrier
    linarith [hδd i hi]
  · rw [ite_eq_right hi] at hBarrier
    linarith

/-! ### Certificates -/

/-- Row-sum slack certificate (`thm:cert`): for an inverse-positive strictly dominant Z-matrix and
`A e = r`, every error component satisfies `|e_i| ≤ max_j |r_j| / s_j`. -/
theorem row_sum_slack_bound {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (e r : ι → ℝ)
    (hInv : InvPos A) (hSdd : SddZMatrix A) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ ⨆ j, |r j| / rowSum A j := by
  refine barrier_bound A e r (fun _ => ⨆ j, |r j| / rowSum A j) hInv hRes fun k => ?_
  have h := (div_le_iff₀ (hSdd.hRowSumPos k)).mp (le_iSup_fin (fun j => |r j| / rowSum A j) k)
  rwa [matVec, ← sum_mul, mul_comm]

/-- Schur–Collatz sliver certificate (Fix 2): for an independent set `S` with positive diagonal and
non-negative row sums (`rowSum A j = 0` is allowed) and positive row sums off `S`,
`|e_i| ≤ ρ_wet + δ_max`. -/
theorem schur_collatz_sliver_bound {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (S : Finset ι) (e r : ι → ℝ)
    (hInv : InvPos A) (hOff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hIndep : ∀ j ∈ S, ∀ m ∈ S, j ≠ m → A j m = 0)
    (hDiag : ∀ j ∈ S, 0 < A j j) (hSlack : ∀ j ∈ S, 0 ≤ rowSum A j)
    (hWet : ∀ k, k ∉ S → 0 < rowSum A k) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ rhoWet A S r + deltaMax A S r := by
  have hδ : ∀ j ∈ S, 0 ≤ |r j| / A j j := fun j hj => div_nonneg (abs_nonneg _) (hDiag j hj).le
  refine two_level_bound A S e r _ _ hInv hOff hSlack hWet hRes hδ
    (Real.iSup_nonneg fun j => hδ j j.2)
    (fun j hj => le_iSup_fin (fun j : {j : ι // j ∈ S} => |r j| / A j j) ⟨j, hj⟩) fun j hj => ?_
  rw [sum_eq_single_of_mem j hj fun m hm hmj => by rw [hIndep j hj m hm hmj.symm, zero_mul],
    mul_div_cancel₀ _ (hDiag j hj).ne']

/-- Schur–Collatz cluster certificate: cells of `S` may be adjacent, provided each has positive
exterior-to-`S` margin `γ_j > 0` and non-negative row sum; then `|e_i| ≤ ρ_wet^cl + δ_max^cl`. -/
theorem schur_collatz_cluster_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (S : Finset ι) (e r : ι → ℝ)
    (hInv : InvPos A) (hOff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hMargin : ∀ j ∈ S, 0 < clusterMargin A S j) (hSlack : ∀ j ∈ S, 0 ≤ rowSum A j)
    (hWet : ∀ k, k ∉ S → 0 < rowSum A k) (hRes : ∀ i, matVec A e i = r i) :
    ∀ i, |e i| ≤ rhoWetCluster A S r + deltaMaxCluster A S r := by
  have hd : 0 ≤ deltaMaxCluster A S r :=
    Real.iSup_nonneg fun j => div_nonneg (abs_nonneg _) (hMargin j j.2).le
  refine two_level_bound A S e r _ _ hInv hOff hSlack hWet hRes (fun _ _ => hd) hd
    (fun _ _ => le_rfl) fun j hj => ?_
  have hSum : ∑ m ∈ S, A j m = clusterMargin A S j := by
    rw [clusterMargin, sum_neg_distrib, sub_neg_eq_add, add_sum_erase S (A j) hj]
  rw [← sum_mul, hSum, mul_comm]
  exact (div_le_iff₀ (hMargin j hj)).mp
    (le_iSup_fin (fun j : {j : ι // j ∈ S} => |r j| / clusterMargin A S j) ⟨j, hj⟩)

/-- Entrywise round-toward-zero truncation `0 ≤ ŵ ≤ w` of normalized off-diagonal weights keeps the
Z-matrix sign, never shrinks a row margin `1 - ∑ w`, and so keeps the operator in `SddZMatrix`. -/
theorem rtz_entrywise_sdd_preservation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w wHat : ι → ι → ℝ)
    (hNonneg : ∀ i j, i ≠ j → 0 ≤ wHat i j) (hLe : ∀ i j, i ≠ j → wHat i j ≤ w i j)
    (hMargin : ∀ i, 0 < 1 - ∑ j ∈ univ.erase i, w i j) :
    (∀ i j, i ≠ j → unitDiagMat wHat i j ≤ 0) ∧
    (∀ i, 1 - ∑ j ∈ univ.erase i, w i j ≤ 1 - ∑ j ∈ univ.erase i, wHat i j ∧
      0 < 1 - ∑ j ∈ univ.erase i, wHat i j) ∧
    SddZMatrix (unitDiagMat wHat) := by
  have hSign : ∀ i j, i ≠ j → unitDiagMat wHat i j ≤ 0 := fun i j hij => by
    rw [unitDiagMat, ite_eq_right hij]
    exact neg_nonpos.mpr (hNonneg i j hij)
  have hMono : ∀ i, 1 - ∑ j ∈ univ.erase i, w i j ≤ 1 - ∑ j ∈ univ.erase i, wHat i j := fun i =>
    sub_le_sub_left (sum_le_sum fun j hj => hLe i j (ne_of_mem_erase hj).symm) 1
  have hPos : ∀ i, 0 < 1 - ∑ j ∈ univ.erase i, wHat i j := fun i => (hMargin i).trans_le (hMono i)
  refine ⟨hSign, fun i => ⟨hMono i, hPos i⟩, hSign, fun i => ?_⟩
  have hRow : ∑ j, unitDiagMat wHat i j = 1 - ∑ j ∈ univ.erase i, wHat i j := by
    rw [← add_sum_erase univ _ (mem_univ i), unitDiagMat, ite_eq_left rfl, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm
  rw [hRow]
  exact hPos i

/-! ### Non-vacuity witnesses -/

/-- The sliver hypotheses hold with an exactly dry cell (`rowSum A 0 = 0`) coupled to a wet cell. -/
theorem schur_collatz_sliver_dry_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (S : Finset (Fin 2)),
      InvPos A ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ j ∈ S, ∀ m ∈ S, j ≠ m → A j m = 0) ∧
      (∀ j ∈ S, 0 < A j j) ∧ (∀ j ∈ S, 0 ≤ rowSum A j) ∧ (∀ k, k ∉ S → 0 < rowSum A k) ∧
      0 ∈ S ∧ rowSum A 0 = 0 ∧ A 0 1 < 0 := by
  refine ⟨!![1, -1; -1, 2], {0}, fun v hv i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hv 0
    have h1 := hv 1
    simp [matVec, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> simp <;> linarith
  all_goals norm_num [rowSum, Fin.forall_fin_two, Fin.sum_univ_two]

/-- The cluster hypotheses hold with two adjacent exactly dry cells coupled to one wet cell. -/
theorem schur_collatz_cluster_dry_witness :
    ∃ (A : Fin 3 → Fin 3 → ℝ) (S : Finset (Fin 3)),
      InvPos A ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ j ∈ S, 0 < clusterMargin A S j) ∧
      (∀ j ∈ S, 0 ≤ rowSum A j) ∧ (∀ k, k ∉ S → 0 < rowSum A k) ∧
      0 ∈ S ∧ 1 ∈ S ∧ A 0 1 < 0 ∧ rowSum A 0 = 0 ∧ rowSum A 1 = 0 := by
  have e0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  refine ⟨!![2, -1, -1; -1, 2, -1; -1, -1, 3], {0, 1}, fun v hv i => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp [matVec, Fin.sum_univ_three] at h0 h1 h2
    fin_cases i <;> simp <;> linarith
  all_goals norm_num [rowSum, clusterMargin, e0, e1, Fin.forall_fin_succ, Fin.sum_univ_three]

/-- The truncation hypotheses hold with a strictly truncated, nonzero off-diagonal weight. -/
theorem rtz_entrywise_truncation_witness :
    ∃ w wHat : Fin 2 → Fin 2 → ℝ,
      (∀ i j, i ≠ j → 0 ≤ wHat i j) ∧ (∀ i j, i ≠ j → wHat i j ≤ w i j) ∧
      (∀ i, 0 < 1 - ∑ j ∈ univ.erase i, w i j) ∧ 0 < wHat 0 1 ∧ wHat 0 1 < w 0 1 := by
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨fun _ _ => 1 / 2, fun _ _ => 1 / 4, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.forall_fin_two, e0, e1]

end FloodLeanFenchelZeroSolveCert
