module

public import FloodLeanCompensatedBlrCholesky.Proof.Common

/-!
Proof plan — `Proof/MMatrixTileDrop` (`BL.1`, `BL.2`)
Strategy:
- `BL.1` (`meijerink_tile_drop_m_matrix`): Maintain the joint inductive invariant on trailing
  indices `i, j ≥ t` for `A_t = exactCholState A t` and `B_t = incompleteCholState A P t`:
  (1) both symmetric on `≥ t`, (2) both non-positive off-diagonal on `≥ t`,
  (3) entrywise `A_t i j ≤ B_t i j` on `≥ t`, and (4) strict trailing row dominance
  `0 < ∑_{j ≥ t} A_t i j`. Each Schur step preserves strict row dominance (margin increases by
  `-(A_t i t / A_t t t) * margin_t ≥ 0`) and preserves `A_{t+1} ≤ B_{t+1}` because
  `0 ≤ B_t i t * B_t t j / B_t t t ≤ A_t i t * A_t t j / A_t t t`, while `applyDrop P` only
  replaces non-positive off-diagonals by `0`, preserving all four invariants.
- `BL.2` (`storage_scaled_ic_spectral_bound`): Apply weighted AM–GM
  `2 |x_i| |x_j| / √(d_i d_j) ≤ x_i² / d_j`? More directly:
  `|E_ij x_i x_j| = (|E_ij| / √(d_i d_j)) * (√d_i |x_i|) * (√d_j |x_j|)
   ≤ (|E_ij| / √(d_i d_j)) * (d_i x_i² + d_j x_j²) / 2`,
  sum over `i ≠ j` using `E.IsSymm` and `E i i = 0`, and apply `rayleigh_spread_of_sandwich`.
Lemmas: `CholInvariant`, `cholInvariant_zero`, `cholInvariant_step`, `cholInvariant_all`,
  `meijerink_tile_drop_m_matrix`, `storage_scaled_ic_energy_bound`,
  `storage_scaled_ic_spectral_bound` (all proved).
first_unjustified_step: Whether compiled supernodal tile-drop Cholesky obeys exact pivot ordering
without FP64 rounding or subnormal underflow on stiff watersheds (abstract-input items in
`Spec/Common.lean`, `PENDING-L2`).
-/

@[expose] public section

open Finset

namespace FloodLeanCompensatedBlrCholesky

noncomputable section

/-! ### `BL.1` — Meijerink–van der Vorst Breakdown-Free Arbitrary Tile-Drop in M-Matrix Cholesky -/

/-- Trailing active index set `{j : Fin n | t ≤ j.val}`. -/
private def tailSet (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => t ≤ j.val)

/-- Joint Meijerink–van der Vorst invariant after `t` elimination steps on trailing submatrices
`A_t = exactCholState A t` and `B_t = incompleteCholState A P t`. -/
private structure CholInvariant {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Prop where
  symM : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → M i j = M j i
  symN : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → N i j = N j i
  offM : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → i ≠ j → M i j ≤ 0
  offN : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → i ≠ j → N i j ≤ 0
  leMN : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → M i j ≤ N i j
  domM : ∀ i : Fin n, t ≤ i.val → 0 < ∑ j ∈ tailSet n t, M i j

private lemma diag_ge_tail_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {t : ℕ}
    (hoff : ∀ i j : Fin n, t ≤ i.val → t ≤ j.val → i ≠ j → M i j ≤ 0)
    {i : Fin n} (hi : t ≤ i.val) :
    ∑ j ∈ tailSet n t, M i j ≤ M i i := by
  have hi_mem : i ∈ tailSet n t := by simp [tailSet, hi]
  rw [← Finset.add_sum_erase _ _ hi_mem]
  have hrest : ∑ j ∈ (tailSet n t).erase i, M i j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => ?_
    have hj' := Finset.mem_erase.mp hj
    have hj_tail : t ≤ j.val := by simpa [tailSet] using hj'.2
    exact hoff i j hi hj_tail (Ne.symm hj'.1)
  linarith

private lemma applyDrop_preserves_inv {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (P : Fin n → Fin n → Bool) {t : ℕ} (h : CholInvariant M N t) :
    CholInvariant M (applyDrop P N) t := by
  refine ⟨h.symM, ?_, h.offM, ?_, ?_, h.domM⟩
  · intro i j hi hj
    simp only [applyDrop, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, Bool.and_comm]
      split_ifs
      · exact h.symN i j hi hj
      · rfl
  · intro i j hi hj hij
    simp only [applyDrop, Matrix.of_apply, hij, ↓reduceIte]
    split_ifs
    · exact h.offN i j hi hj hij
    · exact le_rfl
  · intro i j hi hj
    simp only [applyDrop, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact h.leMN i i hi hj
    · simp only [hij, ↓reduceIte]
      split_ifs
      · exact h.leMN i j hi hj
      · exact h.offM i j hi hj hij

private lemma cholInvariant_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Fin n → Bool) (hM : IsSddMMatrix A) :
    CholInvariant (exactCholState A 0) (incompleteCholState A P 0) 0 := by
  have hbase : CholInvariant A A 0 := by
    refine ⟨fun i j _ _ => hM.1.apply j i, fun i j _ _ => hM.1.apply j i,
      fun i j _ _ hij => hM.2.1 i j hij, fun i j _ _ hij => hM.2.1 i j hij,
      fun _ _ _ _ => le_rfl, fun i _ => ?_⟩
    have hset : tailSet n 0 = Finset.univ := by
      ext j; simp [tailSet]
    rw [hset]
    exact hM.2.2 i
  simpa [exactCholState, incompleteCholState] using applyDrop_preserves_inv P hbase

private lemma schurElimStep_preserves_inv {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    {t : ℕ} (ht : t < n) (h : CholInvariant M N t) :
    CholInvariant (schurElimStep ⟨t, ht⟩ M) (schurElimStep ⟨t, ht⟩ N) (t + 1) := by
  let k : Fin n := ⟨t, ht⟩
  have hk_val : k.val = t := rfl
  have hk_ge : t ≤ k.val := le_rfl
  have hMkk_pos : 0 < M k k :=
    lt_of_lt_of_le (h.domM k hk_ge) (diag_ge_tail_sum h.offM hk_ge)
  have hMkk_le : M k k ≤ N k k := h.leMN k k hk_ge hk_ge
  have hNkk_pos : 0 < N k k := lt_of_lt_of_le hMkk_pos hMkk_le
  have hstepM : ∀ i j : Fin n, t + 1 ≤ i.val → t + 1 ≤ j.val →
      schurElimStep k M i j = M i j - M i k * M k j / M k k := by
    intro i j hi hj
    simp only [schurElimStep, Matrix.of_apply]
    have hnot : ¬ (i.val ≤ k.val ∨ j.val ≤ k.val) := by omega
    rw [ite_eq_right_iff]
    intro hc; exact (hnot hc).elim
  have hstepN : ∀ i j : Fin n, t + 1 ≤ i.val → t + 1 ≤ j.val →
      schurElimStep k N i j = N i j - N i k * N k j / N k k := by
    intro i j hi hj
    simp only [schurElimStep, Matrix.of_apply]
    have hnot : ¬ (i.val ≤ k.val ∨ j.val ≤ k.val) := by omega
    rw [ite_eq_right_iff]
    intro hc; exact (hnot hc).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- symM
    intro i j hi hj
    rw [hstepM i j hi hj, hstepM j i hj hi]
    have hi' : t ≤ i.val := by omega
    have hj' : t ≤ j.val := by omega
    rw [h.symM i j hi' hj', h.symM i k hi' hk_ge, h.symM k j hk_ge hj']
    ring
  · -- symN
    intro i j hi hj
    rw [hstepN i j hi hj, hstepN j i hj hi]
    have hi' : t ≤ i.val := by omega
    have hj' : t ≤ j.val := by omega
    rw [h.symN i j hi' hj', h.symN i k hi' hk_ge, h.symN k j hk_ge hj']
    ring
  · -- offM
    intro i j hi hj hij
    rw [hstepM i j hi hj]
    have hi' : t ≤ i.val := by omega
    have hj' : t ≤ j.val := by omega
    have hik : i ≠ k := fun heq => by subst heq; omega
    have hkj : k ≠ j := fun heq => by subst heq; omega
    have hMik : M i k ≤ 0 := h.offM i k hi' hk_ge hik
    have hMkj : M k j ≤ 0 := h.offM k j hk_ge hj' hkj
    have hMij : M i j ≤ 0 := h.offM i j hi' hj' hij
    have hprod : 0 ≤ M i k * M k j := mul_nonneg_of_nonpos_of_nonpos hMik hMkj
    have hdiv : 0 ≤ M i k * M k j / M k k := div_nonneg hprod hMkk_pos.le
    linarith
  · -- offN
    intro i j hi hj hij
    rw [hstepN i j hi hj]
    have hi' : t ≤ i.val := by omega
    have hj' : t ≤ j.val := by omega
    have hik : i ≠ k := fun heq => by subst heq; omega
    have hkj : k ≠ j := fun heq => by subst heq; omega
    have hNik : N i k ≤ 0 := h.offN i k hi' hk_ge hik
    have hNkj : N k j ≤ 0 := h.offN k j hk_ge hj' hkj
    have hNij : N i j ≤ 0 := h.offN i j hi' hj' hij
    have hprod : 0 ≤ N i k * N k j := mul_nonneg_of_nonpos_of_nonpos hNik hNkj
    have hdiv : 0 ≤ N i k * N k j / N k k := div_nonneg hprod hNkk_pos.le
    linarith
  · -- leMN
    intro i j hi hj
    rw [hstepM i j hi hj, hstepN i j hi hj]
    have hi' : t ≤ i.val := by omega
    have hj' : t ≤ j.val := by omega
    have hik : i ≠ k := fun heq => by subst heq; omega
    have hkj : k ≠ j := fun heq => by subst heq; omega
    have hMik : M i k ≤ 0 := h.offM i k hi' hk_ge hik
    have hMkj : M k j ≤ 0 := h.offM k j hk_ge hj' hkj
    have hNik : N i k ≤ 0 := h.offN i k hi' hk_ge hik
    have hNkj : N k j ≤ 0 := h.offN k j hk_ge hj' hkj
    have hle1 : 0 ≤ -N i k := neg_nonneg.mpr hNik
    have hle2 : 0 ≤ -N k j := neg_nonneg.mpr hNkj
    have hle3 : -N i k ≤ -M i k := neg_le_neg (h.leMN i k hi' hk_ge)
    have hle4 : -N k j ≤ -M k j := neg_le_neg (h.leMN k j hk_ge hj')
    have hprod_le : N i k * N k j ≤ M i k * M k j := by
      have hmul := mul_le_mul hle3 hle4 hle2 (neg_nonneg.mpr hMik)
      linarith
    have hprodN_nn : 0 ≤ N i k * N k j := mul_nonneg_of_nonpos_of_nonpos hNik hNkj
    have hdiv_le : N i k * N k j / N k k ≤ M i k * M k j / M k k := by
      calc
        N i k * N k j / N k k ≤ N i k * N k j / M k k :=
          div_le_div_of_nonneg_left hprodN_nn hMkk_pos hMkk_le
        _ ≤ M i k * M k j / M k k :=
          div_le_div_of_nonneg_right hprod_le hMkk_pos.le
    have hMNij : M i j ≤ N i j := h.leMN i j hi' hj'
    linarith
  · -- domM (strict row margin is non-decreasing!)
    intro i hi
    have hi' : t ≤ i.val := by omega
    have hik : i ≠ k := fun heq => by subst heq; omega
    have hMik : M i k ≤ 0 := h.offM i k hi' hk_ge hik
    have hsplit : tailSet n (t + 1) = (tailSet n t).erase k := by
      ext j
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hj; exact ⟨fun heq => by subst heq; omega, by omega⟩
      · rintro ⟨hjk, hj⟩
        have hne : j.val ≠ t := fun hval => hjk (Fin.ext hval)
        omega
    have hk_mem : k ∈ tailSet n t := by simp [tailSet, k]
    have hsum_eq :
        ∑ j ∈ tailSet n (t + 1), schurElimStep k M i j =
        (∑ j ∈ tailSet n t, M i j) - (M i k / M k k) * (∑ j ∈ tailSet n t, M k j) := by
      have hrew : ∑ j ∈ tailSet n (t + 1), schurElimStep k M i j =
          ∑ j ∈ (tailSet n t).erase k, (M i j - M i k * M k j / M k k) := by
        rw [hsplit]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : t + 1 ≤ j.val := by
          rw [← hsplit] at hj
          simpa [tailSet] using hj
        exact hstepM i j hi hj'
      rw [hrew, Finset.sum_sub_distrib]
      have hfactor :
          (∑ j ∈ (tailSet n t).erase k, M i k * M k j / M k k) =
          (M i k / M k k) * (∑ j ∈ (tailSet n t).erase k, M k j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hfactor]
      have hSi : ∑ j ∈ tailSet n t, M i j = M i k + ∑ j ∈ (tailSet n t).erase k, M i j :=
        (Finset.add_sum_erase _ _ hk_mem).symm
      have hSk : ∑ j ∈ tailSet n t, M k j = M k k + ∑ j ∈ (tailSet n t).erase k, M k j :=
        (Finset.add_sum_erase _ _ hk_mem).symm
      rw [hSi, hSk]
      field_simp [hMkk_pos.ne']
      ring
    rw [hsum_eq]
    have hdom_i : 0 < ∑ j ∈ tailSet n t, M i j := h.domM i hi'
    have hdom_k : 0 < ∑ j ∈ tailSet n t, M k j := h.domM k hk_ge
    have hnonneg : 0 ≤ -(M i k / M k k) * (∑ j ∈ tailSet n t, M k j) :=
      mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hMik hMkk_pos.le)) hdom_k.le
    linarith

private lemma cholInvariant_all {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → Fin n → Bool) (hM : IsSddMMatrix A) :
    ∀ t : ℕ, t ≤ n → CholInvariant (exactCholState A t) (incompleteCholState A P t) t := by
  intro t
  induction t with
  | zero =>
    intro _
    exact cholInvariant_zero A P hM
  | succ t ih =>
    intro htn
    have ht : t < n := by omega
    have hprev := ih (by omega)
    have hstep := schurElimStep_preserves_inv ht hprev
    have hdrop := applyDrop_preserves_inv P hstep
    simpa [exactCholState, incompleteCholState, ht] using hdrop

/-- `BL.1`: Meijerink–van der Vorst breakdown-free arbitrary tile-drop in M-matrix Cholesky. -/
theorem meijerink_tile_drop_m_matrix
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → Fin n → Bool)
    (hM : SddMMatrixValid A) :
    ∀ k : Fin n,
      0 < exactCholPivot A k ∧
      0 < incompleteCholPivot A P k ∧
      exactCholPivot A k ≤ incompleteCholPivot A P k := by
  intro k
  have hinv := cholInvariant_all A P hM k.val k.isLt.le
  have hex_pos : 0 < exactCholPivot A k :=
    lt_of_lt_of_le (hinv.domM k le_rfl) (diag_ge_tail_sum hinv.offM le_rfl)
  have hle : exactCholPivot A k ≤ incompleteCholPivot A P k :=
    hinv.leMN k k le_rfl le_rfl
  exact ⟨hex_pos, lt_of_lt_of_le hex_pos hle, hle⟩

/-! ### `BL.2` — Storage-Scaled `κ(T)`-Independent Spectral Bound for Tile-Drop `IC(τ)` -/

lemma storage_scaled_ic_energy_bound
    {n : ℕ} (d : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (hd : ∀ i : Fin n, 0 < d i)
    (hEsym : E.IsSymm)
    (hEdiag : ∀ i : Fin n, E i i = 0)
    (hRow : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| / Real.sqrt (d i * d j) ≤ δ)
    (x : Fin n → ℝ) :
    |quadForm E x| ≤ δ * ∑ i : Fin n, d i * (x i) ^ 2 := by
  have h1 : |quadForm E x| ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * |x i| * |x j| := by
    unfold quadForm
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hEdiag, mul_zero, zero_mul, abs_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul]
    linarith
  have h2 : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      |E i j| * |x i| * |x j| ≤
        (|E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2 + d j * (x j) ^ 2) / 2 := by
    intro i j _
    have hdi : 0 < d i := hd i
    have hdj : 0 < d j := hd j
    have hsqrt_pos : 0 < Real.sqrt (d i * d j) := Real.sqrt_pos.mpr (mul_pos hdi hdj)
    have ham : 2 * (Real.sqrt (d i) * |x i|) * (Real.sqrt (d j) * |x j|) ≤
        d i * (x i) ^ 2 + d j * (x j) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (d i) * |x i| - Real.sqrt (d j) * |x j|) ^ 2 := sq_nonneg _
      have hsi : (Real.sqrt (d i)) ^ 2 = d i := Real.sq_sqrt hdi.le
      have hsj : (Real.sqrt (d j)) ^ 2 = d j := Real.sq_sqrt hdj.le
      have hxi : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
      have hxj : |x j| ^ 2 = (x j) ^ 2 := sq_abs _
      nlinarith
    have hprod : Real.sqrt (d i) * Real.sqrt (d j) = Real.sqrt (d i * d j) :=
      (Real.sqrt_mul hdi.le (d j)).symm
    have hmul := mul_le_mul_of_nonneg_left ham
        (div_nonneg (abs_nonneg (E i j)) hsqrt_pos.le)
    have hLHS :
        (|E i j| / Real.sqrt (d i * d j)) *
          (2 * (Real.sqrt (d i) * |x i|) * (Real.sqrt (d j) * |x j|)) =
        2 * (|E i j| * |x i| * |x j|) := by
      calc
        (|E i j| / Real.sqrt (d i * d j)) *
            (2 * (Real.sqrt (d i) * |x i|) * (Real.sqrt (d j) * |x j|))
            = (|E i j| / Real.sqrt (d i * d j)) *
                (2 * (Real.sqrt (d i) * Real.sqrt (d j)) * |x i| * |x j|) := by ring
        _ = (|E i j| / Real.sqrt (d i * d j)) *
                (2 * Real.sqrt (d i * d j) * |x i| * |x j|) := by rw [hprod]
        _ = 2 * (|E i j| * |x i| * |x j|) := by field_simp [hsqrt_pos.ne']
    linarith
  have hsum_le :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * |x i| * |x j| ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((|E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2) / 2 +
         (|E i j| / Real.sqrt (d i * d j)) * (d j * (x j) ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have := h2 i j hj
    linarith
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (|E i j| / Real.sqrt (d i * d j)) * (d j * (x j) ^ 2) / 2) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (|E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2) / 2) := by
    have hrw1 : ∀ f : Fin n → Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrw1, hrw1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      have hsym : E j i = E i j := hEsym.apply i j
      rw [hsym, mul_comm (d j) (d i)]
  have hcomb :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((|E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2) / 2 +
         (|E i j| / Real.sqrt (d i * d j)) * (d j * (x j) ^ 2) / 2)) =
      ∑ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, |E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc
    |quadForm E x|
        ≤ ∑ i : Fin n,
            (∑ j ∈ Finset.univ.erase i, |E i j| / Real.sqrt (d i * d j)) * (d i * (x i) ^ 2) := by
          exact h1.trans (hsum_le.trans_eq hcomb)
    _ ≤ ∑ i : Fin n, δ * (d i * (x i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hRow i) (mul_nonneg (hd i).le (sq_nonneg _))
    _ = δ * ∑ i : Fin n, d i * (x i) ^ 2 := by rw [Finset.mul_sum]

/-- `BL.2`: Storage-scaled `κ(T)`-independent spectral bound for tile-drop `IC(τ)`. -/
theorem storage_scaled_ic_spectral_bound
    {n : ℕ} (d : Fin n → ℝ) (T E : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (h : StorageScaledIcValid d T E δ) :
    IsSymPosDef (diagMat d + T) ∧
    IsSymPosDef (diagMat d + T + E) ∧
    (∀ x : Fin n → ℝ,
      (1 - δ) * quadForm (diagMat d + T) x ≤ quadForm (diagMat d + T + E) x ∧
      quadForm (diagMat d + T + E) x ≤ (1 + δ) * quadForm (diagMat d + T) x) ∧
    (∀ x y : Fin n → ℝ, (∃ i, x i ≠ 0) → (∃ i, y i ≠ 0) →
      rayleighQuot (diagMat d + T + E) (diagMat d + T) x /
        rayleighQuot (diagMat d + T + E) (diagMat d + T) y ≤ (1 + δ) / (1 - δ)) := by
  obtain ⟨hd, hT, hEsym, hEdiag, hδ0, hδ1, hRow⟩ := h
  have hPD_A : IsSymPosDef (diagMat d + T) := quadForm_pos_of_pos_diag_spsd d T hd hT
  have hsand : ∀ x : Fin n → ℝ,
      (1 - δ) * quadForm (diagMat d + T) x ≤ quadForm (diagMat d + T + E) x ∧
      quadForm (diagMat d + T + E) x ≤ (1 + δ) * quadForm (diagMat d + T) x := by
    intro x
    have hE := abs_le.mp (storage_scaled_ic_energy_bound d E δ hd hEsym hEdiag hRow x)
    have hA : quadForm (diagMat d + T) x = (∑ i : Fin n, d i * (x i) ^ 2) + quadForm T x := by
      rw [quadForm_add, quadForm_diagMat]
    have hAE : quadForm (diagMat d + T + E) x = quadForm (diagMat d + T) x + quadForm E x :=
      quadForm_add (diagMat d + T) E x
    have hTnn : 0 ≤ quadForm T x := hT.2 x
    have hDleA : ∑ i : Fin n, d i * (x i) ^ 2 ≤ quadForm (diagMat d + T) x := by linarith
    have hδD : δ * ∑ i : Fin n, d i * (x i) ^ 2 ≤ δ * quadForm (diagMat d + T) x :=
      mul_le_mul_of_nonneg_left hDleA hδ0
    constructor <;> linarith
  have hlo : 0 < 1 - δ := sub_pos.mpr hδ1
  have hPD_AE : IsSymPosDef (diagMat d + T + E) := by
    refine ⟨hPD_A.1.add hEsym, fun x hx => ?_⟩
    exact lt_of_lt_of_le (mul_pos hlo (hPD_A.2 x hx)) (hsand x).1
  refine ⟨hPD_A, hPD_AE, hsand, ?_⟩
  intro x y hx hy
  unfold rayleighQuot
  exact rayleigh_spread_of_sandwich hlo (hPD_A.2 x hx) (hPD_A.2 y hy)
    (hsand x).1 (hsand x).2 (hsand y).1 (hsand y).2

end

end FloodLeanCompensatedBlrCholesky
