module

public import FloodLeanRtzQuantizedSddKron.Spec.KronCondensation
public import FloodLeanRtzQuantizedSddKron.Proof.Common

/-!
Proof plan — `KronCondensation` (`RQ.3`, `RQ.4`, `RQ.6`)
Strategy: prove ONE Gaussian-elimination step (`kron_step_preserves_sdd_m_matrix`) via the
exact margin identity `m'_i = m_i - A_ip m_p / A_pp` (`A_ip ≤ 0`, `m_p > 0`, `A_pp > 0`), then
lift it to any duplicate-free sliver list by list induction. Back-substitution is pure block
algebra on `matVec`/`matMul` (`A_SS Sinv = I` cancels the sliver rows; the condensed equation
cancels the kept rows). Permutation congruence is a reindexing by `Fintype.sum_equiv` /
`Equiv.sum_comp`; a decoupled dry row reduces to `A_ii δ_i = 0`.
Lemmas: `kron_step_margin` · `kron_step_preserves_sdd_m_matrix` · `kron_list_aux` ·
  `kron_sliver_condensation_preserves_sdd_m_matrix` · `matMul_eq_id` · `matVec_schur` ·
  `sliver_back_substitution_residual_zero` · `kron_back_substitution_exact` ·
  `perm_congruence_preserves_symmetric` · `perm_congruence_preserves_spd` ·
  `perm_congruence_preserves_sdd_m_matrix` · `dry_tile_exact_zero`
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Whether the engine's sliver factorization delivers `A_SS Sinv = I`
accurately enough in floating point that the exact zero-residual identity survives (PENDING-L2).
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.KronCondensation

/-- Exact row-margin identity of one Kron step: `m'_i = m_i - A_ip m_p / A_pp`. -/
theorem kron_step_margin {n : Type*} [DecidableEq n]
    (F : Finset n) (A : n → n → ℝ) (p : n) (hpp : A p p ≠ 0) (hp : p ∈ F) (i : n) :
    rowMargin (F.erase p) (kronElim A p) i =
      rowMargin F A i - A i p * rowMargin F A p / A p p := by
  have hinv : A p p * (A p p)⁻¹ = 1 := mul_inv_cancel₀ hpp
  have hsi : rowMargin F A i = A i p + ∑ j ∈ F.erase p, A i j :=
    (Finset.add_sum_erase F (A i) hp).symm
  have hsp := sddOn_split F A p hp
  have hfac : ∑ j ∈ F.erase p, A i p * A p j / A p p =
      A i p / A p p * ∑ j ∈ F.erase p, A p j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hexp : rowMargin (F.erase p) (kronElim A p) i =
      ∑ j ∈ F.erase p, A i j - A i p / A p p * ∑ j ∈ F.erase p, A p j := by
    unfold rowMargin kronElim
    rw [Finset.sum_sub_distrib, hfac]
  rw [hexp]
  linear_combination (-1 : ℝ) * hsi + (A i p / A p p) * hsp + A i p * hinv

/-- RQ.3a One-node Kron reduction (the `1 × 1`-block Schur complement) of an SDD M-matrix on
the active set `F` is an SDD M-matrix on `F \ {p}`, with non-decreasing row margins. -/
theorem kron_step_preserves_sdd_m_matrix {n : Type*} [DecidableEq n]
    (F : Finset n) (A : n → n → ℝ) (p : n) (hA : SddMMatrixOn F A) (hp : p ∈ F) :
    SddMMatrixOn (F.erase p) (kronElim A p) ∧
      ∀ i ∈ F.erase p, rowMargin F A i ≤ rowMargin (F.erase p) (kronElim A p) i := by
  have hpp : 0 < A p p := sddOn_diag_pos hA hp
  have hrp : 0 < rowMargin F A p := hA.hMarginPos p hp
  have hcorr : ∀ i ∈ F.erase p, 0 ≤ (-A i p) * rowMargin F A p / A p p := by
    intro i hi
    have hip : A i p ≤ 0 :=
      hA.hOffNonpos i (Finset.mem_of_mem_erase hi) p hp (Finset.ne_of_mem_erase hi)
    exact div_nonneg (mul_nonneg (by linarith) hrp.le) hpp.le
  have hmono : ∀ i ∈ F.erase p, rowMargin F A i ≤ rowMargin (F.erase p) (kronElim A p) i := by
    intro i hi
    rw [kron_step_margin F A p hpp.ne' hp i]
    have hc := hcorr i hi
    have hneg : A i p * rowMargin F A p / A p p = -((-A i p) * rowMargin F A p / A p p) := by
      ring
    linarith
  refine ⟨⟨fun i hi j hj => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩, hmono⟩
  · have hiF := Finset.mem_of_mem_erase hi
    have hjF := Finset.mem_of_mem_erase hj
    unfold kronElim
    rw [hA.hSymm i hiF j hjF, hA.hSymm i hiF p hp, hA.hSymm p hp j hjF]
    ring
  · have hiF := Finset.mem_of_mem_erase hi
    have hjF := Finset.mem_of_mem_erase hj
    have h1 := hA.hOffNonpos i hiF j hjF hij
    have h2 := hA.hOffNonpos i hiF p hp (Finset.ne_of_mem_erase hi)
    have h3 := hA.hOffNonpos p hp j hjF (Ne.symm (Finset.ne_of_mem_erase hj))
    have h4 : 0 ≤ (-A i p) * (-A p j) / A p p :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hpp.le
    have h5 : A i p * A p j / A p p = (-A i p) * (-A p j) / A p p := by ring
    unfold kronElim
    linarith
  · have hm := hmono i hi
    have hpos := hA.hMarginPos i (Finset.mem_of_mem_erase hi)
    linarith

theorem kron_list_aux {n : Type*} [DecidableEq n] (ps : List n) :
    ∀ (F : Finset n) (A : n → n → ℝ), SddMMatrixOn F A → ps.Nodup → (∀ p ∈ ps, p ∈ F) →
      SddMMatrixOn (ps.foldl Finset.erase F) (ps.foldl kronElim A) ∧
      ∀ i ∈ ps.foldl Finset.erase F,
        rowMargin F A i ≤ rowMargin (ps.foldl Finset.erase F) (ps.foldl kronElim A) i := by
  induction ps with
  | nil =>
    intro F A hA _ _
    exact ⟨hA, fun i _ => le_rfl⟩
  | cons p ps ih =>
    intro F A hA hNodup hSub
    rw [List.nodup_cons] at hNodup
    have hp : p ∈ F := hSub p (by simp)
    obtain ⟨hStep, hMono⟩ := kron_step_preserves_sdd_m_matrix F A p hA hp
    have hSub' : ∀ q ∈ ps, q ∈ F.erase p := by
      intro q hq
      refine Finset.mem_erase.mpr ⟨?_, hSub q (by simp [hq])⟩
      rintro rfl
      exact hNodup.1 hq
    obtain ⟨hS, hM⟩ := ih (F.erase p) (kronElim A p) hStep hNodup.2 hSub'
    exact ⟨hS, fun i hi =>
      le_trans (hMono i (foldl_erase_subset ps (F.erase p) i hi)) (hM i hi)⟩

/-- RQ.3b Sliver condensation: eliminating ANY duplicate-free list of active sliver pivots
one at a time keeps a symmetric SDD M-matrix on the remaining nodes, and every remaining row
margin is at least its original margin. -/
theorem kron_sliver_condensation_preserves_sdd_m_matrix {n : Type*} [DecidableEq n]
    (F : Finset n) (A : n → n → ℝ) (ps : List n)
    (hA : SddMMatrixOn F A) (hNodup : ps.Nodup) (hSub : ∀ p ∈ ps, p ∈ F) :
    SddMMatrixOn (ps.foldl Finset.erase F) (ps.foldl kronElim A) ∧
      ∀ i ∈ ps.foldl Finset.erase F,
        rowMargin F A i ≤ rowMargin (ps.foldl Finset.erase F) (ps.foldl kronElim A) i :=
  kron_list_aux ps F A hA hNodup hSub

theorem matMul_eq_id {s : Type*} [Fintype s] [DecidableEq s] {ASS Sinv : s → s → ℝ}
    (hInv : SliverInverse ASS Sinv) :
    matMul ASS Sinv = fun i j => if i = j then (1 : ℝ) else 0 :=
  funext fun i => funext fun j => hInv.hInv i j

/-- RQ.4a Sliver back-substitution `x_S = A_SS⁻¹ (b_S - A_SF x_F)` zeroes the residual on
EVERY eliminated sliver row, for any interface value `x_F`. -/
theorem sliver_back_substitution_residual_zero {s f : Type*}
    [Fintype s] [DecidableEq s] [Fintype f]
    (ASS Sinv : s → s → ℝ) (ASF : s → f → ℝ) (bS : s → ℝ) (xF : f → ℝ)
    (hInv : SliverInverse ASS Sinv) :
    ∀ i, bS i - matVec ASS (backSubst Sinv ASF bS xF) i - matVec ASF xF i = 0 := by
  intro i
  unfold backSubst
  rw [matVec_matVec, matMul_eq_id hInv, matVec_delta]
  ring

theorem matVec_schur {s f : Type*} [Fintype s] [Fintype f]
    (Sinv : s → s → ℝ) (ASF : s → f → ℝ) (AFS : f → s → ℝ) (AFF : f → f → ℝ)
    (xF : f → ℝ) (i : f) :
    matVec (schurComplement Sinv ASF AFS AFF) xF i =
      matVec AFF xF i - matVec AFS (matVec Sinv (matVec ASF xF)) i := by
  have e : schurComplement Sinv ASF AFS AFF =
      fun i j => AFF i j - matMul AFS (matMul Sinv ASF) i j := rfl
  rw [e, matVec_sub_mat, matVec_matVec Sinv ASF xF, matVec_matVec AFS (matMul Sinv ASF) xF]

/-- RQ.4b Exact Kron condensation: if `x_F` solves the condensed system
`S_F x_F = b_F - A_FS A_SS⁻¹ b_S`, then `(x_S, x_F)` with back-substituted `x_S` solves the
full block system exactly (zero residual on sliver AND kept rows). -/
theorem kron_back_substitution_exact {s f : Type*}
    [Fintype s] [DecidableEq s] [Fintype f]
    (ASS Sinv : s → s → ℝ) (ASF : s → f → ℝ) (AFS : f → s → ℝ) (AFF : f → f → ℝ)
    (bS : s → ℝ) (bF : f → ℝ) (xF : f → ℝ)
    (hInv : SliverInverse ASS Sinv)
    (hSchur : ∀ i, matVec (schurComplement Sinv ASF AFS AFF) xF i = condensedRhs Sinv AFS bS bF i) :
    (∀ i, bS i - matVec ASS (backSubst Sinv ASF bS xF) i - matVec ASF xF i = 0) ∧
      (∀ i, bF i - matVec AFS (backSubst Sinv ASF bS xF) i - matVec AFF xF i = 0) := by
  refine ⟨sliver_back_substitution_residual_zero ASS Sinv ASF bS xF hInv, fun i => ?_⟩
  have h := hSchur i
  rw [matVec_schur] at h
  unfold condensedRhs at h
  unfold backSubst
  rw [matVec_sub_fun, matVec_sub_vec]
  linarith

/-- RQ.6a Permutation congruence `P A Pᵀ` preserves symmetry. -/
theorem perm_congruence_preserves_symmetric {n : Type*}
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : IsSymmetric A) :
    IsSymmetric (permCong σ A) := by
  intro i j
  show A (σ i) (σ j) = A (σ j) (σ i)
  exact hA (σ i) (σ j)

/-- RQ.6b Permutation congruence `P A Pᵀ` preserves strict positive definiteness. -/
theorem perm_congruence_preserves_spd {n : Type*} [Fintype n]
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : IsStrictPosDef A) :
    IsStrictPosDef (permCong σ A) := by
  intro x ⟨k, hk⟩
  have hq : quadForm (permCong σ A) x = quadForm A (fun i => x (σ.symm i)) := by
    unfold quadForm permCong
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    simp only [Equiv.symm_apply_apply]
  rw [hq]
  exact hA _ ⟨σ k, by
    show x (σ.symm (σ k)) ≠ 0
    rw [Equiv.symm_apply_apply]
    exact hk⟩

/-- RQ.6c Permutation congruence `P A Pᵀ` preserves the SDD M-matrix structure exactly,
permuting the row margins. -/
theorem perm_congruence_preserves_sdd_m_matrix {n : Type*} [Fintype n]
    (σ : Equiv.Perm n) (A : n → n → ℝ) (hA : SddMMatrix A) :
    SddMMatrix (permCong σ A) ∧
      ∀ i, rowMargin Finset.univ (permCong σ A) i = rowMargin Finset.univ A (σ i) := by
  have hA' : SddMMatrixOn Finset.univ A := hA
  have hm : ∀ i, rowMargin Finset.univ (permCong σ A) i = rowMargin Finset.univ A (σ i) := by
    intro i
    unfold rowMargin permCong
    exact Equiv.sum_comp σ (fun j => A (σ i) j)
  refine ⟨?_, hm⟩
  show SddMMatrixOn Finset.univ (permCong σ A)
  refine ⟨fun i _ j _ => ?_, fun i _ j _ hij => ?_, fun i _ => ?_⟩
  · exact hA'.hSymm (σ i) (Finset.mem_univ _) (σ j) (Finset.mem_univ _)
  · exact hA'.hOffNonpos (σ i) (Finset.mem_univ _) (σ j) (Finset.mem_univ _) (σ.injective.ne hij)
  · rw [hm i]
    exact hA'.hMarginPos (σ i) (Finset.mem_univ _)

/-- RQ.6d Decoupled dry tiles are exact: every solution of `A δ = b` has `δ_i = 0` on every
decoupled dry row (`A_DD` diagonal, `A_DW = 0`, `b_D = 0`). -/
theorem dry_tile_exact_zero {n : Type*} [Fintype n]
    (A : n → n → ℝ) (b : n → ℝ) (dry : Finset n) (hD : DryDecoupled A b dry)
    (x : n → ℝ) (hx : ∀ i, matVec A x i = b i) :
    ∀ i ∈ dry, x i = 0 := by
  intro i hi
  have hrow : matVec A x i = A i i * x i := by
    unfold matVec
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hD.hDecoupled i hi j hji, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h0 : A i i * x i = 0 := by
    rw [← hrow, hx i, hD.hRhs i hi]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (hD.hDiag i hi)
  · exact h

end FloodLeanRtzQuantizedSddKron.KronCondensation
