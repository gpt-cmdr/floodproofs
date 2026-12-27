module

public import FloodLeanKronLtsNepinGuarantees.Spec.Kron
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sequential elimination and recovery

Strategy: count fill by its two endpoints. Express the original residual on a recovered
vector as a zero pivot row and exactly the reduced residual elsewhere. Sum this identity
and telescope the storage shift. Apply the row error estimate during reverse substitution.
Blueprint (proved): pivotBounds → closure, storageStep, rowError. freshEnds → sparseStep.
zeroFlux, pivotResidual, coreResidual → systemStep. All one-step results → iterateKron.
first_unjustified_step: identifying a numerical pivot policy with this exact sequence.
A boundary probe for L2 should vary small storage and check error after two adjacent pivots.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

open Network

variable {a : Network} {p : ℕ}

private theorem pivotBounds (ha : a.SDDM) (hp : p ∈ a.nodes) :
    0 < a.diag p ∧ 0 ≤ a.coupling p ∧ a.coupling p < a.diag p := by
  have h : 0 ≤ a.coupling p :=
    Finset.sum_nonneg fun j hj => (ha.2 p hp j (Finset.mem_of_mem_erase hj)).1
  have hs := (ha.1 p hp).1
  exact ⟨add_pos_of_pos_of_nonneg hs h, h, lt_add_of_pos_left _ hs⟩

private theorem closure (ha : a.SDDM) (hp : p ∈ a.nodes) :
    (a.eliminate p).SDDM := by
  have hd := (pivotBounds ha hp).1
  constructor
  · intro i hi
    change i ∈ a.nodes.erase p at hi
    have hi' := Finset.mem_of_mem_erase hi
    have h := (ha.2 i hi' p hp).1
    exact ⟨add_pos_of_pos_of_nonneg (ha.1 i hi').1
      (div_nonneg (mul_nonneg h (ha.1 p hp).1.le) hd.le), ite_eq_left rfl⟩
  · intro i hi j hj
    change i ∈ a.nodes.erase p at hi
    change j ∈ a.nodes.erase p at hj
    have hi' := Finset.mem_of_mem_erase hi
    have hj' := Finset.mem_of_mem_erase hj
    obtain ⟨hij, sij⟩ := ha.2 i hi' j hj'
    obtain ⟨hip, sip⟩ := ha.2 i hi' p hp
    obtain ⟨hpj, spj⟩ := ha.2 p hp j hj'
    by_cases e : i = j
    · subst j
      simp [eliminate]
    · simp only [eliminate, ite_eq_right e, ite_eq_right (Ne.symm e)]
      refine ⟨add_nonneg hij (div_nonneg (mul_nonneg hip hpj) hd.le), ?_⟩
      rw [sij, sip, spj, mul_comm (a.w p i)]

private theorem zeroFlux (ha : a.SDDM) (x : ℕ → ℝ) :
    (∑ i ∈ a.nodes, a.flux x i) = 0 := by
  have flip : (∑ i ∈ a.nodes, a.flux x i) = -(∑ i ∈ a.nodes, a.flux x i) := by
    unfold flux
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(ha.2 j hj i hi).2]
    ring
  linarith

private theorem storageStep (ha : a.SDDM) (hp : p ∈ a.nodes) :
    (a.eliminate p).total + a.s p ^ 2 / a.diag p = a.total := by
  have hd := (pivotBounds ha hp).1
  have shift : (a.eliminate p).total =
      (∑ i ∈ a.nodes.erase p, a.s i) + a.coupling p * (a.s p / a.diag p) := by
    unfold coupling
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [eliminate, (ha.2 i (Finset.mem_of_mem_erase hi) p hp).2]
    ring
  rw [shift, add_assoc]
  have h : a.coupling p * (a.s p / a.diag p) + a.s p ^ 2 / a.diag p = a.s p := by
    field_simp
    unfold diag
    ring
  rw [h]
  exact Finset.sum_erase_add _ _ hp

/-- A new edge can only join two actual neighbors of the pivot. -/
private theorem freshEnds (ha : a.SDDM) (hp : p ∈ a.nodes) {i j : ℕ}
    (he : (i, j) ∈ (a.eliminate p).edges \ a.edges) :
    i < j ∧ i ∈ a.nodes.erase p ∧ j ∈ a.nodes.erase p ∧ a.w p i ≠ 0 ∧ a.w p j ≠ 0 := by
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp he
  simp only [edges, Finset.mem_filter, Finset.mem_product] at hb hn
  obtain ⟨⟨hi, hj⟩, hij, hw⟩ := hb
  change i ∈ a.nodes.erase p at hi
  change j ∈ a.nodes.erase p at hj
  have h0 : a.w i j = 0 := by
    by_contra h
    exact hn ⟨⟨Finset.mem_of_mem_erase hi, Finset.mem_of_mem_erase hj⟩, hij, h⟩
  have hsym := (ha.2 i (Finset.mem_of_mem_erase hi) p hp).2
  refine ⟨hij, hi, hj, ?_, ?_⟩
  · intro h
    exact hw (by simp [eliminate, h0, hsym, h])
  · intro h
    exact hw (by simp [eliminate, h0, h])

private theorem sparseStep (ha : a.SDDM) (hp : p ∈ a.nodes)
    (hd : ∃ u v : ℕ, ∀ j ∈ a.nodes.erase p, j = u ∨ j = v ∨ a.w p j = 0) :
    ((a.eliminate p).edges \ a.edges).card ≤ 1 ∧ (a.eliminate p).edges.card ≤ a.edges.card := by
  obtain ⟨u, v, huv⟩ := hd
  have hf : ((a.eliminate p).edges \ a.edges).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨i, j⟩ he ⟨k, l⟩ he'
    obtain ⟨hij, hi, hj, wi, wj⟩ := freshEnds ha hp he
    obtain ⟨hkl, hk, hl, wk, wl⟩ := freshEnds ha hp he'
    have ei := (huv i hi).imp_right fun h => h.resolve_right wi
    have ej := (huv j hj).imp_right fun h => h.resolve_right wj
    have ek := (huv k hk).imp_right fun h => h.resolve_right wk
    have el := (huv l hl).imp_right fun h => h.resolve_right wl
    apply Prod.ext <;> dsimp <;> omega
  refine ⟨hf, ?_⟩
  have hdiff : ((a.eliminate p).edges \ a.edges).card ≤
      (a.edges \ (a.eliminate p).edges).card := by
    by_cases h : 0 < ((a.eliminate p).edges \ a.edges).card
    · obtain ⟨⟨i, j⟩, he⟩ := Finset.card_pos.mp h
      obtain ⟨_, hi, _, wi, _⟩ := freshEnds ha hp he
      obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
      apply hf.trans
      apply Finset.card_pos.mpr
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have wip : a.w i p ≠ 0 := by rw [(ha.2 i hi' p hp).2]; exact wi
        exact ⟨(i, p), by simp [edges, eliminate, hi', hp, hlt, wip]⟩
      · exact ⟨(p, i), by simp [edges, eliminate, hi', hp, hgt, wi]⟩
    · omega
  have e₁ := Finset.card_sdiff_add_card_inter (a.eliminate p).edges a.edges
  have e₂ := Finset.card_sdiff_add_card_inter a.edges (a.eliminate p).edges
  rw [Finset.inter_comm] at e₂
  omega

private def residual (a : Network) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  a.s i * x i + a.flux x i - a.b i

private def moment (a : Network) (p : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ a.nodes.erase p, a.w p j * x j

private def across (a : Network) (p i : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ a.nodes.erase p, a.w i j * (t - x j)

private theorem pivotAcross (a : Network) (p : ℕ) (x : ℕ → ℝ) (t : ℝ) :
    across a p p x t = a.coupling p * t - moment a p x := by
  unfold across coupling moment
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem liftedFlux (hp : p ∈ a.nodes) (x : ℕ → ℝ) (i : ℕ) :
    a.flux (a.liftRow p x) i =
      across a p i x (a.liftRow p x i) +
        a.w i p * (a.liftRow p x i - a.liftRow p x p) := by
  unfold flux
  rw [← Finset.sum_erase_add _ _ hp]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [liftRow, ite_eq_right (Finset.ne_of_mem_erase hj)]

private theorem reducedFlux (a : Network) (p : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    (a.eliminate p).flux x i = across a p i x (x i) +
      (a.w i p / a.diag p) * (a.coupling p * x i - moment a p x) := by
  rw [← pivotAcross]
  unfold across flux
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp
  · simp only [eliminate, ite_eq_right e]
    ring

private theorem pivotResidual (ha : a.SDDM) (hp : p ∈ a.nodes) (x : ℕ → ℝ) :
    residual a (a.liftRow p x) p = 0 := by
  have hd := (pivotBounds ha hp).1
  have he : a.diag p * a.liftRow p x p = a.b p + moment a p x := by
    rw [liftRow, ite_eq_left rfl]
    unfold moment
    field_simp
  unfold diag at he
  unfold residual
  rw [liftedFlux hp, pivotAcross, sub_self, mul_zero]
  linarith only [he]

private theorem coreResidual (ha : a.SDDM) (hp : p ∈ a.nodes) (x : ℕ → ℝ)
    (i : ℕ) (hi : i ∈ a.nodes.erase p) :
    residual a (a.liftRow p x) i = residual (a.eliminate p) x i := by
  have hd := (pivotBounds ha hp).1
  have ti : a.liftRow p x i = x i := ite_eq_right (Finset.ne_of_mem_erase hi)
  have tp : a.liftRow p x p = (a.b p + moment a p x) / a.diag p := ite_eq_left rfl
  unfold residual
  rw [liftedFlux hp, reducedFlux, ti, tp]
  simp only [eliminate]
  field_simp
  unfold diag
  ring

private theorem residualSum (ha : a.SDDM) (x : ℕ → ℝ) :
    (∑ i ∈ a.nodes, residual a x i) = a.balance x := by
  unfold residual balance
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, zeroFlux ha, add_zero,
    Finset.sum_sub_distrib]

private theorem systemStep (ha : a.SDDM) (hp : p ∈ a.nodes) (x : ℕ → ℝ) :
    a.balance (a.liftRow p x) = (a.eliminate p).balance x ∧
    (a.Solves (a.liftRow p x) ↔ (a.eliminate p).Solves x) := by
  constructor
  · rw [← residualSum ha, ← residualSum (closure ha hp),
      ← Finset.sum_erase_add _ _ hp, pivotResidual ha hp, add_zero]
    exact Finset.sum_congr rfl (coreResidual ha hp x)
  · constructor
    · intro h i hi
      apply sub_eq_zero.mp
      change residual (a.eliminate p) x i = 0
      rw [← coreResidual ha hp x i hi]
      exact sub_eq_zero.mpr (h i (Finset.mem_of_mem_erase hi))
    · intro h i hi
      apply sub_eq_zero.mp
      change residual a (a.liftRow p x) i = 0
      by_cases e : i = p
      · subst i
        exact pivotResidual ha hp x
      · have hi' := Finset.mem_erase.mpr ⟨e, hi⟩
        rw [coreResidual ha hp x i hi']
        exact sub_eq_zero.mpr (h i hi')

private theorem rowError (ha : a.SDDM) (hp : p ∈ a.nodes) (x y : ℕ → ℝ) (ε : ℝ)
    (he : 0 ≤ ε) (h : (a.eliminate p).Close x y ε) :
    |a.liftRow p x p - a.liftRow p y p| ≤ ε ∧
    (0 < ε → |a.liftRow p x p - a.liftRow p y p| < ε) := by
  have hd := (pivotBounds ha hp).1
  have hlt := (pivotBounds ha hp).2.2
  have bound : |moment a p x - moment a p y| ≤ a.coupling p * ε := by
    unfold moment coupling
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hw := (ha.2 p hp j (Finset.mem_of_mem_erase hj)).1
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (h j hj) hw
  have e : |a.liftRow p x p - a.liftRow p y p| =
      |moment a p x - moment a p y| / a.diag p := by
    have pivot (v : ℕ → ℝ) : a.liftRow p v p = (a.b p + moment a p v) / a.diag p :=
      ite_eq_left rfl
    rw [pivot x, pivot y, div_sub_div_same, add_sub_add_left_eq_sub, abs_div, abs_of_pos hd]
  rw [e]
  constructor
  · rw [div_le_iff₀ hd, mul_comm ε]
    exact bound.trans (mul_le_mul_of_nonneg_right hlt.le he)
  · intro hpos
    rw [div_lt_iff₀ hd, mul_comm ε]
    exact lt_of_le_of_lt bound (mul_lt_mul_of_pos_right hlt hpos)

private theorem iterateKron (ps : List ℕ) (ha : a.SDDM) (hl : a.Legal ps) :
    let b := a.reduceNet ps
    b.nodes ⊆ a.nodes ∧ b.SDDM ∧ a.SafePivots ps ∧ a.SparseSteps ps ∧
    b.edges.card ≤ a.edges.card ∧ b.total + a.loss ps = a.total ∧
    0 ≤ a.loss ps ∧ (ps ≠ [] → 0 < a.loss ps) ∧
    (∀ x, (∀ i ∈ b.nodes, a.recover ps x i = x i) ∧
      a.balance (a.recover ps x) = b.balance x ∧
      (a.Solves (a.recover ps x) ↔ b.Solves x)) ∧
    (∀ x y ε, 0 ≤ ε → b.Close x y ε →
      a.Close (a.recover ps x) (a.recover ps y) ε ∧
      (0 < ε → ∀ i ∈ a.nodes, i ∉ b.nodes →
        |a.recover ps x i - a.recover ps y i| < ε)) := by
  induction ps generalizing a with
  | nil =>
    simp only [reduceNet, recover, loss, SafePivots, SparseSteps]
    refine ⟨fun _ hi => hi, ha, trivial, trivial, le_rfl, add_zero _, le_rfl,
      fun h => (h rfl).elim, fun _ => ⟨fun _ _ => trivial, trivial, trivial⟩, ?_⟩
    exact fun _ _ _ _ hc => ⟨hc, fun _ _ hi hn => (hn hi).elim⟩
  | cons p ps ih =>
    rw [Legal] at hl
    obtain ⟨hp, deg, tail⟩ := hl
    obtain ⟨hsub, hc, hs, hz, he, ht, hn, _, hr, herr⟩ :=
      ih (closure ha hp) tail
    obtain ⟨hd, hcouple, hlt⟩ := pivotBounds ha hp
    obtain ⟨hfill, hedge⟩ := sparseStep ha hp deg
    have hpos := add_pos_of_pos_of_nonneg
      (div_pos (pow_pos (ha.1 p hp).1 2) hd) hn
    simp only [reduceNet, recover, loss, SafePivots, SparseSteps]
    refine ⟨fun _ hi => Finset.mem_of_mem_erase (hsub hi), hc,
      ⟨hd, div_nonneg hcouple hd.le, (div_lt_one hd).mpr hlt, hs⟩,
      ⟨hfill, hedge, hz⟩, he.trans hedge, ?_, hpos.le, fun _ => hpos, ?_, ?_⟩
    · rw [add_comm (a.s p ^ 2 / a.diag p), ← add_assoc, ht, storageStep ha hp]
    · intro x
      obtain ⟨hx, hb, hv⟩ := hr x
      obtain ⟨hbal, hsolve⟩ := systemStep ha hp ((a.eliminate p).recover ps x)
      refine ⟨?_, hbal.trans hb, hsolve.trans hv⟩
      intro i hi
      have hi' : i ∈ a.nodes.erase p := hsub hi
      rw [liftRow, ite_eq_right (Finset.ne_of_mem_erase hi'), hx i hi]
    · intro x y ε hε hxy
      obtain ⟨hclose, hstrict⟩ := herr x y ε hε hxy
      obtain ⟨hpweak, hpstrict⟩ := rowError ha hp _ _ ε hε hclose
      constructor
      · intro i hi
        by_cases e : i = p
        · subst i
          exact hpweak
        · simp only [liftRow, ite_eq_right e]
          exact hclose i (Finset.mem_erase.mpr ⟨e, hi⟩)
      · intro hε' i hi hout
        by_cases e : i = p
        · subst i
          exact hpstrict hε'
        · simp only [liftRow, ite_eq_right e]
          exact hstrict hε' i (Finset.mem_erase.mpr ⟨e, hi⟩) hout

theorem iterated_kron_mmatrix_closure_and_linf_cert (a : Network) (ps : List ℕ) :
    a.KronData ps →
    let b := a.reduceNet ps
    b.SDDM ∧ a.SafePivots ps ∧ a.SparseSteps ps ∧ b.edges.card ≤ a.edges.card ∧
    b.total + a.loss ps = a.total ∧ 0 < a.loss ps ∧
    (∀ x, (∑ i ∈ a.nodes, a.flux x i) = 0 ∧ (∑ i ∈ b.nodes, b.flux x i) = 0) ∧
    (∀ x, (∀ i ∈ b.nodes, a.recover ps x i = x i) ∧
      a.balance (a.recover ps x) = b.balance x ∧
      (a.Solves (a.recover ps x) ↔ b.Solves x)) ∧
    (∀ x y ε, 0 ≤ ε → b.Close x y ε →
      a.Close (a.recover ps x) (a.recover ps y) ε ∧
      (0 < ε → ∀ i ∈ a.nodes, i ∉ b.nodes →
        |a.recover ps x i - a.recover ps y i| < ε)) := by
  rintro ⟨ha, hne, hl⟩
  obtain ⟨_, hb, hs, hz, he, ht, _, hp, hr, hc⟩ := iterateKron ps ha hl
  exact ⟨hb, hs, hz, he, ht, hp hne, fun x => ⟨zeroFlux ha x, zeroFlux hb x⟩, hr, hc⟩

end FloodLeanKronLtsNepinGuarantees
