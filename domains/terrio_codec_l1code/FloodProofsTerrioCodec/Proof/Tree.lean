import FloodProofsTerrioCodec.Proof.Blocks
import FloodProofsTerrioCodec.Spec.Huffman

/-! Proof plan — `Tree`: depths in a tree of parent pointers
Strategy: `depth` counts the steps to the root. Parents ascend, so depths descend along the array
(`depth_anti`). At most two nodes share a parent, so among the nodes from `j` on a level has at most
twice as many as the level above it (`nodesAt_le`).
Definitions: `depth` · `nodesAt`
Lemmas: `depth_root` · `depth_lt` · `TreeFn.mono'` · `TreeFn.two'` · `depth_anti` · `depth_le` ·
`nodesAt_step` · `nodesAt_root` · `nodesAt_le` (all 9 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that `build_tree` makes such a tree is `Proof/BuildTree.lean`.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### Depths in a tree given by parent indices -/

/-- The number of steps from node `k` to the root. -/
def depth (par : Nat → Nat) (root k : Nat) : Nat :=
  if _h : k < root ∧ k < par k then depth par root (par k) + 1 else 0
termination_by root - k
decreasing_by omega

variable {par : Nat → Nat} {root : Nat}

theorem depth_root : depth par root root = 0 := by
  rw [depth, dite_eq_right (by omega)]

theorem depth_lt (h : TreeFn par root) {k : Nat} (hk : k < root) :
    depth par root k = depth par root (par k) + 1 := by
  rw [depth, dite_eq_left ⟨hk, (h.up k hk).1⟩]

theorem TreeFn.mono' (h : TreeFn par root) {k k' : Nat} (hkk : k ≤ k') (hk : k' < root) :
    par k ≤ par k' := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih => exact le_trans (ih (by omega)) (h.mono m hk)

theorem TreeFn.two' (h : TreeFn par root) {k k' : Nat} (hkk : k + 2 ≤ k') (hk : k' < root) :
    par k < par k' :=
  lt_of_lt_of_le (h.two k (by omega)) (h.mono' hkk hk)

theorem depth_anti (h : TreeFn par root) : ∀ (n k k' : Nat), root - k ≤ n → k ≤ k' → k' ≤ root →
    depth par root k' ≤ depth par root k := by
  intro n
  induction n with
  | zero =>
    intro k k' hn hkk hk
    obtain rfl : k = k' := by omega
    exact le_refl _
  | succ n ih =>
    intro k k' hn hkk hk
    rcases Nat.eq_or_lt_of_le hk with h0 | h0
    · rw [h0, depth_root]; exact Nat.zero_le _
    · rw [depth_lt h h0, depth_lt h (by omega : k < root)]
      have h1 := h.up k (by omega)
      have h2 := h.up k' h0
      exact Nat.succ_le_succ (ih _ _ (by omega) (h.mono' hkk h0) h2.2)

theorem depth_le (h : TreeFn par root) : ∀ (n k : Nat), root - k ≤ n → k ≤ root →
    depth par root k ≤ root - k := by
  intro n
  induction n with
  | zero =>
    intro k hn hk
    obtain rfl : k = root := by omega
    rw [depth_root]; omega
  | succ n ih =>
    intro k hn hk
    rcases Nat.eq_or_lt_of_le hk with h0 | h0
    · rw [h0, depth_root]; omega
    · have h1 := h.up k h0
      rw [depth_lt h h0]
      have := ih (par k) (by omega) h1.2
      omega

/-- The number of nodes `j..=root` at depth `d`. -/
def nodesAt (par : Nat → Nat) (root j d : Nat) : Nat :=
  ((Finset.Icc j root).filter (fun m => depth par root m = d)).card

theorem nodesAt_step {j : Nat} (hj : j < root + 1) (hj0 : 0 < j) (d : Nat) :
    nodesAt par root (j - 1) d =
      nodesAt par root j d + if depth par root (j - 1) = d then 1 else 0 := by
  have hins : Finset.Icc (j - 1) root = insert (j - 1) (Finset.Icc j root) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [nodesAt, hins, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp; omega), nodesAt]
  · rw [nodesAt, Nat.add_zero]

theorem nodesAt_root (d : Nat) : nodesAt par root root d = if d = 0 then 1 else 0 := by
  rw [nodesAt, Finset.Icc_self, Finset.filter_singleton, depth_root]
  split <;> rename_i h
  · rw [ite_eq_left h.symm]; rfl
  · rw [ite_eq_right (fun h' => h h'.symm)]; rfl

/-- A binary tree has at most twice as many nodes at a depth as at the depth before. -/
theorem nodesAt_le (h : TreeFn par root) {j d : Nat} (hd : 0 < d) :
    nodesAt par root j d ≤ 2 * nodesAt par root (j + 1) (d - 1) := by
  unfold nodesAt
  apply Finset.card_le_mul_card_image_of_maps_to (f := par)
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
    have hmr : m < root := by
      rcases Nat.eq_or_lt_of_le hm.1.2 with h0 | h0
      · rw [h0, depth_root] at hm; omega
      · exact h0
    have h1 := h.up m hmr
    rw [depth_lt h hmr] at hm
    exact ⟨⟨by omega, h1.2⟩, by omega⟩
  · intro p _
    by_contra hcon
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (not_le.1 hcon)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy hz
    have lt : ∀ m, m ≤ root → depth par root m = d → m < root := fun m hm hmd => by
      rcases Nat.eq_or_lt_of_le hm with h0 | h0
      · rw [h0, depth_root] at hmd; omega
      · exact h0
    have hx' := lt x hx.1.1.2 hx.1.2
    have hy' := lt y hy.1.1.2 hy.1.2
    have hz' := lt z hz.1.1.2 hz.1.2
    have key : ∀ u v, u + 2 ≤ v → v < root → par u = p → par v = p → False := fun u v huv hv h1 h2 => by
      have := h.two' huv hv
      omega
    rcases (by omega : x + 2 ≤ y ∨ y + 2 ≤ x ∨ x + 2 ≤ z ∨ z + 2 ≤ x ∨ y + 2 ≤ z ∨ z + 2 ≤ y) with
      h0 | h0 | h0 | h0 | h0 | h0
    · exact key _ _ h0 hy' hx.2 hy.2
    · exact key _ _ h0 hx' hy.2 hx.2
    · exact key _ _ h0 hz' hx.2 hz.2
    · exact key _ _ h0 hx' hz.2 hx.2
    · exact key _ _ h0 hz' hy.2 hz.2
    · exact key _ _ h0 hy' hz.2 hy.2

end FloodProofsTerrioCodec
