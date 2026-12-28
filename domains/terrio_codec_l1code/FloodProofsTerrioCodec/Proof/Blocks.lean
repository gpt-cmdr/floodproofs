import FloodProofsTerrioCodec.Proof.Bytes

/-! Proof plan — `Blocks`: blocks of a list, and loops over a range
Strategy: A row of samples is a list cut into blocks of `n` bytes. Writing block `i` with
`setSlice!` changes that block and no other. `range_loop` is the rule for the extracted
`for i in a..n` loops: an invariant that the body keeps holds at the end, by `loop.spec_decr_nat`
with the measure `n - i`.
Lemmas: `block_length` · `slice_eq_block` · `block_getElem?` · `block_getElem!` · `block_congr` ·
`block_setSlice_same` · `setSlice_getElem?_out` · `block_setSlice_ne` · `leNat_byte` ·
`getElem!_set_eq'` · `getElem!_set_ne'` · `getElem!_take'` · `spec_exists_ok` · `range_loop` ·
`next_lt` · `next_ge` (all 16 proved; 0 open)
first_unjustified_step: that the model of `Range<usize>` as an iterator in the pinned `Aeneas.Std`
is what `core` does (trusted library).
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

theorem block_length (n : Nat) (l : List U8) (i : Nat) (h : (i + 1) * n ≤ l.length) :
    (block n l i).length = n := by
  have : (i + 1) * n = i * n + n := by ring
  simp only [block, List.length_take, List.length_drop]; omega

theorem slice_eq_block (n : Nat) (l : List U8) (i a b : Nat) (ha : a = i * n) (hb : b = (i + 1) * n) :
    l.slice a b = block n l i := by
  have : (i + 1) * n - i * n = n := by rw [Nat.succ_mul]; omega
  rw [List.slice, block, ha, hb, this]

theorem block_getElem? (n : Nat) (l : List U8) (i k : Nat) (h : k < n) :
    (block n l i)[k]? = l[i * n + k]? := by
  simp [block, h, List.getElem?_drop]

theorem block_getElem! (n : Nat) (l : List U8) (i k : Nat) (h : k < n) :
    (block n l i)[k]! = l[i * n + k]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, block_getElem? n l i k h]

/-- Two blocks agree when the lists agree on the block's range. -/
theorem block_congr (n : Nat) (l l' : List U8) (i : Nat)
    (h : ∀ k, k < n → l[i * n + k]? = l'[i * n + k]?) : block n l i = block n l' i := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [block_getElem? n l i k hk, block_getElem? n l' i k hk, h k hk]
  · simp [block, hk]

theorem block_setSlice_same (n : Nat) (l s : List U8) (i a : Nat) (ha : a = i * n)
    (hs : s.length = n) (h : (i + 1) * n ≤ l.length) : block n (l.setSlice! a s) i = s := by
  have : (i + 1) * n = i * n + n := by ring
  subst ha
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [block_getElem? n _ i k hk, List.setSlice!_getElem?_middle _ _ _ _ (by omega)]
    congr 1; omega
  · rw [List.getElem?_eq_none (by rw [block_length n _ i (by simpa using h)]; omega),
      List.getElem?_eq_none (by omega)]

theorem setSlice_getElem?_out (n : Nat) (l s : List U8) (i a j : Nat) (ha : a = i * n)
    (hs : s.length = n) (h : j < i * n ∨ (i + 1) * n ≤ j) :
    (l.setSlice! a s)[j]? = l[j]? := by
  have : (i + 1) * n = i * n + n := by ring
  exact List.setSlice!_getElem?_same _ _ _ _ (by omega)

theorem block_setSlice_ne (n : Nat) (l s : List U8) (i a j : Nat) (ha : a = i * n)
    (hs : s.length = n) (hij : j ≠ i) : block n (l.setSlice! a s) j = block n l j := by
  apply block_congr
  intro k hk
  apply setSlice_getElem?_out n l s i a _ ha hs
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · left
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this; omega

/-! ### Bytes of numbers and entries of lists -/

/-- Byte `b` of a little-endian number. -/
theorem leNat_byte : ∀ (l : List U8) (b : Nat), b < l.length → leNat l / 256 ^ b % 256 = (l[b]!).val
  | [], b, h => by simp at h
  | x :: l, 0, _ => by
    have := U8_lt x
    simp only [leNat, pow_zero, Nat.div_one, List.getElem!_cons_zero]; omega
  | x :: l, b + 1, h => by
    have hx := U8_lt x
    have ih := leNat_byte l b (by simpa using h)
    rw [List.getElem!_cons_succ, ← ih, leNat, pow_succ, mul_comm (256 ^ b), ← Nat.div_div_eq_div_mul,
      show (x.val + 256 * leNat l) / 256 = leNat l by omega]

theorem getElem!_set_eq' {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem getElem!_set_ne' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getElem!_eq_getElem?_getD]

theorem getElem!_take' {α : Type} [Inhabited α] (l : List α) (n j : Nat) (h : j < n) :
    (l.take n)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_left h,
    ← List.getElem!_eq_getElem?_getD]

/-! ### Loops -/

/-- A Hoare triple gives the value the program returns. -/
theorem spec_exists_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ y, m = ok y ∧ P y := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- The induction rule for a `for i in a..n` loop as Aeneas prints it. -/
theorem range_loop {β γ : Type}
    {f : core.ops.range.Range Usize × β →
      Result (ControlFlow (core.ops.range.Range Usize × β) γ)}
    {n : Usize} (inv : Nat → β → Prop) {post : γ → Prop}
    (hstep : ∀ (i i' : Usize) (x : β), i.val < n.val → i'.val = i.val + 1 → inv i.val x →
      f ({ start := i, «end» := n }, x) ⦃ r => ∃ x', r = .cont ({ start := i', «end» := n }, x') ∧
        inv (i.val + 1) x' ⦄)
    (hdone : ∀ (i : Usize) (x : β), n.val ≤ i.val → inv i.val x →
      f ({ start := i, «end» := n }, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {a : Usize} {x : β} (h0 : inv a.val x) :
    loop f ({ start := a, «end» := n }, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (measure := fun s => n.val - s.1.start.val)
    (inv := fun s => s.1.end = n ∧ inv s.1.start.val s.2)
  · rintro ⟨⟨i, m⟩, x⟩ ⟨hm, hx⟩
    simp only at hm hx
    subst hm
    by_cases hi : i.val < m.val
    · obtain ⟨i', hi'⟩ : ∃ i' : Usize, i'.val = i.val + 1 :=
        ⟨UScalar.ofNatCore (ty := .Usize) (i.val + 1) (by have := m.hBounds; omega),
          UScalar.ofNatCore_val_eq _⟩
      apply WP.spec_mono (hstep i i' x hi hi' hx)
      rintro r ⟨x', rfl, hx'⟩
      simp only [hi']
      exact ⟨⟨trivial, hx'⟩, by omega⟩
    · apply WP.spec_mono (hdone i x (by omega) hx)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨rfl, h0⟩

theorem next_lt {i i' n : Usize} (h : i.val < n.val) (h' : i'.val = i.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := n }
      = ok (some i, { start := i', «end» := n }) := by
  have := core.iter.range.IteratorRange.next_Usize_spec { start := i, «end» := n }
  obtain ⟨⟨o, r⟩, hr, h1, h2⟩ := spec_exists_ok this
  simp only [h, ite_true] at h1
  rw [hr]
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨a, b⟩ := r
  simp only at h1 h2
  rw [h2, show a = i' from UScalar.eq_of_val_eq (by rw [h1, h'])]

theorem next_ge {i n : Usize} (h : n.val ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := n }
      = ok (none, { start := i, «end» := n }) := by
  have := core.iter.range.IteratorRange.next_Usize_spec { start := i, «end» := n }
  obtain ⟨⟨o, r⟩, hr, h1, h2⟩ := spec_exists_ok this
  simp only [show ¬ (i.val < n.val) by omega, ite_false] at h1
  rw [hr]
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨a, b⟩ := r
  simp only at h1 h2
  rw [h2, h1]

end FloodProofsTerrioCodec
