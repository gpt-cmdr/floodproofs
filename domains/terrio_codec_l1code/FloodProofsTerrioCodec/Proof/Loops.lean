import FloodProofsTerrioCodec.Proof.Blocks
import FloodProofsTerrioCodec.Extracted.Funs

/-! Proof plan — `Loops`: rules for the other kinds of loop
Strategy: As `range_loop` of `Proof/Blocks.lean`, for the iterators the Huffman code uses:
`(0..n).rev()`, `a..n` on `u32`, `(1..=n).rev()`, `a..=n` and `iter().enumerate()`. For each: what
`next` returns, then the rule, by `loop.spec_decr_nat` with the number of items left as the measure.
Definitions: `RevLeft` · `revNext` · `enumNext`
Lemmas: `exists_pred` · `exists_succ` · `step_lt_usize` · `step_lt_u32` · `step_le_u32` ·
`step_clone_u32` · `step_back` · `rev_next_succ` · `rev_next_zero` · `rev_range_loop` ·
`next_lt_u32` · `next_ge_u32` · `range_loop_u32` · `RevLeft.next` · `RevLeft.done` · `rev_incl_loop`
· `incl_loop` · `enum_next_lt` · `enum_next_ge` · `enum_loop` (all 20 proved; 0 open)
first_unjustified_step: that the models of `Rev`, `RangeInclusive` and `Enumerate` in the pinned
`Aeneas.Std` are what `core` does (trusted library).
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### Iterators -/

theorem exists_pred {ty : UScalarTy} (k : UScalar ty) (h : 0 < k.val) :
    ∃ k' : UScalar ty, k.val = k'.val + 1 :=
  ⟨UScalar.ofNatCore (k.val - 1) (by have := k.hBounds; omega), by
    rw [UScalar.ofNatCore_val_eq]; omega⟩

theorem exists_succ {ty : UScalarTy} (k n : UScalar ty) (h : k.val < n.val) :
    ∃ k' : UScalar ty, k'.val = k.val + 1 :=
  ⟨UScalar.ofNatCore (k.val + 1) (by have := n.hBounds; omega), UScalar.ofNatCore_val_eq _⟩

theorem step_lt_usize (a b : Usize) :
    core.iter.range.StepUsize.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl
theorem step_lt_u32 (a b : U32) :
    core.iter.range.StepU32.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl
theorem step_le_u32 (a b : U32) :
    core.iter.range.StepU32.partialOrdInst.le a b = ok (decide (a.val ≤ b.val)) := rfl

theorem step_clone_u32 (a : U32) : core.iter.range.StepU32.cloneInst.clone a = ok a := rfl

theorem step_back {ty : UScalarTy} {c : core.clone.Clone (UScalar ty)}
    {p : core.cmp.PartialOrd (UScalar ty) (UScalar ty)} {k k' : UScalar ty} (h : k.val = k'.val + 1) :
    (core.iter.range.UScalarStep ty c p).backward_checked k 1#usize = ok (some k') := by
  simp only [core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked]
  have h1 : (1#usize).val ≤ k.val := by simp; omega
  rw [dite_eq_left h1]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  simp; omega

/-- `(0..k+1).rev()` yields `k`. -/
theorem rev_next_succ {k k' : Usize} (h : k.val = k'.val + 1) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨{ start := 0#usize, «end» := k }⟩ = ok (some k', ⟨{ start := 0#usize, «end» := k' }⟩) := by
  have hlt : (0#usize).val < k.val := by simp; omega
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, step_lt_usize, bind_ok,
    decide_eq_true hlt, ite_true, step_back h, uncurry_apply_pair]

theorem rev_next_zero :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨{ start := 0#usize, «end» := 0#usize }⟩
      = ok (none, ⟨{ start := 0#usize, «end» := 0#usize }⟩) := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, step_lt_usize, bind_ok,
    Nat.lt_irrefl, decide_false, ite_false, uncurry_apply_pair, Bool.false_eq_true]

/-- The induction rule for `for k in (0..n).rev()`: `inv k` holds when `k` items are left. -/
theorem rev_range_loop {β γ : Type}
    {f : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × β →
      Result (ControlFlow (core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × β) γ)}
    (inv : Nat → β → Prop) {post : γ → Prop}
    (hstep : ∀ (k k' : Usize) (x : β), k.val = k'.val + 1 → inv k.val x →
      f (⟨{ start := 0#usize, «end» := k }⟩, x)
      ⦃ r => ∃ x', r = .cont (⟨{ start := 0#usize, «end» := k' }⟩, x') ∧ inv k'.val x' ⦄)
    (hdone : ∀ x : β, inv 0 x →
      f (⟨{ start := 0#usize, «end» := 0#usize }⟩, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {n : Usize} {x : β} (h0 : inv n.val x) :
    loop f (⟨{ start := 0#usize, «end» := n }⟩, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (measure := fun s => s.1.iter.end.val)
    (inv := fun s => s.1.iter.start = 0#usize ∧ inv s.1.iter.end.val s.2)
  · rintro ⟨⟨⟨a, k⟩⟩, x⟩ ⟨ha, hx⟩
    simp only at ha hx
    subst ha
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · obtain rfl : k = 0#usize := UScalar.eq_of_val_eq hk
      apply WP.spec_mono (hdone x (by simpa using hx))
      rintro r ⟨y, rfl, hy⟩
      exact hy
    · obtain ⟨k', hk'⟩ := exists_pred k hk
      apply WP.spec_mono (hstep k k' x hk' hx)
      rintro r ⟨x', rfl, hx'⟩
      exact ⟨⟨rfl, hx'⟩, by simp only; omega⟩
  · exact ⟨rfl, h0⟩

/-! `for _ in 0..n` with a `u32` counter -/

theorem next_lt_u32 {i i' n : U32} (h : i.val < n.val) (h' : i'.val = i.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := i, «end» := n }
      = ok (some i, { start := i', «end» := n }) := by
  have := core.iter.range.IteratorRange.next_U32_spec { start := i, «end» := n }
  obtain ⟨⟨o, r⟩, hr, h1, h2⟩ := spec_exists_ok this
  simp only [h, ite_true] at h1
  rw [hr]
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨a, b⟩ := r
  simp only at h1 h2
  rw [h2, show a = i' from UScalar.eq_of_val_eq (by rw [h1, h'])]

theorem next_ge_u32 {i n : U32} (h : n.val ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := i, «end» := n }
      = ok (none, { start := i, «end» := n }) := by
  have := core.iter.range.IteratorRange.next_U32_spec { start := i, «end» := n }
  obtain ⟨⟨o, r⟩, hr, h1, h2⟩ := spec_exists_ok this
  simp only [show ¬ (i.val < n.val) by omega, ite_false] at h1
  rw [hr]
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨a, b⟩ := r
  simp only at h1 h2
  rw [h2, h1]

theorem range_loop_u32 {β γ : Type}
    {f : core.ops.range.Range U32 × β →
      Result (ControlFlow (core.ops.range.Range U32 × β) γ)}
    {n : U32} (inv : Nat → β → Prop) {post : γ → Prop}
    (hstep : ∀ (i i' : U32) (x : β), i.val < n.val → i'.val = i.val + 1 → inv i.val x →
      f ({ start := i, «end» := n }, x) ⦃ r => ∃ x', r = .cont ({ start := i', «end» := n }, x') ∧
        inv (i.val + 1) x' ⦄)
    (hdone : ∀ (i : U32) (x : β), n.val ≤ i.val → inv i.val x →
      f ({ start := i, «end» := n }, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {a : U32} {x : β} (h0 : inv a.val x) :
    loop f ({ start := a, «end» := n }, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (measure := fun s => n.val - s.1.start.val)
    (inv := fun s => s.1.end = n ∧ inv s.1.start.val s.2)
  · rintro ⟨⟨i, m⟩, x⟩ ⟨hm, hx⟩
    simp only at hm hx
    subst hm
    by_cases hi : i.val < m.val
    · obtain ⟨i', hi'⟩ := exists_succ i m hi
      apply WP.spec_mono (hstep i i' x hi hi' hx)
      rintro r ⟨x', rfl, hx'⟩
      simp only [hi']
      exact ⟨⟨trivial, hx'⟩, by omega⟩
    · apply WP.spec_mono (hdone i x (by omega) hx)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨rfl, h0⟩

/-! `for k in (1..=n).rev()` with a `u32` counter -/

/-- The iterator `(1..=n).rev()` when `k` items are left. -/
def RevLeft (it : core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32)) (k : Nat) : Prop :=
  it.iter.start = 1#u32 ∧
    ((0 < k ∧ it.iter.end.val = k ∧ it.iter.exhausted = false) ∨ (k = 0 ∧ it.iter.exhausted = true))

abbrev revNext := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (terrio_codec.core.ops.range.RangeInclusive.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
    core.iter.range.StepU32)

theorem RevLeft.next {it : core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32)}
    {k : Nat} (h : RevLeft it (k + 1)) :
    ∃ (len : U32) (it' : _), revNext it = ok (some len, it') ∧ len.val = k + 1 ∧ RevLeft it' k := by
  obtain ⟨⟨a, e, x⟩⟩ := it
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  obtain ⟨h0, h3, h4⟩ : 0 < k + 1 ∧ e.val = k + 1 ∧ x = false := by
    rcases h2 with h | h
    · exact h
    · omega
  subst h1 h4
  have hle : (1#u32).val ≤ e.val := by simp; omega
  simp only [revNext, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.ops.range.RangeInclusive.is_empty, step_lt_u32, step_le_u32, bind_ok, decide_eq_true hle,
    Bool.not_true, Bool.false_eq_true, ite_false, pure]
  by_cases hlt : (1#u32).val < e.val
  · obtain ⟨e', he'⟩ := exists_pred e (by omega)
    have hk0 : 0 < k := by simp at hlt; omega
    simp only [decide_eq_true hlt, ite_true, step_back he', bind_ok, uncurry_apply_pair]
    exact ⟨e, _, rfl, h3, rfl, Or.inl ⟨hk0, by simp only; omega, rfl⟩⟩
  · have hk0 : k = 0 := by simp at hlt; omega
    simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false, step_clone_u32, bind_ok,
      uncurry_apply_pair]
    exact ⟨e, _, rfl, h3, rfl, Or.inr ⟨hk0, rfl⟩⟩

theorem RevLeft.done {it : core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32)}
    (h : RevLeft it 0) : revNext it = ok (none, it) := by
  obtain ⟨⟨a, e, x⟩⟩ := it
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  obtain rfl : x = true := by
    rcases h2 with h | h
    · omega
    · exact h.2
  simp only [revNext, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.ops.range.RangeInclusive.is_empty, bind_ok, ite_true, uncurry_apply_pair]

/-- The induction rule for `for k in (1..=n).rev()`: `inv k` holds when `k` items are left. -/
theorem rev_incl_loop {β γ : Type}
    {f : core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32) × β →
      Result (ControlFlow (core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32) × β) γ)}
    (inv : Nat → β → Prop) {post : γ → Prop}
    (hstep : ∀ (len : U32) (it it' : _) (x : β), revNext it = ok (some len, it') → 0 < len.val →
      inv len.val x → f (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ inv (len.val - 1) x' ⦄)
    (hdone : ∀ (it : _) (x : β), revNext it = ok (none, it) → inv 0 x →
      f (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {n : U32} {x : β} (hn : 0 < n.val) (h0 : inv n.val x) :
    loop f (⟨⟨1#u32, n, false⟩⟩, x) ⦃ post ⦄ := by
  have h1 : RevLeft ⟨⟨1#u32, n, false⟩⟩ n.val := ⟨rfl, Or.inl ⟨hn, rfl, rfl⟩⟩
  apply loop.spec_decr_nat
    (measure := fun s => if s.1.iter.exhausted then 0 else s.1.iter.end.val)
    (inv := fun s => ∃ k, RevLeft s.1 k ∧ inv k s.2)
  · rintro ⟨it, x⟩ ⟨k, hk, hx⟩
    simp only at hk hx
    rcases k with _ | k
    · apply WP.spec_mono (hdone it x hk.done hx)
      rintro r ⟨y, rfl, hy⟩
      exact hy
    · obtain ⟨len, it', hnext, hlen, hk'⟩ := hk.next
      apply WP.spec_mono (hstep len it it' x hnext (by omega) (hlen ▸ hx))
      rintro r ⟨x', rfl, hx'⟩
      refine ⟨⟨k, hk', by rwa [hlen, Nat.add_sub_cancel] at hx'⟩, ?_⟩
      simp only
      have m : ∀ (i : core.iter.adapters.rev.Rev (core.ops.range.RangeInclusive U32)) (j : Nat),
          RevLeft i j → (if i.iter.exhausted = true then 0 else i.iter.end.val) = j := by
        rintro i j ⟨_, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
        · rw [h3, h2]; rfl
        · rw [h2, h1]; rfl
      rw [m _ _ hk, m _ _ hk']
      omega
  · exact ⟨n.val, h1, h0⟩

/-! `for k in a..=n` with a `usize` counter -/

/-- The induction rule for `for k in a..=n`: `inv k` holds before item `k`. -/
theorem incl_loop {β γ : Type}
    {f : core.ops.range.RangeInclusive Usize × β →
      Result (ControlFlow (core.ops.range.RangeInclusive Usize × β) γ)}
    (inv : Nat → β → Prop) {post : γ → Prop} {a n : Usize}
    (hstep : ∀ (i : Usize) (it it' : _) (x : β),
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
        core.iter.range.StepUsize it = ok (some i, it') → a.val ≤ i.val → i.val ≤ n.val →
      inv i.val x → f (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ inv (i.val + 1) x' ⦄)
    (hdone : ∀ (it it' : _) (x : β),
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
        core.iter.range.StepUsize it = ok (none, it') → inv (n.val + 1) x →
      f (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {x : β} (han : a.val ≤ n.val + 1) (h0 : inv a.val x) :
    loop f (⟨a, n, false⟩, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun s => if s.1.exhausted then 0 else n.val + 1 - s.1.start.val + 1)
    (inv := fun s => s.1.end = n ∧ a.val ≤ s.1.start.val ∧
      ((s.1.exhausted = false ∧ s.1.start.val ≤ n.val + 1 ∧ inv s.1.start.val s.2) ∨
       (s.1.exhausted = true ∧ inv (n.val + 1) s.2)))
  · rintro ⟨⟨s, e, b⟩, x⟩ ⟨he, has, hx⟩
    simp only at he has hx
    subst he
    obtain ⟨⟨o, it'⟩, hnext, hs⟩ := spec_exists_ok
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec ⟨s, e, b⟩)
    simp only [WP.uncurry'_pair] at hs
    rcases hx with ⟨hb, hse, hx⟩ | ⟨hb, hx⟩
    · subst hb
      rcases Nat.lt_or_ge e.val s.val with h1 | h1
      · rw [ite_eq_left (Or.inr h1)] at hs
        obtain ⟨rfl, rfl⟩ := hs
        apply WP.spec_mono (hdone _ _ x hnext (by rwa [show s.val = e.val + 1 by omega] at hx))
        rintro r ⟨y, rfl, hy⟩
        exact hy
      · rw [ite_eq_right (by simp; omega)] at hs
        have hstep' : ∀ (h : o = some s), f (⟨s, e, false⟩, x)
            ⦃ r => ∃ x', r = .cont (it', x') ∧ inv (s.val + 1) x' ⦄ := fun h => by
          subst h
          exact hstep s _ _ x hnext has h1 hx
        rcases Nat.lt_or_ge s.val e.val with h2 | h2
        · rw [ite_eq_left h2] at hs
          obtain ⟨ho, h3, h4, h5⟩ := hs
          apply WP.spec_mono (hstep' ho)
          rintro r ⟨x', rfl, hx'⟩
          simp only [h5, Bool.false_eq_true, ite_false]
          refine ⟨⟨h4, by omega, Or.inl ⟨trivial, by omega, by rwa [h3]⟩⟩, ?_⟩
          show e.val + 1 - it'.start.val + 1 < e.val + 1 - s.val + 1
          omega
        · rw [ite_eq_right (by omega)] at hs
          obtain ⟨ho, h3, h4, h5⟩ := hs
          apply WP.spec_mono (hstep' ho)
          rintro r ⟨x', rfl, hx'⟩
          simp only [h5, Bool.false_eq_true, ite_false, ite_true]
          refine ⟨⟨h4, by rw [h3]; exact has, Or.inr ⟨trivial, by rwa [show e.val = s.val by omega]⟩⟩, ?_⟩
          show 0 < e.val + 1 - s.val + 1
          omega
    · subst hb
      rw [ite_eq_left (Or.inl rfl)] at hs
      obtain ⟨rfl, rfl⟩ := hs
      apply WP.spec_mono (hdone _ _ x hnext hx)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨rfl, le_refl _, Or.inl ⟨rfl, han, h0⟩⟩

/-! `for (i, &x) in s.iter().enumerate()` -/

abbrev enumNext {T : Type} := core.iter.adapters.enumerate.IteratorEnumerate.next
  (core.iter.traits.iterator.IteratorSliceIter T)

theorem enum_next_lt {T : Type} [Inhabited T] {s : Slice T} {i i' : Usize} (h : i.val < s.val.length)
    (h' : i'.val = i.val + 1) :
    enumNext ⟨⟨s, i.val⟩, i⟩ = ok (some (i, s.val[i.val]!), ⟨⟨s, i'.val⟩, i'⟩) := by
  have h1 : i.val < s.len.val := by simpa using h
  obtain ⟨j, hj, hj'⟩ := spec_exists_ok (Usize.add_spec (x := i) (y := 1#usize)
    (by have := s.property; simp; omega))
  have : j = i' := UScalar.eq_of_val_eq (by rw [hj', h']; rfl)
  subst this
  simp only [enumNext, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, dite_eq_left h1, bind_ok, uncurry_apply_pair, hj]
  rw [h']
  congr 3
  exact congrArg _ ((Slice.getElem_Nat_eq _ _ h).trans (List.Inhabited_getElem_eq_getElem! _ _ h))

theorem enum_next_ge {T : Type} {s : Slice T} {i : Usize} (h : s.val.length ≤ i.val) :
    enumNext ⟨⟨s, i.val⟩, i⟩ = ok (none, ⟨⟨s, i.val⟩, i⟩) := by
  have h1 : ¬ i.val < s.len.val := by simpa using h
  simp only [enumNext, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, dite_eq_right h1, bind_ok, uncurry_apply_pair]

/-- The induction rule for `for (i, &x) in s.iter().enumerate()`. -/
theorem enum_loop {T β γ : Type}
    {f : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × β →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × β) γ)}
    {s : Slice T} (inv : Nat → β → Prop) {post : γ → Prop}
    (hstep : ∀ (i i' : Usize) (x : β), i.val < s.val.length → i'.val = i.val + 1 → inv i.val x →
      f (⟨⟨s, i.val⟩, i⟩, x) ⦃ r => ∃ x', r = .cont (⟨⟨s, i'.val⟩, i'⟩, x') ∧
        inv (i.val + 1) x' ⦄)
    (hdone : ∀ (i : Usize) (x : β), s.val.length ≤ i.val → inv i.val x →
      f (⟨⟨s, i.val⟩, i⟩, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    {x : β} (h0 : inv 0 x) :
    loop f (⟨⟨s, 0⟩, 0#usize⟩, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (measure := fun p => s.val.length - p.1.count.val)
    (inv := fun p => p.1.iter = ⟨s, p.1.count.val⟩ ∧ inv p.1.count.val p.2)
  · rintro ⟨⟨it, i⟩, x⟩ ⟨hit, hx⟩
    simp only at hit hx
    subst hit
    by_cases hi : i.val < s.val.length
    · obtain ⟨i', hi'⟩ : ∃ i' : Usize, i'.val = i.val + 1 := by
        obtain ⟨i', hi'⟩ := exists_succ i s.len (by simpa using hi)
        exact ⟨i', hi'⟩
      apply WP.spec_mono (hstep i i' x hi hi' hx)
      rintro r ⟨x', rfl, hx'⟩
      simp only [hi']
      exact ⟨⟨trivial, hx'⟩, by omega⟩
    · apply WP.spec_mono (hdone i x (by omega) hx)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨rfl, by simpa using h0⟩

end FloodProofsTerrioCodec
