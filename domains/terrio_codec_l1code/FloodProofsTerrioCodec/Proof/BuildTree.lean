import FloodProofsTerrioCodec.Proof.TreeInv

/-! Proof plan — `BuildTree`: `build_tree`, H2a
Strategy: Each branch of the loop body ends in `Ready`: writing the new node restores the invariant,
which `bt_tail` does. The comparisons of frequencies only choose the branch. Every choice keeps the
invariant, so the leaves need not be sorted, and nothing follows about the lengths being optimal.
Definitions: `Ready` · `BtInv` · `BtPost` · `Chosen`
Lemmas: `TreeInv.lt` · `bt_tail` · `topSum_le` · `ready20` · `ready11` · `ready02` ·
`getElem_eq_get!` · `freq_add` · `ptr_word` · `block02` · `block11` · `bt_body_spec` ·
`build_tree_spec` (all 13 proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate
terrio's `build_tree`, which is extracted as it stands, faithfully (trusted, not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-- The node made last has no parent yet. -/
theorem TreeInv.lt {a0 a : List U32} {n i b e : Nat} (h : TreeInv a0 n a i b e) (he : 0 < e) :
    b < e := by
  have h1 := h.be
  by_contra h2
  have := h.up (e - 1) (by omega)
  omega

/-- What the code has before it writes node `e`: the children are chosen, `f` is their joint
frequency (in the high bits) and the children of `e` that are internal nodes point to `e`. -/
structure Ready (a0 : List U32) (n : Nat) (a : Slice U32) (i b : Usize) (f : U32) (e : Nat) :
    Prop where
  lt : e < a.val.length
  low : f.val % 1024 = 0
  next : ∀ v : U32, v.val = f.val + symAt a.val e → TreeInv a0 n (a.val.set e v) i.val b.val (e + 1)

/-- The invariant of the loop. -/
def BtInv (a0 : List U32) (n : Nat) (last : Usize) :
    Slice U32 × Usize × Usize × Usize → Prop :=
  fun (a, i, b, e) => TreeInv a0 n a.val i.val b.val e.val ∧ e.val < last.val

/-- The loop's post-condition. -/
def BtPost (a0 : List U32) (n : Nat) (a : Slice U32) : Prop :=
  ∃ i b, TreeInv a0 n a.val i b (n - 1)

theorem bt_tail (a0 : List U32) (n : Nat) (a1 : Slice U32) (last i1 b1 e : Usize) (f : U32)
    (hlast : last.val + 1 = n) (hn : n ≤ 1024) (h : Ready a0 n a1 i1 b1 f e.val) (he : e.val < last.val) :
    (do
      let i9 ← Slice.index_usize a1 e
      let (_, index_mut_back) ← Slice.index_mut_usize a1 e
      let e1 ← e + 1#usize
      if e1 >= last
      then ok (ControlFlow.done (index_mut_back (f ||| (i9 &&& 1023#u32))))
      else ok (ControlFlow.cont (index_mut_back (f ||| (i9 &&& 1023#u32)), i1, b1, e1)) :
        Result (ControlFlow (Slice U32 × Usize × Usize × Usize) (Slice U32)))
    ⦃ r => match r with
      | ControlFlow.cont x => BtInv a0 n last x ∧ last.val - x.2.2.2.val < last.val - e.val
      | ControlFlow.done y => BtPost a0 n y ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  step as ⟨x, hx⟩
  step as ⟨y, back, hy, hback⟩
  step as ⟨e1, he1⟩
  have hx' : (x &&& 1023#u32).val = symAt a1.val e.val := by
    rw [u32_and_mask, hx, List.Inhabited_getElem_eq_getElem! _ _ h1, symAt]
  have hv : (f ||| (x &&& 1023#u32)).val = f.val + symAt a1.val e.val := by
    rw [u32_or h2 (by rw [hx']; exact symAt_lt _ _), hx']
  have h4 := h3 _ hv
  split
  · rename_i hge
    have : last.val ≤ e1.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨i1.val, b1.val, ?_⟩
    rw [hback, Slice.set_val_eq, show n - 1 = e.val + 1 by omega]
    exact h4
  · rename_i hge
    have : e1.val < last.val := by scalar_tac
    simp only [WP.spec_ok, BtInv]
    refine ⟨⟨?_, this⟩, by omega⟩
    rw [hback, Slice.set_val_eq, he1]
    exact h4

theorem topSum_le (a : List U32) {p q r s : Nat} (h1 : r ≤ p) (h2 : q ≤ s) :
    topSum a p q ≤ topSum a r s :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h1 h2)

theorem ready20 {a0 : List U32} {n : Nat} {a : Slice U32} {i b e i2 : Usize} {f : U32}
    (h : TreeInv a0 n a.val i.val b.val e.val) (hn : n ≤ a0.length) (hi : i.val + 2 ≤ n)
    (hf : f.val = (topAt a.val i.val + topAt a.val (i.val + 1)) * 1024) (hi2 : i2.val = i.val + 2) :
    Ready a0 n a i2 b f e.val := by
  have h1 := h.len
  have h2 := h.count
  have h3 := h.be
  refine ⟨by omega, by omega, fun v hv => ?_⟩
  rw [hi2]
  exact h.step20 hn hi v (by rw [hv, hf])

theorem ready11 {a0 : List U32} {n : Nat} {a : Slice U32} {i b e i1 b1 : Usize} {f w : U32}
    (h : TreeInv a0 n a.val i.val b.val e.val) (hn : n ≤ a0.length) (hi : i.val + 1 ≤ n)
    (hb : b.val + 1 ≤ e.val) (hw : w.val = e.val * 1024 + symAt a.val b.val)
    (hf : f.val = (topAt a.val i.val + topAt a.val b.val) * 1024) (hi1 : i1.val = i.val + 1)
    (hb1 : b1.val = b.val + 1) : Ready a0 n (a.set b w) i1 b1 f e.val := by
  have h1 := h.len
  have h2 := h.count
  have hs := symAt_set a.val b.val e.val w (by omega) hw
  refine ⟨by simp; omega, by omega, fun v hv => ?_⟩
  rw [hi1, hb1, Slice.set_val_eq]
  rw [Slice.set_val_eq, hs] at hv
  exact h.step11 hn hi hb w v hw (by rw [hv, hf])

theorem ready02 {a0 : List U32} {n : Nat} {a : Slice U32} {i b e b1 b2 : Usize} {f w w' : U32}
    (h : TreeInv a0 n a.val i.val b.val e.val) (hn : n ≤ a0.length) (hb : b.val + 2 ≤ e.val)
    (hw : w.val = e.val * 1024 + symAt a.val b.val)
    (hw' : w'.val = e.val * 1024 + symAt a.val (b.val + 1))
    (hf : f.val = (topAt a.val b.val + topAt a.val (b.val + 1)) * 1024) (hb1 : b1.val = b.val + 1)
    (hb2 : b2.val = b.val + 2) : Ready a0 n ((a.set b w).set b1 w') i b2 f e.val := by
  have h1 := h.len
  have h2 := h.count
  have h4 := h.leaves
  have hs1 := fun m => symAt_set a.val b.val m w (by omega) hw
  have hs := symAt_set (a.val.set b.val w) (b.val + 1) e.val w' (by simp; omega)
    ((hs1 (b.val + 1)).symm ▸ hw')
  refine ⟨by simp; omega, by omega, fun v hv => ?_⟩
  rw [hb2, Slice.set_val_eq, Slice.set_val_eq, hb1]
  rw [Slice.set_val_eq, Slice.set_val_eq, hb1, hs, hs1] at hv
  exact h.step02 hn hb w w' v hw hw' (by rw [hv, hf])

theorem getElem_eq_get! {a : Slice U32} {x : U32} {k : Nat} (hk : k < a.val.length)
    (h : x = a.val[k]) : x = a.val[k]! := by
  rw [h, List.Inhabited_getElem_eq_getElem! _ _ hk]

theorem freq_add (x y : U32) (h : x.val / 1024 + y.val / 1024 < 2 ^ 22) :
    ((x &&& 4294966272#u32) + (y &&& 4294966272#u32))
    ⦃ z => z.val = (x.val / 1024 + y.val / 1024) * 1024 ⦄ := by
  have h1 := u32_and_freq x
  have h2 := u32_and_freq y
  apply WP.spec_mono (U32.add_spec (by rw [h1, h2]; scalar_tac))
  intro z hz
  rw [hz, h1, h2]; omega

theorem ptr_word (e : Usize) (he : e.val < 1024) :
    ((UScalar.cast .U32 e : U32) <<< 10#u32)
    ⦃ p => ∀ y : U32, (p ||| (y &&& 1023#u32)).val = e.val * 1024 + y.val % 1024 ⦄ := by
  have hc : (UScalar.cast .U32 e : U32).val = e.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le he (by simp [UScalarTy.numBits])
  apply WP.spec_mono (u32_shl _ (by omega))
  intro p hp y
  rw [u32_or (by omega) (by rw [u32_and_mask]; omega), hp, hc, u32_and_mask]

/-- What the choice of the children returns: the array, `i`, `b` and the joint frequency. -/
def Chosen (a0 : List U32) (n e : Nat) : Slice U32 × Usize × Usize × U32 → Prop :=
  fun (a, i, b, f) => Ready a0 n a i b f e

theorem block02 {a0 : List U32} {n : Nat} {a : Slice U32} {i b e b1 b2 : Usize} {x : U32}
    (h : TreeInv a0 n a.val i.val b.val e.val) (hn : n ≤ a0.length) (hn' : n ≤ 1024)
    (hF : topSum a0 0 n < 2 ^ 22) (hb : b.val + 2 ≤ e.val) (hen : e.val < n)
    (hx : x = a.val[b.val]!) (hb1 : b1.val = b.val + 1) (hb2 : b2.val = b.val + 2) :
    (do
      let y ← Slice.index_usize a b1
      let f ← (x &&& 4294966272#u32) + (y &&& 4294966272#u32)
      let p ← (UScalar.cast .U32 e : U32) <<< 10#u32
      let a2 ← Slice.update a b (p ||| (x &&& 1023#u32))
      let q ← (UScalar.cast .U32 e : U32) <<< 10#u32
      let y' ← Slice.index_usize a2 b1
      let s ← Slice.update a2 b1 (q ||| (y' &&& 1023#u32))
      ok (s, i, b2, f)) ⦃ r => Chosen a0 n e.val r ⦄ := by
  have h1 := h.len
  have hf := h.freq
  have hs := topSum_le a.val (p := b.val) (q := b.val + 2) (r := b.val) (s := e.val) (le_refl _) hb
  rw [topSum_two] at hs
  step as ⟨y, hy⟩
  have hy := getElem_eq_get! (by omega) hy
  rw [hb1] at hy
  apply WP.spec_bind (freq_add x y (by
    rw [hx, hy]; simp only [topAt] at hs; omega))
  intro f hf
  apply WP.spec_bind (ptr_word e (by omega))
  intro p hp
  step as ⟨a2, ha2⟩
  apply WP.spec_bind (ptr_word e (by omega))
  intro q hq
  step as ⟨y', hy'⟩
  have hy' := getElem_eq_get! (by rw [ha2]; simp; omega) hy'
  step as ⟨s, hs⟩
  rw [ha2, Slice.set_val_eq, getElem!_set_ne' _ _ _ _ (by omega), hb1] at hy'
  rw [hs, ha2]
  exact ready02 h hn hb (by rw [hp, hx, symAt]) (by rw [hq, hy', symAt])
    (by rw [hf, hx, hy, topAt, topAt]) hb1 hb2

theorem block11 {a0 : List U32} {n : Nat} {a : Slice U32} {i b e : Usize} {x y : U32}
    (h : TreeInv a0 n a.val i.val b.val e.val) (hn : n ≤ a0.length) (hn' : n ≤ 1024)
    (hF : topSum a0 0 n < 2 ^ 22) (hi : i.val + 1 ≤ n) (hb : b.val + 1 ≤ e.val) (hen : e.val < n)
    (hx : x = a.val[i.val]!) (hy : y = a.val[b.val]!)
    {k : Slice U32 → U32 → Result (Slice U32 × Usize × Usize × U32)}
    (hk : ∀ s f, (∀ i1 b1 : Usize, i1.val = i.val + 1 → b1.val = b.val + 1 →
      Ready a0 n s i1 b1 f e.val) → k s f ⦃ r => Chosen a0 n e.val r ⦄) :
    (do
      let f ← (x &&& 4294966272#u32) + (y &&& 4294966272#u32)
      let p ← (UScalar.cast .U32 e : U32) <<< 10#u32
      let s ← Slice.update a b (p ||| (y &&& 1023#u32))
      k s f) ⦃ r => Chosen a0 n e.val r ⦄ := by
  have h1 := h.len
  have hf := h.freq
  have hs := topSum_le a.val (p := i.val) (q := i.val + 1) (r := i.val) (s := n) (le_refl _) hi
  have hs' := topSum_le a.val (p := b.val) (q := b.val + 1) (r := b.val) (s := e.val) (le_refl _) hb
  rw [topSum_one] at hs hs'
  apply WP.spec_bind (freq_add x y (by rw [hx, hy]; simp only [topAt] at hs hs'; omega))
  intro f hf
  apply WP.spec_bind (ptr_word e (by omega))
  intro p hp
  step as ⟨s, hs⟩
  apply hk
  intro i1 b1 hi1 hb1
  rw [hs]
  exact ready11 h hn hi hb (by rw [hp, hy, symAt]) (by rw [hf, hx, hy, topAt, topAt]) hi1 hb1

theorem bt_body_spec (a0 : List U32) (n : Nat) (a : Slice U32) (last i b e : Usize)
    (hlast : last.val + 1 = n) (hn : n ≤ a0.length) (hn' : n ≤ 1024) (hF : topSum a0 0 n < 2 ^ 22)
    (h : TreeInv a0 n a.val i.val b.val e.val) (he : e.val < last.val) :
    build_tree_loop.body last a i b e
    ⦃ r => match r with
      | ControlFlow.cont x => BtInv a0 n last x ∧ last.val - x.2.2.2.val < last.val - e.val
      | ControlFlow.done y => BtPost a0 n y ⦄ := by
  have h1 := h.len
  have h2 := h.count
  have h3 := h.be
  have h4 := h.leaves
  have hf := h.freq
  have twoLeaves : ∀ {x y : U32}, i.val < last.val → x = a.val[i.val]! → y = a.val[i.val + 1]! →
      (do
        let f ← (x &&& 4294966272#u32) + (y &&& 4294966272#u32)
        let i2 ← i + 2#usize
        let i9 ← Slice.index_usize a e
        let (_, index_mut_back) ← Slice.index_mut_usize a e
        let e1 ← e + 1#usize
        if e1 >= last
        then ok (ControlFlow.done (index_mut_back (f ||| (i9 &&& 1023#u32))))
        else ok (ControlFlow.cont (index_mut_back (f ||| (i9 &&& 1023#u32)), i2, b, e1)) :
          Result (ControlFlow (Slice U32 × Usize × Usize × Usize) (Slice U32)))
      ⦃ r => match r with
        | ControlFlow.cont x => BtInv a0 n last x ∧ last.val - x.2.2.2.val < last.val - e.val
        | ControlFlow.done y => BtPost a0 n y ⦄ := by
    intro x y hil hx hy
    have hs := topSum_le a.val (p := i.val) (q := i.val + 2) (r := i.val) (s := n) (le_refl _)
      (by omega)
    rw [topSum_two] at hs
    apply WP.spec_bind (freq_add x y (by rw [hx, hy]; simp only [topAt] at hs; omega))
    intro f hf
    step as ⟨i2, hi2⟩
    exact bt_tail a0 n a last i2 b e f hlast hn'
      (ready20 h hn (by omega) (by rw [hf, hx, hy, topAt, topAt]) hi2) he
  simp only [build_tree_loop.body, FREQ_MASK_eq, SYMBOL_MASK_eq, NUM_SYMBOL_BITS_eq, bind_ok, lift]
  split
  · rename_i hil
    have hil : i.val < last.val := by scalar_tac
    split
    · step as ⟨x, hx⟩
      step as ⟨i1, hi1⟩
      step as ⟨y, hy⟩
      exact twoLeaves hil (getElem_eq_get! (by omega) hx)
        (by rw [getElem_eq_get! (by omega) hy, hi1])
    · rename_i hbe
      have hbe : b.val < e.val :=
        lt_of_le_of_ne h3 fun h' => hbe (UScalar.eq_of_val_eq h')
      step as ⟨i1, hi1⟩
      step as ⟨y, hy⟩
      step as ⟨x, hx⟩
      have hx := getElem_eq_get! (by omega) hx
      split
      · step as ⟨z, hz⟩
        step as ⟨w, hw⟩
        exact twoLeaves hil (getElem_eq_get! (by omega) hz)
          (by rw [getElem_eq_get! (by omega) hw, hi1])
      · step as ⟨b2, hb2⟩
        apply WP.spec_bind (Pₘ := Chosen a0 n e.val)
        · split
          · rename_i hb2e
            have hb2e : b2.val ≤ e.val := by scalar_tac
            split
            · exfalso; scalar_tac
            · step as ⟨b1, hb1⟩
              step as ⟨y, hy⟩
              step as ⟨z, hz⟩
              split
              · exact block02 h hn hn' hF (by omega) (by omega) hx hb1 hb2
              · apply block11 h hn hn' hF (by omega) (by omega) (by omega)
                  (getElem_eq_get! (by omega) hz) hx
                intro s f hr
                exact (WP.spec_ok _).2 (hr _ _ hi1 hb1)
          · step as ⟨z, hz⟩
            apply block11 h hn hn' hF (by omega) (by omega) (by omega)
              (getElem_eq_get! (by omega) hz) hx
            intro s f hr
            step as ⟨b1, hb1⟩
            exact hr _ _ hi1 hb1
        · rintro ⟨a1, i8, b1, f⟩ hr
          exact bt_tail a0 n a1 last i8 b1 e f hlast hn' hr he
  · rename_i hil
    have hil : last.val ≤ i.val := by scalar_tac
    have hbe : b.val < e.val := by omega
    step as ⟨b2, hb2⟩
    apply WP.spec_bind (Pₘ := Chosen a0 n e.val)
    · split
      · rename_i hb2e
        have hb2e : b2.val ≤ e.val := by scalar_tac
        split
        · rename_i hi
          step as ⟨x, hx⟩
          step as ⟨b1, hb1⟩
          exact block02 h hn hn' hF (by omega) (by omega) (getElem_eq_get! (by omega) hx) hb1 hb2
        · rename_i hi
          have hi : i.val ≤ last.val := by scalar_tac
          step as ⟨b1, hb1⟩
          step as ⟨y, hy⟩
          step as ⟨z, hz⟩
          split
          · step as ⟨x, hx⟩
            exact block02 h hn hn' hF (by omega) (by omega) (getElem_eq_get! (by omega) hx) hb1 hb2
          · step as ⟨x, hx⟩
            apply block11 h hn hn' hF (by omega) (by omega) (by omega)
              (getElem_eq_get! (by omega) hz) (getElem_eq_get! (by omega) hx)
            intro s f hr
            step as ⟨i1, hi1⟩
            exact hr _ _ hi1 hb1
      · rename_i hb2e
        have hb2e : e.val < b2.val := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        apply block11 h hn hn' hF (by omega) (by omega) (by omega)
          (getElem_eq_get! (by omega) hx) (getElem_eq_get! (by omega) hy)
        intro s f hr
        step as ⟨i1, hi1⟩
        step as ⟨b1, hb1⟩
        exact hr _ _ hi1 hb1
    · rintro ⟨a1, i8, b1, f⟩ hr
      exact bt_tail a0 n a1 last i8 b1 e f hlast hn' hr he

/-- `build_tree` makes a tree in which every node below the root points up, the parents ascend and
no parent has more than two children. The low ten bits stay. -/
theorem build_tree_spec (a : Slice U32) (cnt : Usize) (h2 : 2 ≤ cnt.val)
    (hn : cnt.val ≤ a.val.length) (hn' : cnt.val ≤ 1024) (hF : topSum a.val 0 cnt.val < 2 ^ 22) :
    build_tree a cnt ⦃ a' => a'.val.length = a.val.length ∧ (∀ k, symAt a'.val k = symAt a.val k) ∧
      TreeFn (topAt a'.val) (cnt.val - 2) ⦄ := by
  unfold build_tree
  step as ⟨last, hlast⟩
  have key : build_tree_loop a last 0#usize 0#usize 0#usize ⦃ y => BtPost a.val cnt.val y ⦄ := by
    unfold build_tree_loop
    apply loop.spec_decr_nat (measure := fun x => last.val - x.2.2.2.val)
      (inv := BtInv a.val cnt.val last)
    · rintro ⟨a1, i, b, e⟩ ⟨h, he⟩
      apply WP.spec_mono (bt_body_spec a.val cnt.val a1 last i b e (by omega) hn hn' hF h he)
      rintro (x | y) h
      · exact h
      · exact h
    · exact ⟨TreeInv.init _ _, by simp; omega⟩
  apply WP.spec_mono key
  rintro a' ⟨i, b, h⟩
  exact ⟨h.len, h.sym, h.done (h.lt (by omega)) (by omega)⟩

end FloodProofsTerrioCodec
