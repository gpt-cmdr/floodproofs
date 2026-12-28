import FloodProofsTerrioCodec.Proof.LenCounts

/-! Proof plan — `TreeInv`: the invariant of `build_tree`
Strategy: `e` nodes are made; `i` leaves and `b` of the nodes have a parent. Parents lie above their
children, ascend, and have at most two. The frequencies still in play add up to the total of the
leaves, so no sum outgrows its 22 bits. `step20`, `step11` and `step02` are the three choices: two
leaves, one of each, two nodes.
Definitions: `topSum` · `TreeInv`
Lemmas: `topSum_split` · `topSum_congr` · `topSum_zero` · `topSum_one` · `topSum_two` ·
`TreeInv.init` · `TreeInv.step` · `topAt_set_eq` · `symAt_set` · `symAt_lt` · `TreeInv.step20` ·
`TreeInv.step11` · `TreeInv.step02` · `TreeInv.done` (all 14 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that the extracted loop takes these steps is `Proof/BuildTree.lean`.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-- The sum of the high parts of entries `p..q`. -/
def topSum (a : List U32) (p q : Nat) : Nat := ∑ m ∈ Finset.Ico p q, topAt a m

theorem topSum_split (a : List U32) {p q r : Nat} (h1 : p ≤ q) (h2 : q ≤ r) :
    topSum a p q + topSum a q r = topSum a p r := Finset.sum_Ico_consecutive _ h1 h2

theorem topSum_congr {a a' : List U32} {p q : Nat} (h : ∀ m, p ≤ m → m < q → a'[m]! = a[m]!) :
    topSum a' p q = topSum a p q :=
  Finset.sum_congr rfl fun m hm => by
    rw [Finset.mem_Ico] at hm; rw [topAt, h m hm.1 hm.2, topAt]

theorem topSum_zero (a : List U32) (p : Nat) : topSum a p (p + 0) = 0 := by
  rw [topSum, Nat.add_zero, Finset.Ico_self, Finset.sum_empty]

theorem topSum_one (a : List U32) (p : Nat) : topSum a p (p + 1) = topAt a p := by
  rw [topSum, Finset.sum_Ico_succ_top (le_refl p), Finset.Ico_self, Finset.sum_empty, Nat.zero_add]

theorem topSum_two (a : List U32) (p : Nat) : topSum a p (p + 2) = topAt a p + topAt a (p + 1) := by
  rw [← topSum_split a (Nat.le_succ p) (by omega : p + 1 ≤ p + 2), topSum_one, topSum_one]

/-- The state of `build_tree`: of the `n` leaves `i` are used, of the `e` internal nodes made so
far `b` have a parent. -/
structure TreeInv (a0 : List U32) (n : Nat) (a : List U32) (i b e : Nat) : Prop where
  len : a.length = a0.length
  count : i + b = 2 * e
  be : b ≤ e
  leaves : i ≤ n
  freq : topSum a i n + topSum a b e = topSum a0 0 n
  sym : ∀ k, symAt a k = symAt a0 k
  up : ∀ k, k < b → k < topAt a k ∧ topAt a k < e
  mono : ∀ k, k + 1 < b → topAt a k ≤ topAt a (k + 1)
  two : ∀ k, k + 2 < b → topAt a k < topAt a (k + 2)

theorem TreeInv.init (a0 : List U32) (n : Nat) : TreeInv a0 n a0 0 0 0 :=
  ⟨rfl, rfl, le_refl _, Nat.zero_le _, by simp [topSum], fun _ => rfl, fun k hk => absurd hk (by omega),
    fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩

/-- One new node `e`: `ki` leaves and `kb` internal nodes become its children. -/
theorem TreeInv.step {a0 a a' : List U32} {n i b e ki kb : Nat} (h : TreeInv a0 n a i b e)
    (hk : ki + kb = 2) (hi : i + ki ≤ n) (hb : b + kb ≤ e) (hlen : a'.length = a.length)
    (hpar : ∀ m, b ≤ m → m < b + kb → topAt a' m = e)
    (hnew : topAt a' e = topSum a i (i + ki) + topSum a b (b + kb))
    (hsym : ∀ m, symAt a' m = symAt a m)
    (hsame : ∀ m, (m < b ∨ b + kb ≤ m) → m ≠ e → a'[m]! = a[m]!) :
    TreeInv a0 n a' (i + ki) (b + kb) (e + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have old : ∀ k, k < b → topAt a' k = topAt a k := fun k hk => by
    rw [topAt, hsame k (Or.inl hk) (by omega), topAt]
  refine ⟨by omega, by omega, by omega, hi, ?_, fun k => by rw [hsym, h6], fun k hkb => ?_,
    fun k hkb => ?_, fun k hkb => ?_⟩
  · have e1 : topSum a' (i + ki) n = topSum a (i + ki) n :=
      topSum_congr fun m hm _ => hsame m (Or.inr (by omega)) (by omega)
    have e2 : topSum a' (b + kb) e = topSum a (b + kb) e :=
      topSum_congr fun m hm hm' => hsame m (Or.inr hm) (by omega)
    have e3 := topSum_split a' (p := b + kb) (q := e) (r := e + 1) hb (by omega)
    have e4 := topSum_split a (p := i) (q := i + ki) (r := n) (by omega) hi
    have e5 := topSum_split a (p := b) (q := b + kb) (r := e) (by omega) hb
    rw [topSum_one] at e3
    omega
  · by_cases hkb' : k < b
    · rw [old k hkb']
      have := h7 k hkb'
      omega
    · rw [hpar k (by omega) hkb]; omega
  · by_cases hk1 : k + 1 < b
    · rw [old k (by omega), old (k + 1) hk1]; exact h8 k hk1
    · rw [hpar (k + 1) (by omega) hkb]
      by_cases hk2 : k < b
      · rw [old k hk2]; exact le_of_lt (h7 k hk2).2
      · rw [hpar k (by omega) (by omega)]
  · by_cases hk1 : k + 2 < b
    · rw [old k (by omega), old (k + 2) hk1]; exact h9 k hk1
    · rw [hpar (k + 2) (by omega) hkb, old k (by omega)]
      exact (h7 k (by omega)).2

theorem topAt_set_eq (a : List U32) (k : Nat) (v : U32) (hk : k < a.length) {t s : Nat}
    (hv : v.val = t * 1024 + s) (hs : s < 1024) : topAt (a.set k v) k = t := by
  rw [topAt, getElem!_set_eq' _ _ _ hk, hv]; omega

theorem symAt_set (a : List U32) (k m : Nat) (v : U32) (hk : k < a.length) {t : Nat}
    (hv : v.val = t * 1024 + symAt a k) : symAt (a.set k v) m = symAt a m := by
  by_cases h : m = k
  · subst h
    have : symAt a m < 1024 := Nat.mod_lt _ (by norm_num)
    rw [symAt, getElem!_set_eq' _ _ _ hk, hv]; omega
  · rw [symAt, getElem!_set_ne' _ _ _ _ (fun h' => h h'.symm), symAt]

theorem symAt_lt (a : List U32) (k : Nat) : symAt a k < 1024 := Nat.mod_lt _ (by norm_num)

variable {a0 a : List U32} {n i b e : Nat}

/-- Two leaves. -/
theorem TreeInv.step20 (h : TreeInv a0 n a i b e) (hn : n ≤ a0.length) (hi : i + 2 ≤ n) (v : U32)
    (hv : v.val = (topAt a i + topAt a (i + 1)) * 1024 + symAt a e) :
    TreeInv a0 n (a.set e v) (i + 2) b (e + 1) := by
  have hl := h.len
  have h2 := h.count
  have h3 := h.be
  have he : e < a.length := by omega
  refine h.step (ki := 2) (kb := 0) rfl hi (by omega) (by simp) (fun m h1 h2 => by omega) ?_
    (fun m => symAt_set a e m v he hv) (fun m _ hm => getElem!_set_ne' _ _ _ _ (fun h' => hm h'.symm))
  rw [topAt_set_eq a e v he hv (symAt_lt _ _), topSum_two, topSum_zero]
  exact (Nat.add_zero _).symm

/-- A leaf and an internal node. -/
theorem TreeInv.step11 (h : TreeInv a0 n a i b e) (hn : n ≤ a0.length) (hi : i + 1 ≤ n)
    (hb : b + 1 ≤ e) (w v : U32) (hw : w.val = e * 1024 + symAt a b)
    (hv : v.val = (topAt a i + topAt a b) * 1024 + symAt a e) :
    TreeInv a0 n ((a.set b w).set e v) (i + 1) (b + 1) (e + 1) := by
  have hl := h.len
  have h2 := h.count
  have he : e < (a.set b w).length := by simp; omega
  have hbl : b < a.length := by omega
  have hs : symAt (a.set b w) e = symAt a e := symAt_set a b e w hbl hw
  refine h.step (ki := 1) (kb := 1) rfl hi hb (by simp) (fun m h1 h2 => ?_) ?_ (fun m => ?_)
    (fun m hm hm' => ?_)
  · obtain rfl : m = b := by omega
    rw [topAt, getElem!_set_ne' _ _ _ _ (by omega), ← topAt,
      topAt_set_eq a m w hbl hw (symAt_lt _ _)]
  · rw [topAt_set_eq _ e v he hv (symAt_lt _ _), topSum_one, topSum_one]
  · rw [symAt_set _ e m v he (hs ▸ hv), symAt_set a b m w hbl hw]
  · rw [getElem!_set_ne' _ _ _ _ (fun h' => hm' h'.symm), getElem!_set_ne' _ _ _ _ (by omega)]

/-- Two internal nodes. -/
theorem TreeInv.step02 (h : TreeInv a0 n a i b e) (hn : n ≤ a0.length)
    (hb : b + 2 ≤ e) (w w' v : U32) (hw : w.val = e * 1024 + symAt a b)
    (hw' : w'.val = e * 1024 + symAt a (b + 1))
    (hv : v.val = (topAt a b + topAt a (b + 1)) * 1024 + symAt a e) :
    TreeInv a0 n (((a.set b w).set (b + 1) w').set e v) i (b + 2) (e + 1) := by
  have hl := h.len
  have h2 := h.count
  have h4 := h.leaves
  have hbl : b < a.length := by omega
  have hbl' : b + 1 < (a.set b w).length := by simp; omega
  have he : e < ((a.set b w).set (b + 1) w').length := by simp; omega
  have hs1 : ∀ m, symAt (a.set b w) m = symAt a m := fun m => symAt_set a b m w hbl hw
  have hs2 : ∀ m, symAt ((a.set b w).set (b + 1) w') m = symAt a m := fun m => by
    rw [symAt_set _ (b + 1) m w' hbl' ((hs1 (b + 1)).symm ▸ hw'), hs1]
  refine h.step (ki := 0) (kb := 2) rfl (by omega) hb (by simp) (fun m h1 h2 => ?_) ?_ (fun m => ?_)
    (fun m hm hm' => ?_)
  · rw [topAt, getElem!_set_ne' _ _ _ _ (by omega), ← topAt]
    by_cases hm : m = b
    · subst hm
      rw [topAt, getElem!_set_ne' _ _ _ _ (by omega), ← topAt,
        topAt_set_eq a m w hbl hw (symAt_lt _ _)]
    · obtain rfl : m = b + 1 := by omega
      rw [topAt_set_eq _ (b + 1) w' hbl' hw' (symAt_lt _ _)]
  · rw [topAt_set_eq _ e v he hv (symAt_lt _ _), topSum_two, topSum_zero, Nat.zero_add]
  · rw [symAt_set _ e m v he ((hs2 e).symm ▸ hv), hs2]
  · rw [getElem!_set_ne' _ _ _ _ (fun h' => hm' h'.symm), getElem!_set_ne' _ _ _ _ (by omega),
      getElem!_set_ne' _ _ _ _ (by omega)]

/-- The last node made is the root. -/
theorem TreeInv.done (h : TreeInv a0 n a i b e) (hbe : b < e) (hn : e + 1 = n) :
    TreeFn (topAt a) (n - 2) := by
  obtain ⟨_, h2, _, h4, _, _, h7, h8, h9⟩ := h
  obtain rfl : b = n - 2 := by omega
  exact ⟨fun k hk => ⟨(h7 k hk).1, by have := (h7 k hk).2; omega⟩, h8, h9⟩

end FloodProofsTerrioCodec
