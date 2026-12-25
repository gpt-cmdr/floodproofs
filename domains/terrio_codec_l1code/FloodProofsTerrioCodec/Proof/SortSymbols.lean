import FloodProofsTerrioCodec.Proof.BuildTree
import FloodProofsTerrioCodec.Proof.Sort

/-! Proof plan — `SortSymbols`: `sort_symbols`
Strategy: After `i` symbols the first `n` words are the packed entries `f * 1024 + s` of the symbols
that occur, and the others have length 0 (`SymInv`). The sort permutes those words; that it also
puts them in order is not used.
Definitions: `freqAt` · `usedList` · `entries` · `SymInv`
Lemmas: `usedList_succ` · `usedList_length_le` · `take_set_succ` · `sort_symbols_loop_spec` ·
`sort_model_perm` · `take_setSlice_zero` · `sort_symbols_spec` (all 7 proved; 0 open)
first_unjustified_step: that the model of `sort_unstable` in `Extracted/FunsExternal.lean` permutes
as `core`'s function does (compared by `insertion_sort_equals_sort_unstable`, not proved).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-- The frequency of symbol `s`. -/
def freqAt (freqs : List U32) (s : Nat) : Nat := (freqs[s]!).val

/-- The symbols below `i` that occur, ascending. -/
def usedList (f : Nat → Nat) (i : Nat) : List Nat := (List.range i).filter (fun s => f s ≠ 0)

/-- The entries `sort_symbols` writes for the symbols below `i`. -/
def entries (f : Nat → Nat) (i : Nat) : List Nat := (usedList f i).map (fun s => f s * 1024 + s)

theorem usedList_succ (f : Nat → Nat) (i : Nat) :
    usedList f (i + 1) = usedList f i ++ if f i ≠ 0 then [i] else [] := by
  unfold usedList
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : f i = 0 <;> simp [h]

theorem usedList_length_le (f : Nat → Nat) (i : Nat) : (usedList f i).length ≤ i := by
  refine le_trans (List.length_filter_le _ _) ?_
  rw [List.length_range]

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (v : α) (h : n < l.length) :
    (l.set n v).take (n + 1) = l.take n ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self h, List.take_set_of_le (le_refl n)]; rfl

/-- The state of the loop in `sort_symbols` before symbol `i`. -/
structure SymInv (freqs : List U32) (i : Nat) (lens : List U8) (cw : List U32) (n : Nat) : Prop where
  lens_len : lens.length = freqs.length
  cw_len : cw.length = freqs.length
  n_eq : n = (usedList (freqAt freqs) i).length
  unused : ∀ s, s < i → freqAt freqs s = 0 → (lens[s]!).val = 0
  ent : (cw.take n).map (fun x => x.val) = entries (freqAt freqs) i

theorem sort_symbols_loop_spec (freqs : Slice U32) (lens : Slice U8) (cw : Slice U32)
    (hN : freqs.val.length ≤ 1024) (hl : lens.val.length = freqs.val.length)
    (hc : cw.val.length = freqs.val.length)
    (hF : ∀ s, s < freqs.val.length → freqAt freqs.val s < 2 ^ 22) :
    sort_symbols_loop ⟨⟨freqs, 0⟩, 0#usize⟩ lens cw 0#usize
    ⦃ r => SymInv freqs.val freqs.val.length r.1.val r.2.1.val r.2.2.val ⦄ := by
  unfold sort_symbols_loop
  apply enum_loop (s := freqs)
    (inv := fun i (p : Slice U8 × Slice U32 × Usize) => i ≤ freqs.val.length ∧ SymInv freqs.val i p.1.val p.2.1.val p.2.2.val)
  · rintro i i' ⟨lens1, cw1, n⟩ hi hi' ⟨_, h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    have hnle := usedList_length_le (freqAt freqs.val) i.val
    have hfi := hF i.val hi
    simp only [sort_symbols_loop.body, enum_next_lt hi hi', bind_ok, uncurry_apply_pair,
      NUM_SYMBOL_BITS_eq, lift]
    split
    · rename_i hne
      have hne' : freqAt freqs.val i.val ≠ 0 := fun h => bne_iff_ne.1 hne (UScalar.eq_of_val_eq h)
      apply WP.spec_bind (u32_shl _ hfi)
      intro x hx
      have hcast : (UScalar.cast .U32 i : U32).val = i.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        exact lt_of_lt_of_le (by omega : i.val < 1024) (by simp [UScalarTy.numBits])
      step as ⟨s, hs⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, hi, h1, by rw [hs]; simpa using h2, ?_, fun s hs' hs'' => ?_, ?_⟩
      · simp only [hn1, usedList_succ, ite_eq_left hne', List.length_append, h3]; rfl
      · by_cases hsi : s = i.val
        · subst hsi; exact absurd hs'' hne'
        · exact h4 s (by omega) hs''
      · simp only
        rw [hs, hn1, Slice.set_val_eq, take_set_succ _ _ _ (by omega), List.map_append, h5, entries,
          entries, usedList_succ, List.map_append, ite_eq_left hne']
        congr 1
        simp only [List.map_cons, List.map_nil]
        rw [u32_or' (by omega) (by omega), hx, hcast]
        rfl
    · rename_i hne
      have hne' : freqAt freqs.val i.val = 0 := by
        by_contra h
        exact hne (bne_iff_ne.2 fun h' => h (by rw [freqAt, h']; rfl))
      step as ⟨s, hs⟩
      refine ⟨_, rfl, hi, by rw [hs]; simpa using h1, h2, ?_, fun s' hs' hs'' => ?_, ?_⟩
      · simp only [usedList_succ, hne', h3]; simp
      · rw [hs, Slice.set_val_eq]
        by_cases hsi : s' = i.val
        · subst hsi; rw [getElem!_set_eq' _ _ _ (by omega)]; rfl
        · rw [getElem!_set_ne' _ _ _ _ (fun h => hsi h.symm)]
          exact h4 s' (by omega) hs''
      · simp only [h5, entries, usedList_succ, hne']; simp
  · rintro i ⟨lens1, cw1, n⟩ hi ⟨hi', h⟩
    simp only [sort_symbols_loop.body, enum_next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, le_antisymm hi' hi ▸ h⟩
  · refine ⟨Nat.zero_le _, hl, hc, by simp [usedList], fun s hs => absurd hs (by omega), by simp [entries, usedList]⟩

theorem sort_model_perm (s : Slice U32) :
    ∃ r, core.slice.Slice.sort_unstable core.cmp.OrdU32 s = ok r ∧ r.val.Perm s.val := by
  obtain ⟨r, hr, hp, _⟩ := spec_exists_ok (insertion_sort_u32_spec s)
  exact ⟨r, by rw [← insertion_sort_eq_model, hr], hp⟩

theorem take_setSlice_zero {α : Type} (l s : List α) (h : s.length ≤ l.length) :
    (l.setSlice! 0 s).take s.length = s := by
  simp [List.setSlice!, h]

theorem sort_symbols_spec (freqs : Slice U32) (lens : Slice U8) (cw : Slice U32)
    (hN : freqs.val.length ≤ 1024) (hl : lens.val.length = freqs.val.length)
    (hc : cw.val.length = freqs.val.length)
    (hF : ∀ s, s < freqs.val.length → freqAt freqs.val s < 2 ^ 22) :
    sort_symbols freqs lens cw
    ⦃ n lens' cw' => lens'.val.length = freqs.val.length ∧ cw'.val.length = freqs.val.length ∧
      n.val = (usedList (freqAt freqs.val) freqs.val.length).length ∧
      (∀ s, s < freqs.val.length → freqAt freqs.val s = 0 → (lens'.val[s]!).val = 0) ∧
      ((cw'.val.take n.val).map (fun x => x.val)).Perm (entries (freqAt freqs.val) freqs.val.length) ⦄ := by
  unfold sort_symbols
  simp only [core.slice.Slice.iter, bind_ok, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  apply WP.spec_bind (sort_symbols_loop_spec freqs lens cw hN hl hc hF)
  rintro ⟨lens1, cw1, n⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  have hnle := usedList_length_le (freqAt freqs.val) freqs.val.length
  simp only [uncurry_apply_pair]
  step as ⟨s, back, hs, hslen, hback⟩
  obtain ⟨s1, hs1, hp⟩ := sort_model_perm s
  rw [hs1, bind_ok]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  have hlen : s1.val.length = n.val := by rw [hp.length_eq]; exact hslen
  have htake : (back s1).val.take n.val = s1.val := by
    rw [hback, ← hlen]
    exact take_setSlice_zero _ _ (by omega)
  refine ⟨h1, by rw [hback, List.length_setSlice!, h2], h3, h4, ?_⟩
  rw [htake, ← h5]
  have : s.val = cw1.val.take n.val := by rw [hs]; simp [List.slice]
  rw [← this]
  exact hp.map _

end FloodProofsTerrioCodec
