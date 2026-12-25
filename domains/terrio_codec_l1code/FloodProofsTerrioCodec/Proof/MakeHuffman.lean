import FloodProofsTerrioCodec.Proof.PrefixFree
import FloodProofsTerrioCodec.Proof.Decode

/-! Proof plan — `MakeHuffman`: `make_huffman_code`
Strategy: Composition: sort, tree, counts, codewords. `GoodCode` collects what the headline theorems
say about the result. With fewer than two used symbols the function returns early with the codes 0
and 1, one bit each (`TwoCodes`).
Definitions: `GoodCode`
Lemmas: `usedCount_eq` · `make_huffman_code_spec` (all 2 proved; 0 open)
first_unjustified_step: `HuffmanArgs`, which terrio's calls have to satisfy (`Proof/Huffman.lean`).
Inside the function: the model of `sort_unstable` (`Proof/SortSymbols.lean`), then that the lowered
`compute_length_counts` does what terrio's text does (compared by `check` in
`rust_src/src/huffman/tests.rs`, not proved); `make_huffman_code` itself differs from terrio's text
only in calling it.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-- Everything the theorems about `make_huffman_code` need. -/
structure GoodCode (M : Nat) (freqs : List U32) (lens : List U8) (cw : List U32) : Prop where
  lens_len : lens.length = freqs.length
  cw_len : cw.length = freqs.length
  le : ∀ s, s < freqs.length → (lens[s]!).val ≤ M
  used : ∀ s, s < freqs.length → (freqs[s]!).val ≠ 0 → 1 ≤ (lens[s]!).val
  unused : 2 ≤ usedCount freqs → ∀ s, s < freqs.length → (freqs[s]!).val = 0 → (lens[s]!).val = 0
  few : usedCount freqs < 2 → ∀ s, s < freqs.length → (lens[s]!).val ≤ 1
  kraft : kraftSum M lens = 2 ^ M
  canonical : Canonical lens cw

theorem usedCount_eq (freqs : List U32) :
    usedCount freqs = (usedList (freqAt freqs) freqs.length).length :=
  (usedList_length _).symm

theorem make_huffman_code_spec {M : U32} {freqs cw : Slice U32} {lens : Slice U8}
    (h : HuffmanArgs M freqs lens cw) :
    make_huffman_code M freqs lens cw
    ⦃ lens' cw' => GoodCode M.val freqs.val lens'.val cw'.val ⦄ := by
  obtain ⟨⟨hN2, hN⟩, hl, hc, hM, hF, hfit⟩ := h
  have hFs : ∀ s, s < freqs.val.length → freqAt freqs.val s < 2 ^ 22 := fun s hs =>
    lt_of_le_of_lt (Finset.single_le_sum (f := freqAt freqs.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hs)) hF
  unfold make_huffman_code
  apply WP.spec_bind (sort_symbols_spec freqs lens cw hN hl hc hFs)
  rintro ⟨n, lens1, cw1⟩ ⟨h1, h2, h3, h4, h5⟩
  have hnN := usedList_length_le (freqAt freqs.val) freqs.val.length
  have hsym := symMap_of_perm hN (by omega) h5
  have htop := tops_of_perm hN (by omega) h5
  simp only [uncurry_apply_pair]
  split
  · rename_i hn2
    have hn2 : n.val < 2 := by scalar_tac
    have hsymspec : (if (n != 0#usize) = true then do
          let i ← Slice.index_usize cw1 0#usize
          let i1 ← SYMBOL_MASK
          let i2 ← lift (i &&& i1)
          ok (UScalar.cast UScalarTy.Usize i2)
        else ok 0#usize) ⦃ y => y.val < freqs.val.length ∧
          ∀ s, s < freqs.val.length → freqAt freqs.val s ≠ 0 → s = y.val ⦄ := by
      split
      · rename_i hn0
        have hn0 : 0 < n.val := by
          rcases Nat.eq_zero_or_pos n.val with h | h
          · exact absurd (UScalar.eq_of_val_eq h) (bne_iff_ne.1 hn0)
          · exact h
        simp only [SYMBOL_MASK_eq, lift, bind_ok]
        step as ⟨x, hx⟩
        have hx := getElem_eq_get! (by omega) hx
        have hv : (UScalar.cast .Usize (x &&& 1023#u32)).val = symAt cw1.val 0 := by
          rw [u32_to_usize, u32_and_mask, hx]; rfl
        rw [hv]
        refine ⟨(hsym.lt 0 hn0).1, fun s hs hu => ?_⟩
        obtain ⟨p, hp, rfl⟩ := hsym.surj s hs hu
        rw [show p = 0 by omega]
      · rename_i hn0
        have hn0 : n.val = 0 := by
          by_contra h
          exact hn0 (bne_iff_ne.2 fun h' => h (by rw [h']; rfl))
        simp only [WP.spec_ok]
        refine ⟨by simp; omega, fun s hs hu => ?_⟩
        obtain ⟨p, hp, _⟩ := hsym.surj s hs hu
        omega
    apply WP.spec_bind hsymspec
    rintro y ⟨hy1, hy2⟩
    have hzspec : (if (y != 0#usize) = true then ok y else ok 1#usize)
        ⦃ z => 0 < z.val ∧ z.val < freqs.val.length ∧
          ∀ s, s < freqs.val.length → freqAt freqs.val s ≠ 0 → s = 0 ∨ s = z.val ⦄ := by
      split
      · rename_i h0
        simp only [WP.spec_ok]
        refine ⟨?_, hy1, fun s hs hu => Or.inr (hy2 s hs hu)⟩
        rcases Nat.eq_zero_or_pos y.val with h | h
        · exact absurd (UScalar.eq_of_val_eq h) (bne_iff_ne.1 h0)
        · exact h
      · rename_i h0
        have h0 : y.val = 0 := by
          by_contra h
          exact h0 (bne_iff_ne.2 fun h' => h (by rw [h']; rfl))
        simp only [WP.spec_ok]
        exact ⟨by simp, by simp; omega, fun s hs hu => Or.inl ((hy2 s hs hu).trans h0)⟩
    apply WP.spec_bind hzspec
    rintro z ⟨hz1, hz2, hz3⟩
    step as ⟨cw2, hcw2⟩
    step as ⟨lens2, hlens2⟩
    step as ⟨cw3, hcw3⟩
    step as ⟨lens3, hlens3⟩
    have hL : lens3.val = (lens1.val.set 0 1#u8).set z.val 1#u8 := by
      rw [hlens3, hlens2, Slice.set_val_eq, Slice.set_val_eq]; rfl
    have hC : cw3.val = (cw1.val.set 0 0#u32).set z.val 1#u32 := by
      rw [hcw3, hcw2, Slice.set_val_eq, Slice.set_val_eq]; rfl
    have hT : TwoCodes z.val lens3.val cw3.val := by
      refine ⟨hz1, by rw [hL]; simpa [h1] using hz2, ?_, ?_, fun s hs hs0 hsz => ?_, ?_, ?_⟩
      · rw [hL, getElem!_set_ne' _ _ _ _ (by omega), getElem!_set_eq' _ _ _ (by omega)]; rfl
      · rw [hL, getElem!_set_eq' _ _ _ (by simpa [h1] using hz2)]; rfl
      · have hsN : s < freqs.val.length := by simpa [hL, h1] using hs
        rw [hL, getElem!_set_ne' _ _ _ _ (fun h => hsz h.symm),
          getElem!_set_ne' _ _ _ _ (fun h => hs0 h.symm)]
        apply h4 s hsN
        by_contra hu
        rcases hz3 s hsN hu with h | h
        · exact hs0 h
        · exact hsz h
      · rw [hC, getElem!_set_ne' _ _ _ _ (by omega), getElem!_set_eq' _ _ _ (by omega)]; rfl
      · rw [hC, getElem!_set_eq' _ _ _ (by simpa [h2] using hz2)]; rfl
    have hl3 : lens3.val.length = freqs.val.length := by simp [hlens3, hlens2, h1]
    have hle : ∀ s, s < freqs.val.length → (lens3.val[s]!).val ≤ 1 := fun s hs => by
      by_cases hs0 : s = 0
      · rw [hs0, hT.len0]
      · by_cases hsz : s = z.val
        · rw [hsz, hT.lenz]
        · rw [hT.other s (by omega) hs0 hsz]; exact Nat.zero_le _
    refine ⟨hl3, by simp [hcw3, hcw2, h2], fun s hs => le_trans (hle s hs) hM.1, fun s hs hu => ?_,
      fun h => ?_, fun _ => hle, hT.kraftSum hM.1, hT.canonical⟩
    · rcases hz3 s hs hu with h | h
      · rw [h, hT.len0]
      · rw [h, hT.lenz]
    · rw [usedCount_eq] at h; omega
  · rename_i hn2
    have hn2 : 2 ≤ n.val := by scalar_tac
    apply WP.spec_bind (build_tree_spec cw1 n hn2 (by omega) (by omega)
      (by rw [topSum, ← Finset.range_eq_Ico, htop]; exact hF))
    rintro cw2 ⟨h6, h7, h8⟩
    step as ⟨r, hr⟩
    apply WP.spec_bind (compute_length_counts_spec cw2 r _ M (by rw [hr]; exact h8) (by omega) hM
      (by rw [usedCount_eq] at hfit; omega))
    rintro ⟨cw3, lc⟩ ⟨hd, hcnt⟩
    have hsame : symAt cw3.val = symAt cw1.val := funext fun k => by rw [hd.sym k, h7 k]
    have hlen := hd.len
    simp only [uncurry_apply_pair]
    apply WP.spec_bind (gen_codewords_spec (t := n.val) (used := fun s => freqAt freqs.val s ≠ 0)
      cw3 lens1 lc M (by rw [hsame, h1]; exact hsym) (by omega) (by omega) (by omega) hM hcnt.kraft
      (by rw [hcnt.total]; omega) (fun s hs hu => h4 s (by omega) (not_not.1 hu)))
    rintro ⟨cw4, lens2⟩ ⟨h9, h10, h11, h12, h13⟩
    simp only [uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨by omega, by omega, fun s hs => ?_, fun s hs hu => ((h11 s (by omega)).1 hu).1,
      fun _ s hs hu => (h11 s (by omega)).2 (not_not.2 hu),
      fun h => absurd h (by rw [usedCount_eq]; omega), h12, h13⟩
    by_cases hu : freqAt freqs.val s = 0
    · rw [(h11 s (by omega)).2 (not_not.2 hu)]; exact Nat.zero_le _
    · exact ((h11 s (by omega)).1 hu).2

end FloodProofsTerrioCodec
