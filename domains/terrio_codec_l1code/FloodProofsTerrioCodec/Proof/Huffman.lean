import FloodProofsTerrioCodec.Proof.MakeHuffman

/-! Proof plan — `Huffman`: headline theorems H1 to H5
Strategy: Each headline theorem restates a specification of the files before it, or a part of
`GoodCode`. `compute_length_counts_needs_tree` runs one iteration of the extracted loop on
`[5120, 0, 0, 0]`: the parent index 5 lies outside the slice, so the function cannot return.
Lemmas: `insertion_sort_u32_sorted_perm` · `insertion_sort_u32_eq_sort_model` · `build_tree_parents`
· `compute_length_counts_kraft_exact` · `make_huffman_code_length_bound_and_kraft` ·
`make_huffman_code_canonical` · `GoodCode.prefixFree` · `make_huffman_code_prefix_free` ·
`make_huffman_code_canonical_codes_fit` · `decode_symbol_left_inverse` · `of_ok` · `bind_eq_ok` ·
`index_lt_of_ok` · `compute_length_counts_needs_tree` (all 14 proved; 0 open)
first_unjustified_step: that terrio's calls satisfy `HuffmanArgs`, above all that the frequencies
add up to less than `2 ^ 22`: beyond that `sort_symbols` can lose bits when it packs them (read off
terrio's text; `README.md`, "What Lean Does NOT Prove"). The next ones, in the order in which
`make_huffman_code` runs: the model of `sort_unstable` in `Extracted/FunsExternal.lean`; that the
lowered `compute_length_counts` does what terrio's text does (compared by `cargo test` on small and
random frequency tables, not proved); the model of `u32::reverse_bits`. Under all of these: that
Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate the crate faithfully (trusted,
not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

theorem insertion_sort_u32_sorted_perm (s : Slice U32) :
    insertion_sort_u32 s ⦃ r => r.val.Perm s.val ∧ Ascending r.val ⦄ :=
  WP.spec_mono (insertion_sort_u32_spec s) fun _ h => ⟨h.1, h.2.pairwise⟩

theorem insertion_sort_u32_eq_sort_model (s : Slice U32) :
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s = insertion_sort_u32 s :=
  (insertion_sort_eq_model s).symm

theorem build_tree_parents {a : Slice U32} {n : Usize} (h : BuildTreeArgs a n) :
    build_tree a n
    ⦃ a' => a'.val.length = a.val.length ∧ (∀ k, symAt a'.val k = symAt a.val k) ∧
      TreeFn (topAt a'.val) (n.val - 2) ⦄ :=
  build_tree_spec a n h.two_le h.le_len h.le_symbols
    (by rw [topSum, ← Finset.range_eq_Ico]; exact h.total)

theorem compute_length_counts_kraft_exact {a : Slice U32} {root : Usize} {maxLen : U32}
    (h : LengthCountArgs a root maxLen) (lc : Array U32 16#usize) :
    compute_length_counts a root lc maxLen
    ⦃ a' lc' => kraft maxLen.val (cnt lc') = 2 ^ maxLen.val ∧
      total maxLen.val (cnt lc') = root.val + 2 ∧
      (∀ l, l = 0 ∨ maxLen.val < l → cnt lc' l = 0) ∧
      a'.val.length = a.val.length ∧ (∀ k, symAt a'.val k = symAt a.val k) ⦄ := by
  apply WP.spec_mono (compute_length_counts_spec a root lc maxLen h.tree h.root_lt h.maxLen_ok h.fits)
  rintro ⟨a', lc'⟩ ⟨hd, hc⟩
  refine ⟨hc.kraft, hc.total, fun l hl => ?_, hd.len, hd.sym⟩
  rcases hl with rfl | hl
  · exact hc.zero
  · exact hc.high l hl

theorem make_huffman_code_length_bound_and_kraft {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => lens'.val.length = freqs.val.length ∧ cw'.val.length = freqs.val.length ∧
      (∀ s, s < freqs.val.length → (lens'.val[s]!).val ≤ maxLen.val) ∧
      (∀ s, s < freqs.val.length → (freqs.val[s]!).val ≠ 0 → 1 ≤ (lens'.val[s]!).val) ∧
      (2 ≤ usedCount freqs.val →
        ∀ s, s < freqs.val.length → (freqs.val[s]!).val = 0 → (lens'.val[s]!).val = 0) ∧
      (usedCount freqs.val < 2 → ∀ s, s < freqs.val.length → (lens'.val[s]!).val ≤ 1) ∧
      kraftSum maxLen.val lens'.val = 2 ^ maxLen.val ⦄ :=
  WP.spec_mono (make_huffman_code_spec h) fun _ g =>
    ⟨g.lens_len, g.cw_len, g.le, g.used, g.unused, g.few, g.kraft⟩

theorem make_huffman_code_canonical {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => Canonical lens'.val cw'.val ⦄ :=
  WP.spec_mono (make_huffman_code_spec h) fun _ g => g.canonical

theorem GoodCode.prefixFree {M : Nat} {freqs cw : List U32} {lens : List U8}
    (g : GoodCode M freqs lens cw) : PrefixFree lens cw :=
  g.canonical.prefixFree (fun s hs => g.le s (g.lens_len ▸ hs)) (le_of_eq g.kraft)

theorem make_huffman_code_prefix_free {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => PrefixFree lens'.val cw'.val ⦄ :=
  WP.spec_mono (make_huffman_code_spec h) fun _ g => g.prefixFree

theorem make_huffman_code_canonical_codes_fit {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => Canonical lens'.val cw'.val ∧
      ∀ s, s < lens'.val.length → 0 < (lens'.val[s]!).val →
        firstCode (fun l => lenCount lens'.val l lens'.val.length) (lens'.val[s]!).val
          + lenCount lens'.val (lens'.val[s]!).val s < 2 ^ (lens'.val[s]!).val ⦄ :=
  WP.spec_mono (make_huffman_code_spec h) fun _ g =>
    ⟨g.canonical, canonical_code_lt (fun s hs => g.le s (g.lens_len ▸ hs)) (le_of_eq g.kraft)⟩

theorem decode_symbol_left_inverse {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => ∀ (s : Usize) (bits : U32), s.val < freqs.val.length →
      0 < (lens'.val[s.val]!).val →
      bits.val % 2 ^ (lens'.val[s.val]!).val = (cw'.val[s.val]!).val →
      decode_symbol bits lens' cw' maxLen = ok (some (s, lens'.val[s.val]!)) ⦄ :=
  WP.spec_mono (make_huffman_code_spec h) fun x g s bits hs h0 hb =>
    decode_symbol_spec bits maxLen x.1 x.2 h.maxLen_ok.2 (g.cw_len.trans g.lens_len.symm)
      g.prefixFree s (g.lens_len ▸ hs) h0 (g.le _ hs) hb

/-! ### Without the tree -/

theorem of_ok {α : Type} {m : Result α} {P : α → Prop} {y : α} (h : m ⦃ P ⦄) (hy : m = ok y) : P y := by
  obtain ⟨y', hy', hP⟩ := spec_exists_ok h
  have : y = y' := by simpa [hy] using hy'
  exact this ▸ hP

theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {r : β}
    (h : Std.bind m k = ok r) : ∃ y, m = ok y ∧ k y = ok r := by
  cases m with
  | ret y => exact ⟨y, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

theorem index_lt_of_ok {s : Slice U32} {i : Usize} {x : U32} (h : Slice.index_usize s i = ok x) :
    i.val < s.val.length := by
  by_contra hge
  have : s[i]? = none := by simp; omega
  simp [Slice.index_usize, this] at h

theorem compute_length_counts_needs_tree :
    ∃ (a : Slice U32) (root : Usize) (maxLen : U32),
      root.val < a.val.length ∧ (1 ≤ maxLen.val ∧ maxLen.val ≤ 15) ∧
      root.val + 2 ≤ 2 ^ maxLen.val ∧
      ∀ lc r, compute_length_counts a root lc maxLen ≠ ok r := by
  refine ⟨words4 5120#u32 0#u32 0#u32 0#u32, 1#usize, 2#u32, by simp [words4], by simp, by simp,
    fun lc r h => ?_⟩
  unfold compute_length_counts at h
  simp only [lift, bind_ok, SYMBOL_MASK_eq, Array.to_slice_mut] at h
  obtain ⟨s1, _, h⟩ := bind_eq_ok h
  obtain ⟨a1, _, h⟩ := bind_eq_ok h
  obtain ⟨x, _, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  have hs2 := of_ok (Slice.update_spec _ _ _ (by simp [words4])) hs2
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default] at hit
  have hit : it = ⟨{ start := 0#usize, «end» := 1#usize }⟩ := by simpa using hit.symm
  subst hit
  unfold compute_length_counts_loop at h
  rw [loop] at h
  obtain ⟨c, hc, _⟩ := bind_eq_ok h
  simp only [compute_length_counts_loop.body, rev_next_succ (k := 1#usize) (k' := 0#usize) rfl,
    bind_ok, uncurry_apply_pair, NUM_SYMBOL_BITS_eq, lift] at hc
  obtain ⟨p, hp, hc⟩ := bind_eq_ok hc
  obtain ⟨q, hq, hc⟩ := bind_eq_ok hc
  obtain ⟨u, hu, _⟩ := bind_eq_ok hc
  have hp : p = 5120#u32 := by
    have := of_ok (Slice.index_usize_spec s2 0#usize (by simp [hs2, words4])) hp
    rw [this]
    simp [hs2, words4]
  have hq := of_ok (u32_top p) hq
  have hlt := index_lt_of_ok hu
  rw [u32_to_usize, hq, hp, hs2] at hlt
  simp [words4] at hlt

end FloodProofsTerrioCodec
