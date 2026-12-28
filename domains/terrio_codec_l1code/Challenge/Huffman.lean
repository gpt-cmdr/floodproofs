import FloodProofsTerrioCodec.Spec.Huffman
import FloodProofsTerrioCodec.Spec.Predictor

/-! `L1-code` challenge `Huffman`: frozen statements over the MACHINE-EXTRACTED
`terrio_codec.huffman.*` definitions (`FloodProofsTerrioCodec/Extracted/Funs.lean`). Trusted;
provers never edit this file.

`H1` to `H5` are the labels of `spec/extract_plan.md`. A statement `f x ⦃ r => P r ⦄` is an Aeneas
Hoare triple, which includes `f x = ok _`: no panic, no overflow, termination. No statement says
that the lengths are optimal. -/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

open terrio_codec.huffman terrio_codec.huffman.lowered

/-- H1a [H] The insertion sort returns an ascending permutation of its argument. -/
theorem insertion_sort_u32_sorted_perm (s : Slice U32) :
    insertion_sort_u32 s ⦃ r => r.val.Perm s.val ∧ Ascending r.val ⦄ := sorry

/-- H1b [H] The definition that stands for `sort_unstable` in the extracted `sort_symbols` gives,
on every slice of `u32`, what the extracted insertion sort gives. -/
theorem insertion_sort_u32_eq_sort_model (s : Slice U32) :
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s = insertion_sort_u32 s := sorry

/-- H2a [H] `build_tree` leaves the parents of a binary tree with the root at `n - 2`, and does not
touch the symbols. -/
theorem build_tree_parents {a : Slice U32} {n : Usize} (h : BuildTreeArgs a n) :
    build_tree a n
    ⦃ a' => a'.val.length = a.val.length ∧ (∀ k, symAt a'.val k = symAt a.val k) ∧
      TreeFn (topAt a'.val) (n.val - 2) ⦄ := sorry

/-- H2b [H] `compute_length_counts` counts as many codewords as the tree has leaves, none longer than
`maxLen`, and the Kraft sum of the counts is exactly 1, also when the tree is deeper than `maxLen`.
The symbols stay. -/
theorem compute_length_counts_kraft_exact {a : Slice U32} {root : Usize} {maxLen : U32}
    (h : LengthCountArgs a root maxLen) (lc : Array U32 16#usize) :
    compute_length_counts a root lc maxLen
    ⦃ a' lc' => kraft maxLen.val (cnt lc') = 2 ^ maxLen.val ∧
      total maxLen.val (cnt lc') = root.val + 2 ∧
      (∀ l, l = 0 ∨ maxLen.val < l → cnt lc' l = 0) ∧
      a'.val.length = a.val.length ∧ (∀ k, symAt a'.val k = symAt a.val k) ⦄ := sorry

/-- H2-neg [H] Without the tree, `H2b` is false: with a parent index outside the slice the function
panics, although the length bound and the number of leaves are as `H2b` wants them. -/
theorem compute_length_counts_needs_tree :
    ∃ (a : Slice U32) (root : Usize) (maxLen : U32),
      root.val < a.val.length ∧ (1 ≤ maxLen.val ∧ maxLen.val ≤ 15) ∧
      root.val + 2 ≤ 2 ^ maxLen.val ∧
      ∀ lc r, compute_length_counts a root lc maxLen ≠ ok r := sorry

/-- H3 [H] `make_huffman_code` returns lengths of at most `maxLen` bits and at least one bit for
every symbol that occurs, and the Kraft sum of the lengths is exactly 1. If two symbols or more
occur, the others get no codeword. If fewer do, no codeword is longer than one bit, so there are
exactly two. -/
theorem make_huffman_code_length_bound_and_kraft {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => lens'.val.length = freqs.val.length ∧ cw'.val.length = freqs.val.length ∧
      (∀ s, s < freqs.val.length → (lens'.val[s]!).val ≤ maxLen.val) ∧
      (∀ s, s < freqs.val.length → (freqs.val[s]!).val ≠ 0 → 1 ≤ (lens'.val[s]!).val) ∧
      (2 ≤ usedCount freqs.val →
        ∀ s, s < freqs.val.length → (freqs.val[s]!).val = 0 → (lens'.val[s]!).val = 0) ∧
      (usedCount freqs.val < 2 → ∀ s, s < freqs.val.length → (lens'.val[s]!).val ≤ 1) ∧
      kraftSum maxLen.val lens'.val = 2 ^ maxLen.val ⦄ := sorry

/-- H4a [H] The codewords are the canonical code of the lengths, as RFC 1951 defines it, each with
its bits reversed. Of the unreversed code of a codeword of `l` bits, `Canonical` uses the low `l`
bits; that there are no others is `H4c`. -/
theorem make_huffman_code_canonical {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => Canonical lens'.val cw'.val ⦄ := sorry

/-- H4b [H] No codeword is a prefix of another one. -/
theorem make_huffman_code_prefix_free {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => PrefixFree lens'.val cw'.val ⦄ := sorry

/-- H4c [H] `H4a` with the bound that it leaves out: the unreversed code of a codeword of `l` bits is
less than `2 ^ l`, so no bit of it is lost. -/
theorem make_huffman_code_canonical_codes_fit {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => Canonical lens'.val cw'.val ∧
      ∀ s, s < lens'.val.length → 0 < (lens'.val[s]!).val →
        firstCode (fun l => lenCount lens'.val l lens'.val.length) (lens'.val[s]!).val
          + lenCount lens'.val (lens'.val[s]!).val s < 2 ^ (lens'.val[s]!).val ⦄ := sorry

/-- H5 [H] Decoding is a left inverse of encoding: if the low bits of a 32-bit word are the codeword
of the symbol `s`, the pack's reference decoder returns `s` and the codeword's length, whatever the
other bits of the word are. -/
theorem decode_symbol_left_inverse {maxLen : U32} {freqs codewords : Slice U32}
    {lens : Slice U8} (h : HuffmanArgs maxLen freqs lens codewords) :
    make_huffman_code maxLen freqs lens codewords
    ⦃ lens' cw' => ∀ (s : Usize) (bits : U32), s.val < freqs.val.length →
      0 < (lens'.val[s.val]!).val →
      bits.val % 2 ^ (lens'.val[s.val]!).val = (cw'.val[s.val]!).val →
      decode_symbol bits lens' cw' maxLen = ok (some (s, lens'.val[s.val]!)) ⦄ := sorry

/-- P6 [point] The frequencies `1, 1, 2, 4` with a limit of 2 bits give four lengths of 2. The codes
`00, 01, 10, 11` come out bit-reversed, and what the buffers held before does not matter. (With a
limit of 3 bits the lengths are `3, 3, 2, 1`: a Rust test, `points_used_in_lean`, not a theorem.) -/
theorem make_huffman_code_point (a b c d : U8) (x y z w : U32) :
    make_huffman_code 2#u32 (words4 1#u32 1#u32 2#u32 4#u32) (bytes4 a b c d) (words4 x y z w)
      = ok (bytes4 2#u8 2#u8 2#u8 2#u8, words4 0#u32 2#u32 1#u32 3#u32) := sorry

/-- P7 [point] The bits `0, 1`, then `1` (the number 6, lowest bit first) start with the codeword
of symbol 1 in `P6`'s code. -/
theorem decode_symbol_point :
    decode_symbol 6#u32 (bytes4 2#u8 2#u8 2#u8 2#u8) (words4 0#u32 2#u32 1#u32 3#u32) 2#u32
      = ok (some (1#usize, 2#u8)) := sorry

end FloodProofsTerrioCodec
