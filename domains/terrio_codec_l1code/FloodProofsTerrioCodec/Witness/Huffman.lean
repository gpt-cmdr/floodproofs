import FloodProofsTerrioCodec.Spec.Huffman
import FloodProofsTerrioCodec.Spec.Predictor
import FloodProofsTerrioCodec.Proof.Huffman

/-! `Huffman` non-vacuity witnesses and concrete point checks.

* `buildTreeArgs_witness`, `lengthCountArgs_witness`, `huffmanArgs_witness`: the hypothesis
  bundles hold. The second witness is a tree deeper than the length limit, and the third is a
  frequency table whose unlimited Huffman code would be longer than the limit, so the
  length-limiting branch is inside the hypotheses.
* `canonical_alone_not_prefixFree`: why `H4b` and `H4c` need more than `H4a`.
* `*_point`: concrete arguments pushed through the EXTRACTED functions. The first follows from
  `make_huffman_code_length_bound_and_kraft` and `make_huffman_code_canonical`, which determine
  the output here; the second from `decode_symbol_left_inverse` (the extracted loops are not
  evaluated by the kernel).
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

open terrio_codec.huffman terrio_codec.huffman.lowered

theorem buildTreeArgs_witness :
    ∃ (a : Slice U32) (n : Usize), BuildTreeArgs a n ∧ n.val = 4 :=
  ⟨words4 1024#u32 1025#u32 2050#u32 4099#u32, 4#usize,
    ⟨by simp, by simp [words4], by simp, by simp [Finset.sum_range_succ, topAt, words4]⟩, by simp⟩

/-- The tree `0 → 1 → 2`: two leaves hang three levels deep, and the limit is two bits. -/
theorem lengthCountArgs_witness :
    ∃ (a : Slice U32) (root : Usize) (maxLen : U32), LengthCountArgs a root maxLen ∧
      topAt a.val 0 = 1 ∧ topAt a.val 1 = root.val ∧ maxLen.val < 3 := by
  refine ⟨words4 1024#u32 2048#u32 0#u32 0#u32, 2#usize, 2#u32, ⟨by simp [words4], ?_, by simp, by simp⟩,
    by simp [topAt, words4], by simp [topAt, words4], by simp⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have hk : k < 2 := by simpa using hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp [topAt, words4]
    · simp [topAt, words4]
  · have hk : k + 1 < 2 := by simpa using hk
    obtain rfl : k = 0 := by omega
    simp [topAt, words4]
  · simp at hk

theorem args_1124 (lens : Slice U8) (cw : Slice U32) (hl : lens.val.length = 4)
    (hc : cw.val.length = 4) :
    HuffmanArgs 2#u32 (words4 1#u32 1#u32 2#u32 4#u32) lens cw := by
  refine ⟨by simp [words4], by simp [hl, words4], by simp [hc, words4], by simp,
    by simp [Finset.sum_range_succ, words4], ?_⟩
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp [words4]

theorem all_four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ s, s < 4 → P s := fun s hs => by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem used_1124 : usedCount (words4 1#u32 1#u32 2#u32 4#u32).val = 4 := by
  have h : ∀ s, s < 4 → ((words4 1#u32 1#u32 2#u32 4#u32).val[s]!).val ≠ 0 :=
    all_four (by simp [words4]) (by simp [words4]) (by simp [words4]) (by simp [words4])
  have hlen : (words4 1#u32 1#u32 2#u32 4#u32).val.length = 4 := rfl
  rw [usedCount, hlen, Finset.filter_true_of_mem fun s hs => h s (Finset.mem_range.1 hs),
    Finset.card_range]

theorem list_four {α : Type} [Inhabited α] {l : List α} (hl : l.length = 4) {a b c d : α}
    (h0 : l[0]! = a) (h1 : l[1]! = b) (h2 : l[2]! = c) (h3 : l[3]! = d) : l = [a, b, c, d] := by
  subst h0 h1 h2 h3
  apply List.ext_getElem (by simp [hl])
  intro s hs _
  rw [List.Inhabited_getElem_eq_getElem! _ _ hs]
  exact all_four (P := fun s => ∀ h, l[s]! = [l[0]!, l[1]!, l[2]!, l[3]!][s]) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s (by omega) _

/-- Four lengths of 1 or 2 bits with Kraft sum 1 are all 2. -/
theorem lengths_1124 {l : List U8} (hl : l.length = 4) (hle : ∀ s, s < 4 → (l[s]!).val ≤ 2)
    (hpos : ∀ s, s < 4 → 1 ≤ (l[s]!).val) (hk : kraftSum 2 l = 2 ^ 2) :
    l = [2#u8, 2#u8, 2#u8, 2#u8] := by
  rw [kraftSum, hl, Finset.filter_true_of_mem fun s hs => by
    have := hpos s (Finset.mem_range.1 hs); omega] at hk
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at hk
  have two : ∀ s, s < 4 → (l[s]!).val = 2 := by
    have key : ∀ m, 1 ≤ m → m ≤ 2 → 2 ^ (2 - m) = 3 - m := fun m h1 h2 => by
      obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · rfl
      · rfl
    have a0 := hle 0 (by norm_num); have b0 := hpos 0 (by norm_num)
    have a1 := hle 1 (by norm_num); have b1 := hpos 1 (by norm_num)
    have a2 := hle 2 (by norm_num); have b2 := hpos 2 (by norm_num)
    have a3 := hle 3 (by norm_num); have b3 := hpos 3 (by norm_num)
    rw [key _ b0 a0, key _ b1 a1, key _ b2 a2, key _ b3 a3] at hk
    exact all_four (by omega) (by omega) (by omega) (by omega)
  exact list_four hl (UScalar.eq_of_val_eq (two 0 (by norm_num)))
    (UScalar.eq_of_val_eq (two 1 (by norm_num))) (UScalar.eq_of_val_eq (two 2 (by norm_num)))
    (UScalar.eq_of_val_eq (two 3 (by norm_num)))

/-- The two-bit reversal, as a number. -/
theorem reversed_two {c x : Nat} (h : ReversedBits 2 c x) : x = c % 2 * 2 + c / 2 % 2 := by
  obtain ⟨h1, h2⟩ := h
  have h3 := h2 0 (by norm_num)
  have h4 := h2 1 (by norm_num)
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at h3 h4
  norm_num at h3 h4
  omega

theorem huffmanArgs_witness :
    ∃ (maxLen : U32) (freqs : Slice U32) (lens : Slice U8) (cw : Slice U32),
      HuffmanArgs maxLen freqs lens cw ∧ 2 ≤ usedCount freqs.val :=
  ⟨2#u32, words4 1#u32 1#u32 2#u32 4#u32, bytes4 0#u8 0#u8 0#u8 0#u8,
    words4 0#u32 0#u32 0#u32 0#u32, args_1124 _ _ rfl rfl, by rw [used_1124]; norm_num⟩

/-- `Canonical` alone does not imply `PrefixFree`. Three codewords of one bit: the code of the third
symbol is 2, its low bit is 0, and that is the codeword of the first symbol. The Kraft sum is 3/2, so
`make_huffman_code` never returns these lengths (`H3`). -/
theorem canonical_alone_not_prefixFree :
    Canonical [1#u8, 1#u8, 1#u8] [0#u32, 1#u32, 0#u32] ∧
      ¬ PrefixFree [1#u8, 1#u8, 1#u8] [0#u32, 1#u32, 0#u32] := by
  refine ⟨fun s hs _ => ?_, fun h => h 0 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩
  have one : ∀ {l c x : Nat}, l = 1 → x = c % 2 → ReversedBits l c x := by
    rintro _ c _ rfl rfl
    refine ⟨Nat.mod_lt _ (by norm_num), fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [Nat.testBit_eq_decide_div_mod_eq]
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by
    simp only [List.length_cons, List.length_nil] at hs
    omega
  all_goals exact one rfl (by decide)

theorem canonical_1124 {k : List U32} (hk : k.length = 4)
    (h : Canonical [2#u8, 2#u8, 2#u8, 2#u8] k) : k = [0#u32, 2#u32, 1#u32, 3#u32] := by
  have hn : ∀ n, n ≤ 4 → lenCount [2#u8, 2#u8, 2#u8, 2#u8] 2 n = n := fun n hn => by
    rw [lenCount, Finset.filter_true_of_mem, Finset.card_range]
    intro s hs
    exact all_four (P := fun s => (([2#u8, 2#u8, 2#u8, 2#u8] : List U8)[s]!).val = 2) rfl rfl rfl rfl s
      (by have := Finset.mem_range.1 hs; omega)
  have h1 : lenCount [2#u8, 2#u8, 2#u8, 2#u8] 1 4 = 0 := by
    rw [lenCount, Finset.filter_false_of_mem, Finset.card_empty]
    intro s hs
    have := all_four (P := fun s => (([2#u8, 2#u8, 2#u8, 2#u8] : List U8)[s]!).val = 2) rfl rfl rfl rfl
      s (Finset.mem_range.1 hs)
    omega
  have hc : ∀ s, s < 4 → (k[s]!).val = s % 2 * 2 + s / 2 % 2 := fun s hs => by
    have h2 := all_four (P := fun s => (([2#u8, 2#u8, 2#u8, 2#u8] : List U8)[s]!).val = 2) rfl rfl
      rfl rfl s hs
    have := h s hs (by rw [h2]; norm_num)
    rw [h2, hn s (by omega)] at this
    have e : firstCode (fun l => lenCount [2#u8, 2#u8, 2#u8, 2#u8] l 4) 2 = 0 := by
      rw [firstCode_succ (by norm_num : 1 ≤ 1), h1]; rfl
    have := reversed_two this
    simp only [List.length_cons, List.length_nil] at this
    rw [e, Nat.zero_add] at this
    exact this
  exact list_four hk (UScalar.eq_of_val_eq (hc 0 (by norm_num)))
    (UScalar.eq_of_val_eq (hc 1 (by norm_num))) (UScalar.eq_of_val_eq (hc 2 (by norm_num)))
    (UScalar.eq_of_val_eq (hc 3 (by norm_num)))

theorem make_huffman_code_point (a b c d : U8) (x y z w : U32) :
    make_huffman_code 2#u32 (words4 1#u32 1#u32 2#u32 4#u32) (bytes4 a b c d) (words4 x y z w)
      = ok (bytes4 2#u8 2#u8 2#u8 2#u8, words4 0#u32 2#u32 1#u32 3#u32) := by
  obtain ⟨⟨l, k⟩, hr, g⟩ := spec_exists_ok (make_huffman_code_spec
    (args_1124 (bytes4 a b c d) (words4 x y z w) rfl rfl))
  have hl : l.val = [2#u8, 2#u8, 2#u8, 2#u8] := lengths_1124 g.lens_len g.le
    (fun s hs => g.used s hs (all_four (P := fun s =>
      ((words4 1#u32 1#u32 2#u32 4#u32).val[s]!).val ≠ 0) (by simp [words4]) (by simp [words4])
      (by simp [words4]) (by simp [words4]) s hs)) g.kraft
  have hk := canonical_1124 g.cw_len (hl ▸ g.canonical)
  rw [hr, Slice.ext l (bytes4 2#u8 2#u8 2#u8 2#u8) (by simpa [bytes4] using hl),
    Slice.ext k (words4 0#u32 2#u32 1#u32 3#u32) (by simpa [words4] using hk)]

theorem decode_symbol_point :
    decode_symbol 6#u32 (bytes4 2#u8 2#u8 2#u8 2#u8) (words4 0#u32 2#u32 1#u32 3#u32) 2#u32
      = ok (some (1#usize, 2#u8)) := by
  have h := decode_symbol_left_inverse (args_1124 (bytes4 0#u8 0#u8 0#u8 0#u8)
    (words4 0#u32 0#u32 0#u32 0#u32) rfl rfl)
  rw [make_huffman_code_point] at h
  exact (WP.spec_ok _).1 h 1#usize 6#u32 (by simp [words4]) (by simp [bytes4])
    (by simp [bytes4, words4])

end FloodProofsTerrioCodec
