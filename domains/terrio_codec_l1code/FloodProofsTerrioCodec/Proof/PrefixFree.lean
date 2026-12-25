import FloodProofsTerrioCodec.Proof.GenCodewords

/-! Proof plan — `PrefixFree`: a canonical code is prefix-free
Strategy: Two codes of one length differ in rank (`lenCount_lt`). The first `l` bits of a longer
code are a number above every code of `l` bits (`firstCode_later`). With the bits reversed, first
bits are low bits (`ReversedBits.prefix_ne`). Both need codes that fit their length, which
`Canonical` does not say and the Kraft sum gives (`canonical_code_lt`). `TwoCodes` is the code of
fewer than two used symbols.
Definitions: `TwoCodes`
Lemmas: `TwoCodes.kraftSum` · `reversed_one_bit` · `TwoCodes.canonical` · `ReversedBits.prefix_ne` ·
`lenCount_mono` · `lenCount_lt` · `Canonical.prefixFree_of_lt` · `canonical_code_lt` ·
`Canonical.prefixFree` (all 9 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that the extracted code is canonical is `Proof/MakeHuffman.lean`.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-! ### Fewer than two used symbols: two codewords of one bit -/

/-- The lengths and codewords terrio returns when fewer than two symbols occur. -/
structure TwoCodes (z : Nat) (lens : List U8) (cw : List U32) : Prop where
  pos : 0 < z
  lt : z < lens.length
  len0 : (lens[0]!).val = 1
  lenz : (lens[z]!).val = 1
  other : ∀ s, s < lens.length → s ≠ 0 → s ≠ z → (lens[s]!).val = 0
  cw0 : (cw[0]!).val = 0
  cwz : (cw[z]!).val = 1

theorem TwoCodes.kraftSum {z M : Nat} {lens : List U8} {cw : List U32} (h : TwoCodes z lens cw)
    (hM : 1 ≤ M) : kraftSum M lens = 2 ^ M := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := h
  have : (Finset.range lens.length).filter (fun s => (lens[s]!).val ≠ 0) = {0, z} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hs'⟩
      by_contra hcon
      rw [not_or] at hcon
      exact hs' (h5 s hs hcon.1 hcon.2)
    · rintro (rfl | rfl)
      · exact ⟨by omega, by omega⟩
      · exact ⟨h2, by omega⟩
  rw [FloodProofsTerrioCodec.kraftSum, this, Finset.sum_pair (by omega), h3, h4]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; omega

theorem reversed_one_bit {b : Nat} (hb : b < 2) : ReversedBits 1 b b :=
  ⟨by omega, fun j hj => by rw [show j = 0 by omega]⟩

theorem TwoCodes.canonical {z : Nat} {lens : List U8} {cw : List U32} (h : TwoCodes z lens cw) :
    Canonical lens cw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro s hs h0
  by_cases hs0 : s = 0
  · subst hs0
    have : firstCode (fun l => lenCount lens l lens.length) 1 + lenCount lens 1 0 = 0 := rfl
    rw [h3, h6, this]
    exact reversed_one_bit (by norm_num)
  · obtain rfl : s = z := by
      by_contra hsz
      rw [h5 s hs hs0 hsz] at h0
      omega
    have : lenCount lens 1 s = 1 := by
      have : (Finset.range s).filter (fun t => (lens[t]!).val = 1) = {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, ht'⟩
          by_contra ht0
          rw [h5 t (by omega) ht0 (by omega)] at ht'
          omega
        · rintro rfl; exact ⟨by omega, h3⟩
      rw [lenCount, this, Finset.card_singleton]
    have h8 : firstCode (fun l => lenCount lens l lens.length) 1 + lenCount lens 1 s = 1 := by
      rw [this]; rfl
    rw [h4, h7, h8]
    exact reversed_one_bit (by norm_num)

/-! ### Prefix-freeness -/

/-- The top bits of a longer code are the low bits of its reversal. -/
theorem ReversedBits.prefix_ne {l l' c c' x x' : Nat} (h : ReversedBits l c x)
    (h' : ReversedBits l' c' x') (hl : l ≤ l') (hc : c < 2 ^ l)
    (hc' : c' < 2 ^ l') (hne : c' / 2 ^ (l' - l) ≠ c) :
    x' % 2 ^ l ≠ x := by
  intro heq
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow]
  by_cases hi : i < l
  · have h1 := h.2 (l - 1 - i) (by omega)
    have h2 := h'.2 (l - 1 - i) (by omega)
    rw [show l - 1 - (l - 1 - i) = i by omega] at h1
    rw [show l' - 1 - (l - 1 - i) = i + (l' - l) by omega] at h2
    rw [← h1, ← h2, ← heq, Nat.testBit_mod_two_pow, decide_eq_true (by omega : l - 1 - i < l),
      Bool.true_and]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem lenCount_mono (lens : List U8) (l : Nat) {n m : Nat} (h : n ≤ m) :
    lenCount lens l n ≤ lenCount lens l m :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem lenCount_lt {lens : List U8} {l s m : Nat} (hs : s < m) (hl : (lens[s]!).val = l) :
    lenCount lens l s < lenCount lens l m := by
  have h1 := lenCount_succ lens l s
  rw [ite_eq_left hl] at h1
  have h2 := lenCount_mono lens l (show s + 1 ≤ m by omega)
  omega

/-- A canonical code in which every code fits its length is prefix-free. So the statement `H4c`
implies `H4b`, which `H4a` alone does not. -/
theorem Canonical.prefixFree_of_lt {lens : List U8} {cw : List U32} (h : Canonical lens cw)
    (hlt : ∀ s, s < lens.length → 0 < (lens[s]!).val →
      firstCode (fun l => lenCount lens l lens.length) (lens[s]!).val
        + lenCount lens (lens[s]!).val s < 2 ^ (lens[s]!).val) :
    PrefixFree lens cw := by
  intro s t hs ht hst h0 hle
  refine (h s hs h0).prefix_ne (h t ht (by omega)) hle (hlt s hs h0) (hlt t ht (by omega)) ?_
  rcases Nat.eq_or_lt_of_le hle with heq | hlt'
  · rw [heq, Nat.sub_self, pow_zero, Nat.div_one]
    rcases Nat.lt_or_gt_of_ne hst with h1 | h1
    · have := lenCount_lt h1 heq; omega
    · have := lenCount_lt h1 (rfl : (lens[t]!).val = (lens[t]!).val); omega
  · obtain ⟨d, hd⟩ : ∃ d, (lens[t]!).val = (lens[s]!).val + d + 1 :=
      ⟨(lens[t]!).val - (lens[s]!).val - 1, by omega⟩
    have h1 := firstCode_later (c := fun l => lenCount lens l lens.length) (d := d) h0
    have h2 := lenCount_lt hs (rfl : (lens[s]!).val = (lens[s]!).val)
    rw [hd, show (lens[s]!).val + d + 1 - (lens[s]!).val = d + 1 by omega]
    have h3 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (d + 1))).2
      (le_trans h1 (Nat.le_add_right _ (lenCount lens ((lens[s]!).val + d + 1) t)))
    omega

/-- If the Kraft sum is at most 1, the canonical code of a symbol fits the symbol's length. -/
theorem canonical_code_lt {lens : List U8} {M : Nat} (hM : ∀ s, s < lens.length → (lens[s]!).val ≤ M)
    (hk : kraftSum M lens ≤ 2 ^ M) (u : Nat) (hu : u < lens.length) (h0 : 0 < (lens[u]!).val) :
    firstCode (fun l => lenCount lens l lens.length) (lens[u]!).val
      + lenCount lens (lens[u]!).val u < 2 ^ (lens[u]!).val := by
  rw [kraftSum_eq hM] at hk
  have h1 := firstCode_le hk h0 (hM u hu)
  have h2 := lenCount_lt hu (rfl : (lens[u]!).val = (lens[u]!).val)
  omega

/-- A canonical code whose Kraft sum is at most 1 is prefix-free. -/
theorem Canonical.prefixFree {lens : List U8} {cw : List U32} {M : Nat} (h : Canonical lens cw)
    (hM : ∀ s, s < lens.length → (lens[s]!).val ≤ M) (hk : kraftSum M lens ≤ 2 ^ M) :
    PrefixFree lens cw :=
  h.prefixFree_of_lt (canonical_code_lt hM hk)

end FloodProofsTerrioCodec
