import FloodProofsTerrioCodec.Proof.GenLengths
import FloodProofsTerrioCodec.Proof.FirstCode

/-! Proof plan — `GenCodes`: `gen_codewords`, the codes
Strategy: `next[l]` starts as `firstCode c l` and then is that plus the number of earlier symbols of
length `l`. `rev_shift`: `reverse_bits() >> (32 - l)` holds the lowest `l` bits in reverse order.
Definitions: `CodesTo`
Lemmas: `u32_double` · `cnt_eq_getElem` · `cnt_set` · `gen_first_codes_spec` · `rev_shift` ·
`lenCount_succ` · `lenCount_le` · `gen_codes_spec` (all 8 proved; 0 open)
first_unjustified_step: that the model of `u32::reverse_bits` in `Extracted/FunsExternal.lean` is
what `core` computes (seven pairs agree in Rust and in Lean, `Witness/ExternalModels.lean`; not
proved).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

theorem u32_double (x : U32) (h : x.val < 2 ^ 31) : (x <<< 1#i32) ⦃ y => y.val = 2 * x.val ⦄ := by
  apply WP.spec_mono (U32.ShiftLeft_IScalar_spec x (1#i32) (by simp) (by simp))
  rintro y ⟨h1, _⟩
  rw [h1, show (1#i32 : I32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · omega
  · simp [U32.size, U32.numBits]; omega

theorem cnt_eq_getElem {lc : Array U32 16#usize} {x : U32} {k : Nat} (hk : k < lc.val.length)
    (h : x = lc.val[k]) : x.val = cnt lc k := by
  rw [cnt, h, List.Inhabited_getElem_eq_getElem! _ _ hk]

theorem cnt_set (lc : Array U32 16#usize) (d : Usize) (x : U32) (hd : d.val < 16) (l : Nat) :
    cnt (lc.set d x) l = if l = d.val then x.val else cnt lc l := by
  unfold cnt
  rw [Array.set_val_eq]
  by_cases h : l = d.val
  · rw [ite_eq_left h, h, getElem!_set_eq' _ _ _ (by simpa using hd)]
  · rw [ite_eq_right h, getElem!_set_ne' _ _ _ _ (fun h' => h h'.symm)]

/-- The second loop of `gen_codewords`: the smallest code of each length. -/
theorem gen_first_codes_spec (lc next : Array U32 16#usize) (M : Usize)
    (hM : 1 ≤ M.val ∧ M.val ≤ 15) (hk : kraft M.val (cnt lc) ≤ 2 ^ M.val)
    (h0 : ∀ l, cnt next l = 0) :
    gen_codewords_loop1 ⟨2#usize, M, false⟩ lc next
    ⦃ r => ∀ l, l ≤ M.val → cnt r l = firstCode (cnt lc) l ⦄ := by
  unfold gen_codewords_loop1
  apply incl_loop (inv := fun k (x : Array U32 16#usize) => ∀ l, l < k →
    cnt x l = firstCode (cnt lc) l)
  · rintro i it it' x hnext h2 hi hx
    have h2 : 2 ≤ i.val := by simpa using h2
    simp only [gen_codewords_loop1.body, hnext, bind_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hu := (cnt_eq_getElem (by simp; omega) hu).trans (hx _ (by omega))
    have hv := cnt_eq_getElem (by simp; omega) hv
    have hle := firstCode_le hk (l := j.val) (by omega) (by omega)
    have h15 : 2 ^ j.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨w, hw⟩
    apply WP.spec_bind (u32_double w (by omega))
    intro y hy
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, fun l hl => ?_⟩
    rw [hx', cnt_set _ _ _ (by omega)]
    by_cases hli : l = i.val
    · rw [ite_eq_left hli, hli, show i.val = j.val + 1 by omega, firstCode_succ (by omega), hy, hw,
        hu, hv]
    · rw [ite_eq_right hli]; exact hx l (by omega)
  · rintro it it' x hnext hx
    simp only [gen_codewords_loop1.body, hnext, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, fun l hl => hx l (by omega)⟩
  · simp; omega
  · intro l hl
    have hl : l < 2 := by simpa using hl
    rw [h0]
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · rfl
    · rfl

/-! ### The codewords -/

/-- Reversing the 32 bits of `c` and dropping `32 - len` of them reverses its `len` low bits. -/
theorem rev_shift (c len i4 : U32) (h2 : len.val ≤ 15) (hi4 : i4.val = 32 - len.val) :
    ((⟨c.bv.reverse⟩ : U32) >>> (i4 &&& 31#u32))
    ⦃ x => 0 < len.val → ReversedBits len.val c.val x.val ⦄ := by
  have h31 : (i4 &&& 31#u32).val = i4.val % 32 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  apply WP.spec_mono (U32.ShiftRight_spec _ (i4 &&& 31#u32)
    (by rw [h31]; exact Nat.mod_lt _ (by norm_num)))
  rintro x ⟨hx, _⟩ h1
  have hs : (i4 &&& 31#u32).val = 32 - len.val := by rw [h31, hi4]; omega
  rw [hs] at hx
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hx, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show 32 - len.val + len.val = 32 by omega]
    exact BitVec.isLt _
  · rw [hx, Nat.testBit_shiftRight]
    change (c.bv.reverse).toNat.testBit _ = c.bv.toNat.testBit _
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_reverse,
      BitVec.getMsbD_eq_getLsbD]
    rw [decide_eq_true (by omega : 32 - len.val + j < 32), Bool.true_and]
    congr 1
    omega

theorem lenCount_succ (lens : List U8) (l n : Nat) :
    lenCount lens l (n + 1) = lenCount lens l n + if (lens[n]!).val = l then 1 else 0 := by
  rw [lenCount, Finset.range_add_one, Finset.filter_insert]
  by_cases h : (lens[n]!).val = l
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem lenCount_le (lens : List U8) (l n : Nat) : lenCount lens l n ≤ n := by
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_range]

/-- The codewords of the first `i` symbols are the canonical ones, `c` being the counts. -/
def CodesTo (c : Nat → Nat) (lens : List U8) (i : Nat) (cw : List U32) : Prop :=
  ∀ s, s < i → 0 < (lens[s]!).val →
    ReversedBits (lens[s]!).val (firstCode c (lens[s]!).val + lenCount lens (lens[s]!).val s)
      (cw[s]!).val

/-- The last loop of `gen_codewords`. -/
theorem gen_codes_spec (c : Nat → Nat) (M : Nat) (hM : M ≤ 15) (hk : kraft M c ≤ 2 ^ M)
    (lens : Slice U8) (a : Slice U32) (next : Array U32 16#usize) (n : Usize)
    (hn : n.val = lens.val.length) (hN : n.val ≤ 1024) (ha : a.val.length = lens.val.length)
    (hl : ∀ s, s < lens.val.length → (lens.val[s]!).val ≤ M)
    (hnext : ∀ l, l ≤ M → cnt next l = firstCode c l) :
    gen_codewords_loop2 { start := 0#usize, «end» := n } a lens next
    ⦃ r => r.val.length = lens.val.length ∧ CodesTo c lens.val lens.val.length r.val ⦄ := by
  have h15 : 2 ^ M ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hM
  have hfirst : ∀ l, l ≤ M → firstCode c l ≤ 2 ^ M := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h]; exact Nat.zero_le _
    · have h1 := firstCode_le hk h hl
      have h2 : 2 ^ l ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hl
      omega
  unfold gen_codewords_loop2
  apply range_loop (inv := fun i (x : Slice U32 × Array U32 16#usize) => i ≤ n.val ∧
    x.1.val.length = lens.val.length ∧ CodesTo c lens.val i x.1.val ∧
    ∀ l, l ≤ M → cnt x.2 l = firstCode c l + lenCount lens.val l i)
  · rintro i i' ⟨a1, next1⟩ hi hi' ⟨_, h1, h2, h3⟩
    simp only at h1 h2 h3
    simp only [gen_codewords_loop2.body, next_lt hi hi', bind_ok, uncurry_apply_pair,
      core.num.U32.reverse_bits, lift]
    step as ⟨x, hx⟩
    have hx : x = lens.val[i.val]! := by
      rw [hx, List.Inhabited_getElem_eq_getElem! _ _ (by omega)]
    have hxM : x.val ≤ M := by rw [hx]; exact hl _ (by omega)
    have hc1 : (UScalar.cast .U32 x : U32).val = x.val := by simp
    have hc2 : (UScalar.cast .Usize (UScalar.cast .U32 x : U32)).val = x.val := by
      rw [u32_to_usize, hc1]
    step as ⟨u, hu⟩
    have hu := cnt_eq_getElem (by simp; omega) hu
    rw [hc2, h3 _ hxM] at hu
    step as ⟨i4, hi4⟩
    apply WP.spec_bind (rev_shift u (UScalar.cast .U32 x) i4 (by omega) hi4)
    intro w hw
    rw [hc1] at hw
    step as ⟨a2, ha2⟩
    step as ⟨u', hu'⟩
    have hu' := cnt_eq_getElem (by simp; omega) hu'
    rw [hc2, h3 _ hxM] at hu'
    have hf := hfirst _ hxM
    have hle := lenCount_le lens.val x.val i.val
    step as ⟨u1, hu1⟩
    step as ⟨next2, hnext2⟩
    refine ⟨_, rfl, by omega, by simp only [ha2]; simpa using h1, fun s hs h0 => ?_, fun l hl => ?_⟩
    · simp only [ha2, Slice.set_val_eq]
      by_cases hsi : s = i.val
      · subst hsi
        rw [getElem!_set_eq' _ _ _ (by omega), ← hx, ← hu]
        exact hw (by rw [hx]; exact h0)
      · rw [getElem!_set_ne' _ _ _ _ (fun h => hsi h.symm)]
        exact h2 s (by omega) h0
    · simp only [hnext2]
      rw [cnt_set _ _ _ (by omega), hc2, lenCount_succ, ← hx]
      by_cases hlx : l = x.val
      · rw [ite_eq_left hlx, ite_eq_left hlx.symm, hu1, hu', hlx, Nat.add_assoc]
      · rw [ite_eq_right hlx, ite_eq_right (fun h => hlx h.symm), h3 l hl, Nat.add_zero]
  · rintro i ⟨a1, next1⟩ hi ⟨hi', h1, h2, _⟩
    simp only [gen_codewords_loop2.body, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    obtain hin : i.val = lens.val.length := by omega
    exact ⟨_, rfl, h1, hin ▸ h2⟩
  · refine ⟨Nat.zero_le _, ha, fun s hs => absurd hs (by simp), fun l hl => ?_⟩
    rw [hnext l hl]
    simp [lenCount]

end FloodProofsTerrioCodec
