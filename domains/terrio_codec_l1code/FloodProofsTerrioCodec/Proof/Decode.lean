import FloodProofsTerrioCodec.Proof.GenCodewords

/-! Proof plan — `Decode`: `decode_symbol`
Strategy: `find_symbol` returns the first symbol with the given length and codeword. `decode_symbol`
tries the lengths 1, 2, ... A match before the length of `s` would be a codeword that starts the
codeword of `s`, which `PrefixFree` excludes; at that length only `s` matches.
Definitions: `IsCode`
Lemmas: `find_symbol_spec` · `one_shl` · `mask_bits` · `decode_symbol_spec` (all 4 proved; 0 open)
first_unjustified_step: that `decode_symbol`, written for this pack, stands for a decoder worth
having: terrio's inflate is table-driven and is not modelled.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-! ### The reference decoder -/

/-- Symbol `s` has the codeword `p` of `l` bits. -/
def IsCode (lens : List U8) (cw : List U32) (l : Nat) (p : U32) (s : Nat) : Prop :=
  (lens[s]!).val = l ∧ cw[s]! = p

theorem find_symbol_spec (p len : U32) (lens : Slice U8) (cw : Slice U32) (n : Usize)
    (hl : n.val ≤ lens.val.length) (hc : n.val ≤ cw.val.length) :
    find_symbol p len lens cw n
    ⦃ r => r.val ≤ n.val ∧ (r.val < n.val → IsCode lens.val cw.val len.val p r.val) ∧
      ∀ s, s < r.val → ¬ IsCode lens.val cw.val len.val p s ⦄ := by
  unfold find_symbol find_symbol_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.val)
    (inv := fun x => x.val ≤ n.val ∧ ∀ s, s < x.val → ¬ IsCode lens.val cw.val len.val p s)
  · rintro x ⟨hx, hs⟩
    have next : ¬ IsCode lens.val cw.val len.val p x.val → x.val < n.val → ∀ y : Usize,
        y.val = x.val + 1 → y.val ≤ n.val ∧ (∀ s, s < y.val → ¬ IsCode lens.val cw.val len.val p s) ∧
          n.val - y.val < n.val - x.val := fun hne hlt y hy =>
      ⟨by omega, fun s hsy => by
        by_cases h : s = x.val
        · rw [h]; exact hne
        · exact hs s (by omega), by omega⟩
    simp only [find_symbol_loop.body, lift, bind_ok]
    split
    · rename_i hlt
      have hlt : x.val < n.val := by scalar_tac
      step as ⟨a, ha⟩
      have ha : a = lens.val[x.val]! := by
        rw [ha, List.Inhabited_getElem_eq_getElem! _ _ (by omega)]
      have hcast : (UScalar.cast .U32 a : U32).val = a.val := by simp
      split
      · rename_i heq
        have heq : a.val = len.val := by rw [← hcast, heq]
        step as ⟨b, hb⟩
        have hb := getElem_eq_get! (by omega) hb
        split
        · rename_i heq'
          simp only [WP.spec_ok]
          exact ⟨by omega, fun _ => ⟨by rw [← ha, heq], by rw [← hb, heq']⟩, hs⟩
        · rename_i hne
          step as ⟨y, hy⟩
          exact next (fun h => hne (hb.trans h.2)) hlt y hy
      · rename_i hne
        step as ⟨y, hy⟩
        exact next (fun h => hne (UScalar.eq_of_val_eq (by rw [hcast, ha, h.1]))) hlt y hy
    · rename_i hge
      have hge : n.val ≤ x.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hx, fun h => absurd h (by omega), hs⟩
  · exact ⟨by simp, fun s hs => absurd hs (by simp)⟩

theorem one_shl (len : U32) (h : len.val ≤ 15) :
    (1#u32 <<< len) ⦃ i => i.val = 2 ^ len.val ⦄ := by
  have h15 : 2 ^ len.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) h
  apply WP.spec_mono (U32.ShiftLeft_spec (1#u32) len (by omega))
  rintro i ⟨hi, _⟩
  rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · simp
  · simp [U32.size, U32.numBits]; omega

theorem mask_bits {bits mask : U32} {l : Nat} (h : mask.val = 2 ^ l - 1) :
    (bits &&& mask).val = bits.val % 2 ^ l := by
  rw [UScalar.val_and, h]; exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem decode_symbol_spec (bits M : U32) (lens : Slice U8) (cw : Slice U32) (hM : M.val ≤ 15)
    (hc : cw.val.length = lens.val.length) (hp : PrefixFree lens.val cw.val) (s : Usize)
    (hs : s.val < lens.val.length) (h0 : 0 < (lens.val[s.val]!).val)
    (hsM : (lens.val[s.val]!).val ≤ M.val)
    (hb : bits.val % 2 ^ (lens.val[s.val]!).val = (cw.val[s.val]!).val) :
    decode_symbol bits lens cw M = ok (some (s, lens.val[s.val]!)) := by
  have key : decode_symbol bits lens cw M ⦃ r => r = some (s, lens.val[s.val]!) ⦄ := by
    have hn : (if lens.len < cw.len then ok lens.len else ok cw.len) = ok lens.len := by
      split
      · rfl
      · congr 1
        exact UScalar.eq_of_val_eq (by simpa using hc)
    have hlen : lens.len.val = lens.val.length := by simp
    have loop_spec : decode_symbol_loop bits lens cw M lens.len 1#u32 lens.len
        ⦃ l r => r = s ∧ l.val = (lens.val[s.val]!).val ⦄ := by
      unfold decode_symbol_loop
      apply loop.spec_decr_nat (measure := fun x => M.val + 1 - x.1.val)
        (inv := fun x => 1 ≤ x.1.val ∧ x.1.val ≤ (lens.val[s.val]!).val)
      · rintro ⟨l, r⟩ ⟨h1, h2⟩
        simp only at h1 h2
        have hlM : l ≤ M := by scalar_tac
        simp only [decode_symbol_loop.body, hlM, ite_true, lift, bind_ok]
        apply WP.spec_bind (one_shl l (by omega))
        intro i hi
        have hpos := Nat.two_pow_pos l.val
        step as ⟨mask, hmask⟩
        have hbits := mask_bits (bits := bits) (hmask.trans (by rw [hi]))
        apply WP.spec_bind (find_symbol_spec (bits &&& mask) l lens cw lens.len (by omega) (by omega))
        rintro r' ⟨hr1, hr2, hr3⟩
        have hlow : bits.val % 2 ^ l.val = (cw.val[s.val]!).val % 2 ^ l.val := by
          rw [← hb, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h2)]
        split
        · rename_i hlt
          have hlt : r'.val < lens.len.val := by scalar_tac
          obtain ⟨hr4, hr5⟩ := hr2 hlt
          have hrs : r'.val = s.val := by
            by_contra hne
            apply hp r'.val s.val (by omega) hs hne (by omega) (by omega)
            rw [hr5, hr4, hbits, hlow]
          simp only [WP.spec_ok]
          exact ⟨UScalar.eq_of_val_eq hrs, by rw [← hrs, hr4]⟩
        · rename_i hge
          have hge : lens.len.val ≤ r'.val := by scalar_tac
          have hlt : l.val < (lens.val[s.val]!).val := by
            rcases Nat.eq_or_lt_of_le h2 with h | h
            · refine absurd ⟨h.symm, ?_⟩ (hr3 s.val (by omega))
              apply UScalar.eq_of_val_eq
              rw [hbits, h, hb]
            · exact h
          step as ⟨l', hl'⟩
          omega
      · simp only [show (1#u32 : U32).val = 1 from rfl]
        exact ⟨le_refl _, h0⟩
    unfold decode_symbol
    simp only [hn, bind_ok]
    apply WP.spec_bind loop_spec
    rintro ⟨l, r⟩ ⟨rfl, hl⟩
    have hlt : r < lens.len := by scalar_tac
    simp only [uncurry_apply_pair, hlt, ite_true, lift, bind_ok, WP.spec_ok]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt, hl]
    simp [UScalarTy.numBits]; omega
  obtain ⟨r, hr, rfl⟩ := spec_exists_ok key
  exact hr

end FloodProofsTerrioCodec
