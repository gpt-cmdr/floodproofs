import FloodProofsTerrioCodec.Spec.Predictor

/-! Proof plan — `Bytes`: the bytes of an integer
Strategy: A little-endian list of bytes stands for the number `leNat`. Aeneas defines
`from_le_bytes`, `to_le_bytes` and `from_be_bytes` through `BitVec`; `fromLEBytes_toNat` reduces
them to `leNat` once, by induction on the list. Wrapping subtraction and addition of `u8` to `u64`
are then arithmetic modulo `256 ^ n`.
Lemmas: `U8_lt` · `leNat_lt` · `leNat_inj` · `fromLEBytes_cons` · `fromLEBytes_toNat` ·
`leNat_toLEBytes` · `fromLE_cast_toNat` · `fromBE_cast_toNat` · `U8_from_le` · `U16_from_le` ·
`U32_from_le` · `U64_from_le` · `U16_from_be` · `U32_from_be` · `U64_from_be` · `U8_to_le` ·
`U16_to_le` · `U32_to_le` · `U64_to_le` · `U16_be_to_le` · `U32_be_to_le` · `U64_be_to_le` ·
`U8_sub_le` · `U16_sub_le` · `U32_sub_le` · `U64_sub_le` · `U8_add_le` · `U16_add_le` · `U32_add_le`
· `U64_add_le` (all 30 proved; 0 open)
first_unjustified_step: that the definitions of `from_le_bytes`, `to_le_bytes`, `from_be_bytes`,
`wrapping_sub` and `wrapping_add` in the pinned `Aeneas.Std` are what `core` computes (trusted
library).
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

theorem U8_lt (b : U8) : b.val < 256 := by scalar_tac

theorem leNat_lt (l : List U8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons b bs ih =>
    have hb := U8_lt b
    simp only [leNat, List.length_cons, pow_succ]
    omega

theorem leNat_inj : ∀ (l l' : List U8), l.length = l'.length → leNat l = leNat l' → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, h' => by
    have ha := U8_lt a
    have hb := U8_lt b
    simp only [leNat] at h'
    have h1 : a.val = b.val := by omega
    have h2 : leNat l = leNat l' := by omega
    rw [UScalar.eq_of_val_eq h1, leNat_inj l l' (by simpa using h) h2]

theorem fromLEBytes_cons (b : Byte) (l : List Byte) :
    BitVec.fromLEBytes (b :: l) = BitVec.setWidth (8 * (b :: l).length) b |||
      ((BitVec.fromLEBytes l).setWidth (8 * (b :: l).length) <<< 8) := by
  rw [BitVec.fromLEBytes]

theorem fromLEBytes_toNat (l : List U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat = leNat l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb := U8_lt b
    have hbs := leNat_lt bs
    show (BitVec.fromLEBytes (U8.bv b :: List.map U8.bv bs)).toNat = b.val + 256 * leNat bs
    rw [fromLEBytes_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih]
    have e : (2 : Nat) ^ (8 * ((U8.bv b :: List.map U8.bv bs).length)) = 256 * 256 ^ bs.length := by
      simp only [List.length_cons, List.length_map, Nat.mul_succ, pow_add, pow_mul]
      norm_num [mul_comm]
    have e1 : (U8.bv b).toNat = b.val := rfl
    rw [e, e1, Nat.mod_eq_of_lt (a := b.val) (by nlinarith [Nat.pos_of_ne_zero (pow_ne_zero bs.length (by norm_num : (256:Nat) ≠ 0))]),
      Nat.mod_eq_of_lt (a := leNat bs) (by nlinarith), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := b.val) (by simpa using hb) (leNat bs)
    norm_num at this
    rw [Nat.or_comm, mul_comm (leNat bs), ← this]
    omega

theorem leNat_toLEBytes {w : Nat} (x : BitVec w) (h : w % 8 = 0) :
    leNat (x.toLEBytes.map (@UScalar.mk UScalarTy.U8)) = x.toNat := by
  rw [← fromLEBytes_toNat]
  have e : (List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) x.toLEBytes)) = x.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [e, BitVec.fromLEBytes_toLEBytes h]
  simp

theorem fromLE_cast_toNat {w : Nat} (l : List U8) (h : 8 * (l.map U8.bv).length = w) :
    ((BitVec.fromLEBytes (l.map U8.bv)).cast h).toNat = leNat l := by
  rw [BitVec.toNat_cast, fromLEBytes_toNat]

theorem fromBE_cast_toNat {w : Nat} (l : List U8) (h : 8 * (l.map U8.bv).length = w) :
    ((BitVec.fromBEBytes (l.map U8.bv)).cast h).toNat = leNat l.reverse := by
  rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast, ← List.map_reverse, fromLEBytes_toNat]

theorem U8_from_le (a : Array U8 1#usize) : (core.num.U8.from_le_bytes a).val = leNat a.val :=
  fromLE_cast_toNat a.val (by simp)
theorem U16_from_le (a : Array U8 2#usize) : (core.num.U16.from_le_bytes a).val = leNat a.val :=
  fromLE_cast_toNat a.val (by simp)
theorem U32_from_le (a : Array U8 4#usize) : (core.num.U32.from_le_bytes a).val = leNat a.val :=
  fromLE_cast_toNat a.val (by simp)
theorem U64_from_le (a : Array U8 8#usize) : (core.num.U64.from_le_bytes a).val = leNat a.val :=
  fromLE_cast_toNat a.val (by simp)

theorem U16_from_be (a : Array U8 2#usize) :
    (core.num.U16.from_be_bytes a).val = leNat a.val.reverse := fromBE_cast_toNat a.val (by simp)
theorem U32_from_be (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = leNat a.val.reverse := fromBE_cast_toNat a.val (by simp)
theorem U64_from_be (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = leNat a.val.reverse := fromBE_cast_toNat a.val (by simp)

theorem U8_to_le (x : U8) : leNat (core.num.U8.to_le_bytes x).val = x.val := by
  simp only [core.num.U8.to_le_bytes, Array.from_val]
  exact leNat_toLEBytes x.bv (by simp)
theorem U16_to_le (x : U16) : leNat (core.num.U16.to_le_bytes x).val = x.val := by
  simp only [core.num.U16.to_le_bytes, Array.from_val]
  exact leNat_toLEBytes x.bv (by simp)
theorem U32_to_le (x : U32) : leNat (core.num.U32.to_le_bytes x).val = x.val := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]
  exact leNat_toLEBytes x.bv (by simp)
theorem U64_to_le (x : U64) : leNat (core.num.U64.to_le_bytes x).val = x.val := by
  simp only [core.num.U64.to_le_bytes, Array.from_val]
  exact leNat_toLEBytes x.bv (by simp)

/-- Loading big-endian and storing little-endian reverses the bytes. -/
theorem U16_be_to_le (a : Array U8 2#usize) :
    (core.num.U16.to_le_bytes (core.num.U16.from_be_bytes a)).val = a.val.reverse :=
  leNat_inj _ _ (by simp) (by rw [U16_to_le, U16_from_be])
theorem U32_be_to_le (a : Array U8 4#usize) :
    (core.num.U32.to_le_bytes (core.num.U32.from_be_bytes a)).val = a.val.reverse :=
  leNat_inj _ _ (by simp) (by rw [U32_to_le, U32_from_be])
theorem U64_be_to_le (a : Array U8 8#usize) :
    (core.num.U64.to_le_bytes (core.num.U64.from_be_bytes a)).val = a.val.reverse :=
  leNat_inj _ _ (by simp) (by rw [U64_to_le, U64_from_be])

theorem U8_sub_le (c p : U8) : leNat (core.num.U8.to_le_bytes (core.num.U8.wrapping_sub c p)).val
    = (c.val + 256 ^ 1 - p.val) % 256 ^ 1 := by
  have := p.hBounds
  rw [U8_to_le, core.num.U8.wrapping_sub_val_eq]
  simp only [UScalar.size, UScalarTy.numBits] at *
  omega
theorem U16_sub_le (c p : U16) : leNat (core.num.U16.to_le_bytes (core.num.U16.wrapping_sub c p)).val
    = (c.val + 256 ^ 2 - p.val) % 256 ^ 2 := by
  have := p.hBounds
  rw [U16_to_le, core.num.U16.wrapping_sub_val_eq]
  simp only [UScalar.size, UScalarTy.numBits] at *
  omega
theorem U32_sub_le (c p : U32) : leNat (core.num.U32.to_le_bytes (core.num.U32.wrapping_sub c p)).val
    = (c.val + 256 ^ 4 - p.val) % 256 ^ 4 := by
  have := p.hBounds
  rw [U32_to_le, core.num.U32.wrapping_sub_val_eq]
  simp only [UScalar.size, UScalarTy.numBits] at *
  omega
theorem U64_sub_le (c p : U64) : leNat (core.num.U64.to_le_bytes (core.num.U64.wrapping_sub c p)).val
    = (c.val + 256 ^ 8 - p.val) % 256 ^ 8 := by
  have := p.hBounds
  rw [U64_to_le, core.num.U64.wrapping_sub_val_eq]
  simp only [UScalar.size, UScalarTy.numBits] at *
  omega
theorem U8_add_le (c p : U8) : leNat (core.num.U8.to_le_bytes (core.num.U8.wrapping_add c p)).val
    = (c.val + p.val) % 256 ^ 1 := by
  rw [U8_to_le, core.num.U8.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]; norm_num
theorem U16_add_le (c p : U16) : leNat (core.num.U16.to_le_bytes (core.num.U16.wrapping_add c p)).val
    = (c.val + p.val) % 256 ^ 2 := by
  rw [U16_to_le, core.num.U16.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]; norm_num
theorem U32_add_le (c p : U32) : leNat (core.num.U32.to_le_bytes (core.num.U32.wrapping_add c p)).val
    = (c.val + p.val) % 256 ^ 4 := by
  rw [U32_to_le, core.num.U32.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]; norm_num
theorem U64_add_le (c p : U64) : leNat (core.num.U64.to_le_bytes (core.num.U64.wrapping_add c p)).val
    = (c.val + p.val) % 256 ^ 8 := by
  rw [U64_to_le, core.num.U64.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]; norm_num

end FloodProofsTerrioCodec
