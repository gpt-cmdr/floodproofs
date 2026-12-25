import FloodProofsTerrioCodec.Proof.Blocks
import FloodProofsTerrioCodec.Extracted.Funs

/-! Proof plan — `Bits`: terrio's packed entries as arithmetic
Strategy: `x & SYMBOL_MASK` is `x % 1024`; `x & FREQ_MASK` is `x / 1024 * 1024`; `|` of a multiple
of 1024 and a number below 1024 is their sum; `x << 10` is `x * 1024` if `x < 2 ^ 22`. Each is
proved on `Nat` and carried to `u32`.
Lemmas: `nat_and_mask` · `nat_and_freq` · `nat_or_low` · `NUM_SYMBOL_BITS_eq` · `u32_and_mask` ·
`u32_and_freq` · `u32_or` · `u32_or'` · `u32_top` · `u32_shl` · `SYMBOL_MASK_eq` · `FREQ_MASK_eq` ·
`u32_to_usize` (all 13 proved; 0 open)
first_unjustified_step: that the shifts and bitwise operators of the pinned `Aeneas.Std` are Rust's
(trusted library).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

theorem nat_and_mask (x : Nat) : x &&& 1023 = x % 1024 :=
  Nat.and_two_pow_sub_one_eq_mod x 10

theorem nat_and_freq (x : Nat) (h : x < 2 ^ 32) : x &&& 4294966272 = x / 1024 * 1024 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (4294966272 : Nat) = (2 ^ 22 - 1) * 2 ^ 10 by norm_num,
    show x / 1024 * 1024 = x / 2 ^ 10 * 2 ^ 10 by norm_num,
    Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : 10 ≤ i
  · by_cases h2 : i - 10 < 22
    · simp [h1, h2]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [show i - 10 + 10 = i by omega,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega : 32 ≤ i)))]
  · simp [h1]

theorem nat_or_low {p q : Nat} (hp : p % 1024 = 0) (hq : q < 1024) : p ||| q = p + q := by
  have h1 : p = 2 ^ 10 * (p / 1024) := by norm_num; omega
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt (by simpa using hq)]

theorem NUM_SYMBOL_BITS_eq : NUM_SYMBOL_BITS = 10#u32 := by
  unfold NUM_SYMBOL_BITS; rfl

theorem u32_and_mask (x : U32) : (x &&& 1023#u32).val = x.val % 1024 := by
  rw [UScalar.val_and]; exact nat_and_mask _

theorem u32_and_freq (x : U32) : (x &&& 4294966272#u32).val = x.val / 1024 * 1024 := by
  rw [UScalar.val_and]; exact nat_and_freq _ (by scalar_tac)

theorem u32_or {p q : U32} (hp : p.val % 1024 = 0) (hq : q.val < 1024) :
    (p ||| q).val = p.val + q.val := by
  rw [UScalar.val_or]; exact nat_or_low hp hq

theorem u32_or' {p q : U32} (hp : p.val < 1024) (hq : q.val % 1024 = 0) :
    (p ||| q).val = q.val + p.val := by
  rw [UScalar.val_or, Nat.lor_comm]; exact nat_or_low hq hp

theorem u32_top (x : U32) : (x >>> 10#u32) ⦃ y => y.val = x.val / 1024 ⦄ := by
  apply WP.spec_mono (U32.ShiftRight_spec x (10#u32) (by simp))
  rintro y ⟨h, _⟩
  rw [h, Nat.shiftRight_eq_div_pow]; rfl

theorem u32_shl (x : U32) (hx : x.val < 2 ^ 22) :
    (x <<< 10#u32) ⦃ y => y.val = x.val * 1024 ⦄ := by
  apply WP.spec_mono (U32.ShiftLeft_spec x (10#u32) (by simp))
  rintro y ⟨h, _⟩
  rw [h, Nat.shiftLeft_eq, show ((10#u32 : U32).val) = 10 from rfl, Nat.mod_eq_of_lt]
  simp [U32.size, U32.numBits]; omega

theorem SYMBOL_MASK_eq : SYMBOL_MASK = ok 1023#u32 := by
  unfold SYMBOL_MASK
  rw [NUM_SYMBOL_BITS_eq]
  obtain ⟨y, hy, h1⟩ := spec_exists_ok (u32_shl (1#u32) (by simp))
  obtain ⟨z, hz, h2⟩ := spec_exists_ok (U32.sub_spec (x := y) (y := 1#u32) (by simp [h1]))
  rw [hy, bind_ok, hz, show z = 1023#u32 from UScalar.eq_of_val_eq (by simp [h1] at h2 ⊢; omega)]

theorem FREQ_MASK_eq : FREQ_MASK = ok 4294966272#u32 := by
  unfold FREQ_MASK
  rw [SYMBOL_MASK_eq, bind_ok]
  congr 1

theorem u32_to_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp

end FloodProofsTerrioCodec
