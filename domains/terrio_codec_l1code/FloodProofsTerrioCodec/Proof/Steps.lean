import FloodProofsTerrioCodec.Proof.Blocks

/-! Proof plan — `Steps`: `step` rules for byte operations
Strategy: One `@[step]` rule for each operation in the bodies of the predictor loops (slice to
array, load, store, wrapping subtraction and addition), stated with `leNat`, so that `step` can walk
a body. All are restatements of `Proof/Bytes.lean`.
Lemmas: `try_from_step` · `U8_load_step` · `U16_load_step` · `U32_load_step` · `U64_load_step` ·
`U8_store_step` · `U16_store_step` · `U32_store_step` · `U64_store_step` · `U8_sub_step` ·
`U16_sub_step` · `U32_sub_step` · `U64_sub_step` · `U8_add_step` · `U16_add_step` · `U32_add_step` ·
`U64_add_step` (all 17 proved; 0 open)
first_unjustified_step: as in `Proof/Bytes.lean`: the `Aeneas.Std` definitions of these operations
are trusted.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### Step rules in the vocabulary of the Spec -/

@[step] theorem try_from_step (N : Usize) (s : Slice U8) (h : s.length = N.val) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s
    ⦃ r => (∃ a : Array U8 N, r = core.result.Result.Ok a) ∧
      ∀ a : Array U8 N, r = core.result.Result.Ok a → a.val = s.val ⦄ := by
  simp only [core.array.TryFromArrayCopySlice.try_from]
  rw [dite_eq_left (by simpa using h)]
  simp

@[step] theorem U8_load_step (a : Array U8 1#usize) :
    lift (core.num.U8.from_le_bytes a) ⦃ c => c.val = leNat a.val ⦄ := by
  simp only [lift, WP.spec_ok, U8_from_le]
@[step] theorem U16_load_step (a : Array U8 2#usize) :
    lift (core.num.U16.from_le_bytes a) ⦃ c => c.val = leNat a.val ⦄ := by
  simp only [lift, WP.spec_ok, U16_from_le]
@[step] theorem U32_load_step (a : Array U8 4#usize) :
    lift (core.num.U32.from_le_bytes a) ⦃ c => c.val = leNat a.val ⦄ := by
  simp only [lift, WP.spec_ok, U32_from_le]
@[step] theorem U64_load_step (a : Array U8 8#usize) :
    lift (core.num.U64.from_le_bytes a) ⦃ c => c.val = leNat a.val ⦄ := by
  simp only [lift, WP.spec_ok, U64_from_le]

@[step] theorem U8_store_step (x : U8) :
    lift (core.num.U8.to_le_bytes x) ⦃ a => leNat a.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, U8_to_le]
@[step] theorem U16_store_step (x : U16) :
    lift (core.num.U16.to_le_bytes x) ⦃ a => leNat a.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, U16_to_le]
@[step] theorem U32_store_step (x : U32) :
    lift (core.num.U32.to_le_bytes x) ⦃ a => leNat a.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, U32_to_le]
@[step] theorem U64_store_step (x : U64) :
    lift (core.num.U64.to_le_bytes x) ⦃ a => leNat a.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, U64_to_le]

@[step] theorem U8_sub_step (c p : U8) : lift (core.num.U8.wrapping_sub c p)
    ⦃ d => d.val = (c.val + 256 ^ 1 - p.val) % 256 ^ 1 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U8_to_le, U8_sub_le]
@[step] theorem U16_sub_step (c p : U16) : lift (core.num.U16.wrapping_sub c p)
    ⦃ d => d.val = (c.val + 256 ^ 2 - p.val) % 256 ^ 2 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U16_to_le, U16_sub_le]
@[step] theorem U32_sub_step (c p : U32) : lift (core.num.U32.wrapping_sub c p)
    ⦃ d => d.val = (c.val + 256 ^ 4 - p.val) % 256 ^ 4 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U32_to_le, U32_sub_le]
@[step] theorem U64_sub_step (c p : U64) : lift (core.num.U64.wrapping_sub c p)
    ⦃ d => d.val = (c.val + 256 ^ 8 - p.val) % 256 ^ 8 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U64_to_le, U64_sub_le]

@[step] theorem U8_add_step (c p : U8) : lift (core.num.U8.wrapping_add c p)
    ⦃ d => d.val = (c.val + p.val) % 256 ^ 1 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U8_to_le, U8_add_le]
@[step] theorem U16_add_step (c p : U16) : lift (core.num.U16.wrapping_add c p)
    ⦃ d => d.val = (c.val + p.val) % 256 ^ 2 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U16_to_le, U16_add_le]
@[step] theorem U32_add_step (c p : U32) : lift (core.num.U32.wrapping_add c p)
    ⦃ d => d.val = (c.val + p.val) % 256 ^ 4 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U32_to_le, U32_add_le]
@[step] theorem U64_add_step (c p : U64) : lift (core.num.U64.wrapping_add c p)
    ⦃ d => d.val = (c.val + p.val) % 256 ^ 8 ⦄ := by
  simp only [lift, WP.spec_ok]; rw [← U64_to_le, U64_add_le]

end FloodProofsTerrioCodec
