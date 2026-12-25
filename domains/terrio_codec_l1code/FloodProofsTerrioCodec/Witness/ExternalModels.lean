import FloodProofsTerrioCodec.Extracted.FunsExternal
import FloodProofsTerrioCodec.Proof.Sort

/-! Golden values for the two hand-written models of `Extracted/FunsExternal.lean`.

The `reverse_bits` pairs are the ones that `rust_src/src/huffman/tests.rs`
(`reverse_bits_pairs_used_in_lean`) checks against the compiled `u32::reverse_bits`. The model of
`sort_unstable` is covered by a theorem instead: `insertion_sort_u32_eq_sort_model` says that on
every slice of `u32` it returns what the insertion sort extracted from Rust returns, and
`insertion_sort_equals_sort_unstable` compares that insertion sort with the compiled
`sort_unstable`. -/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

theorem reverse_bits_golden :
    core.num.U32.reverse_bits 0#u32 = ok 0#u32 ∧
    core.num.U32.reverse_bits 1#u32 = ok 0x80000000#u32 ∧
    core.num.U32.reverse_bits 0x80000000#u32 = ok 1#u32 ∧
    core.num.U32.reverse_bits 0x00000006#u32 = ok 0x60000000#u32 ∧
    core.num.U32.reverse_bits 0x12345678#u32 = ok 0x1E6A2C48#u32 ∧
    core.num.U32.reverse_bits 0xDEADBEEF#u32 = ok 0xF77DB57B#u32 ∧
    core.num.U32.reverse_bits 0xFFFFFFFF#u32 = ok 0xFFFFFFFF#u32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact congrArg ok (UScalar.eq_of_val_eq (by decide))

end FloodProofsTerrioCodec
