import FloodProofsTerrioCodec.Spec.Predictor

/-! `L1-code` challenge `Predictor`: frozen statements over the MACHINE-EXTRACTED
`terrio_codec.tiff_predictor.lowered.*` definitions (`FloodProofsTerrioCodec/Extracted/Funs.lean`).
Trusted; provers never edit this file.

`H6`, `H7` and `H8` are the labels of `spec/extract_plan.md`. A statement `f x ⦃ r => P r ⦄` is an
Aeneas Hoare triple, which includes `f x = ok _`: no panic, no overflow, termination. The buffer is
arbitrary in every statement: its length need not be a whole number of rows. -/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

open terrio_codec.tiff_predictor.lowered

/-- H6a [H] Predictor 2, encoder: every whole row of the output holds the sample-wise differences
of the same row of the input, and the bytes after the last whole row are unchanged. -/
theorem predictor2_encode_spec {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    apply_predictor buf 2#u16 rowSamples spp size
    ⦃ enc => OnRows (w.val * spp.val * size.val) (RowDiff2 size.val spp.val)
        buf.val enc.val ⦄ := sorry

/-- H6b [H] Predictor 2, decoder: the input's rows are the sample-wise differences of the
output's. -/
theorem predictor2_decode_spec {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    unpredict buf w spp size 2#u16
    ⦃ dec => OnRows (w.val * spp.val * size.val) (RowDiff2 size.val spp.val)
        dec.val buf.val ⦄ := sorry

/-- H6c [H] Predictor 2: decoding what was encoded gives the buffer back, byte for byte. -/
theorem predictor2_decode_encode {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    (do let enc ← apply_predictor buf 2#u16 rowSamples spp size
        unpredict enc w spp size 2#u16) = ok buf := sorry

/-- H6d [H] Predictor 2: encoding what was decoded gives the buffer back. With `H6c`, encoder and
decoder are mutually inverse bijections of the buffers of each length. -/
theorem predictor2_encode_decode {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    (do let dec ← unpredict buf w spp size 2#u16
        apply_predictor dec 2#u16 rowSamples spp size) = ok buf := sorry

/-- H7a [H] Predictor 3, encoder: every whole row of the output holds the byte differences of the
same row of the input after its bytes are regrouped into planes, most significant plane first; the
bytes after the last whole row are unchanged. -/
theorem predictor3_encode_spec {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    apply_predictor buf 3#u16 rowSamples spp size
    ⦃ enc => OnRows (w.val * spp.val * size.val)
        (RowDiff3 size.val (w.val * spp.val) spp.val) buf.val enc.val ⦄ := sorry

/-- H7b [H] Predictor 3, decoder: the input's rows are the regrouped byte differences of the
output's, on the split-chain path (`spp = 1`) and on the general one. -/
theorem predictor3_decode_spec {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    unpredict buf w spp size 3#u16
    ⦃ dec => OnRows (w.val * spp.val * size.val)
        (RowDiff3 size.val (w.val * spp.val) spp.val) dec.val buf.val ⦄ := sorry

/-- H7c [H] Predictor 3: decoding what was encoded gives the buffer back, byte for byte. -/
theorem predictor3_decode_encode {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    (do let enc ← apply_predictor buf 3#u16 rowSamples spp size
        unpredict enc w spp size 3#u16) = ok buf := sorry

/-- H7d [H] Predictor 3: encoding what was decoded gives the buffer back. -/
theorem predictor3_encode_decode {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    (do let dec ← unpredict buf w spp size 3#u16
        apply_predictor dec 3#u16 rowSamples spp size) = ok buf := sorry

/-- H8 [H] For one sample to a pixel, the split-chain decoder of a predictor-3 row (`float_planes`)
returns the same row as the sequential one, whatever the two work buffers held before. -/
theorem float_planes_eq_sequential {r tmp tmp' : Slice U8} {wc size row : Usize}
    (h : FloatRowArgs r tmp tmp' wc size row) :
    ∃ out t t', float_row_fast r tmp wc size = ok (out, t) ∧
      float_row_sequential r tmp' wc 1#usize size row = ok (out, t') := sorry

/-- P1 [point] Predictor 2 on the 2-byte samples `1, 256`: the difference is `255`, so the borrow
crosses the bytes (a byte-wise difference would give `[255, 1]`). -/
theorem predictor2_encode_point :
    apply_predictor (bytes4 1#u8 0#u8 0#u8 1#u8) 2#u16 2#usize 1#usize 2#usize
      = ok (bytes4 1#u8 0#u8 255#u8 0#u8) := sorry

/-- P2 [point] The same row and one more byte, which is no whole row and stays as it is. -/
theorem predictor2_encode_point_tail :
    apply_predictor (bytes5 1#u8 0#u8 0#u8 1#u8 7#u8) 2#u16 2#usize 1#usize 2#usize
      = ok (bytes5 1#u8 0#u8 255#u8 0#u8 7#u8) := sorry

/-- P3 [point] Predictor 2 decodes `P1`'s output: `1, 255` sum to `1, 256`. -/
theorem predictor2_decode_point :
    unpredict (bytes4 1#u8 0#u8 255#u8 0#u8) 2#usize 1#usize 2#usize 2#u16
      = ok (bytes4 1#u8 0#u8 0#u8 1#u8) := sorry

/-- P4 [point] Predictor 3 on the `f32` samples `1.0, 2.0` (`0x3F800000, 0x40000000`): the planes
are `3F 40 | 80 00 | 00 00 | 00 00`, and their differences `3F 01 40 80 00 00 00 00`. -/
theorem predictor3_encode_point :
    apply_predictor (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8)
      3#u16 2#usize 1#usize 4#usize
      = ok (bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8) := sorry

/-- P5 [point] Predictor 3 decodes `P4`'s output. -/
theorem predictor3_decode_point :
    unpredict (bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8)
      2#usize 1#usize 4#usize 3#u16
      = ok (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8) := sorry

end FloodProofsTerrioCodec
