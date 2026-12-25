import FloodProofsTerrioCodec.Proof.Buffers
import FloodProofsTerrioCodec.Proof.Unique

/-! Proof plan — `Predictor`: headline theorems H6, H7, H8
Strategy: The four specifications restate `Proof/Buffers.lean`. A round trip needs no calculation:
the original and the decoder's output are related to the encoder's output by one and the same
`OnRows` relation, which leaves room for one buffer only (`Proof/Unique.lean`). `H8`: both paths
give a row whose differences are the input, so they give the same row.
Lemmas: `predictor2_encode_spec` · `predictor2_decode_spec` · `predictor3_encode_spec` ·
`predictor3_decode_spec` · `OnRows.enc2` · `OnRows.raw2` · `OnRows.enc3` · `OnRows.raw3` ·
`predictor2_decode_encode` · `predictor2_encode_decode` · `predictor3_decode_encode` ·
`predictor3_encode_decode` · `float_planes_eq_sequential` (all 13 proved; 0 open)
first_unjustified_step: that the scratch row can be allocated. In the model `vec![0; n]` succeeds for
every `n`; in Rust it fails beyond `isize::MAX` bytes or if the allocator refuses (the first row of the
ledger in `Spec/Predictor.lean`). The next one: that the mirror
`rust_src/src/tiff_predictor/lowered.rs` does what terrio's `apply_predictor` and `unpredict` do.
`cargo test` compares them on a bounded grid; nothing proves it. Then: that Charon `0.1.338` and Aeneas
`nightly-2026.12.10-0a8562f` translate the mirror faithfully (trusted, not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

theorem predictor2_encode_spec {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    apply_predictor buf 2#u16 rowSamples spp size
    ⦃ enc => OnRows (w.val * spp.val * size.val) (RowDiff2 size.val spp.val)
        buf.val enc.val ⦄ := by
  have := apply_predictor2_spec h buf
  rwa [h.row_samples] at this

theorem predictor2_decode_spec {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    unpredict buf w spp size 2#u16
    ⦃ dec => OnRows (w.val * spp.val * size.val) (RowDiff2 size.val spp.val)
        dec.val buf.val ⦄ := by
  have := unpredict2_spec h buf
  rw [h.row_samples] at this
  exact WP.spec_mono this fun _ hh => hh.flip

theorem predictor3_encode_spec {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    apply_predictor buf 3#u16 rowSamples spp size
    ⦃ enc => OnRows (w.val * spp.val * size.val)
        (RowDiff3 size.val (w.val * spp.val) spp.val) buf.val enc.val ⦄ := by
  have := apply_predictor3_spec h buf
  rwa [h.row_samples] at this

theorem predictor3_decode_spec {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    unpredict buf w spp size 3#u16
    ⦃ dec => OnRows (w.val * spp.val * size.val)
        (RowDiff3 size.val (w.val * spp.val) spp.val) dec.val buf.val ⦄ := by
  have := unpredict3_spec h buf
  rw [h.row_samples] at this
  exact WP.spec_mono this fun _ hh => hh.flip

/-- On rows of whole samples predictor 2 determines the encoded buffer. -/
theorem OnRows.enc2 {w spp N : Nat} {l e e' : List U8}
    (h : OnRows (w * spp * N) (RowDiff2 N spp) l e)
    (h' : OnRows (w * spp * N) (RowDiff2 N spp) l e') : e = e' :=
  OnRows.right_unique (n := w * spp * N) (R := RowDiff2 N spp)
    (fun _ _ _ hr h1 h2 => RowDiff2.enc_unique (hr ▸ Nat.dvd_mul_left N _) h1 h2) h h'

/-- And the raw one. -/
theorem OnRows.raw2 {w spp N : Nat} {l l' e : List U8}
    (h : OnRows (w * spp * N) (RowDiff2 N spp) l e)
    (h' : OnRows (w * spp * N) (RowDiff2 N spp) l' e) : l = l' := by
  rcases Nat.eq_zero_or_pos spp with h0 | h0
  · subst h0
    have e1 := h.2.2
    have e2 := h'.2.2
    simp only [Nat.mul_zero, Nat.zero_mul, List.drop_zero] at e1 e2
    rw [← e1, ← e2]
  · exact OnRows.left_unique (n := w * spp * N) (R := RowDiff2 N spp)
      (fun _ _ _ hr h1 h2 => RowDiff2.raw_unique h0 (hr ▸ Nat.dvd_mul_left N _) h1 h2) h h'

theorem OnRows.enc3 {w spp N : Nat} {l e e' : List U8}
    (h : OnRows (w * spp * N) (RowDiff3 N (w * spp) spp) l e)
    (h' : OnRows (w * spp * N) (RowDiff3 N (w * spp) spp) l e') : e = e' :=
  OnRows.right_unique (R := RowDiff3 N (w * spp) spp)
    (fun _ _ _ _ h1 h2 => RowDiff3.enc_unique h1 h2) h h'

theorem OnRows.raw3 {w spp N : Nat} {l l' e : List U8}
    (h : OnRows (w * spp * N) (RowDiff3 N (w * spp) spp) l e)
    (h' : OnRows (w * spp * N) (RowDiff3 N (w * spp) spp) l' e) : l = l' := by
  rcases Nat.eq_zero_or_pos spp with h0 | h0
  · subst h0
    have e1 := h.2.2
    have e2 := h'.2.2
    simp only [Nat.mul_zero, Nat.zero_mul, List.drop_zero] at e1 e2
    rw [← e1, ← e2]
  · exact OnRows.left_unique (fun r _ _ hr h1 h2 => RowDiff3.raw_unique h0 hr h1 h2) h h'

theorem predictor2_decode_encode {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    (do let enc ← apply_predictor buf 2#u16 rowSamples spp size
        unpredict enc w spp size 2#u16) = ok buf := by
  obtain ⟨enc, he, h1⟩ := spec_exists_ok (predictor2_encode_spec h buf)
  obtain ⟨dec, hd, h2⟩ := spec_exists_ok (predictor2_decode_spec h enc)
  have : dec = buf := Slice.ext _ _ (OnRows.raw2 h2 h1)
  rw [he, bind_ok, hd, this]

theorem predictor2_encode_decode {w spp size rowSamples : Usize}
    (h : Predictor2Args w spp size rowSamples) (buf : Slice U8) :
    (do let dec ← unpredict buf w spp size 2#u16
        apply_predictor dec 2#u16 rowSamples spp size) = ok buf := by
  obtain ⟨dec, hd, h1⟩ := spec_exists_ok (predictor2_decode_spec h buf)
  obtain ⟨enc, he, h2⟩ := spec_exists_ok (predictor2_encode_spec h dec)
  have : enc = buf := Slice.ext _ _ (OnRows.enc2 h2 h1)
  rw [hd, bind_ok, he, this]

theorem predictor3_decode_encode {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    (do let enc ← apply_predictor buf 3#u16 rowSamples spp size
        unpredict enc w spp size 3#u16) = ok buf := by
  obtain ⟨enc, he, h1⟩ := spec_exists_ok (predictor3_encode_spec h buf)
  obtain ⟨dec, hd, h2⟩ := spec_exists_ok (predictor3_decode_spec h enc)
  have : dec = buf := Slice.ext _ _ (OnRows.raw3 h2 h1)
  rw [he, bind_ok, hd, this]

theorem predictor3_encode_decode {w spp size rowSamples : Usize}
    (h : Predictor3Args w spp size rowSamples) (buf : Slice U8) :
    (do let dec ← unpredict buf w spp size 3#u16
        apply_predictor dec 3#u16 rowSamples spp size) = ok buf := by
  obtain ⟨dec, hd, h1⟩ := spec_exists_ok (predictor3_decode_spec h buf)
  obtain ⟨enc, he, h2⟩ := spec_exists_ok (predictor3_encode_spec h dec)
  have : enc = buf := Slice.ext _ _ (OnRows.enc3 h2 h1)
  rw [hd, bind_ok, he, this]

theorem float_planes_eq_sequential {r tmp tmp' : Slice U8} {wc size row : Usize}
    (h : FloatRowArgs r tmp tmp' wc size row) :
    ∃ out t t', float_row_fast r tmp wc size = ok (out, t) ∧
      float_row_sequential r tmp' wc 1#usize size row = ok (out, t') := by
  obtain ⟨hsize, hrow, hr, ht, ht'⟩ := h
  obtain ⟨⟨o1, t1⟩, e1, h1, _⟩ := spec_exists_ok
    (float_row_fast_spec r tmp wc size hsize (by omega) (by omega))
  obtain ⟨⟨o2, t2⟩, e2, h2, _⟩ := spec_exists_ok
    (float_row_sequential_spec r tmp' wc 1#usize size row hsize hrow hr ht' (Or.inl rfl))
  have : o1 = o2 := Slice.ext _ _ (RowDiff3.raw_unique (by simp) (by omega) h1 h2)
  subst this
  exact ⟨o1, t1, t2, e1, e2⟩

end FloodProofsTerrioCodec
