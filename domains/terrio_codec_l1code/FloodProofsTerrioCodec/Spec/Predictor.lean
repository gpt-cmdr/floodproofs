import FloodProofsTerrioCodec.Extracted.Funs

/-! `L1-code` spec `Predictor`: what TIFF predictors 2 and 3 do to a buffer, and the argument
bundles of the frozen statements in `Challenge/Predictor.lean`. Definitions only. Trusted;
provers never edit this file.

The functions under test are NOT defined here. They are the machine-extracted definitions
`terrio_codec.tiff_predictor.lowered.*` of `FloodProofsTerrioCodec/Extracted/Funs.lean` (Charon
`0.1.338` -> Aeneas `nightly-2026.12.10-0a8562f`, from `rust_src/src/tiff_predictor/lowered.rs`,
pinned in `spec/extract.lock`). That Rust is a LOWERED MIRROR of terrio's `apply_predictor` and
`unpredict` (why: `spec/extract_plan.md`, section 1). Every statement here is about the mirror,
and `cargo test` compares the mirror with terrio's text.

Read as statements about Rust, `H6` and `H7` need one condition more than their hypotheses: the
scratch row can be allocated (first row of the ledger). It has `w * spp * size` bytes, which must be
at most `isize::MAX`, and the allocator must grant them. If the buffer holds a whole row, the first
part is met, because no Rust slice is longer. The decoder of predictor 2 has no scratch row.

Abstraction & Placeholder Ledger — Predictor
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| an allocation of any length that fits `usize` succeeds in the model. In Rust it fails beyond `isize::MAX` bytes, or if the allocator refuses: terrio's decoder (`fallible::filled_now`) then returns an error, the mirror and terrio's encoder (`vec![0u8; n]`) panic or end the process | startup-override | `lowered.rs` `apply_predictor`, `unpredict`; terrio's functions in `tests/terrio_fallible.rs` | `terrio_returns_an_error_when_the_scratch_row_is_refused`, `mirror_panics_when_the_scratch_row_is_refused` |
| terrio's `apply_predictor` and `unpredict` are replaced by a lowered mirror (indexed loops, helper functions) | abstract-input | `rust_src/src/tiff_predictor/lowered.rs`, table in its header; upstream text in `rust_src/src/tiff_predictor.rs` | `rust_src/src/tiff_predictor/tests.rs` `encoder_mirror_equals_upstream`, `decoder_mirror_equals_upstream` |
| `size` outside `{1, 2, 4, 8}` (predictor 2) or `{2, 4, 8}` (predictor 3). Size 0: nothing happens. Encoder: predictor 3 works at size 1 too; every size but 0, 1, 2, 4, 8 panics (`unreachable!`) at the first whole row. Decoder: predictor 2 reads the samples as `u64` and panics at the first addition; predictor 3 goes byte by byte and panics above size 8 | skipped-branch | `lowered.rs` `encode_row`, `decode_row2`, `join_row_any` | `other_sizes_and_predictors` (sizes 0 to 10), `decoder_mirror_equals_upstream` (predictor 3 at sizes 1 to 8) |
| predictors other than 2 and 3. Encoder: nothing happens below 2, and every value above 3 is taken for 3. Decoder: nothing happens | skipped-branch | `lowered.rs` `apply_predictor`, `unpredict` | `other_sizes_and_predictors` (0 to 5 and 65535) |
| a row whose length does not fit `usize` (`fits` below). It is multiplied out before the predictor is looked at, so with overflow checks both functions panic for every predictor. Without them, as in terrio's release build, it wraps, and mirror and terrio can differ | skipped-branch | `lowered.rs` `apply_predictor`, `unpredict` (`row_samples * size`) | `row_longer_than_usize`, run with and without the checks |
| the encoder is told one row length and the decoder another (`row_samples` below) | skipped-branch | the callers | `encoder_row_and_decoder_width_must_agree`: the round trip fails |
| native-endian loads and stores are little-endian | startup-override | `lowered.rs` header | none: `oracle_needs_a_little_endian_host` only makes sure of the host; no big-endian run |
| `usize` width is `System.Platform.numBits` (32 or 64), left generic by Aeneas | abstract-input | `Extracted/Funs.lean` | `cargo test` on a 64-bit host and, without the tests of panics, on `wasm32-unknown-unknown` (32 bits) |
-/

namespace FloodProofsTerrioCodec

open Aeneas Aeneas.Std

/-- The number whose little-endian bytes are the given list. -/
def leNat : List U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leNat bs

/-- Block `i` of `l` when `l` is cut into blocks of `n` elements. -/
def block (n : Nat) (l : List U8) (i : Nat) : List U8 := (l.drop (i * n)).take n

/-- TIFF predictor 2 on one row of samples of `N` bytes, `s` samples to a pixel: a sample of
`enc` is the sample of `raw` minus the one a pixel before it, modulo `256 ^ N`; the first pixel
is kept. -/
def RowDiff2 (N s : Nat) (raw enc : List U8) : Prop :=
  enc.length = raw.length ∧
  ∀ i, (i + 1) * N ≤ raw.length →
    leNat (block N enc i) =
      if i < s then leNat (block N raw i)
      else (leNat (block N raw i) + 256 ^ N - leNat (block N raw (i - s))) % 256 ^ N

/-- Byte `j` of a row of `rs` samples of `N` bytes after its bytes are regrouped into `N` planes
of `rs` bytes, the plane of the most significant bytes first. -/
def planeByte (N rs : Nat) (raw : List U8) (j : Nat) : U8 :=
  raw[j % rs * N + (N - 1 - j / rs)]!

/-- TIFF predictor 3 on one row of `rs` samples of `N` bytes, `s` samples to a pixel: a byte of
`enc` is the byte of the regrouped row minus the one `s` bytes before it, modulo 256; the first
`s` bytes are kept. -/
def RowDiff3 (N rs s : Nat) (raw enc : List U8) : Prop :=
  enc.length = raw.length ∧
  ∀ j, j < raw.length →
    (enc[j]!).val =
      if j < s then (planeByte N rs raw j).val
      else ((planeByte N rs raw j).val + 256 - (planeByte N rs raw (j - s)).val) % 256

/-- `R` holds between each whole row of `n` bytes of `l` and the same row of `l'`, and what is
left after the last whole row is the same in both. -/
def OnRows (n : Nat) (R : List U8 → List U8 → Prop) (l l' : List U8) : Prop :=
  l'.length = l.length ∧
  (∀ c, (c + 1) * n ≤ l.length → R (block n l c) (block n l' c)) ∧
  l'.drop (l.length / n * n) = l.drop (l.length / n * n)

/-- Hypothesis bundle for predictor 2: a row is `w` pixels of `spp` samples of `size` bytes, the
encoder is told `w * spp` samples, and the row's length fits `usize`. Nothing is assumed about
the buffer. -/
structure Predictor2Args (w spp size rowSamples : Usize) : Prop where
  row_samples : rowSamples.val = w.val * spp.val
  size_ok : size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8
  fits : w.val * spp.val * size.val ≤ Usize.max

/-- Hypothesis bundle for predictor 3: as `Predictor2Args`, for the sizes of floating-point
samples. -/
structure Predictor3Args (w spp size rowSamples : Usize) : Prop where
  row_samples : rowSamples.val = w.val * spp.val
  size_ok : size.val = 2 ∨ size.val = 4 ∨ size.val = 8
  fits : w.val * spp.val * size.val ≤ Usize.max

/-- Hypothesis bundle for the two decoders of one predictor-3 row: `r` is a row of `wc` samples
of `size` bytes, one sample to a pixel, and each decoder's work buffer is as long. -/
structure FloatRowArgs (r tmp tmp' : Slice U8) (wc size row : Usize) : Prop where
  size_ok : size.val = 2 ∨ size.val = 4 ∨ size.val = 8
  row_eq : row.val = wc.val * size.val
  r_len : r.val.length = row.val
  tmp_len : tmp.val.length = row.val
  tmp'_len : tmp'.val.length = row.val

/-- The buffer of four bytes `[a, b, c, d]` (for the point checks). -/
def bytes4 (a b c d : U8) : Slice U8 :=
  Slice.from [a, b, c, d] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- The buffer of five bytes `[a, b, c, d, e]` (for the point checks). -/
def bytes5 (a b c d e : U8) : Slice U8 :=
  Slice.from [a, b, c, d, e] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- The buffer of eight bytes `[a, b, c, d, e, f, g, h]` (for the point checks). -/
def bytes8 (a b c d e f g h : U8) : Slice U8 :=
  Slice.from [a, b, c, d, e, f, g, h]
    (by simp only [List.length_cons, List.length_nil]; scalar_tac)

end FloodProofsTerrioCodec
