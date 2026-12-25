# Extraction and statements: `domains/terrio_codec_l1code`

> **Epistemic status: `HYPOTHESIS`.** This file records what is extracted, how, and what the labels
> `H1` to `H8` in `Challenge/` mean. The machine-readable pins are in [`extract.lock`](extract.lock).

## 1. What is extracted

Source: `opengeos/terrio` at `c587061111c365ee4612c4d85738148ecd0d92b7` (2026-12-24). The copied
line ranges are listed in [`../rust_src/README.md`](../rust_src/README.md) and pinned by SHA-256 in
the lock.

The plan was to extract terrio's text as it stands. Each function was tried alone with the pinned
tools (Charon `0.1.338`, Aeneas `nightly-2026.12.10-0a8562f`; times on an idle desktop), with this
result:

| Function (terrio's text) | Result | What the pack extracts |
| :--- | :--- | :--- |
| `sort_symbols` | translated (15 s) | terrio's text |
| `build_tree` | translated (127 s) | terrio's text |
| `gen_codewords` | translated (32 s) | terrio's text |
| `compute_length_counts` | fails: `Unimplemented` at its inner loop; partial file | mirror: the inner loop is a function |
| `make_huffman_code` | fails, because it calls `compute_length_counts` | terrio's text, calling the mirror of that function |
| `float_planes` | fails: `Can't end abstraction … non-endable`, `Unreachable`; partial file | mirror |
| `unpredict` | fails: 9 errors after 312 s, in `float_planes`, in its own body and in its closures; partial file | mirror |
| `apply_predictor` | **translated** (871 s), but 7 functions and 1 type have no model | mirror |

A partial file holds an `axiom` in place of the function that failed, so the pack accepts none:
`scripts/regen_extract.py` stops at any `Generated the partial file`, `Ignoring the body of` or
`[Error]` line.

**The mirror of `apply_predictor` is a choice, not a need.** At the first try, on a busy machine,
Aeneas had printed nothing after 1200 s and was stopped. The mirror was written, and the theorems
proved, in the belief that the function does not translate. A second try showed that it does. A
theorem about that translation would not depend on the mirror. It would depend on models, still to
be written and then trusted, of `<[T]>::chunks_exact_mut`, `ChunksExactMut<T>` with its `next` and
`next_back`, `<[T]>::as_chunks`, `into_iter` of `&Vec<T>`, `Result::unwrap_or_default` and
`mem::size_of`. The decoder has no such way out: terrio's `unpredict` and `float_planes` fail.

`rust_src/src/tiff_predictor/lowered.rs` opens with a table of every rewriting rule. That a mirror
returns what terrio's text returns is not proved: `cargo test` compares the two byte for byte.

Two functions of the crate are not terrio's: `insertion_sort_u32` (`H1`) and `decode_symbol` (`H5`).

The module of the predictors is called `tiff_predictor` because terrio's functions have an argument
called `predictor`: in the generated Lean the argument would hide the namespace of that name.

## 2. External functions

Two `core` functions have no model in the Aeneas library: `u32::reverse_bits` and
`<[T]>::sort_unstable`. `FloodProofsTerrioCodec/Extracted/FunsExternal.lean` defines both, so no
axiom remains. Of the 49 `core` and `alloc` functions that the extracted code calls directly, that
is 4 %. For terrio's own text of the eight functions above it would be 9 of 66 (14 %). With the
methods of the trait instances in use, it is 2 of 110 (2 %), and for terrio's own text 15 of 152
(10 %) and the types `ChunksExactMut` and `array::IntoIter`. Lists: `external_share` in the lock.

## 3. The labels

| Label | Statement | Before the extraction it was planned as | Why it changed |
| :-: | :--- | :--- | :--- |
| `H1` | the insertion sort returns an ascending permutation; it equals the model of `sort_unstable` | the first half | the second half ties the model to extracted code |
| `H2` | `build_tree` returns the parents of a tree; on a tree, `compute_length_counts` returns counts with Kraft sum 1, one per leaf, none beyond the limit | the second half, for any input | **false** for any input: with a parent index outside the slice the function panics. `compute_length_counts_needs_tree` proves that |
| `H3` | `make_huffman_code`: length limit, a codeword for each symbol that occurs, Kraft sum 1 | the same, for a variant with the insertion sort | now for terrio's `make_huffman_code`, through the model of `sort_unstable` |
| `H4` | the codewords are RFC 1951's canonical code of the lengths; no codeword is a prefix of another | prefix-freedom of `gen_codewords` alone | stated for the whole construction, where the lengths come from; the canonical-code statement is stronger and implies it |
| `H5` | the reference decoder returns `s` if the bits read start with the codeword of `s` | the same, for `codeword ||| (tail <<< length)` | stated for every `u32` whose low bits are the codeword |
| `H6`, `H7` | predictors 2 and 3: what the encoder and the decoder compute, and that each undoes the other | the two round trips, for buffers of whole rows | holds for a buffer of any length; the specifications keep two wrong inverses from passing |
| `H8` | the split-chain decoder of a predictor-3 row equals the sequential one | the same | no change |

## 4. Commands

`scripts/regen_extract.py` runs them from the lock, in a copy of `rust_src/`:

```bash
charon cargo --preset=aeneas \
  --start-from terrio_codec::tiff_predictor::lowered::apply_predictor \
  --start-from terrio_codec::tiff_predictor::lowered::unpredict \
  --start-from terrio_codec::huffman::lowered::make_huffman_code \
  --start-from terrio_codec::huffman::lowered::insertion_sort_u32 \
  --start-from terrio_codec::huffman::lowered::decode_symbol \
  --dest-file terrio_codec.llbc
aeneas -backend lean -split-files -subdir FloodProofsTerrioCodec/Extracted -dest lean terrio_codec.llbc
```

Aeneas needs about two minutes for this crate on an idle desktop.
