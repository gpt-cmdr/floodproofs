# `rust_src/`: the Rust that is extracted, and terrio's text to compare it with

The crate `terrio_codec` has two modules. Each holds terrio's own text and, in a child module
`lowered`, the form that the pinned Aeneas translates.

| File | Content | Extracted? |
| :--- | :--- | :--- |
| `src/huffman.rs` | lines 40-42, 46-47 and 173-299 of `crates/terrio/src/deflate_compress.rs`, unchanged | `sort_symbols`, `build_tree`, `gen_codewords` and their constants |
| `src/huffman/lowered.rs` | `compute_length_counts` with its inner loop as a function; `make_huffman_code`, which calls it; `insertion_sort_u32` and `decode_symbol`, written for this pack | yes |
| `src/tiff_predictor.rs` | lines 2505-2570 of `crates/terrio/src/drivers/gtiff_write.rs` (`apply_predictor`) and 1351-1468 of `crates/terrio/src/tiff_codecs.rs` (`float_planes`, `unpredict`), unchanged | no: the text the mirror is tested against |
| `src/tiff_predictor/lowered.rs` | both functions with loops over chunks, iterator chains and closures replaced by loops over indices (table in its header) | yes |
| `src/*/tests.rs` | the comparison of each `lowered` module with terrio's text, the theorems' claims as tests, and what happens outside their hypotheses | no |
| `src/tiff_predictor/tests/terrio_fallible.rs` | lines 3523-3527, 3534-3537 and 3550-3557 of `crates/terrio/src/dataset.rs` (terrio's fallible allocation) and, once more, lines 1351-1468 of `tiff_codecs.rs`, unchanged | no: tests only |

Source: [`opengeos/terrio`](https://github.com/opengeos/terrio) at commit
`c587061111c365ee4612c4d85738148ecd0d92b7` (2026-12-24), MIT License. The notices are in
[`LICENSE-UPSTREAM.txt`](LICENSE-UPSTREAM.txt). Every copied range stands between a
`// >>> upstream PATH lines A-B` and a `// <<< upstream` line, and `../spec/extract.lock` pins the
SHA-256 of each range and of the four upstream files. To compare the ranges with a checkout of
terrio at that commit:

```bash
python -I -B ../scripts/check_l1code_hygiene.py --upstream-root <terrio checkout>
```

In `tiff_predictor.rs` a stand-in replaces terrio's fallible allocation, and the mirror allocates with
`vec!`. Where memory is refused they therefore panic, and terrio returns an error;
`tests/terrio_fallible.rs` has terrio's own allocation, to test that.

The tests (edition 2024, no dependencies; they need a little-endian host):

```bash
cargo test && cargo test --release
CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false cargo test --release   # as in terrio's release build
CARGO_TARGET_WASM32_UNKNOWN_UNKNOWN_RUNNER="node ../scripts/run_wasm_tests.mjs" \
  cargo test --release --lib --target wasm32-unknown-unknown       # 32-bit `usize`; without the tests of panics
```

The crate's name fixes the Lean namespace `terrio_codec`, and the line numbers of `huffman.rs` and
the two `lowered.rs` files appear in the generated `Funs.lean`. After any change to them, or to
terrio's functions: copy the new ranges (also into `tests/terrio_fallible.rs`), run
`../scripts/regen_extract.py` on Linux (it fails on the old hashes), update `../spec/extract.lock`,
`../spec/SHA256SUMS.txt` and the records in `../evidence/` from a clean regeneration, and check the
proofs again. Never edit `Extracted/Types.lean` or `Extracted/Funs.lean` by hand.
