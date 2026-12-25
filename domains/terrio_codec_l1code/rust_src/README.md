# `rust_src/`: the Rust that is extracted, and terrio's text to compare it with

The crate `terrio_codec` has two modules. Each holds terrio's own text and, in a child module
`lowered`, the form that the pinned Aeneas translates.

| File | Content | Extracted? |
| :--- | :--- | :--- |
| `src/huffman.rs` | lines 40-42, 46-47 and 173-299 of `crates/terrio/src/deflate_compress.rs`, unchanged | `sort_symbols`, `build_tree`, `gen_codewords` and their constants |
| `src/huffman/lowered.rs` | `compute_length_counts` with its inner loop as a function; `make_huffman_code`, which calls it; `insertion_sort_u32` and `decode_symbol`, written for this pack | yes |
| `src/tiff_predictor.rs` | lines 2505-2570 of `crates/terrio/src/drivers/gtiff_write.rs` (`apply_predictor`) and 1351-1468 of `crates/terrio/src/tiff_codecs.rs` (`float_planes`, `unpredict`), unchanged | no: the text the mirror is tested against |
| `src/tiff_predictor/lowered.rs` | both functions with loops over chunks, iterator chains and closures replaced by loops over indices (table in its header) | yes |
| `src/*/tests.rs` | the comparison of each `lowered` module with terrio's text, and the theorems' claims as tests | no |

Source: [`opengeos/terrio`](https://github.com/opengeos/terrio) at commit
`c587061111c365ee4612c4d85738148ecd0d92b7` (2026-12-24), MIT License. The notices are in
[`LICENSE-UPSTREAM.txt`](LICENSE-UPSTREAM.txt). Every copied range stands between a
`// >>> upstream PATH lines A-B` and a `// <<< upstream` line, and `../spec/extract.lock` pins the
SHA-256 of each range and of the three upstream files. To compare the ranges with a checkout of
terrio at that commit:

```bash
python -I -B ../scripts/check_l1code_hygiene.py --upstream-root <terrio checkout>
```

The tests (edition 2024, no dependencies, a few seconds; they need a little-endian host):

```bash
cargo test --release
```

The crate's name fixes the Lean namespace `terrio_codec`, and the line numbers of `huffman.rs` and
the two `lowered.rs` files appear in the generated `Funs.lean`. After any change to them, or to
terrio's functions: copy the new ranges, run `../scripts/regen_extract.py` on Linux (it fails on the
old hashes), update `../spec/extract.lock` and `../spec/SHA256SUMS.txt` from a clean regeneration,
and check the proofs again. Never edit `Extracted/Types.lean` or `Extracted/Funs.lean` by hand.
