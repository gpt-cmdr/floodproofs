# FloodProofs Domain: `domains/terrio_codec_l1code` (`FloodProofsTerrioCodec`)

> **Epistemic status: `HYPOTHESIS`** (Track 2, `L1-code` candidate). The pack has 26 frozen Lean statements about the pinned, machine-extracted integer and byte computations. Their proofs compile with Lean `v4.36.0` and use only the axioms `propext`, `Classical.choice` and `Quot.sound` ([verification record](#verification-record)). The status stays `HYPOTHESIS` until all of this has happened:
> 1. someone who did not write the proofs has reviewed the frozen statements (`Spec/`, `Challenge/`) and this version of the pack. **That is still due**;
> 2. Linux Tier A CI (`verify-domain.yml`: `bubblewrap --paranoid`, SLSA attestation) and `verify-l1code-terrio-codec.yml` pass on this pack;
> 3. a cross-family adversarial audit closes with `0` Blockers and `0` Majors.
>
> **Public label after that, NOT attached now:** `KERNEL-VERIFIED (EXACT ARITHMETIC)`, for the frozen statements only and with the qualifier "`L1-code`: extracted safe Rust, integer semantics, nightly MIR". It would not upgrade any `L2`–`L4` claim, and it would not mean that "terrio is formally verified".

This `L1-code` pack has Lean theorems about **machine-extracted Rust**: two safe-Rust parts of
[terrio](https://github.com/opengeos/terrio), a pure-Rust library for geospatial data I/O, are
translated to Lean by Charon and Aeneas, and the theorems are about the translation.

1. **TIFF predictors 2 and 3** (`apply_predictor`, `unpredict`): what encoder and decoder compute, and
   that each undoes the other, on a buffer of any length.
2. **The canonical, length-limited Huffman code** of the DEFLATE encoder (`make_huffman_code`, derived
   from libdeflate): no codeword is longer than the limit, the Kraft sum is exactly 1, the codewords
   are RFC 1951's canonical code, no codeword is a prefix of another, and a reference decoder reads
   them back.

The words of the statements are defined in two files, which are trusted and should be read first:
`FloodProofsTerrioCodec/Spec/Predictor.lean` and `FloodProofsTerrioCodec/Spec/Huffman.lean`.

**Read this before you quote it: the theorems are about a mirror.** For `apply_predictor`,
`unpredict`, `float_planes` and `compute_length_counts` they are not about terrio's own text but about
a **lowered mirror**: the same algorithm with nested loops, chunk iterators and closures rewritten as
loops over indices (`rust_src/src/*/lowered.rs`). That a mirror computes what terrio's text computes
is **tested, not proved**. The predictor mirrors are rewritten throughout; the mirror of
`compute_length_counts` differs from terrio's text in one inner loop. `sort_symbols`, `build_tree` and
`gen_codewords` are extracted from terrio's text unchanged.

The pinned Aeneas fails on terrio's text of `compute_length_counts`. It also failed on `unpredict` and
`float_planes`, but in a slightly older text of the two; terrio's exact text was not tried alone. It
does translate terrio's `apply_predictor`, but a theorem about that translation would have to trust
models of seven more library functions and one type, and nobody has written them
([`spec/extract_plan.md`](spec/extract_plan.md), section 1).

**Read this too: in Lean an allocation always succeeds.** In Rust it need not. Predictors 2 and 3 copy
each row into a scratch row of `w * spp * size` bytes (only the decoder of predictor 2 has none). More
than `isize::MAX` bytes cannot be allocated, however much memory is free, and the allocator can refuse
less. terrio's decoder then returns an error before it touches the buffer; terrio's encoder and both
mirrors panic, or end the process. So read H6 and H7 as statements about a call in Rust only where the
scratch row has at most `isize::MAX` bytes **and** is granted. The first part holds whenever the buffer
contains a whole row, because no Rust slice is longer than `isize::MAX` bytes.

Attribution: William M. Katzenmeyer, P.E., C.F.M. (ORCID: [0009-0009-3288-8204](https://orcid.org/0009-0009-3288-8204)), CLB Engineering Corporation. The Rust under `rust_src/src/` is terrio's and its upstreams' (libdeflate, GDAL, lerc-rust) and adaptations of it, MIT License: [`rust_src/LICENSE-UPSTREAM.txt`](rust_src/LICENSE-UPSTREAM.txt), which must stay with any copy.

## How a theorem reaches the Rust

From the call in terrio down to the kernel. The top row is outside every theorem.

| Step | What happens | Trust |
| :--- | :--- | :--- |
| a call in terrio → the function on its own | the arguments fit the hypotheses, and the scratch row is allocated. terrio's decoder allocates with `try_reserve_exact`; `rust_src/src/tiff_predictor.rs` has a stand-in for that, which panics where terrio returns an error | **outside the theorems**. The boundary is tested with terrio's own allocation functions (`tests/terrio_fallible.rs`); that terrio's calls fit the hypotheses is read off its text |
| `rust_src/src/{huffman,tiff_predictor}.rs` | five line ranges of three terrio files at `c5870611` | copy checked by SHA-256 (`spec/extract.lock`, `scripts/check_l1code_hygiene.py`), and against the public files with `--upstream-root` |
| `rust_src/src/*/lowered.rs` | the mirrors of `apply_predictor`, `unpredict`, `float_planes`, `compute_length_counts` | **tested only**: `cargo test` compares them with terrio's text ([below](#tests-outside-lean)) |
| `rustc nightly-2026-11-25` → MIR → Charon `0.1.338` → Aeneas `nightly-2026.12.10-0a8562f` | writes `Extracted/Types.lean`, `Extracted/Funs.lean` and the list of external functions | **trusted**: compiler, two translators, and Aeneas's Lean models of integers, slices, vectors, arrays and iterators |
| `Extracted/FunsExternal.lean` | definitions (no axioms) of the two `core` functions Aeneas has no model for: `u32::reverse_bits`, `<[T]>::sort_unstable` | **trusted** as models; compared with the compiled functions on sample values, and for `u32` the sort equals the extracted insertion sort (`H1b`) |
| `Spec/`, `Challenge/` | the definitions and statements | **to be reviewed** by a person or a model of another family |
| `Proof/`, `Witness/` | the proofs | checked by the Lean kernel |

`Types.lean` and `Funs.lean` are never edited by hand: `scripts/regen_extract.py` runs the pinned
tools again and requires identical bytes.

## Frozen theorems (`L1`)

Every row is `L1`: a statement about the extracted Lean model. A statement `f x ⦃ r => P r ⦄` is an
Aeneas Hoare triple. It includes that `f x` returns **in that model**: no panic, no integer overflow,
termination. In the column "Rust", **T** is terrio's text; **M** the lowered mirror; **C** a copy of
terrio's body that stands in the mirror's module, so that it calls the mirror of
`compute_length_counts`; **W** a function written for this pack.

| # | Theorem (`FloodProofsTerrioCodec.`) | Rust | Statement |
| :-: | :--- | :--- | :--- |
| H1a | `insertion_sort_u32_sorted_perm` | `insertion_sort_u32` (W) | returns an ascending permutation of its argument |
| H1b | `insertion_sort_u32_eq_sort_model` | the same | equals the model of `sort_unstable` on every slice of `u32` |
| H2a | `build_tree_parents` | `build_tree` (T) | leaves the parents of a binary tree with `n` leaves, and does not touch the symbols |
| H2b | `compute_length_counts_kraft_exact` | `compute_length_counts` (M) | on such a tree: as many codewords as leaves (a number, not which leaf gets which), none longer than the limit, Kraft sum exactly 1, also when the tree is deeper than the limit |
| H2-neg | `compute_length_counts_needs_tree` | the same | without the tree, H2b is false: a counterexample |
| H3 | `make_huffman_code_length_bound_and_kraft` | `make_huffman_code` (C) | every length is at most the limit; every symbol that occurs has a codeword; Kraft sum exactly 1; symbols that do not occur have none, unless fewer than two occur, when there are two codewords of one bit |
| H4a | `make_huffman_code_canonical` | the same | the stored bits are those of RFC 1951's canonical code of the lengths (section 3.2.2), in reverse order (3.1.1) |
| H4c | `make_huffman_code_canonical_codes_fit` | the same | H4a, and every one of those canonical codes fits its length, so that no bit of it is lost |
| H4b | `make_huffman_code_prefix_free` | the same | no codeword is a prefix of another |
| H5 | `decode_symbol_left_inverse` | the same, and `decode_symbol` (W) | if the low bits of a 32-bit word are the codeword of `s`, the pack's reference decoder returns `s` and the codeword's length, whatever the other bits are |
| H6a, H6b | `predictor2_encode_spec`, `predictor2_decode_spec` | `apply_predictor`, `unpredict` (M) | predictor 2: encoded samples are the differences of the raw ones, modulo `256^size`, for the encoder's output and for the decoder's input |
| H6c, H6d | `predictor2_decode_encode`, `predictor2_encode_decode` | the same | predictor 2: decode after encode, and encode after decode, give back the buffer |
| H7a, H7b | `predictor3_encode_spec`, `predictor3_decode_spec` | the same | predictor 3: encoded bytes are the differences of the bytes regrouped into planes, most significant first |
| H7c, H7d | `predictor3_decode_encode`, `predictor3_encode_decode` | the same | predictor 3: both round trips |
| H8 | `float_planes_eq_sequential` | `float_row_fast`, `float_row_sequential` (M) | with one sample to a pixel, the split-chain decoder of a predictor-3 row (the mirror of terrio's `float_planes`) returns the same row as the sequential one. Each has a scratch buffer as long as the row, and what is left in the two can differ |
| P1–P5 | `predictor2_encode_point`, `predictor2_encode_point_tail`, `predictor2_decode_point`, `predictor3_encode_point`, `predictor3_decode_point` | `apply_predictor`, `unpredict` (M) | small buffers with written-out results |
| P6 | `make_huffman_code_point` | `make_huffman_code` (C) | frequencies `1, 1, 2, 4` with a limit of 2 bits: lengths `2, 2, 2, 2`, codewords `0, 2, 1, 3` |
| P7 | `decode_symbol_point` | `decode_symbol` (W) | with that table the word 6 decodes to symbol 1, of 2 bits |

**Read H4a together with H3 or H4c.** For a codeword of `l` bits, `Canonical` fixes the low `l` bits of
the *unreversed* canonical code, and does not say that this code has no higher bits. Lengths that ask
for too many codewords satisfy `Canonical` with two equal codewords, so **`Canonical` alone does not
imply `PrefixFree`** (`canonical_alone_not_prefixFree` in `Witness/Huffman.lean`). For what
`make_huffman_code` returns there are no higher bits: that follows from the lengths and the Kraft sum of
H3, and H4c states it. H4c implies H4b (`Canonical.prefixFree_of_lt` in `Proof/PrefixFree.lean`).

**Hypotheses** (`spec/headline.txt` pairs each bundle with a witness that satisfies it):

- `HuffmanArgs` (H3–H5): 2 to 1024 symbols; output buffers of that length, holding anything; a limit of
  1 to 15 bits; at most `2^limit` symbols that occur; frequencies that add up to less than `2^22`.
- `Predictor2Args`, `Predictor3Args` (H6, H7): samples of 1, 2, 4 or 8 bytes (predictor 3: 2, 4 or 8);
  the encoder is told `w * spp` samples to a row, where the decoder is told `w` and `spp`; the row's
  length fits `usize`. Nothing about the buffer: bytes after the last whole row are left alone, and the
  theorems say so. For a statement about Rust add the condition on the scratch row (above).
- `BuildTreeArgs`, `LengthCountArgs`, `FloatRowArgs` (H2a, H2b, H8): in `Spec/`.

What happens outside them: [Tests outside Lean](#tests-outside-lean).

`spec/extract_plan.md` lists how the statements differ from the ones planned before the extraction.
Only one planned statement was false (H2, now H2b with its counterexample H2-neg).

## What Lean Does NOT Prove (`domains/terrio_codec_l1code`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| A scratch row can be allocated | No | In the model it always can. terrio's decoder returns an error if not, the mirror panics or ends the process. |
| terrio's calls satisfy the hypotheses | No | For the Huffman code, read off `deflate_compress.rs`: `make_huffman_code` is called with (14 bits, 288 symbols), (15, 32) and (7, 19). A block covers fewer than 305,000 bytes: one that begins with fewer left takes them all, and any other is closed after the token or chain of lazy matches that passes 300,000, which adds at most 966 bytes (lines 1228-1232, 1261-1290, 1327-1403). No more symbols than bytes are counted, plus one for the end of the block, and the tables of the fixed code are built from sums of 512 and 32, so every sum of frequencies stays far below `2^22`. For the predictors nothing is claimed about terrio's readers and writers. |
| The lowered mirrors do what terrio's `apply_predictor`, `unpredict`, `float_planes` and `compute_length_counts` do | No (tested) | `cargo test` compares them ([below](#tests-outside-lean)). `float_planes` is compared only through `unpredict`, which hands it rows of the right length; for other lengths the two texts differ. |
| terrio's binaries compute these functions | No | The theorems are about the MIR of one nightly compiler. Code generation and the stable toolchain are outside, and so is the release profile, in which an overflow wraps instead of panicking. |
| Charon, Aeneas and Aeneas's Lean library are right | No (trusted) | Reduced, not removed, by the byte-identical regeneration and by refusing every partial output. |
| `reverse_bits` and `sort_unstable` behave as modelled | No (trusted) | `Extracted/FunsExternal.lean`. The sort model stands for `core`'s function only where the order is total and equal elements are identical, as for `u32`. |
| The Huffman code is optimal, or how far it is from optimal | No | Nothing here compares its cost with another code. Whatever is said about compression ratio needs other evidence. |
| terrio's inflate decodes this code | No | H5 is about a small reference decoder in `rust_src/src/huffman/lowered.rs`. terrio's table-driven inflate is not modelled and not run here. |
| The rest of DEFLATE and TIFF: match finder, block splitting, the coding of the lengths, bit writer, zlib framing and Adler-32, strips, tiles, IFDs, other codecs | No | Outside the extracted functions. |
| Big-endian hosts, SIMD variants | No | The mirrors are scalar and little-endian, and so is every host the tests ran on. |
| Sizes and predictors outside the hypotheses | No | The tests compare mirror and terrio there too, panics included. |
| 32-bit targets | Partly | The theorems leave the width of `usize` open (32 or 64 bits). The tests ran on a 64-bit host and, without the six that need unwinding, on `wasm32-unknown-unknown`; on no other 32-bit target. |
| Floating-point values | Not applicable | Predictor 3 moves and subtracts bytes. Every bit pattern survives a round trip, NaN payloads and `-0.0` included. |
| `L2`–`L4` claims, performance, solution verification, physical validation, engineering approval | No | `L1-code` never upgrades `L2`–`L4`. |

## Tests outside Lean

`cargo test --release` in `rust_src/` runs 20 tests. The numbers below count passes of a loop, not
different inputs: some inputs repeat, and some return before they reach the code in question.

Inside the hypotheses:

- predictor mirrors against terrio's text: 22,832 encoder and 30,600 decoder cases (1 to 5 samples to a
  pixel, 0 to 33 pixels, none to three rows and up to three bytes more, which are whole rows as well
  where a row is that short; the encoder also with strides that do not divide the row). The decoder is
  compared a second time with terrio's own allocation in place;
- Huffman mirror against terrio's text, from random leftover buffer contents: 18,856 small tables (all
  of them over five values, up to five symbols, limits 1 to 6), 10,500 random ones, Fibonacci
  frequencies, 1024 symbols, and a frequency sum of `2^22 - 1`;
- the two external models against the compiled functions, on sample values;
- what H1, H3, H4a, H4b, H5, H6a, H6c, H6d, H7a, H7c, H7d and H8 claim, computed directly on sample inputs,
  and the points P6 and P7.

Outside the hypotheses, terrio's text and the mirror side by side:

| Condition left out | Test | What happens |
| :--- | :--- | :--- |
| the scratch row can be allocated (no hypothesis: the model has no such limit) | `terrio_returns_an_error_when_the_scratch_row_is_refused`, `mirror_panics_when_the_scratch_row_is_refused` | a row of `isize::MAX + 1` bytes: terrio's decoder returns `OutOfMemory` for predictor 3 and succeeds for predictor 2; the mirror panics where terrio returns the error; both encoders panic |
| `fits`: the row's length fits `usize` | `row_longer_than_usize` | with overflow checks a panic, whatever the predictor. Without them the length wraps, and there is a case in which terrio's encoder returns and the mirror panics |
| `size_ok`, and predictors other than 2 and 3 | `other_sizes_and_predictors`: 7,700 cases, sizes 0 to 10, predictors 0 to 5 and 65535 | mirror and terrio agree, panics included; the ledger in `Spec/Predictor.lean` says which sizes panic |
| `row_samples`: encoder and decoder are told the same row | `encoder_row_and_decoder_width_must_agree` | the round trip fails |
| `symbols`, `maxLen_ok`, `fits` of `HuffmanArgs` | `outside_the_hypotheses`: six cases | a panic, or a symbol that occurs without a codeword |
| `lens_len`, `codewords_len` | `output_buffers_of_other_lengths` | a buffer that is too short panics, a longer one does not always |
| `total`: frequencies add up to less than `2^22` | `frequency_sums_beyond_the_bound`: three cases | the weight of a symbol is lost, so that the most frequent one gets one of the longest codewords; or the sum overflows, which panics with overflow checks; one larger sum does no harm |

Not tested: `BuildTreeArgs`, `LengthCountArgs` and `FloatRowArgs` broken in Rust; an allocator that
refuses a row below `isize::MAX` bytes on the mirror's side, which would end the process.

The tests ran in four builds: debug; release; release without overflow checks, as terrio's own release
profile has it; and `wasm32-unknown-unknown`. `scripts/mutation_check.py` changes one place of a mirror
at a time (29 changes) and requires that a test of that module fails by name; all 29 are rejected.

## External functions

The extracted code calls 49 `core` and `alloc` functions directly. The Aeneas library has models of 47;
the other two are defined in `FunsExternal.lean`; none is an axiom. Charon declares 110 functions in
all, with the methods of the trait instances in use, and the same two have no model.
[`evidence/external_calls.txt`](evidence/external_calls.txt) lists them, and
`scripts/external_calls.py` derives the list from the `.llbc` file pinned in `spec/extract.lock`.

## Proof blueprint

315 theorems in 29 files under `Proof/`, none with a `sorry`. Each file starts with its strategy, its
lemmas and its `first_unjustified_step`.

| Step | Files, in order of use |
| :--- | :--- |
| Bytes, blocks, one step of a loop | `Bytes` → `Blocks` → `Steps` |
| Predictor, one row | `Steps` → `EncodeKernels` → `EncodeRows`; `Steps` → `DecodeKernels` → `DecodeRows` |
| Predictor, the buffer (H6a, H6b, H7a, H7b) | `DecodeRows` → `Buffers` |
| Differences determine the row, which gives the round trips and H8 without calculation | `DecodeKernels` → `Unique`; `Buffers`, `Unique` → `Predictor` |
| Tree and Kraft arithmetic (no extracted code) | `Tree` → `Counts`; `LenCounts` → `TreeInv` |
| H1, H2 | `Sort`; `Bits`, `Loops`, `Counts` → `LenCounts`; `TreeInv` → `BuildTree` |
| `sort_symbols`: which symbol sits where | `BuildTree`, `Sort` → `SortSymbols` → `SymMap` |
| `gen_codewords`: lengths, first codes, codewords | `SymMap`, `LengthPos` → `GenLengths`; `LengthPos` → `FirstCode`; both → `GenCodes` → `GenCodewords` |
| H3 to H5 | `GenCodewords` → `PrefixFree`, `Decode` → `MakeHuffman` → `Huffman` |

**`first_unjustified_step`.** Predictors: from a call in terrio to the function on its own, above all that
the scratch row is allocated. Then: that the mirror does what terrio's text does. Huffman: that terrio's
calls satisfy the hypotheses, above all the bound on the sum of the frequencies. Then, in the order in
which the function runs: the model of `sort_unstable`, the mirror of `compute_length_counts`, the model
of `reverse_bits`. Under all of these: that Charon and Aeneas translate faithfully. For the encoder,
`apply_predictor`, the mirror can be avoided: extract terrio's text, and trust the models which that needs.

**Order of writing.** The definitions in `Spec/Predictor.lean` were written before the kernel proofs, but
the text of `Challenge/Predictor.lean` after the row and buffer lemmas had been proved. In the Huffman
half, H1 and H2 were proved before `Challenge/Huffman.lean` existed; H3 to H5 were frozen before
`sort_symbols`, `gen_codewords` and `make_huffman_code` were proved. After that freeze H3 gained a
conjunct, P6 and P7 were added, and four ledger rows got a test. Nothing was weakened. One AI model wrote
statements and proofs in one session, each theorem in one prover round of compile-and-fix iterations;
none was given up. H4c came later, with the counterexample `canonical_alone_not_prefixFree`. The 25
statements that existed before it were not touched, and in `Spec/` only comments changed.

## Package layout

- `rust_src/`: the crate `terrio_codec` ([README](rust_src/README.md)).
- `spec/extract.lock`: every pin: sources, line ranges, tools, commands, expected SHA-256.
- `spec/extract_plan.md`: what was extracted and why, and the labels H1 to H8.
- `spec/generated/FunsExternal_Template.lean`: Aeneas's list of external functions (machine output).
- `FloodProofsTerrioCodec/Extracted/`: `Types.lean`, `Funs.lean` (machine output), `FunsExternal.lean`.
- `FloodProofsTerrioCodec/Spec/`: definitions, hypothesis bundles, Abstraction & Placeholder Ledgers.
- `Challenge/`, `Challenge.lean`: the frozen statements, with `sorry`, for `lake comparator`.
- `FloodProofsTerrioCodec/Proof/`, `FloodProofsTerrioCodec/Witness/`, `Solution.lean`: proofs, witnesses, points.
- `comparator.json`, `spec/headline.txt`, `spec/PrintAxioms.lean`, `spec/SHA256SUMS.txt`: frozen manifest.
- `scripts/`: `regen_extract.py` (Linux), `external_calls.py`, `check_l1code_hygiene.py`,
  `mutation_check.py`, `run_wasm_tests.mjs`. Their own tests: `tests/test_terrio_codec_l1code.py` in the repository.
- `evidence/`: the logs of the runs behind this README ([index](evidence/README.md)).

## Reproduce

```bash
# Rust, any little-endian host, in domains/terrio_codec_l1code/rust_src:
cargo test && cargo test --release
CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false cargo test --release
rustup target add wasm32-unknown-unknown   # the next line needs Node.js
CARGO_TARGET_WASM32_UNKNOWN_UNKNOWN_RUNNER="node ../scripts/run_wasm_tests.mjs" \
  cargo test --release --lib --target wasm32-unknown-unknown
python -I -B ../scripts/mutation_check.py

# The copied Rust against terrio, in the repository's root:
git clone -c core.autocrlf=false https://github.com/opengeos/terrio ../terrio
git -C ../terrio checkout c587061111c365ee4612c4d85738148ecd0d92b7
python -I -B domains/terrio_codec_l1code/scripts/check_l1code_hygiene.py --upstream-root ../terrio

# Extraction, Linux x86_64 only (Charon and Aeneas have no Windows build):
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
curl -fsSLO https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.10-0a8562f/aeneas-linux-x86_64.tar.gz
echo "d6234cb3ce6ed4e634c6983e45defbc9f78003665d1f3a073e0c8428ef3f64c8  aeneas-linux-x86_64.tar.gz" | sha256sum -c
mkdir aeneas && tar -xzf aeneas-linux-x86_64.tar.gz -C aeneas
python3 -I -B domains/terrio_codec_l1code/scripts/regen_extract.py --aeneas-bin "$PWD/aeneas" --keep
# The last line but one names the directory that was kept:
python3 -I -B domains/terrio_codec_l1code/scripts/external_calls.py <kept>/rust_src/terrio_codec.llbc --check

# Lean v4.36.0 (elan), any OS, in domains/terrio_codec_l1code:
lake exe cache get && lake build --wfail FloodProofsTerrioCodec Solution
lake env lean spec/PrintAxioms.lean > print-axioms.log
python -I -B scripts/check_l1code_hygiene.py --axioms-from print-axioms.log
lake env lean --run ../../gate/AxiomAudit.lean FloodProofsTerrioCodec
```

`spec/PrintAxioms.lean` imports `Solution`, which a plain `lake build` leaves out. `lake exe cache get`
downloads compiled Mathlib files; these commands do not rebuild them. On Windows the first build ends
with exit code 1 although everything compiles: Aeneas's Lean library has no release archive for Windows,
so Lake compiles it from source and warns (`aeneas:extraDep`), and `--wfail` counts that warning. Run the
command again; the second build passes.

## Verification record

Local runs; none is an attestation. [`evidence/README.md`](evidence/README.md) says how each was run,
with which tools, and how to match its log to the files here.

| Check | Record |
| :--- | :--- |
| `gate/gate.sh`, steps 1 to 7, with `GATE_PARANOID=1 GATE_REQUIRE_PINNED_SUMS=1 GATE_SKIP_CACHE=1 GATE_UNSANDBOXED=1`: warnings as errors, axiom allowlist and witnesses, `leanchecker` on every module, `lake comparator --paranoid` on all 26 statements | `evidence/runs/gate.log` |
| `spec/PrintAxioms.lean`: 26 entries, each `[propext, Classical.choice, Quot.sound]` | `evidence/runs/axioms.log` |
| `scripts/check_l1code_hygiene.py --axioms-from … --upstream-root …`, and its unit tests | `evidence/runs/hygiene.log` |
| `cargo test` in the four builds | `evidence/runs/rust-tests.log` |
| `scripts/mutation_check.py` | `evidence/runs/mutation.log` |
| `scripts/regen_extract.py`, twice, from different directories, on the first version of this pack; the files that enter the extraction are the same bytes today | `evidence/extraction_1.txt`, `evidence/extraction_2.txt` |
| Aeneas on single functions of terrio | `evidence/upstream_text_probes.txt` |

**Not run:** anything under `bubblewrap`, so there is no Tier A and no Tier B result (the comparator says
of such a run: "Sandbox disabled, this run is not trustworthy"); the two CI workflows; the extraction
with this version of `regen_extract.py`, which needs Linux; a big-endian host; a 32-bit target other than
`wasm32-unknown-unknown`.
