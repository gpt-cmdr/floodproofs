# FloodProofs Domain: `domains/terrio_codec_l1code` (`FloodProofsTerrioCodec`)

> **Epistemic status: `HYPOTHESIS`.** The 25 frozen theorems compile with Lean `v4.36.0` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`; the extraction regenerates byte for byte ([verification record](#verification-record)). The status stays `HYPOTHESIS` until all of this has happened:
> 1. someone who did not write the proofs has read the frozen statements (`Spec/`, `Challenge/`) and says that they mean what the tables below say. This **statement review has not been done**;
> 2. Linux Tier A CI (`verify-domain.yml`: `bubblewrap --paranoid`, SLSA attestation) and `verify-l1code-terrio-codec.yml` pass on this pack;
> 3. a cross-family adversarial audit closes with `0` Blockers and `0` Majors.
>
> **Target label (NOT attached):** `KERNEL-VERIFIED (EXTRACTED SAFE-RUST, INTEGER SEMANTICS, nightly MIR)`, for the frozen statements only. It would not upgrade any `L2`–`L4` claim, and it would not mean that "terrio is formally verified".

This `L1-code` pack has Lean theorems about **machine-extracted Rust**: two safe-Rust parts of
[terrio](https://github.com/opengeos/terrio), a pure-Rust library for geospatial data I/O, are
translated to Lean by Charon and Aeneas, and the theorems are about the translation.

1. **TIFF predictors 2 and 3** (`apply_predictor`, `unpredict`): what encoder and decoder compute, and
   that each undoes the other, on a buffer of any length.
2. **The canonical, length-limited Huffman code** of the DEFLATE encoder (`make_huffman_code`, derived
   from libdeflate): no codeword is longer than the limit, the Kraft sum is exactly 1, the codewords
   are RFC 1951's canonical code, no codeword is a prefix of another, and a reference decoder reads
   them back.

**Read this before you quote it.** For `apply_predictor`, `unpredict`, `float_planes` and
`compute_length_counts` the theorems are not about terrio's own text but about a **lowered mirror**:
the same algorithm with nested loops, chunk iterators and closures rewritten as loops over indices
(`rust_src/src/*/lowered.rs`). That a mirror computes what terrio's text computes is **tested, not
proved**. The predictor mirrors are rewritten throughout; the mirror of `compute_length_counts`
differs from terrio's text in one inner loop. `sort_symbols`, `build_tree` and `gen_codewords` are
extracted from terrio's text unchanged.

For three of the four some rewriting is forced: the pinned Aeneas fails on terrio's text of
`unpredict`, `float_planes` and `compute_length_counts`. For `apply_predictor` it is not. Aeneas
translates terrio's text of it, but a theorem about that translation would have to trust models of
seven more library functions and one type, and nobody has written them
([`spec/extract_plan.md`](spec/extract_plan.md), section 1).

Attribution: William M. Katzenmeyer, P.E., C.F.M. (ORCID: [0009-0009-3288-8204](https://orcid.org/0009-0009-3288-8204)), CLB Engineering Corporation. The Rust under `rust_src/src/` is terrio's and its upstreams' (libdeflate, GDAL, lerc-rust), MIT License: [`rust_src/LICENSE-UPSTREAM.txt`](rust_src/LICENSE-UPSTREAM.txt).

## How a theorem reaches the Rust

| Step | What happens | Trust |
| :--- | :--- | :--- |
| `rust_src/src/{huffman,tiff_predictor}.rs` | five line ranges of three terrio files at `c5870611` | copy checked by SHA-256 (`spec/extract.lock`, `scripts/check_l1code_hygiene.py`) |
| `rust_src/src/*/lowered.rs` | the mirrors of `apply_predictor`, `unpredict`, `float_planes`, `compute_length_counts` | **tested only**: `cargo test` compares them with terrio's text ([below](#tests-outside-lean)) |
| `rustc nightly-2026-11-25` → MIR → Charon `0.1.338` → Aeneas `nightly-2026.12.10-0a8562f` | writes `Extracted/Types.lean`, `Extracted/Funs.lean` and the list of external functions | **trusted**: compiler, two translators, and Aeneas's Lean models of integers, slices, arrays and iterators |
| `Extracted/FunsExternal.lean` | definitions (no axioms) of the two `core` functions Aeneas has no model for: `u32::reverse_bits`, `<[T]>::sort_unstable` | **trusted** as models; compared with the compiled functions on sample values, and for `u32` the sort equals the extracted insertion sort (`H1b`) |
| `Spec/`, `Challenge/` | the definitions and statements | **to be reviewed** by a person or a model of another family |
| `Proof/`, `Witness/` | the proofs | checked by the Lean kernel |

`Types.lean` and `Funs.lean` are never edited by hand: `scripts/regen_extract.py` runs the pinned
tools again and requires identical bytes.

## Frozen theorems

A statement `f x ⦃ r => P r ⦄` is an Aeneas Hoare triple. It includes that `f x` returns: no panic,
no integer overflow, termination. In the column "Rust", **T** is terrio's text, **M** the lowered
mirror, **W** a function written for this pack.

| # | Theorem (`FloodProofsTerrioCodec.`) | Rust | Statement |
| :-: | :--- | :--- | :--- |
| H1a | `insertion_sort_u32_sorted_perm` | `insertion_sort_u32` (W) | returns an ascending permutation of its argument |
| H1b | `insertion_sort_u32_eq_sort_model` | the same | equals the model of `sort_unstable` on every slice of `u32` |
| H2a | `build_tree_parents` | `build_tree` (T) | leaves the parents of a binary tree with `n` leaves, and does not touch the symbols |
| H2b | `compute_length_counts_kraft_exact` | `compute_length_counts` (M) | on such a tree: one codeword per leaf, none longer than the limit, Kraft sum exactly 1, also when the tree is deeper than the limit |
| H2-neg | `compute_length_counts_needs_tree` | the same | without the tree, H2b is false: a counterexample |
| H3 | `make_huffman_code_length_bound_and_kraft` | `make_huffman_code` (T, calls M) | every length is at most the limit; every symbol that occurs has a codeword; Kraft sum exactly 1; symbols that do not occur have none, unless fewer than two occur, when there are two codewords of one bit |
| H4a | `make_huffman_code_canonical` | the same | the codewords are RFC 1951's canonical code of the lengths (section 3.2.2), bits reversed (3.1.1) |
| H4b | `make_huffman_code_prefix_free` | the same | no codeword is a prefix of another |
| H5 | `decode_symbol_left_inverse` | the same, and `decode_symbol` (W) | if the bits read start with the codeword of `s`, the reference decoder returns `s` and the codeword's length, whatever follows |
| H6a, H6b | `predictor2_encode_spec`, `predictor2_decode_spec` | `apply_predictor`, `unpredict` (M) | predictor 2: encoded samples are the differences of the raw ones, modulo `256^size`, for the encoder's output and for the decoder's input |
| H6c, H6d | `predictor2_decode_encode`, `predictor2_encode_decode` | the same | predictor 2: decode after encode, and encode after decode, give back the buffer |
| H7a, H7b | `predictor3_encode_spec`, `predictor3_decode_spec` | the same | predictor 3: encoded bytes are the differences of the bytes regrouped into planes, most significant first |
| H7c, H7d | `predictor3_decode_encode`, `predictor3_encode_decode` | the same | predictor 3: both round trips |
| H8 | `float_planes_eq_sequential` | `float_row_fast`, `float_row_sequential` (M) | with one sample to a pixel, terrio's split-chain decoder of a predictor-3 row equals the sequential one |
| P1–P5 | `predictor2_encode_point`, `predictor2_encode_point_tail`, `predictor2_decode_point`, `predictor3_encode_point`, `predictor3_decode_point` | `apply_predictor`, `unpredict` (M) | small buffers with written-out results |
| P6, P7 | `make_huffman_code_point`, `decode_symbol_point` | `make_huffman_code`, `decode_symbol` | frequencies `1, 1, 2, 4` with a limit of 2 bits, where the limit changes the lengths |

**Hypotheses** (`spec/headline.txt` pairs each bundle with a witness that satisfies it):

- `HuffmanArgs` (H3–H5): 2 to 1024 symbols; buffers of that length, holding anything; a limit of 1
  to 15 bits; at most `2^limit` symbols that occur; **frequencies that add up to less than `2^22`**.
  Without any one of the conditions on symbols, limit and frequencies the claim fails
  (`outside_the_hypotheses` in the Rust tests).
- `Predictor2Args`, `Predictor3Args` (H6, H7): samples of 1, 2, 4 or 8 bytes (predictor 3: 2, 4 or 8);
  the encoder is told `w * spp` samples to a row; the row's length fits `usize`. Nothing about the
  buffer: bytes after the last whole row are left alone, and the theorems say so.
- `BuildTreeArgs`, `LengthCountArgs`, `FloatRowArgs` (H2a, H2b, H8): in `Spec/`.

**Read H4a together with H3.** `Canonical` fixes the low `l` bits of a code of `l` bits. That the
code has no higher bits is not part of H4a. It follows from the length limit and the Kraft sum in H3
(by `kraftSum_eq` and `firstCode_le` under `Proof/`), but no frozen theorem says so.

`spec/extract_plan.md` lists how the statements differ from the ones planned before the extraction.
Only one planned statement was false (H2, now H2b with its counterexample H2-neg).

## What Lean Does NOT Prove (`domains/terrio_codec_l1code`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| The lowered mirrors do what terrio's `apply_predictor`, `unpredict`, `float_planes` and `compute_length_counts` do | No (tested) | The largest gap. `cargo test` compares them on 53,432 buffers and 29,356 frequency tables. |
| terrio's binaries compute these functions | No | The theorems are about the MIR of one nightly compiler. Code generation, the release profile (which does not check for overflow) and the stable toolchain are outside. |
| Charon, Aeneas and Aeneas's Lean library are right | No (trusted) | Reduced, not removed, by the byte-identical regeneration and by refusing every partial output. |
| `reverse_bits` and `sort_unstable` behave as modelled | No (trusted) | `Extracted/FunsExternal.lean`. The sort model stands for `core`'s function only where the order is total and equal elements are identical, as for `u32`. |
| The Huffman code is optimal, or how far it is from optimal | No | Nothing here compares its cost with another code. Whatever is said about compression ratio needs other evidence. |
| terrio's calls satisfy the hypotheses | No | Read off the text: `make_huffman_code` is called with (14 bits, 288 symbols), (15, 32) and (7, 19), and a block ends after at most 305,000 bytes, so the frequencies stay far below `2^22` (`deflate_compress.rs` lines 1228-1232). |
| terrio's inflate decodes this code | No | H5 is about a small reference decoder in `rust_src/src/huffman/lowered.rs`. terrio's table-driven inflate is not modelled and not run here. |
| The rest of DEFLATE and TIFF: match finder, block splitting, the coding of the lengths, bit writer, zlib framing and Adler-32, strips, tiles, IFDs, other codecs | No | Outside the extracted functions. |
| Other variants of the same functions (SIMD, big-endian hosts) | No | The mirrors are scalar and little-endian. |
| Sizes and predictors outside the hypotheses | No | The tests compare mirror and terrio there too (predictors 0 to 4, sizes 1 to 8 for predictor 3). |
| 32-bit targets | Partly | The theorems leave the width of `usize` open (32 or 64 bits). The comparison with terrio's text ran on 64-bit hosts only. |
| Memory running out | No | An allocation always succeeds in the model; terrio's error return is replaced. |
| Floating-point values | Not applicable | Predictor 3 moves and subtracts bytes. Every bit pattern survives a round trip, NaN payloads and `-0.0` included. |
| `L2`–`L4` claims, solution verification, physical validation, engineering approval | No | `L1-code` never upgrades `L2`–`L4`. |

## Tests outside Lean

`cargo test --release` in `rust_src/` (14 tests) covers what the proofs cannot:

- predictor mirrors against terrio's text: 22,832 encoder and 30,600 decoder buffers (1 to 5 samples to
  a pixel, 0 to 33 pixels, none to three rows, whole and cut);
- Huffman mirror against terrio's text, from random leftover buffer contents: 18,856 small tables (all
  of them over five values, up to five symbols, limits 1 to 6), 10,500 random ones, Fibonacci
  frequencies, 1024 symbols, and a frequency sum of `2^22 - 1`;
- the two external models against the compiled functions;
- each hypothesis broken once.

`scripts/mutation_check.py` changes one line of a mirror at a time (23 changes); the tests reject all 23.

## External functions

The extracted code calls 49 `core` and `alloc` functions directly. The Aeneas library models 47; two
(4 %) are defined in `FunsExternal.lean`; none is an axiom. For terrio's own text of the same
functions it would be 9 of 66 (14 %). If the methods of the trait instances in use count as well, it
is 2 of 110 (2 %), and for terrio's own text 15 of 152 (10 %) and two types. The lists are in
`spec/extract.lock` (`external_share`).

## Proof blueprint

312 theorems in 29 files under `Proof/`, all proved. Each file starts with its strategy, its lemmas
and its `first_unjustified_step`.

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

**`first_unjustified_step`.** Predictors: that the mirror does what terrio's text does. Huffman: the same
for `compute_length_counts`, then the two external models. For both, next: that Charon and Aeneas
translate faithfully. For the encoder, `apply_predictor`, the first step can be replaced: extract
terrio's text, and trust the models which that needs.

**Order of writing.** The definitions in `Spec/Predictor.lean` were written before the kernel proofs, but
the text of `Challenge/Predictor.lean` after the row and buffer lemmas had been proved. In the Huffman
half, H1 and H2 were proved before `Challenge/Huffman.lean` existed; H3 to H5 were frozen before
`sort_symbols`, `gen_codewords` and `make_huffman_code` were proved. After that freeze H3 gained a
conjunct, P6 and P7 were added, and four ledger rows got a test. Nothing was weakened. The work did not
stop for a review of the statements, so that review is still due (status, item 1). One AI model wrote
statements and proofs in one session, each theorem in one prover round of compile-and-fix iterations;
none was given up.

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
- `scripts/`: `regen_extract.py` (Linux), `check_l1code_hygiene.py`, `mutation_check.py`.

## Reproduce

```bash
# Rust, any little-endian host:
cargo test --release --manifest-path domains/terrio_codec_l1code/rust_src/Cargo.toml
python -I -B domains/terrio_codec_l1code/scripts/mutation_check.py

# Extraction, Linux x86_64 only (Charon and Aeneas have no Windows build):
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
curl -fsSLO https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.10-0a8562f/aeneas-linux-x86_64.tar.gz
echo "d6234cb3ce6ed4e634c6983e45defbc9f78003665d1f3a073e0c8428ef3f64c8  aeneas-linux-x86_64.tar.gz" | sha256sum -c
mkdir aeneas && tar -xzf aeneas-linux-x86_64.tar.gz -C aeneas
python3 -I -B domains/terrio_codec_l1code/scripts/regen_extract.py --aeneas-bin "$PWD/aeneas"

# Lean v4.36.0 (elan), any OS:
cd domains/terrio_codec_l1code
lake exe cache get && lake build --wfail FloodProofsTerrioCodec Solution
lake env lean spec/PrintAxioms.lean > print-axioms.log
python -I -B scripts/check_l1code_hygiene.py --axioms-from print-axioms.log
lake env lean --run ../../gate/AxiomAudit.lean FloodProofsTerrioCodec
```

`spec/PrintAxioms.lean` imports `Solution`, which a plain `lake build` leaves out. On Windows the first
build ends with exit code 1 although everything compiles: Aeneas's Lean library has no release archive
for Windows, so Lake compiles it from source and warns (`aeneas:extraDep`), and `--wfail` counts that
warning. Run the command again; the second build passes.

## Verification record

Local runs, 2026-12-24, on a `git archive` of commit `099c780`, which introduced this pack; the next
commit changed only this README. Lean and Rust ran on Windows, the extraction on a Linux userland.
None of this is an attestation.

| Check | Result |
| :--- | :--- |
| `gate/gate.sh`, steps 1 to 7, with `GATE_PARANOID=1 GATE_REQUIRE_PINNED_SUMS=1 GATE_SKIP_CACHE=1 GATE_UNSANDBOXED=1` | `GATE PASS` |
| in it, step 4: `lake build --wfail` | 3685 jobs, no warning |
| step 5: `gate/AxiomAudit.lean` | `audited 2593 declarations in FloodProofsTerrioCodec, 15 headline theorems, 0 failures` |
| step 6: `leanchecker` | 37 modules replayed |
| step 7: `lake comparator --paranoid --inadvisably-no-sandbox` | all 25 accepted by the paranoid and the default Lean kernel, lean4lean, nanoda, con-leche and con-ron |
| `FORMAL_TREE_SHA256` of that commit (it covers this README) | `faae1db156c74af68d5f9ba1dbaf4741aa2fe63a1fb0dbcbdbc74b87978f0eca` |
| `COMPARATOR_THEOREMS_SHA256` | `f11592c3f707b123793ee20029f61533f9178f808c47a1d41854285efd53a10a` |
| `spec/PrintAxioms.lean`, 25 theorems | each `[propext, Classical.choice, Quot.sound]` |
| `scripts/regen_extract.py`, twice, from different directories | `PASS` both times: identical `.llbc`, `Types.lean`, `Funs.lean`, template; 0 fail-closed messages |
| `cargo test`, debug and `--release` | 14 passed, 0 failed |
| `scripts/mutation_check.py` | `PASS`: 23 of 23 changes rejected |
| `scripts/check_l1code_hygiene.py --axioms-from … --upstream-root …` | `PASS (i-vii)`; with one violation planted at a time, 21 of 21 reported |
| the commands under [Reproduce](#reproduce), as printed there, with Aeneas compiled from source | all pass; the first build ended with the exit code 1 explained there; Aeneas's 272 `.olean` files came out byte for byte as the gate had used them |

**Not run:** anything under `bubblewrap`, so there is no Tier A and no Tier B result (the comparator says
of this run: "Sandbox disabled, this run is not trustworthy"); the two CI workflows; a 32-bit or
big-endian host.
