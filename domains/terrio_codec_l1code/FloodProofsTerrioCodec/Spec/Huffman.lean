import FloodProofsTerrioCodec.Extracted.Funs

/-! `L1-code` spec `Huffman`: what terrio's canonical, length-limited Huffman construction returns,
and the argument bundles of the frozen statements in `Challenge/Huffman.lean`. Definitions only.
Trusted; provers never edit this file.

The functions under test are NOT defined here. They are the machine-extracted definitions
`terrio_codec.huffman.*` of `FloodProofsTerrioCodec/Extracted/Funs.lean` (Charon `0.1.338` ->
Aeneas `nightly-2026.12.10-0a8562f`, pinned in `spec/extract.lock`). `sort_symbols`, `build_tree`
and `gen_codewords` are extracted from terrio's text as it stands. `compute_length_counts` and
`make_huffman_code` are extracted from a LOWERED MIRROR, `rust_src/src/huffman/lowered.rs`,
because the pinned Aeneas rejects the loop nested in the first; `cargo test` compares the mirror
with terrio's text. `insertion_sort_u32` and `decode_symbol` were written for this pack and are
not terrio code.

A tree entry is a `u32` that holds a symbol in its low ten bits and, in the 22 bits above, first
a frequency, then the index of the parent node, then a depth.

Indexing is total here: `l[k]!` is 0 for a `k` beyond the end of `l`, where Rust panics. So what
`H2a` and `H2b` say of every `k` (`symAt`) and of every length (`cnt`, whose array ends at 15) is
about the Rust only up to the end, and about that 0 beyond it.

Abstraction & Placeholder Ledger — Huffman
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| terrio's `compute_length_counts` is replaced by a lowered mirror whose inner loop is a function | abstract-input | `rust_src/src/huffman/lowered.rs`; upstream text in `rust_src/src/huffman.rs` | `rust_src/src/huffman/tests.rs` `check`, run by `small_alphabets_exhaustively`, `degenerate_and_fibonacci_worst_cases`, `ten_thousand_random_distributions` |
| `<[u32]>::sort_unstable` is a definition, not extracted code: `core` implements it with `unsafe` | abstract-input | `FloodProofsTerrioCodec/Extracted/FunsExternal.lean` | `insertion_sort_equals_sort_unstable`; in Lean `insertion_sort_u32_eq_sort_model` |
| `u32::reverse_bits` is a definition (a compiler intrinsic in `core`) | abstract-input | `FloodProofsTerrioCodec/Extracted/FunsExternal.lean` | `reverse_bits_pairs_used_in_lean`, the same pairs in `Witness/ExternalModels.lean` |
| the frequencies add up to less than `2 ^ 22` (`total` below); beyond that a packed entry can lose high bits or overflow, but not every larger sum fails | skipped-branch | `huffman.rs` `sort_symbols`, `build_tree` | `degenerate_and_fibonacci_worst_cases` runs the largest sum allowed, `frequency_sums_beyond_the_bound` larger ones. That terrio keeps to it is read off its text, not proved (`README.md`, "What Lean Does NOT Prove") |
| `max_len` outside `1 ..= 15`, more used symbols than codewords of `max_len` bits, more than 1024 symbols, fewer than 2 | skipped-branch | `huffman.rs` `make_huffman_code`; terrio calls it with (14, 288 symbols), (15, 32) and (7, 19) | `outside_the_hypotheses`: a panic, or a symbol that occurs without a codeword |
| output buffers that are shorter or longer than the frequencies (`lens_len`, `codewords_len` below) | skipped-branch | `huffman.rs` `make_huffman_code`, `gen_codewords` | `output_buffers_of_other_lengths`: a short one panics, a long one does not always |
| `decode_symbol` stands for a decoder; terrio's table-driven inflate is not modelled | abstract-input | `rust_src/src/huffman/lowered.rs` | `check` decodes codewords with random bits after them; nothing in this pack runs terrio's inflate |
| `usize` width is `System.Platform.numBits` (32 or 64), left generic by Aeneas | abstract-input | `Extracted/Funs.lean` | `cargo test` on a 64-bit host and, without the tests of panics, on `wasm32-unknown-unknown` (32 bits) |
-/

namespace FloodProofsTerrioCodec

open Aeneas Aeneas.Std

/-- Every entry is at most every later one. -/
def Ascending (l : List U32) : Prop := l.Pairwise (fun a b => a.val ≤ b.val)

/-- The low ten bits of entry `k`: its symbol. -/
def symAt (a : List U32) (k : Nat) : Nat := (a[k]!).val % 1024

/-- The high 22 bits of entry `k`: a frequency, a parent's index or a depth. -/
def topAt (a : List U32) (k : Nat) : Nat := (a[k]!).val / 1024

/-- `par` gives the parents of the nodes `0 .. root` of a tree: a parent has a larger index than
its children, the parents ascend, and no three nodes share one. -/
structure TreeFn (par : Nat → Nat) (root : Nat) : Prop where
  up : ∀ k, k < root → k < par k ∧ par k ≤ root
  mono : ∀ k, k + 1 < root → par k ≤ par (k + 1)
  two : ∀ k, k + 2 < root → par k < par (k + 2)

/-- The number of codewords of `l` bits in the array of counts. -/
def cnt (lc : Array U32 16#usize) (l : Nat) : Nat := (lc.val[l]!).val

/-- The number of codewords of `1 ..= M` bits, `c l` being that of `l` bits. -/
def total (M : Nat) (c : Nat → Nat) : Nat := ∑ l ∈ Finset.Icc 1 M, c l

/-- The Kraft sum of the counts, in units of `2 ^ -M`: a complete code has the sum `2 ^ M`. -/
def kraft (M : Nat) (c : Nat → Nat) : Nat := ∑ l ∈ Finset.Icc 1 M, c l * 2 ^ (M - l)

/-- The Kraft sum of a list of codeword lengths, in units of `2 ^ -M`. Length 0 means that the
symbol has no codeword. Meant for lengths of at most `M`: a longer one counts as if it were `M`, since
`M - l` is 0 then. -/
def kraftSum (M : Nat) (lens : List U8) : Nat :=
  ∑ s ∈ (Finset.range lens.length).filter (fun s => (lens[s]!).val ≠ 0), 2 ^ (M - (lens[s]!).val)

/-- The number of symbols that occur. -/
def usedCount (freqs : List U32) : Nat :=
  ((Finset.range freqs.length).filter (fun s => (freqs[s]!).val ≠ 0)).card

/-- How many of the first `n` symbols have a codeword of `l` bits. -/
def lenCount (lens : List U8) (l n : Nat) : Nat :=
  ((Finset.range n).filter (fun s => (lens[s]!).val = l)).card

/-- RFC 1951, section 3.2.2, step 2: the smallest code of each length, `c l` being the number of
codes of length `l`. -/
def firstCode (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | l + 2 => 2 * (firstCode c (l + 1) + c (l + 1))

/-- `x` holds the `l` bits of the code `c` in reverse order. RFC 1951, section 3.1.1: a Huffman
code is packed starting with its most significant bit, and the first bit packed is the lowest. -/
def ReversedBits (l c x : Nat) : Prop :=
  x < 2 ^ l ∧ ∀ j, j < l → x.testBit j = c.testBit (l - 1 - j)

/-- RFC 1951, section 3.2.2: the codewords are the canonical code of the lengths. The code of a
symbol is the smallest one of its length plus the number of earlier symbols of that length.

For a codeword of `l` bits this uses the low `l` bits of that number, the unreversed code, and does
not say that there are no higher ones. If there are, two codewords can be equal, so `Canonical` alone
does not imply `PrefixFree` (`canonical_alone_not_prefixFree` in `Witness/Huffman.lean`). In what
`make_huffman_code` returns there are none: `make_huffman_code_canonical_codes_fit`. -/
def Canonical (lens : List U8) (cw : List U32) : Prop :=
  ∀ s, s < lens.length → 0 < (lens[s]!).val →
    ReversedBits (lens[s]!).val
      (firstCode (fun l => lenCount lens l lens.length) (lens[s]!).val
        + lenCount lens (lens[s]!).val s)
      (cw[s]!).val

/-- No codeword starts another one, the first bit of a codeword being its lowest. Meant for codewords
without bits above their length, which `Canonical` guarantees: a word `cw[s]` with such a bit
satisfies the inequality trivially. -/
def PrefixFree (lens : List U8) (cw : List U32) : Prop :=
  ∀ s t, s < lens.length → t < lens.length → s ≠ t →
    0 < (lens[s]!).val → (lens[s]!).val ≤ (lens[t]!).val →
    (cw[t]!).val % 2 ^ (lens[s]!).val ≠ (cw[s]!).val

/-- Hypothesis bundle for `build_tree`: `n` leaves in the first `n` entries, with frequencies that
add up to less than `2 ^ 22`. They need not be sorted: that matters to the lengths being optimal,
which no statement here claims. -/
structure BuildTreeArgs (a : Slice U32) (n : Usize) : Prop where
  two_le : 2 ≤ n.val
  le_len : n.val ≤ a.val.length
  le_symbols : n.val ≤ 1024
  total : ∑ k ∈ Finset.range n.val, topAt a.val k < 2 ^ 22

/-- Hypothesis bundle for `compute_length_counts`: the entries `0 ..= root` are a tree as
`build_tree` leaves it, and its `root + 2` leaves can have codewords of `maxLen` bits. -/
structure LengthCountArgs (a : Slice U32) (root : Usize) (maxLen : U32) : Prop where
  root_lt : root.val < a.val.length
  tree : TreeFn (topAt a.val) root.val
  maxLen_ok : 1 ≤ maxLen.val ∧ maxLen.val ≤ 15
  fits : root.val + 2 ≤ 2 ^ maxLen.val

/-- Hypothesis bundle for `make_huffman_code`. What the two output buffers hold on entry is
arbitrary. -/
structure HuffmanArgs (maxLen : U32) (freqs : Slice U32) (lens : Slice U8) (codewords : Slice U32) :
    Prop where
  symbols : 2 ≤ freqs.val.length ∧ freqs.val.length ≤ 1024
  lens_len : lens.val.length = freqs.val.length
  codewords_len : codewords.val.length = freqs.val.length
  maxLen_ok : 1 ≤ maxLen.val ∧ maxLen.val ≤ 15
  total : ∑ s ∈ Finset.range freqs.val.length, (freqs.val[s]!).val < 2 ^ 22
  fits : usedCount freqs.val ≤ 2 ^ maxLen.val

/-- The slice of four words `[a, b, c, d]` (for the point checks). -/
def words4 (a b c d : U32) : Slice U32 :=
  Slice.from [a, b, c, d] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

end FloodProofsTerrioCodec
