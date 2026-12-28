// SPDX-FileCopyrightText: Copyright 2016 Eric Biggers
// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT
//
//! terrio's canonical, length-limited Huffman construction (derived from libdeflate).
//!
//! Every line between a `// >>> upstream` marker and the next `// <<< upstream` marker is a
//! byte-identical line range of `crates/terrio/src/deflate_compress.rs` in `opengeos/terrio` at commit
//! `c587061111c365ee4612c4d85738148ecd0d92b7`. `scripts/check_l1code_hygiene.py` pins the SHA-256
//! of each range. The markers, this header and the two `mod` lines are the only added text.
//!
//! The extraction reads `sort_symbols`, `build_tree` and `gen_codewords` from here unmodified.
//! `compute_length_counts` (a loop nested in a loop) is rejected by the pinned Aeneas, so
//! [`lowered`] holds it with the inner loop moved into a function.

pub mod lowered;
#[cfg(test)]
mod tests;

// >>> upstream crates/terrio/src/deflate_compress.rs lines 40-42
const MAX_LITLEN_CODEWORD_LEN: u32 = 14;
const MAX_OFFSET_CODEWORD_LEN: u32 = 15;
const MAX_PRE_CODEWORD_LEN: u32 = 7;
// <<< upstream
// >>> upstream crates/terrio/src/deflate_compress.rs lines 46-47
const NUM_LITLEN_SYMS: usize = 288;
const NUM_OFFSET_SYMS: usize = 32;
// <<< upstream

// >>> upstream crates/terrio/src/deflate_compress.rs lines 173-299
const NUM_SYMBOL_BITS: u32 = 10;
const SYMBOL_MASK: u32 = (1 << NUM_SYMBOL_BITS) - 1;
const FREQ_MASK: u32 = !SYMBOL_MASK;

/// Codewords and lengths; litlen in [0, 288), offset in [288, 320) so that the
/// lengths are contiguous like `struct deflate_lens`.
#[derive(Clone)]
struct Codes {
    cw: [u32; NUM_LITLEN_SYMS + NUM_OFFSET_SYMS],
    lens: [u8; NUM_LITLEN_SYMS + NUM_OFFSET_SYMS],
}

/// Sorts the used symbols by (frequency, symbol). libdeflate uses a counting
/// sort plus heapsort; entries are distinct, so any sort gives the same order.
fn sort_symbols(freqs: &[u32], lens: &mut [u8], symout: &mut [u32]) -> usize {
    let mut n = 0;
    for (sym, &f) in freqs.iter().enumerate() {
        if f != 0 {
            symout[n] = sym as u32 | (f << NUM_SYMBOL_BITS);
            n += 1;
        } else {
            lens[sym] = 0;
        }
    }
    symout[..n].sort_unstable();
    n
}

fn build_tree(a: &mut [u32], sym_count: usize) {
    let last_idx = sym_count - 1;
    let (mut i, mut b, mut e) = (0usize, 0usize, 0usize);
    loop {
        let new_freq;
        if i < last_idx && (b == e || (a[i + 1] & FREQ_MASK) <= (a[b] & FREQ_MASK)) {
            new_freq = (a[i] & FREQ_MASK) + (a[i + 1] & FREQ_MASK);
            i += 2;
        } else if b + 2 <= e && (i > last_idx || (a[b + 1] & FREQ_MASK) < (a[i] & FREQ_MASK)) {
            new_freq = (a[b] & FREQ_MASK) + (a[b + 1] & FREQ_MASK);
            a[b] = ((e as u32) << NUM_SYMBOL_BITS) | (a[b] & SYMBOL_MASK);
            a[b + 1] = ((e as u32) << NUM_SYMBOL_BITS) | (a[b + 1] & SYMBOL_MASK);
            b += 2;
        } else {
            new_freq = (a[i] & FREQ_MASK) + (a[b] & FREQ_MASK);
            a[b] = ((e as u32) << NUM_SYMBOL_BITS) | (a[b] & SYMBOL_MASK);
            i += 1;
            b += 1;
        }
        a[e] = new_freq | (a[e] & SYMBOL_MASK);
        e += 1;
        if e >= last_idx {
            break;
        }
    }
}

fn compute_length_counts(a: &mut [u32], root_idx: usize, len_counts: &mut [u32; 16], max_len: u32) {
    len_counts.fill(0);
    len_counts[1] = 2;
    a[root_idx] &= SYMBOL_MASK;
    for node in (0..root_idx).rev() {
        let parent = (a[node] >> NUM_SYMBOL_BITS) as usize;
        let parent_depth = a[parent] >> NUM_SYMBOL_BITS;
        let mut depth = parent_depth + 1;
        a[node] = (a[node] & SYMBOL_MASK) | (depth << NUM_SYMBOL_BITS);
        if depth >= max_len {
            depth = max_len;
            loop {
                depth -= 1;
                if len_counts[depth as usize] != 0 {
                    break;
                }
            }
        }
        len_counts[depth as usize] -= 1;
        len_counts[depth as usize + 1] += 2;
    }
}

fn gen_codewords(a: &mut [u32], lens: &mut [u8], len_counts: &[u32; 16], max_len: u32) {
    let mut i = 0;
    for len in (1..=max_len).rev() {
        for _ in 0..len_counts[len as usize] {
            lens[(a[i] & SYMBOL_MASK) as usize] = len as u8;
            i += 1;
        }
    }
    let mut next = [0u32; 16];
    for len in 2..=max_len as usize {
        next[len] = (next[len - 1] + len_counts[len - 1]) << 1;
    }
    for sym in 0..lens.len() {
        let len = lens[sym] as u32;
        a[sym] = next[len as usize].reverse_bits() >> ((32 - len) & 31);
        next[len as usize] += 1;
    }
}

/// deflate_make_huffman_code(): length-limited canonical Huffman code.
fn make_huffman_code(max_len: u32, freqs: &[u32], lens: &mut [u8], codewords: &mut [u32]) {
    let num_used = sort_symbols(freqs, lens, codewords);
    if num_used < 2 {
        let sym = if num_used != 0 { (codewords[0] & SYMBOL_MASK) as usize } else { 0 };
        let nonzero_idx = if sym != 0 { sym } else { 1 };
        codewords[0] = 0;
        lens[0] = 1;
        codewords[nonzero_idx] = 1;
        lens[nonzero_idx] = 1;
        return;
    }
    build_tree(codewords, num_used);
    let mut len_counts = [0u32; 16];
    compute_length_counts(codewords, num_used - 2, &mut len_counts, max_len);
    gen_codewords(codewords, lens, &len_counts, max_len);
}

#[derive(Clone)]
struct Freqs {
    litlen: [u32; NUM_LITLEN_SYMS],
    offset: [u32; NUM_OFFSET_SYMS],
}

fn make_huffman_codes(freqs: &Freqs, codes: &mut Codes) {
    let (ll_lens, off_lens) = codes.lens.split_at_mut(NUM_LITLEN_SYMS);
    let (ll_cw, off_cw) = codes.cw.split_at_mut(NUM_LITLEN_SYMS);
    make_huffman_code(MAX_LITLEN_CODEWORD_LEN, &freqs.litlen, ll_lens, ll_cw);
    make_huffman_code(MAX_OFFSET_CODEWORD_LEN, &freqs.offset, off_lens, off_cw);
}
// <<< upstream
