// SPDX-FileCopyrightText: Copyright 2016 Eric Biggers
// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT
//
//! What the extraction needs beyond the verbatim functions of the parent module.
//!
//! * [`compute_length_counts`] is upstream's, with its inner `loop` moved into
//!   [`deepest_open_level`]: the pinned Aeneas answers "Unimplemented" for the nested loop.
//! * [`make_huffman_code`] is upstream's text; only the `compute_length_counts` it calls differs.
//! * [`insertion_sort_u32`] and [`decode_symbol`] are written for this pack and are not terrio
//!   code. The first realizes the model of `slice::sort_unstable`; the second states what it means
//!   to decode a codeword.

use super::{NUM_SYMBOL_BITS, SYMBOL_MASK, build_tree, gen_codewords, sort_symbols};

/// The deepest level above `max_len` that still has a codeword to split.
fn deepest_open_level(len_counts: &[u32; 16], max_len: u32) -> u32 {
    let mut depth = max_len;
    loop {
        depth -= 1;
        if len_counts[depth as usize] != 0 {
            break;
        }
    }
    depth
}

pub fn compute_length_counts(a: &mut [u32], root_idx: usize, len_counts: &mut [u32; 16], max_len: u32) {
    len_counts.fill(0);
    len_counts[1] = 2;
    a[root_idx] &= SYMBOL_MASK;
    for node in (0..root_idx).rev() {
        let parent = (a[node] >> NUM_SYMBOL_BITS) as usize;
        let parent_depth = a[parent] >> NUM_SYMBOL_BITS;
        let mut depth = parent_depth + 1;
        a[node] = (a[node] & SYMBOL_MASK) | (depth << NUM_SYMBOL_BITS);
        if depth >= max_len {
            depth = deepest_open_level(len_counts, max_len);
        }
        len_counts[depth as usize] -= 1;
        len_counts[depth as usize + 1] += 2;
    }
}

/// deflate_make_huffman_code(): length-limited canonical Huffman code.
pub fn make_huffman_code(max_len: u32, freqs: &[u32], lens: &mut [u8], codewords: &mut [u32]) {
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

/// Moves the entries of `slice[..i]` greater than `key` one place right; returns the free place.
fn shift_right(slice: &mut [u32], i: usize, key: u32) -> usize {
    let mut j = i;
    while j > 0 && slice[j - 1] > key {
        slice[j] = slice[j - 1];
        j -= 1;
    }
    j
}

/// Insertion sort: an extracted function with the contract of `<[u32]>::sort_unstable`.
pub fn insertion_sort_u32(slice: &mut [u32]) {
    let n = slice.len();
    let mut i = 1usize;
    while i < n {
        let key = slice[i];
        let j = shift_right(slice, i, key);
        slice[j] = key;
        i += 1;
    }
}

/// The first symbol below `n` with length `len` and codeword `prefix`, or `n`.
fn find_symbol(prefix: u32, len: u32, lens: &[u8], codewords: &[u32], n: usize) -> usize {
    let mut sym = 0usize;
    while sym < n {
        if lens[sym] as u32 == len && codewords[sym] == prefix {
            break;
        }
        sym += 1;
    }
    sym
}

/// Reference decoder: the symbol whose codeword is the shortest one that starts `bits_lsb` (first
/// bit lowest, as RFC 1951 packs them), with its length.
pub fn decode_symbol(bits_lsb: u32, lens: &[u8], codewords: &[u32], max_len: u32) -> Option<(usize, u8)> {
    let n = if lens.len() < codewords.len() { lens.len() } else { codewords.len() };
    let mut len = 1u32;
    let mut sym = n;
    while len <= max_len {
        let mask = (1u32 << len) - 1;
        sym = find_symbol(bits_lsb & mask, len, lens, codewords, n);
        if sym < n {
            break;
        }
        len += 1;
    }
    if sym < n { Some((sym, len as u8)) } else { None }
}
