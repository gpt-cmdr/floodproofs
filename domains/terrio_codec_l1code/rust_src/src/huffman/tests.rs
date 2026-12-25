//! The lowered mirror against upstream's text, then the properties the theorems state.

use super::lowered;
use super::{Codes, Freqs, MAX_LITLEN_CODEWORD_LEN, MAX_OFFSET_CODEWORD_LEN, MAX_PRE_CODEWORD_LEN, NUM_LITLEN_SYMS, NUM_OFFSET_SYMS};
use crate::test_rng::XorShift64;

/// Runs upstream and mirror from the same leftover buffer contents, requires equal results, then
/// checks what H3, H4a, H4b and H5 state. Returns the lengths.
fn check(max_len: u32, freqs: &[u32], rng: &mut XorShift64, check_decode: bool) -> Vec<u8> {
    let n = freqs.len();
    let garbage_lens: Vec<u8> = (0..n).map(|_| rng.next_u8()).collect();
    let garbage_cw: Vec<u32> = (0..n).map(|_| rng.next_u32()).collect();
    let (mut lens, mut cw) = (garbage_lens.clone(), garbage_cw.clone());
    super::make_huffman_code(max_len, freqs, &mut lens, &mut cw);
    let (mut lens2, mut cw2) = (garbage_lens, garbage_cw);
    lowered::make_huffman_code(max_len, freqs, &mut lens2, &mut cw2);
    assert_eq!(lens, lens2, "lengths, max_len={max_len} freqs={freqs:?}");
    assert_eq!(cw, cw2, "codewords, max_len={max_len} freqs={freqs:?}");

    let mut kraft = 0u64;
    let mut used = Vec::new();
    for s in 0..n {
        let l = u32::from(lens[s]);
        assert!(l <= max_len, "symbol {s} length {l} > {max_len}");
        assert!(freqs[s] == 0 || l >= 1, "used symbol {s} has length 0");
        if l > 0 {
            assert!(cw[s] < 1 << l);
            kraft += 1 << (max_len - l);
            used.push(s);
        }
    }
    assert_eq!(kraft, 1 << max_len, "Kraft sum, max_len={max_len} freqs={freqs:?}");
    if freqs.iter().filter(|&&f| f != 0).count() >= 2 {
        assert!((0..n).all(|s| freqs[s] != 0 || lens[s] == 0), "an unused symbol has a codeword");
    }
    // The canonical code as RFC 1951, section 3.2.2, computes it from the lengths.
    let mut bl_count = [0u32; 16];
    for &s in &used {
        bl_count[usize::from(lens[s])] += 1;
    }
    let (mut next_code, mut code) = ([0u32; 16], 0u32);
    for bits in 1..=max_len as usize {
        code = (code + bl_count[bits - 1]) << 1;
        next_code[bits] = code;
    }
    for &s in &used {
        let l = usize::from(lens[s]);
        let c = next_code[l];
        next_code[l] += 1;
        assert_eq!(cw[s], (0..l).fold(0, |r, j| r | (c >> (l - 1 - j) & 1) << j), "code of symbol {s}");
    }
    if check_decode {
        for &s in &used {
            for &t in &used {
                assert!(s == t || lens[s] > lens[t] || cw[t] & ((1 << lens[s]) - 1) != cw[s], "{s} is a prefix of {t}");
            }
            let stream = cw[s] | (rng.next_u32() << lens[s]);
            assert_eq!(lowered::decode_symbol(stream, &lens, &cw, max_len), Some((s, lens[s])));
        }
    }
    lens
}

/// Every frequency vector over {0, 1, 2, 3, 8} up to length 5, with every length limit allowed.
#[test]
fn small_alphabets_exhaustively() {
    let mut rng = XorShift64::new(0x5EED_0003);
    let values = [0u32, 1, 2, 3, 8];
    let mut cases = 0u32;
    for n in 2..=5usize {
        for code in 0..values.len().pow(n as u32) {
            let mut c = code;
            let freqs: Vec<u32> = (0..n).map(|_| { let v = values[c % values.len()]; c /= values.len(); v }).collect();
            let used = freqs.iter().filter(|&&f| f != 0).count();
            for max_len in 1..=6u32 {
                if used <= 1 << max_len {
                    check(max_len, &freqs, &mut rng, true);
                    cases += 1;
                }
            }
        }
    }
    println!("exhaustive cases: {cases}");
}

#[test]
fn degenerate_and_fibonacci_worst_cases() {
    let mut rng = XorShift64::new(0xDEAD_BEEF_CAFE_BABE);
    for n in [2usize, 19, 32, 288] {
        check(MAX_PRE_CODEWORD_LEN, &vec![0u32; n], &mut rng, true);
        for single in [0, 1, n - 1] {
            let mut f = vec![0u32; n];
            f[single] = 42;
            check(MAX_PRE_CODEWORD_LEN, &f, &mut rng, true);
        }
    }
    for n in [2usize, 3, 4, 7, 8, 15, 16, 19, 31, 32, 64, 128, 256, 288] {
        let max_len = if n <= 19 { MAX_PRE_CODEWORD_LEN } else if n <= 32 { MAX_OFFSET_CODEWORD_LEN } else { MAX_LITLEN_CODEWORD_LEN };
        check(max_len, &vec![1u32; n], &mut rng, n <= 64);
    }
    // Fibonacci frequencies make the deepest trees: 21 levels for 22 symbols, so every limit
    // below that runs the length-limiting path.
    let mut fib = [1u32; 22];
    for i in 2..fib.len() {
        fib[i] = fib[i - 1] + fib[i - 2];
    }
    for max_len in [5u32, 6, 7, 10, 14, 15] {
        let lens = check(max_len, &fib, &mut rng, true);
        assert_eq!(u32::from(*lens.iter().max().unwrap()), max_len, "the limit is reached");
    }
    // The edges of the theorem's hypotheses: 1024 symbols, a frequency sum of 2^22 - 1.
    check(15, &vec![1u32; 1024], &mut rng, false);
    check(10, &vec![4095u32; 1024], &mut rng, false);
    let mut heavy = vec![1u32; 1024];
    heavy[7] = (1 << 22) - 1 - 1023;
    check(10, &heavy, &mut rng, false);

    let mut freqs = Freqs { litlen: [0; NUM_LITLEN_SYMS], offset: [0; NUM_OFFSET_SYMS] };
    freqs.litlen[..22].copy_from_slice(&fib);
    freqs.offset[..22].copy_from_slice(&fib);
    let mut codes = Codes { cw: [0; NUM_LITLEN_SYMS + NUM_OFFSET_SYMS], lens: [0; NUM_LITLEN_SYMS + NUM_OFFSET_SYMS] };
    super::make_huffman_codes(&freqs, &mut codes);
    assert_eq!(codes.lens[..NUM_LITLEN_SYMS].to_vec(), check(MAX_LITLEN_CODEWORD_LEN, &freqs.litlen, &mut rng, true));
    assert_eq!(codes.lens[NUM_LITLEN_SYMS..].to_vec(), check(MAX_OFFSET_CODEWORD_LEN, &freqs.offset, &mut rng, true));
}

#[test]
fn ten_thousand_random_distributions() {
    let mut rng = XorShift64::new(0x1234_5678_9ABC_DEF0);
    for case in 0..10_500usize {
        let (n, max_len, check_decode) = match case % 4 {
            0 => (19usize, MAX_PRE_CODEWORD_LEN, true),
            1 => (32usize, MAX_OFFSET_CODEWORD_LEN, true),
            2 => (16usize, 4 + (case as u32 / 4 % 4), true),
            _ => (288usize, MAX_LITLEN_CODEWORD_LEN, case < 100),
        };
        let mode = rng.next_u32() % 5;
        let mut total = 0u64;
        let mut freqs = vec![0u32; n];
        for f in &mut freqs {
            let raw = match mode {
                0 => rng.next_u32() % 16,
                1 => 1u32 << (rng.next_u32() % 13),
                2 => if rng.next_u32() % 6 == 0 { 1 + rng.next_u32() % 500 } else { 0 },
                3 => 1 + rng.next_u32() % 3,
                _ => rng.next_u32() % 2,
            };
            if total + u64::from(raw) < 1 << 22 {
                *f = raw;
                total += u64::from(raw);
            }
        }
        check(max_len, &freqs, &mut rng, check_decode);
    }
}

/// H1, and the probe of the `sort_unstable` model: the extracted sort gives what std gives.
#[test]
fn insertion_sort_equals_sort_unstable() {
    let mut rng = XorShift64::new(0x5EED_0004);
    for n in 0..=96usize {
        for spread in [1u32, 2, 7, 1000, u32::MAX] {
            let mut a: Vec<u32> = (0..n).map(|_| rng.next_u32() % spread).collect();
            let mut b = a.clone();
            lowered::insertion_sort_u32(&mut a);
            b.sort_unstable();
            assert_eq!(a, b);
        }
    }
}

/// The probe of the `reverse_bits` model: the pairs `Witness/ExternalModels.lean` evaluates.
#[test]
fn reverse_bits_pairs_used_in_lean() {
    for (x, y) in [
        (0u32, 0u32),
        (1, 0x8000_0000),
        (0x8000_0000, 1),
        (0x0000_0006, 0x6000_0000),
        (0x1234_5678, 0x1E6A_2C48),
        (0xDEAD_BEEF, 0xF77D_B57B),
        (0xFFFF_FFFF, 0xFFFF_FFFF),
    ] {
        assert_eq!(x.reverse_bits(), y);
        assert_eq!((0..32).fold(0u32, |r, i| r | ((x >> i & 1) << (31 - i))), y);
    }
}

/// `make_huffman_code_point` and `decode_symbol_point` of `Challenge/Huffman.lean`.
#[test]
fn points_used_in_lean() {
    let mut rng = XorShift64::new(0x5EED_0005);
    assert_eq!(check(2, &[1, 1, 2, 4], &mut rng, true), [2, 2, 2, 2]);
    assert_eq!(check(3, &[1, 1, 2, 4], &mut rng, true), [3, 3, 2, 1], "without the limit");
    let (mut lens, mut cw) = ([7u8; 4], [7u32; 4]);
    lowered::make_huffman_code(2, &[1, 1, 2, 4], &mut lens, &mut cw);
    assert_eq!((lens, cw), ([2, 2, 2, 2], [0, 2, 1, 3]));
    assert_eq!(lowered::decode_symbol(6, &lens, &cw, 2), Some((1, 2)));
}

/// Each hypothesis of `HuffmanArgs` on the symbols, the limit and the frequencies, broken once:
/// upstream and mirror still agree, and either both panic or a symbol that occurs is left without
/// a codeword. So none of them can be dropped. (Both profiles check for overflow; without the
/// check the last case would wrap instead of panicking.)
#[test]
fn outside_the_hypotheses() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    type MakeCode = fn(u32, &[u32], &mut [u8], &mut [u32]);
    let run = |make: MakeCode, max_len: u32, freqs: &[u32]| {
        catch_unwind(AssertUnwindSafe(|| {
            let (mut lens, mut cw) = (vec![0u8; freqs.len()], vec![0u32; freqs.len()]);
            make(max_len, freqs, &mut lens, &mut cw);
            (lens, cw)
        }))
        .ok()
    };
    let mut wide = vec![0u32; 1025];
    wide[3] = 1;
    wide[1024] = 1;
    for (what, max_len, freqs, panics) in [
        ("no symbol", 7, vec![], true),
        ("one symbol", 7, vec![5], true),
        ("1025 symbols", 10, wide, false),
        ("a limit of 0 bits", 0, vec![1, 1], false),
        ("a limit of 16 bits", 16, vec![1, 1], true),
        ("three symbols in one bit", 1, vec![1, 1, 1], true),
        ("a frequency sum of 2^22", 7, vec![1 << 21, 1 << 21], true),
    ] {
        let (up, low) = (run(super::make_huffman_code, max_len, &freqs), run(lowered::make_huffman_code, max_len, &freqs));
        assert_eq!(up, low, "{what}");
        assert_eq!(up.is_none(), panics, "{what}");
        if let Some((lens, _)) = up {
            assert!(freqs.iter().zip(&lens).any(|(&f, &l)| f != 0 && l == 0), "{what}");
        }
    }
}
