//! The lowered mirror against upstream's text, the properties the theorems state, and what happens
//! outside their hypotheses.

use std::io::ErrorKind;
use std::panic::{AssertUnwindSafe, catch_unwind};

use super::lowered;
use crate::test_rng::XorShift64;

mod terrio_fallible;

fn bytes(rng: &mut XorShift64, n: usize) -> Vec<u8> {
    (0..n).map(|_| rng.next_u8()).collect()
}

/// The value of `f`, or the message it panics with.
fn run<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|e| match e.downcast::<String>() {
        Ok(s) => *s,
        Err(e) => e.downcast_ref::<&str>().expect("a panic with a message").to_string(),
    })
}

/// What `f` leaves in a copy of `orig`, or `None` if it panics.
fn outcome(orig: &[u8], f: impl FnOnce(&mut [u8])) -> Option<Vec<u8>> {
    let mut buf = orig.to_vec();
    run(|| f(&mut buf)).ok().map(|()| buf)
}

/// Does an overflow panic in this build? It does in both profiles of `Cargo.toml`. With
/// `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false` it wraps, as in terrio's own release build.
fn overflow_checks() -> bool {
    run(|| std::hint::black_box(u8::MAX) + std::hint::black_box(1)).is_err()
}

/// Every (rows, trailing bytes) the shape tests use. The tail counts bytes: where a row is no longer
/// than that, it holds whole rows as well.
const TAILS: [(usize, usize); 5] = [(0, 0), (0, 1), (1, 0), (2, 1), (3, 3)];

#[test]
fn oracle_needs_a_little_endian_host() {
    assert!(cfg!(target_endian = "little"), "upstream's `unpredict` is native-endian");
}

#[test]
fn encoder_mirror_equals_upstream() {
    let mut rng = XorShift64::new(0x5EED_0001);
    let mut cases = 0u32;
    for predictor in 0..=4u16 {
        for size in [1usize, 2, 4, 8] {
            for stride in 1..=5usize {
                for w in 0..=33usize {
                    for (rows, tail) in TAILS {
                        let rs = w * stride;
                        let orig = bytes(&mut rng, rows * rs * size + tail);
                        let (mut up, mut low) = (orig.clone(), orig);
                        super::apply_predictor(&mut up, predictor, rs, stride, size);
                        lowered::apply_predictor(&mut low, predictor, rs, stride, size);
                        assert_eq!(up, low, "predictor={predictor} size={size} stride={stride} w={w} rows={rows} tail={tail}");
                        cases += 1;
                    }
                }
            }
        }
    }
    // Strides that are not a divisor of the row, and longer than it.
    for size in [1usize, 2, 4, 8] {
        for rs in 1..=9usize {
            for stride in 0..=80usize {
                for predictor in [2u16, 3] {
                    let orig = bytes(&mut rng, 2 * rs * size);
                    let (mut up, mut low) = (orig.clone(), orig);
                    super::apply_predictor(&mut up, predictor, rs, stride, size);
                    lowered::apply_predictor(&mut low, predictor, rs, stride, size);
                    assert_eq!(up, low, "predictor={predictor} size={size} stride={stride} rs={rs}");
                    cases += 1;
                }
            }
        }
    }
    println!("encoder parity cases: {cases}");
}

#[test]
fn decoder_mirror_equals_upstream() {
    let mut rng = XorShift64::new(0x5EED_0002);
    let mut cases = 0u32;
    for predictor in 0..=4u16 {
        let sizes: &[usize] = if predictor == 2 { &[1, 2, 4, 8] } else { &[1, 2, 3, 4, 5, 6, 7, 8] };
        for &size in sizes {
            for spp in 1..=5usize {
                for w in 0..=33usize {
                    for (rows, tail) in TAILS {
                        let orig = bytes(&mut rng, rows * w * spp * size + tail);
                        let (mut up, mut real, mut low) = (orig.clone(), orig.clone(), orig);
                        super::unpredict(&mut up, w, spp, size, predictor).unwrap();
                        terrio_fallible::unpredict(&mut real, w, spp, size, predictor).unwrap();
                        lowered::unpredict(&mut low, w, spp, size, predictor);
                        assert_eq!(up, low, "predictor={predictor} size={size} spp={spp} w={w} rows={rows} tail={tail}");
                        assert_eq!(real, low, "terrio's allocation, predictor={predictor} size={size} spp={spp} w={w}");
                        cases += 1;
                    }
                }
            }
        }
    }
    println!("decoder parity cases: {cases}");
}

/// A row of `isize::MAX + 1` bytes, one more than any `Vec` can hold: (w, spp, size).
const ROW_BEYOND_ISIZE_MAX: (usize, usize, usize) = (1 << (usize::BITS - 2), 1, 2);

/// terrio's decoder asks for its scratch row with `try_reserve_exact` and hands a refusal on as an
/// error, whether `Vec` refuses it (a row beyond `isize::MAX` bytes) or the allocator does. Predictor
/// 2 is undone in place, without a scratch row.
#[test]
fn terrio_returns_an_error_when_the_scratch_row_is_refused() {
    let (w, spp, size) = ROW_BEYOND_ISIZE_MAX;
    assert_eq!(w * spp * size, isize::MAX as usize + 1);
    let decode = |w, spp, size, predictor| terrio_fallible::unpredict(&mut [], w, spp, size, predictor).map_err(|e| e.kind());
    assert_eq!(decode(w, spp, size, 3), Err(ErrorKind::OutOfMemory));
    assert_eq!(decode(w, spp, size, 2), Ok(()));
    // `isize::MAX` bytes pass the check of `Vec`. No 64-bit allocator has them (a 32-bit one may).
    if usize::BITS == 64 {
        assert_eq!(decode(isize::MAX as usize, 1, 1, 3), Err(ErrorKind::OutOfMemory));
    }
}

/// The same row here: the first step at which this crate leaves terrio, before any loop runs. The
/// stand-in of `tiff_predictor.rs` and the mirror allocate with `vec!`, which panics (or, where the
/// allocator refuses, ends the process: not run). The paired tests have `vec!` on both sides and
/// cannot see that. The row fits `usize`, so the hypotheses of the theorems hold for it: the Lean
/// model of `Vec` has no limit at `isize::MAX`.
#[test]
#[cfg_attr(panic = "abort", ignore = "needs unwinding")]
fn mirror_panics_when_the_scratch_row_is_refused() {
    let (w, spp, size) = ROW_BEYOND_ISIZE_MAX;
    let capacity = "capacity overflow".to_string();
    assert_eq!(run(|| super::unpredict(&mut [], w, spp, size, 3).unwrap()), Err(capacity.clone()));
    assert_eq!(run(|| lowered::unpredict(&mut [], w, spp, size, 3)), Err(capacity.clone()));
    assert_eq!(run(|| super::unpredict(&mut [], w, spp, size, 2).unwrap()), Ok(()));
    assert_eq!(run(|| lowered::unpredict(&mut [], w, spp, size, 2)), Ok(()));
    // terrio's encoder uses `vec!` itself, for both predictors.
    for predictor in [2u16, 3] {
        assert_eq!(run(|| super::apply_predictor(&mut [], predictor, w * spp, spp, size)), Err(capacity.clone()));
        assert_eq!(run(|| lowered::apply_predictor(&mut [], predictor, w * spp, spp, size)), Err(capacity.clone()));
    }
}

/// A row whose length does not fit `usize` (`fits` in the hypotheses). Both functions multiply it out
/// before they look at the predictor or the buffer, so it panics for every predictor. In a build
/// without the overflow check the product wraps instead, and there the mirror is no longer terrio.
#[test]
#[cfg_attr(panic = "abort", ignore = "needs unwinding")]
fn row_longer_than_usize() {
    let checked = overflow_checks();
    let overflow = "attempt to multiply with overflow".to_string();
    for predictor in [0u16, 1, 2, 3, 4, u16::MAX] {
        // Wrapped, the first two are still longer than any `Vec`, and the third is 0.
        for (w, spp, size) in [(usize::MAX, 1, 2), (usize::MAX / 2 + 1, 1, 3), (usize::MAX / 2 + 1, 1, 2)] {
            let what = format!("predictor={predictor} w={w} spp={spp} size={size}");
            let enc = run(|| super::apply_predictor(&mut [], predictor, w * spp, spp, size));
            assert_eq!(enc, run(|| lowered::apply_predictor(&mut [], predictor, w * spp, spp, size)), "{what}");
            let dec = run(|| super::unpredict(&mut [], w, spp, size, predictor).unwrap());
            assert_eq!(dec, run(|| lowered::unpredict(&mut [], w, spp, size, predictor)), "{what}");
            if checked {
                assert_eq!((enc, dec), (Err(overflow.clone()), Err(overflow.clone())), "{what}");
            }
        }
    }
    // The product `w * spp` overflows only in the decoder: the encoder is given it.
    let dec = run(|| super::unpredict(&mut [], usize::MAX, 2, 1, 0).unwrap());
    assert_eq!(dec, run(|| lowered::unpredict(&mut [], usize::MAX, 2, 1, 0)));
    assert_eq!(dec, if checked { Err(overflow) } else { Ok(()) });
    // Without the check a product can wrap to a short row. terrio's encoder then stops at the end of
    // that row where the mirror indexes past it.
    if !checked {
        let (w, buf) = (usize::MAX / 2 + 2, [1u8, 2, 3, 4, 5]);
        assert_eq!(w.wrapping_mul(2), 2);
        assert_eq!(outcome(&buf, |b| super::apply_predictor(b, 2, w, 1, 2)), Some(buf.to_vec()));
        assert_eq!(outcome(&buf, |b| lowered::apply_predictor(b, 2, w, 1, 2)), None);
    }
}

/// Sample sizes and predictors that the theorems leave out. terrio and mirror agree there as well,
/// down to the panics, and this is what they do.
#[test]
#[cfg_attr(panic = "abort", ignore = "needs unwinding")]
fn other_sizes_and_predictors() {
    let mut rng = XorShift64::new(0x5EED_0006);
    let mut cases = 0u32;
    for predictor in [0u16, 1, 2, 3, 4, 5, u16::MAX] {
        for size in 0..=10usize {
            for spp in 0..=3usize {
                for w in 0..=4usize {
                    for (rows, tail) in TAILS {
                        let (row, usual) = (w * spp * size, matches!(size, 1 | 2 | 4 | 8));
                        let orig = bytes(&mut rng, rows * row + tail);
                        let what = format!("predictor={predictor} size={size} spp={spp} w={w} rows={rows} tail={tail}");
                        let whole_row = row > 0 && orig.len() >= row;

                        let encode = |predictor: u16| outcome(&orig, |b| super::apply_predictor(b, predictor, w * spp, spp, size));
                        let enc = encode(predictor);
                        assert_eq!(enc, outcome(&orig, |b| lowered::apply_predictor(b, predictor, w * spp, spp, size)), "{what}");
                        // `unreachable!` at the first whole row, for predictor 3 not at size 1.
                        assert_eq!(enc.is_none(), predictor >= 2 && whole_row && !usual, "{what}");
                        // Everything above 3 is encoded as 3.
                        assert!(predictor <= 3 || enc == encode(3), "{what}");

                        let dec = outcome(&orig, |b| super::unpredict(b, w, spp, size, predictor).unwrap());
                        assert_eq!(dec, outcome(&orig, |b| terrio_fallible::unpredict(b, w, spp, size, predictor).unwrap()), "{what}");
                        assert_eq!(dec, outcome(&orig, |b| lowered::unpredict(b, w, spp, size, predictor)), "{what}");
                        // Predictor 2 reads any other size as `u64`, which fails at the first addition, in the
                        // second pixel of a row. Predictor 3 collects a sample in eight bytes.
                        let panics = match predictor {
                            2 => whole_row && !usual && w > 1,
                            3 => whole_row && size > 8,
                            _ => false,
                        };
                        assert_eq!(dec.is_none(), panics, "{what}");

                        // Nothing to do: no size, no such predictor, and no decoding above 3.
                        assert!(size > 0 && predictor >= 2 || enc.as_ref() == Some(&orig), "{what}");
                        assert!(size > 0 && matches!(predictor, 2 | 3) || dec.as_ref() == Some(&orig), "{what}");
                        cases += 1;
                    }
                }
            }
        }
    }
    println!("other sizes and predictors: {cases} cases");
}

/// The encoder is told the samples of a row, the decoder its pixels. That they agree is the caller's
/// part (`row_samples` in the hypotheses): otherwise the decoder undoes other rows.
#[test]
fn encoder_row_and_decoder_width_must_agree() {
    let orig = [1u8, 4, 12, 31];
    for (predictor, size, want) in [(2u16, 1usize, [1u8, 4, 16, 35]), (3, 2, [32, 4, 13, 1])] {
        let (row_samples, w) = (2 / size, 4 / size);
        let mut up = orig;
        super::apply_predictor(&mut up, predictor, row_samples, 1, size);
        super::unpredict(&mut up, w, 1, size, predictor).unwrap();
        let mut low = orig;
        lowered::apply_predictor(&mut low, predictor, row_samples, 1, size);
        lowered::unpredict(&mut low, w, 1, size, predictor);
        assert_eq!((up, low), (want, want), "predictor={predictor}");
    }
}

/// H6 and H7 on upstream's text and on the mirror: each undoes the other, whatever the length.
#[test]
fn round_trips_in_both_directions() {
    let mut rng = XorShift64::new(0xA1B2_C3D4_E5F6_0718);
    for predictor in [2u16, 3] {
        for size in [1usize, 2, 4, 8] {
            for spp in 0..=5usize {
                for w in 0..=64usize {
                    let rows = if w % 7 == 0 { 3 } else { 2 };
                    let orig = bytes(&mut rng, rows * w * spp * size + w % 3);
                    let mut a = orig.clone();
                    super::apply_predictor(&mut a, predictor, w * spp, spp, size);
                    super::unpredict(&mut a, w, spp, size, predictor).unwrap();
                    assert_eq!(a, orig, "upstream decode(encode) p={predictor} size={size} spp={spp} w={w}");
                    super::unpredict(&mut a, w, spp, size, predictor).unwrap();
                    super::apply_predictor(&mut a, predictor, w * spp, spp, size);
                    assert_eq!(a, orig, "upstream encode(decode) p={predictor} size={size} spp={spp} w={w}");
                    lowered::apply_predictor(&mut a, predictor, w * spp, spp, size);
                    lowered::unpredict(&mut a, w, spp, size, predictor);
                    assert_eq!(a, orig, "mirror decode(encode) p={predictor} size={size} spp={spp} w={w}");
                    lowered::unpredict(&mut a, w, spp, size, predictor);
                    lowered::apply_predictor(&mut a, predictor, w * spp, spp, size);
                    assert_eq!(a, orig, "mirror encode(decode) p={predictor} size={size} spp={spp} w={w}");
                }
            }
        }
    }
}

/// H8: `unpredict`'s two paths for one sample a pixel give the same row.
#[test]
fn fast_float_path_equals_sequential_path() {
    let mut rng = XorShift64::new(0x0F1E_2D3C_4B5A_6978);
    for size in [2usize, 4, 8] {
        for wc in 0..=130usize {
            let row = wc * size;
            let orig = bytes(&mut rng, row);
            let (mut fast, mut seq) = (orig.clone(), orig);
            let (mut t1, mut t2) = (bytes(&mut rng, row), bytes(&mut rng, row));
            lowered::float_row_fast(&mut fast, &mut t1, wc, size);
            lowered::float_row_sequential(&mut seq, &mut t2, wc, 1, size, row);
            assert_eq!(fast, seq, "size={size} wc={wc}");
        }
    }
}

/// What TIFF asks for, computed directly, so that two wrong inverses cannot agree with each other.
#[test]
fn encoder_computes_the_tiff_differences() {
    let mut rng = XorShift64::new(0x71FF_0006);
    let le = |b: &[u8]| b.iter().rev().fold(0u128, |a, &x| (a << 8) | u128::from(x));
    for size in [1usize, 2, 4, 8] {
        for spp in 1..=4usize {
            for w in 1..=9usize {
                let rs = w * spp;
                let raw = bytes(&mut rng, rs * size);
                let mut enc = raw.clone();
                lowered::apply_predictor(&mut enc, 2, rs, spp, size);
                let at = |b: &[u8], i: usize| le(&b[i * size..(i + 1) * size]);
                for i in 0..rs {
                    let want = if i < spp { at(&raw, i) } else { (at(&raw, i) + (1 << (8 * size)) - at(&raw, i - spp)) % (1 << (8 * size)) };
                    assert_eq!(at(&enc, i), want);
                }
                let mut enc3 = raw.clone();
                lowered::apply_predictor(&mut enc3, 3, rs, spp, size);
                let mut planes = vec![0u8; raw.len()];
                for i in 0..rs {
                    for b in 0..size {
                        planes[b * rs + i] = raw[i * size + (size - 1 - b)];
                    }
                }
                for j in 0..raw.len() {
                    let want = if j < spp { planes[j] } else { planes[j].wrapping_sub(planes[j - spp]) };
                    assert_eq!(enc3[j], want);
                }
            }
        }
    }
}
