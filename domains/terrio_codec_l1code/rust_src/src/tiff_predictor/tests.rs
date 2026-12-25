//! The lowered mirror against upstream's text, then the properties the theorems state.

use super::lowered;
use crate::test_rng::XorShift64;

fn bytes(rng: &mut XorShift64, n: usize) -> Vec<u8> {
    (0..n).map(|_| rng.next_u8()).collect()
}

/// Every (rows, trailing bytes) the shape tests use: none, one and several rows, whole and cut.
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
                        let (mut up, mut low) = (orig.clone(), orig);
                        super::unpredict(&mut up, w, spp, size, predictor).unwrap();
                        lowered::unpredict(&mut low, w, spp, size, predictor);
                        assert_eq!(up, low, "predictor={predictor} size={size} spp={spp} w={w} rows={rows} tail={tail}");
                        cases += 1;
                    }
                }
            }
        }
    }
    println!("decoder parity cases: {cases}");
}

/// A row whose length does not fit `usize`: upstream and mirror panic at the multiplication, before
/// they look at the buffer. (Both profiles check for overflow; a build without the check wraps.)
#[test]
fn row_longer_than_usize_panics_in_both() {
    let panics = |f: fn()| std::panic::catch_unwind(f).is_err();
    assert!(panics(|| super::apply_predictor(&mut [], 2, usize::MAX, 1, 2)));
    assert!(panics(|| lowered::apply_predictor(&mut [], 2, usize::MAX, 1, 2)));
    for (w, spp, size) in [(usize::MAX, 1, 2), (usize::MAX, 2, 1)] {
        let p = std::panic::catch_unwind(|| super::unpredict(&mut [], w, spp, size, 3).unwrap());
        let q = std::panic::catch_unwind(|| lowered::unpredict(&mut [], w, spp, size, 3));
        assert!(p.is_err() && q.is_err(), "w={w} spp={spp} size={size}");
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
