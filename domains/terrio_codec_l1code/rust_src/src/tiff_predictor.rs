// SPDX-FileCopyrightText: Copyright (c) 2000, Frank Warmerdam
// SPDX-FileCopyrightText: Copyright (c) 2007-2010, Even Rouault <even dot rouault at spatialys.com>
// SPDX-FileCopyrightText: Copyright (c) 1998, 2002, Frank Warmerdam <warmerdam@pobox.com>
// SPDX-FileCopyrightText: Copyright (c) 2007-2015, Even Rouault <even dot rouault at spatialys dot com>
// SPDX-FileCopyrightText: lerc-rust contributors
// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT
//
//! terrio's TIFF predictors 2 (horizontal differencing) and 3 (floating point): the oracle the
//! lowered mirror is tested against. NOT extracted (why: `spec/extract_plan.md`, section 1).
//!
//! Every line between a `// >>> upstream` marker and the next `// <<< upstream` marker is a
//! byte-identical line range of `crates/terrio/src/drivers/gtiff_write.rs` or `crates/terrio/src/tiff_codecs.rs`
//! in `opengeos/terrio` at commit `c587061111c365ee4612c4d85738148ecd0d92b7`.
//! `scripts/check_l1code_hygiene.py` pins the SHA-256 of each range. The rest is harness text:
//! the `mod` lines and [`fallible`], which stands in for terrio's fallible allocation.
//! `unpredict` works in native-endian order, so the oracle is only meaningful on a little-endian
//! host; the tests assert that.

pub mod lowered;
#[cfg(test)]
mod tests;

/// Stand-in for `crate::dataset::fallible`: same result, but it aborts when memory runs out
/// instead of returning an error.
mod fallible {
    pub(crate) fn filled_now<T: Clone>(len: usize, value: T, _what: &str) -> std::io::Result<Vec<T>> {
        Ok(vec![value; len])
    }
}

// >>> upstream crates/terrio/src/drivers/gtiff_write.rs lines 2505-2570
/// Applies a TIFF predictor to the little-endian rows of a chunk, as libtiff does: 2 differences
/// each sample with the previous pixel's (as unsigned integers of the sample size, wrapping); 3
/// splits each row's samples into byte planes, most significant first, then differences each
/// byte with the one `stride` bytes before.
///
/// `size` is the sample size in bytes: 1, 2, 4 or 8, as [`DataType::size_bytes`] gives for the
/// types that take a predictor. Other sizes panic.
fn apply_predictor(buf: &mut [u8], predictor: u16, row_samples: usize, stride: usize, size: usize) {
    let row_len = row_samples * size;
    if predictor < 2 || row_len == 0 {
        return;
    }
    // Each row is first copied (predictor 2) or split into byte planes (3) into `src`, then
    // differenced forward from it: reading and writing separate buffers lets the loops vectorize.
    let mut src = vec![0u8; row_len];
    for row in buf.chunks_exact_mut(row_len) {
        if predictor == 2 {
            src.copy_from_slice(row);
            macro_rules! diff {
                ($t:ty) => {{
                    const N: usize = std::mem::size_of::<$t>();
                    let at = stride.min(row_samples) * N;
                    let cur = src[at..].chunks_exact(N);
                    for (d, (c, p)) in row[at..].chunks_exact_mut(N).zip(cur.zip(src.chunks_exact(N))) {
                        let c = <$t>::from_le_bytes(c.try_into().unwrap_or_default());
                        let p = <$t>::from_le_bytes(p.try_into().unwrap_or_default());
                        d.copy_from_slice(&c.wrapping_sub(p).to_le_bytes());
                    }
                }};
            }
            match size {
                1 => diff!(u8),
                2 => diff!(u16),
                4 => diff!(u32),
                8 => diff!(u64),
                _ => unreachable!("a sample of {size} bytes"),
            }
        } else {
            // Little-endian bytes: byte `b` goes to plane `size - 1 - b`, most significant first.
            // Whole samples shifted and narrowed vectorize, which reading every `size`th byte does not.
            macro_rules! planes {
                ($t:ty) => {{
                    const N: usize = std::mem::size_of::<$t>();
                    for (b, plane) in src.chunks_exact_mut(row_samples).rev().enumerate() {
                        for (d, s) in plane.iter_mut().zip(row.as_chunks::<N>().0) {
                            *d = (<$t>::from_le_bytes(*s) >> (8 * b)) as u8;
                        }
                    }
                }};
            }
            match size {
                1 => src.copy_from_slice(row),
                2 => planes!(u16),
                4 => planes!(u32),
                8 => planes!(u64),
                _ => unreachable!("a sample of {size} bytes"),
            }
            // `src[at + k]` is paired with `src[k]`: `at` is `stride` whenever the loop runs.
            let at = stride.min(row_len);
            row[..at].copy_from_slice(&src[..at]);
            for (d, (c, p)) in row[at..].iter_mut().zip(src[at..].iter().zip(&src)) {
                *d = c.wrapping_sub(*p);
            }
        }
    }
}
// <<< upstream

// >>> upstream crates/terrio/src/tiff_codecs.rs lines 1351-1468
/// The `wc` samples of `N` bytes of a row under the floating-point predictor, from `planes`, the
/// row as stored (its byte planes, differenced along the row), into `out`. A byte's value is the
/// sum of the row's bytes up to it: each plane's sums run as a chain of their own, from the sum of
/// the planes before it, rather than one chain along the row, and each sample is written as its
/// bytes are summed: 1.3 to 1.9 times as fast on 512 x 512 Float32 tiles, 2.2 times on Float64.
#[inline(always)]
fn float_planes<const N: usize>(planes: &[u8], out: &mut [u8], wc: usize) {
    let planes: [&[u8]; N] = std::array::from_fn(|b| &planes[b * wc..(b + 1) * wc]);
    let mut sums = [0u8; N];
    let mut before = 0u8;
    for (sum, plane) in sums.iter_mut().zip(planes) {
        *sum = before;
        before = plane.iter().fold(before, |a, &x| a.wrapping_add(x));
    }
    for (v, out) in out.as_chunks_mut::<N>().0.iter_mut().enumerate() {
        for (sum, plane) in sums.iter_mut().zip(planes) {
            *sum = sum.wrapping_add(plane[v]);
        }
        // Most significant first, so big-endian, in native-endian order.
        *out = sums;
        if cfg!(target_endian = "little") {
            out.reverse();
        }
    }
}

/// Undoes a predictor on rows of `w` pixels of `spp` samples of `size` bytes, native-endian:
/// horizontal differencing (2) or the floating-point predictor (3), whose byte planes give
/// native-endian samples whatever the file's byte order, through a row of its own, allocated
/// fallibly. Other predictors leave `data` as it is.
pub(crate) fn unpredict(data: &mut [u8], w: usize, spp: usize, size: usize, predictor: u16) -> std::io::Result<()> {
    let row = w * spp * size;
    if row == 0 {
        return Ok(());
    }
    match predictor {
        2 => {
            for r in data.chunks_exact_mut(row) {
                macro_rules! acc {
                    ($t:ty) => {{
                        for i in spp..w * spp {
                            let (a, b) = (i * size, (i - spp) * size);
                            let prev = <$t>::from_ne_bytes(r[b..b + size].try_into().unwrap());
                            let cur = <$t>::from_ne_bytes(r[a..a + size].try_into().unwrap());
                            r[a..a + size].copy_from_slice(&cur.wrapping_add(prev).to_ne_bytes());
                        }
                    }};
                }
                match size {
                    1 => acc!(u8),
                    2 => acc!(u16),
                    4 => acc!(u32),
                    _ => acc!(u64),
                }
            }
        }
        3 => {
            // Byte planes, most significant first, differenced along the row.
            let wc = w * spp;
            let mut tmp = fallible::filled_now(row, 0u8, "a TIFF row of the floating-point predictor")?;
            for r in data.chunks_exact_mut(row) {
                // A sample a pixel: each plane's sums as a chain of its own, from a copy of the row.
                if spp == 1 && matches!(size, 2 | 4 | 8) {
                    tmp.copy_from_slice(r);
                    match size {
                        2 => float_planes::<2>(&tmp, r, wc),
                        4 => float_planes::<4>(&tmp, r, wc),
                        _ => float_planes::<8>(&tmp, r, wc),
                    }
                    continue;
                }
                // The sums along the row, into `tmp`.
                if spp == 1 {
                    let mut sum = 0u8;
                    for (t, &x) in tmp.iter_mut().zip(r.iter()) {
                        sum = sum.wrapping_add(x);
                        *t = sum;
                    }
                } else {
                    tmp[..spp].copy_from_slice(&r[..spp]);
                    for i in spp..row {
                        tmp[i] = r[i].wrapping_add(tmp[i - spp]);
                    }
                }
                // Each sample from its bytes, one in each plane: most significant first, so
                // big-endian, in native-endian order.
                macro_rules! join {
                    ($n:literal, $t:ty) => {{
                        let planes: [&[u8]; $n] = std::array::from_fn(|b| &tmp[b * wc..(b + 1) * wc]);
                        for (v, out) in r.as_chunks_mut::<$n>().0.iter_mut().enumerate() {
                            *out = <$t>::from_be_bytes(std::array::from_fn(|b| planes[b][v])).to_ne_bytes();
                        }
                    }};
                }
                match size {
                    2 => join!(2, u16),
                    4 => join!(4, u32),
                    8 => join!(8, u64),
                    _ => {
                        for v in 0..wc {
                            let mut be = [0u8; 8];
                            for (b, byte) in be[..size].iter_mut().enumerate() {
                                *byte = tmp[b * wc + v];
                            }
                            let out = &mut r[v * size..(v + 1) * size];
                            out.copy_from_slice(&be[..size]);
                            if cfg!(target_endian = "little") {
                                out.reverse();
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
    Ok(())
}
// <<< upstream
