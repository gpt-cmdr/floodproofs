// SPDX-FileCopyrightText: Copyright (c) 1998, Frank Warmerdam
// SPDX-FileCopyrightText: Copyright (c) 2008-2012, Even Rouault <even dot rouault at spatialys.com>
// SPDX-FileCopyrightText: lerc-rust contributors
// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT
//
//! terrio's predictor decoder with terrio's own allocation. Tests only; NOT extracted.
//!
//! `tiff_predictor.rs` holds the same text of `float_planes` and `unpredict`, but there the module
//! `fallible` is a stand-in that cannot return an error. The mirror is compared with that text, so
//! those comparisons say nothing about the replaced allocation. Here `fallible` is terrio's.
//!
//! Every line between a `// >>> upstream` marker and the next `// <<< upstream` marker is a
//! byte-identical line range of `crates/terrio/src/dataset.rs` or `crates/terrio/src/tiff_codecs.rs`
//! in `opengeos/terrio` at commit `c587061111c365ee4612c4d85738148ecd0d92b7`;
//! `scripts/check_l1code_hygiene.py` pins the SHA-256 of each range.

/// The part of terrio's `crate::dataset::fallible` that `unpredict` uses.
mod fallible {
// >>> upstream crates/terrio/src/dataset.rs lines 3523-3527
    /// The error of an allocation of `bytes` (`None`: more than the address space) for `what`.
    pub(crate) fn out_of_memory(bytes: Option<usize>, what: &str) -> std::io::Error {
        let size = bytes.map_or_else(|| "more bytes than the address space holds".to_string(), |b| format!("{b} bytes"));
        std::io::Error::new(std::io::ErrorKind::OutOfMemory, format!("cannot allocate {size} for {what}"))
    }
// <<< upstream

// >>> upstream crates/terrio/src/dataset.rs lines 3534-3537
    /// Reserves room for `extra` more elements, or an error.
    pub(crate) fn reserve<T>(v: &mut Vec<T>, extra: usize, what: &str) -> std::io::Result<()> {
        v.try_reserve_exact(extra).map_err(|_| out_of_memory(extra.checked_mul(size_of::<T>()), what))
    }
// <<< upstream

// >>> upstream crates/terrio/src/dataset.rs lines 3550-3557
    /// `len` copies of `value` written now, into a reserved buffer: for buffers decoders fill whole
    /// (chunks), allocated on several threads at once.
    pub(crate) fn filled_now<T: Clone>(len: usize, value: T, what: &str) -> std::io::Result<Vec<T>> {
        let mut v = Vec::new();
        reserve(&mut v, len, what)?;
        v.resize(len, value);
        Ok(v)
    }
// <<< upstream
}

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
