// SPDX-FileCopyrightText: Copyright (c) 2000, Frank Warmerdam
// SPDX-FileCopyrightText: Copyright (c) 2007-2010, Even Rouault <even dot rouault at spatialys.com>
// SPDX-FileCopyrightText: Copyright (c) 1998, 2002, Frank Warmerdam <warmerdam@pobox.com>
// SPDX-FileCopyrightText: Copyright (c) 2007-2015, Even Rouault <even dot rouault at spatialys dot com>
// SPDX-FileCopyrightText: lerc-rust contributors
// SPDX-FileCopyrightText: Copyright (c) 2026 Qiusheng Wu and Terrio contributors
// SPDX-License-Identifier: MIT
//
//! The parent module's predictors as loops over indices. The theorems of the pack are about THIS
//! module, not about the verbatim text; `tests.rs` compares the two.
//!
//! What was changed, everywhere the same way:
//!
//! | upstream | here |
//! | :-- | :-- |
//! | `for r in buf.chunks_exact_mut(n) { .. }` | `for c in 0..buf.len() / n { f(&mut buf[c * n..(c + 1) * n]) }` |
//! | a loop inside a loop, or a `macro_rules!` loop inside a `match` | the inner loop is a function |
//! | `a.iter_mut().zip(b.iter().zip(c))` | `for i in ..` with indices |
//! | `chunks_exact(N)`, `as_chunks::<N>().0`, `as_chunks_mut::<N>().0` | `[i * N..(i + 1) * N]` |
//! | `let planes: [&[u8]; N] = from_fn(\|b\| &p[b * wc..(b + 1) * wc])`, `planes[b][v]` | `p[b * wc + v]` |
//! | `plane.iter().fold(before, \|a, &x\| a.wrapping_add(x))` | [`plane_sum`] |
//! | `unwrap_or_default()` on a slice of the right length | `unwrap()` |
//! | native-endian `from_ne_bytes`, `to_ne_bytes`, `cfg!(target_endian = "little")` | little-endian |
//! | fallible allocation, `io::Result<()>` | `vec![0u8; n]`, `()` |

// ---- Encoder: `apply_predictor` ----------------------------------------------------------------

/// `diff!($t)`: each sample minus the one `stride` samples before, from the copy `src`.
macro_rules! diff_row {
    ($name:ident, $t:ty, $n:literal) => {
        fn $name(row: &mut [u8], src: &[u8], row_samples: usize, stride: usize) {
            for i in stride..row_samples {
                let c = <$t>::from_le_bytes(src[i * $n..(i + 1) * $n].try_into().unwrap());
                let p = <$t>::from_le_bytes(src[(i - stride) * $n..(i - stride + 1) * $n].try_into().unwrap());
                row[i * $n..(i + 1) * $n].copy_from_slice(&c.wrapping_sub(p).to_le_bytes());
            }
        }
    };
}
diff_row!(diff_row_u8, u8, 1);
diff_row!(diff_row_u16, u16, 2);
diff_row!(diff_row_u32, u32, 4);
diff_row!(diff_row_u64, u64, 8);

/// `planes!($t)`: byte `b` of every sample, and then every plane, most significant first.
macro_rules! split_planes {
    ($plane:ident, $planes:ident, $t:ty, $n:literal) => {
        fn $plane(plane: &mut [u8], row: &[u8], row_samples: usize, b: usize) {
            for i in 0..row_samples {
                let s = <$t>::from_le_bytes(row[i * $n..(i + 1) * $n].try_into().unwrap());
                plane[i] = (s >> (8 * b)) as u8;
            }
        }
        fn $planes(src: &mut [u8], row: &[u8], row_samples: usize) {
            for b in 0..$n {
                $plane(&mut src[($n - 1 - b) * row_samples..($n - b) * row_samples], row, row_samples, b);
            }
        }
    };
}
split_planes!(split_plane_u16, split_planes_u16, u16, 2);
split_planes!(split_plane_u32, split_planes_u32, u32, 4);
split_planes!(split_plane_u64, split_planes_u64, u64, 8);

/// The bytes of `src`, each minus the one `stride` bytes before.
fn diff_bytes(row: &mut [u8], src: &[u8], stride: usize) {
    let row_len = row.len();
    let at = stride.min(row_len);
    row[..at].copy_from_slice(&src[..at]);
    for i in at..row_len {
        row[i] = src[i].wrapping_sub(src[i - at]);
    }
}

/// The body of `apply_predictor`'s loop over rows.
fn encode_row(row: &mut [u8], src: &mut [u8], predictor: u16, row_samples: usize, stride: usize, size: usize) {
    if predictor == 2 {
        src.copy_from_slice(row);
        match size {
            1 => diff_row_u8(row, src, row_samples, stride),
            2 => diff_row_u16(row, src, row_samples, stride),
            4 => diff_row_u32(row, src, row_samples, stride),
            8 => diff_row_u64(row, src, row_samples, stride),
            _ => unreachable!(),
        }
    } else {
        match size {
            1 => src.copy_from_slice(row),
            2 => split_planes_u16(src, row, row_samples),
            4 => split_planes_u32(src, row, row_samples),
            8 => split_planes_u64(src, row, row_samples),
            _ => unreachable!(),
        }
        diff_bytes(row, src, stride);
    }
}

pub fn apply_predictor(buf: &mut [u8], predictor: u16, row_samples: usize, stride: usize, size: usize) {
    let row_len = row_samples * size;
    if predictor < 2 || row_len == 0 {
        return;
    }
    let mut src = vec![0u8; row_len];
    for c in 0..buf.len() / row_len {
        encode_row(&mut buf[c * row_len..(c + 1) * row_len], &mut src, predictor, row_samples, stride, size);
    }
}

// ---- Decoder: `unpredict` ----------------------------------------------------------------------

/// `acc!($t)`: each sample plus the one `spp` samples before, in place.
macro_rules! acc_row {
    ($name:ident, $t:ty) => {
        fn $name(r: &mut [u8], w: usize, spp: usize, size: usize) {
            for i in spp..w * spp {
                let (a, b) = (i * size, (i - spp) * size);
                let prev = <$t>::from_le_bytes(r[b..b + size].try_into().unwrap());
                let cur = <$t>::from_le_bytes(r[a..a + size].try_into().unwrap());
                r[a..a + size].copy_from_slice(&cur.wrapping_add(prev).to_le_bytes());
            }
        }
    };
}
acc_row!(acc_row_u8, u8);
acc_row!(acc_row_u16, u16);
acc_row!(acc_row_u32, u32);
acc_row!(acc_row_u64, u64);

/// The body of `unpredict`'s loop over rows for predictor 2.
fn decode_row2(r: &mut [u8], w: usize, spp: usize, size: usize) {
    match size {
        1 => acc_row_u8(r, w, spp, size),
        2 => acc_row_u16(r, w, spp, size),
        4 => acc_row_u32(r, w, spp, size),
        _ => acc_row_u64(r, w, spp, size),
    }
}

/// `before` plus the bytes of `plane`.
fn plane_sum(plane: &[u8], before: u8) -> u8 {
    let mut a = before;
    for i in 0..plane.len() {
        a = a.wrapping_add(plane[i]);
    }
    a
}

/// The first loop of `float_planes`: the sum of the bytes before each plane.
fn plane_starts<const N: usize>(planes: &[u8], wc: usize) -> [u8; N] {
    let mut sums = [0u8; N];
    let mut before = 0u8;
    for b in 0..N {
        sums[b] = before;
        before = plane_sum(&planes[b * wc..(b + 1) * wc], before);
    }
    sums
}

/// The inner loop of `float_planes`: byte `v` of each plane onto that plane's sum.
fn add_column<const N: usize>(sums: &mut [u8; N], planes: &[u8], wc: usize, v: usize) {
    for b in 0..N {
        sums[b] = sums[b].wrapping_add(planes[b * wc + v]);
    }
}

fn float_planes<const N: usize>(planes: &[u8], out: &mut [u8], wc: usize) {
    let mut sums = plane_starts::<N>(planes, wc);
    for v in 0..wc {
        add_column::<N>(&mut sums, planes, wc, v);
        let o = &mut out[v * N..(v + 1) * N];
        o.copy_from_slice(&sums);
        o.reverse();
    }
}

/// The sums along the row `r`, into `tmp`.
fn sum_row(tmp: &mut [u8], r: &[u8], spp: usize, row: usize) {
    if spp == 1 {
        let mut sum = 0u8;
        for i in 0..row {
            sum = sum.wrapping_add(r[i]);
            tmp[i] = sum;
        }
    } else {
        tmp[..spp].copy_from_slice(&r[..spp]);
        for i in spp..row {
            tmp[i] = r[i].wrapping_add(tmp[i - spp]);
        }
    }
}

/// Byte `v` of each of the `N` planes.
fn plane_bytes<const N: usize>(tmp: &[u8], wc: usize, v: usize) -> [u8; N] {
    let mut be = [0u8; N];
    for b in 0..N {
        be[b] = tmp[b * wc + v];
    }
    be
}

/// `join!($n, $t)`: each sample from its bytes, one in each plane, most significant first.
macro_rules! join_row {
    ($name:ident, $n:literal, $t:ty) => {
        fn $name(r: &mut [u8], tmp: &[u8], wc: usize) {
            for v in 0..wc {
                let s = <$t>::from_be_bytes(plane_bytes::<$n>(tmp, wc, v)).to_le_bytes();
                r[v * $n..(v + 1) * $n].copy_from_slice(&s);
            }
        }
    };
}
join_row!(join_row_u16, 2, u16);
join_row!(join_row_u32, 4, u32);
join_row!(join_row_u64, 8, u64);

/// `join!` for the other sizes: byte `v` of the first `size` planes.
fn plane_bytes_any(tmp: &[u8], wc: usize, v: usize, size: usize) -> [u8; 8] {
    let mut be = [0u8; 8];
    for b in 0..size {
        be[b] = tmp[b * wc + v];
    }
    be
}

fn join_row_any(r: &mut [u8], tmp: &[u8], wc: usize, size: usize) {
    for v in 0..wc {
        let be = plane_bytes_any(tmp, wc, v, size);
        let out = &mut r[v * size..(v + 1) * size];
        out.copy_from_slice(&be[..size]);
        out.reverse();
    }
}

/// `unpredict`'s fast path: one pixel a sample, each plane's sums as a chain of its own.
pub fn float_row_fast(r: &mut [u8], tmp: &mut [u8], wc: usize, size: usize) {
    tmp.copy_from_slice(r);
    match size {
        2 => float_planes::<2>(tmp, r, wc),
        4 => float_planes::<4>(tmp, r, wc),
        _ => float_planes::<8>(tmp, r, wc),
    }
}

/// `unpredict`'s general path: one chain of sums along the row, then each byte to its sample.
pub fn float_row_sequential(r: &mut [u8], tmp: &mut [u8], wc: usize, spp: usize, size: usize, row: usize) {
    sum_row(tmp, r, spp, row);
    match size {
        2 => join_row_u16(r, tmp, wc),
        4 => join_row_u32(r, tmp, wc),
        8 => join_row_u64(r, tmp, wc),
        _ => join_row_any(r, tmp, wc, size),
    }
}

/// The body of `unpredict`'s loop over rows for predictor 3.
fn decode_row3(r: &mut [u8], tmp: &mut [u8], wc: usize, spp: usize, size: usize, row: usize) {
    if spp == 1 && matches!(size, 2 | 4 | 8) {
        float_row_fast(r, tmp, wc, size);
    } else {
        float_row_sequential(r, tmp, wc, spp, size, row);
    }
}

pub fn unpredict(data: &mut [u8], w: usize, spp: usize, size: usize, predictor: u16) {
    let row = w * spp * size;
    if row == 0 {
        return;
    }
    match predictor {
        2 => {
            for c in 0..data.len() / row {
                decode_row2(&mut data[c * row..(c + 1) * row], w, spp, size);
            }
        }
        3 => {
            let wc = w * spp;
            let mut tmp = vec![0u8; row];
            for c in 0..data.len() / row {
                decode_row3(&mut data[c * row..(c + 1) * row], &mut tmp, wc, spp, size, row);
            }
        }
        _ => {}
    }
}
