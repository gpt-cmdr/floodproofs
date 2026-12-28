//! Extraction crate `terrio_codec` of the FloodProofs `L1-code` pack `domains/terrio_codec_l1code`.
//!
//! [`huffman`] and [`tiff_predictor`] hold byte-identical line ranges of `opengeos/terrio` (see
//! `../README.md`). Their `lowered` child modules hold the form the pinned Aeneas can translate;
//! `cargo test --release` compares the two on every shape the tests cover.
//! No dependencies, no `unsafe`, no SIMD.
//!
//! The module is not called `predictor` because terrio's functions have an argument of that name:
//! in the generated Lean the argument would hide the namespace, and the file would not compile.

// Upstream's private items are used either by the tests or by the extraction, not by both.
#![allow(dead_code)]

pub mod huffman;
pub mod tiff_predictor;

#[cfg(test)]
mod test_rng {
    pub struct XorShift64(u64);

    impl XorShift64 {
        pub fn new(seed: u64) -> Self {
            Self(seed)
        }

        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        pub fn next_u32(&mut self) -> u32 {
            self.next_u64() as u32
        }

        pub fn next_u8(&mut self) -> u8 {
            self.next_u64() as u8
        }
    }
}
