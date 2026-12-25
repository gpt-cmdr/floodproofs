---
slug: extracting-rust-hydraulics-into-lean4
title: Extracting Real Rust Hydraulics into Lean 4 with Charon & Aeneas
category: field
date: 2026-12-11
read_minutes: 7
badge: L1-CODE
summary: Field notes from our first Lean 4 packs about models that a tool extracted from Rust source. What such a proof covers, and what stays with testing and review.
pull_quote: An L1 proof is about a model written by hand. An L1-code proof is about a model that a tool extracted from pinned Rust source. Neither is a proof about the compiled program.
anchored: proofs.html#h5_limits_l1code | domains/h5_limits_l1code | 16 theorems about a model extracted from pinned Rust HDF5 limit checks · HYPOTHESIS | info ; proofs.html#calendar_hinnant_l1code | domains/calendar_hinnant_l1code | 23 theorems about a model extracted from pinned Rust calendar code · HYPOTHESIS | info ; proofs.html | Formal Proof Registry | Every Lean 4 pack with its evidence and its limits | ok
---

One of the sharpest criticisms of formal verification in scientific computing is the **transcription gap**: you can prove a gorgeous Lean 4 theorem about a shallow-water formula or an orifice rating curve, yet still ship a subtle integer overflow, sign flip, or boundary clamp bug in the production C, Fortran, or Rust implementation.

In our first wave of domain packs (`domains/swmm`, `domains/benchmark1d2d`, and `domains/faer_direct_accel`) the Lean models are written by hand. Two of the three packs add `L2` probes for part of their statements, and each README lists what its proofs leave out. That narrows the gap. It does not close it.

With **Charon and Aeneas** we can take another step for small, pure Rust functions: a tool translates pinned Rust source into Lean 4, and the theorems are about that translation. We call this **`L1-code`**. It is still an `L1` proof, a proof about a model. The translation tools, the Lean models of Rust's library functions, the Rust compiler and the machine all stay outside the theorem.

## Our first two `L1-code` domain packs

1. **`domains/h5_limits_l1code` (16 theorems):** six integer limit checks of a Rust HDF5 writer, from a pinned commit on a branch that was not merged upstream when the pack was made. The theorems say exactly when the extracted functions accept a size or an element count and when they reject it, and that a saturating counter stops at its limit instead of wrapping around.
2. **`domains/calendar_hinnant_l1code` (23 theorems):** calendar conversions from pinned commits of `fast-dss` and `fast-hdf`. For dates in the years 1 to 9999, the extracted functions turn a date into a day number and back without loss, keep the order of dates, and give the same day number in both libraries.

Both packs are labeled **`HYPOTHESIS`** on [/proofs](../proofs.html). They were compiled and replayed locally with Lean `v4.36.0`. Their READMEs still list the Tier A run and the cross-family audit as open, and there is no published receipt for either. Saying that plainly on the label is part of the discipline.

**Added 2026-12-24:** a third pack, `domains/terrio_codec_l1code`, is about TIFF predictors and Huffman codes from the Rust library terrio. Four of its functions were rewritten by hand before extraction, and the theorems are about the rewritten functions. That these compute the same as terrio's own is tested, not proved. This pack is a `HYPOTHESIS` too.

## What changes when the model comes from real Rust

Extracting Rust has taught us three things:

- **Pure boundary helpers are the sweet spot.** Start with deterministic, allocation-free numerical guards, index bounds, calendar math, and regime-switch selectors rather than trying to extract a 10,000-line parallel solver loop on day one.
- **Small refactors unlock extraction, and they need evidence of their own.** Replacing an opaque iterator chain or macro-generated match arm with a clean, branch-explicit helper function often makes the Rust *easier* for human reviewers to read. But a theorem about the new function says something about the old one only if the two compute the same, and that has to be tested or proved separately.
- **Freeze the source SHA alongside the Lean proof.** Every `L1-code` pack records the exact upstream Rust commit and the SHA-256 of the source it used, so anyone can check which text the proof is about and whether upstream has changed since.

> An L1 proof is about a model written by hand. An L1-code proof is about a model that a tool extracted from pinned Rust source. Neither is a proof about the compiled program.

We are still early with `L1-code`, and floating-point PDE kernels remain a much harder frontier than integer guards and exact-rational models. Even so, letting a tool write the model removes one place where a person can copy the code wrongly.

**Corrected 2026-12-24.** Earlier versions of this article said that an `L1-code` proof verifies the Rust functions that users compile and run. It does not. It covers a model extracted from the source. They also said that both packs had passed a cross-family review, but no receipt of one is published, and that all three packs of the first wave were tested against unmodified compiled binaries, which is not so.
