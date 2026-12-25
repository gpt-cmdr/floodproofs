---
slug: extracting-rust-hydraulics-into-lean4
title: Extracting Real Rust Hydraulics into Lean 4 with Charon & Aeneas
category: field
date: 2026-12-11
read_minutes: 7
badge: L1-CODE
summary: Field notes from promoting our first two shipping Rust modules into machine-checked Lean 4 packs — bridging the gap between handwritten mathematical specs and compiled engine code.
pull_quote: An L1 mathematical proof verifies the equations you wrote down in Lean. An L1-code proof verifies the actual Rust functions your users compile and run.
anchored: proofs.html#h5_limits_l1code | domains/h5_limits_l1code | 16 theorems extracted from pinned Rust HDF5 limits · HYPOTHESIS | info ; proofs.html#calendar_hinnant_l1code | domains/calendar_hinnant_l1code | 23 theorems extracted from Rust civil-calendar code · HYPOTHESIS | info ; proofs.html | All 21 Lean 4 Proof Packs | 5 Tier A SLSA + 16 additional isolated packages on main | ok
---

One of the sharpest criticisms of formal verification in scientific computing is the **transcription gap**: you can prove a gorgeous Lean 4 theorem about a shallow-water formula or an orifice rating curve, yet still ship a subtle integer overflow, sign flip, or boundary clamp bug in the production C, Fortran, or Rust implementation.

For our first wave of domain packs (`domains/swmm`, `domains/benchmark1d2d`, and `domains/faer_direct_accel`), we closed as much of that gap as possible by pairing handwritten `L1` Lean models with `L2` empirical differential probes against unmodified compiled binaries, plus explicit Abstraction & Placeholder Ledgers documenting every simplification.

With **Charon and Aeneas**, we can now take the next step for pure Rust engine modules: **extracting the shipping Rust source directly into Lean 4 (`L1-code`)**.

## Our first two live `L1-code` domain packs

Twenty-one isolated Lean 4 packages now live on `main` in [gpt-cmdr/floodproofs](https://github.com/gpt-cmdr/floodproofs), including our first two Charon/Aeneas `L1-code` packs:

1. **`domains/h5_limits_l1code` (16 theorems):** Extracts pinned Rust HDF5 resource-limit guard functions directly from shipping code, proving overflow safety, cap monotonicity, and non-zero bound preservation over exact machine integer semantics.
2. **`domains/calendar_hinnant_l1code` (23 theorems):** Extracts pinned Rust civil-calendar conversion routines shared across hydrological time-series readers, proving leap-year invariants and exact round-trip bijections across century boundaries.

Both packs are currently labeled **`HYPOTHESIS`** on [/proofs](../proofs.html) because they have passed clean local Lean `v4.36.0` replay and cross-family review but have not yet completed the full Tier A SLSA clean-room GitHub Actions attestation pipeline. Saying that plainly on the label is part of the discipline.

## What changes when you verify real Rust instead of a math sketch

Extracting real Rust teaches three immediate engineering lessons:

- **Pure boundary helpers are the sweet spot.** Start with deterministic, allocation-free numerical guards, index bounds, calendar math, and regime-switch selectors rather than trying to extract a 10,000-line parallel solver loop on day one.
- **Small, behavior-preserving refactors unlock extraction.** Replacing an opaque iterator chain or macro-generated match arm with a clean, branch-explicit helper function often makes the Rust *easier* for human reviewers to read while keeping compiled behavior byte-identical.
- **Freeze the source SHA alongside the Lean proof.** Every `L1-code` pack records the exact upstream Rust commit and SHA-256 of the extracted file so anyone can check whether the proof still matches the shipping crate.

> An L1 mathematical proof verifies the equations you wrote down in Lean. An L1-code proof verifies the actual Rust functions your users compile and run.

We are still early on the `L1-code` ladder, and floating-point PDE kernels remain a much harder frontier than integer guards and exact-rational models. Even so, seeing real hydraulic-tooling Rust functions pass the Lean 4 kernel without a hand-written middleman is a genuine milestone for trustworthy flood software.
