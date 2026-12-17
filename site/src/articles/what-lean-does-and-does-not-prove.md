---
slug: what-lean-does-and-does-not-prove
title: What Lean 4 Does (and Does Not) Prove About a Flood Model
category: explainer
date: 2026-12-10
read_minutes: 4
badge: C1–C8
summary: A plain-English guide for hydraulic engineers, researchers, and agency reviewers on code verification versus physical validation — and why a theorem is never a P.E. seal.
pull_quote: Lean 4 proves that your stated mathematical logic holds without gaps. It never measures a single drop of rain in a watershed.
anchored: factory.html#not-proved | What Lean Does NOT Prove | Full scope boundary register on /factory | hold ; proofs.html#swmm | domains/swmm (Tier A SLSA) | 29 theorems + L2 probes on OpenSWMM Engine, developed by HydroCouple | ok ; proofs.html#b1d2d | domains/benchmark1d2d | 63 analytic 1D/2D shallow-water reference theorems | ok
---

Whenever "formal verification" or "Lean 4 proofs" enters a flood-modeling conversation, two opposite misunderstandings show up almost immediately.

One group assumes a theorem prover can magically guarantee that a flood map is physically accurate and ready for regulatory submittal. The other assumes theorem provers are purely theoretical exercises disconnected from real engineering software. Both views miss what formal verification actually does well.

## Code verification vs. physical validation

Hydraulic modeling rests on distinct layers of verification and validation, which FloodProofs separates cleanly across its `L1–L4` evidence ladder (plus physical validation outside Lean):

- **Mathematical model consistency (`L1`) and extracted source proofs (`L1-code`):** Does the discrete equation, rating-curve transition, timestep limiter, or extracted pure Rust helper satisfy its stated continuity, conservation, or monotonicity invariants for *all* admissible inputs — not just the five test cases you remembered to run?
- **Empirical differential reality (`L2`):** Does the unmodified compiled engine binary actually exhibit the defect or speedup on realistic meshes, including dry high-ground cells (`C2`), reversing flow (`C5`), and `t = 0` startup jumps (`C8`)?
- **Sensitivity, convergence & invariance checks (`L3`):** How do numerical residuals behave under grid/step refinement and parameter perturbations?
- **IEEE-754 floating-point bounds (`L4`):** Do binary64 rounding error bounds preserve sign, monotonicity, and non-overflow guarantees over logical `Float.Model` semantics?
- **Physical validation & engineering judgment (outside Lean):** Does the watershed hydrology, bathymetry, roughness calibration, and boundary condition represent the real river during a historic or design storm?

Lean 4 is extraordinarily strong at the first two layers. In `domains/swmm` (covering `OpenSWMM Engine, developed by HydroCouple`), machine-checked proofs pin down exact branch-boundary conditions across all positive heads and depths — catching subtle edge cases that random fuzzing can miss. In `domains/benchmark1d2d`, 63 frozen theorems lock down classical analytical shallow-water solutions (Ritter, Stoker, Bélanger, MacDonald, Thacker) as machine-verified reference benchmarks.

## Six things a Lean proof never does

Every FloodProofs domain pack and paper ships with an explicit **"What Lean Does NOT Prove"** table because overclaiming destroys trust faster than a bug:

1. **It is not physical validation.** Proving a 1D/2D shallow-water formula is mathematically consistent does not validate terrain survey quality, Manning's *n* calibration, or storm meteorology.
2. **It is not a Professional Engineer (P.E.) seal.** Engineering responsibility, site-specific judgment, and regulatory compliance remain strictly human duties.
3. **It is not agency endorsement or regulatory acceptance.** FloodProofs publishes neutral, reproducible technical evidence — never a solver ranking or pass/fail seal for FEMA, USACE, or any agency.
4. **An `L1` model does not automatically cover modified upstream code.** When an upstream maintainer adopts a refined version of a fix (as documented on our `T13` disclosure), the frozen proof still proves only the frozen pre-review specification until a fresh `T13b` pack is written.
5. **It does not replace compiled-binary testing (`L2`).** As our Sprint 1 Chord-Newton refutation showed, a formula can be algebraically root-equivalent in Lean and still lose wall-clock time on real wetting fronts.
6. **It does not verify the informal derivation in a paper or textbook.** Lean checks that a formal proof establishes the formal theorem statement under its stated definitions — not whether a paper's prose derivation is error-free, nor whether the Lean proof even followed the same steps (an agent can take a completely different algebraic shortcut or quietly rely on Lean's `x / 0 = 0` convention). As Sean Welleck highlights in his CMU tutorial [*Lean for Machine Learning Researchers*](https://youtu.be/kV598ytepMI), you still have to inspect the formal definitions first (before asking an agent to prove anything) and audit prose arguments independently.

> Lean 4 proves that your stated mathematical logic holds without gaps. It never measures a single drop of rain in a watershed.

Used honestly, formal verification is neither magic nor ivory-tower theater. It is a sharp, permanent engineering caliper: it eliminates entire classes of algebraic, boundary, and overflow bugs so hydraulic engineers can spend their judgment on the physics, data, and communities that actually matter.
