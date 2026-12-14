---
slug: why-we-publish-what-died
title: Why We Publish What Died: Honest Denominators in AI-Assisted Flood Science
category: editorial
date: 2026-12-11
read_minutes: 6
featured: true
badge: LAUNCH DISPATCH
summary: Every AI coding wave can generate ten plausible hydraulic optimizations before lunch. Without pre-registered controls and a public graveyard for refuted ideas, benchmarks quietly turn into survivorship bias.
pull_quote: Root equivalence at convergence is not contraction across a dry-to-wet jump. That is why the proof and the empirical probe must never share a courtroom.
anchored: ledger.html#refuted | Split Ledger: Chord-Newton Refuted | 0.73–1.07× wall time · decided by C2 + C8 | refute ; papers/floodproofs-flagship.html | Paper 8: Flagship Technical Report | 113 Tier A SLSA theorems · 35-row CLAIM_MAP | ok ; https://github.com/gpt-cmdr/floodproofs/blob/main/AGENTS.md | Wide-Funnel Skills 8–10 | idea-intake · funnel-harvester · wave-director | info
---

Modern coding agents have changed the bottleneck in computational hydraulics. Generating a plausible sparse-solver shortcut, a clever wet/dry clamp, or a vectorized loop rewrite no longer takes a month; an agent can propose five of them in an afternoon and write a benchmark script where every single one looks promising.

That speed creates a quieter danger: **survivorship bias at machine scale**. When a team runs twenty solver experiments, quietly discards the nineteen that failed or stalled on a tricky wetting front, and publishes only the one that won on a cherry-picked mesh, the literature fills up with brittle claims that nobody can reproduce on real watersheds.

## Keeping the proof and the probe in separate courtrooms

In our first sparse direct-solver sprint (`faer_direct_accel`), we tested an Inner-Sweep Chord-Newton rule that reused an existing sparse factorization across inner Newton iterations. On paper — and in a frozen Lean 4 fixed-point model — the algebra looked clean: if the iteration converges, it converges to the exact same root as full Newton.

> Root equivalence at convergence is not contraction across a dry-to-wet jump. That is why the proof and the empirical probe must never share a courtroom.

Before touching production solver code, we ran our pre-registered hydraulic control suite, including `C2` (dry high-ground cell) and `C8` (startup `t = 0` and wetting-front step-growth jump). The unguarded reuse rule 2-cycled and failed to converge. Even after adding guards, the measured wall-time ratio across every configuration landed at `0.73–1.07×` of full Newton (`0.74–0.97×` at the default `rho_max = 0.35`), with up to 22% *more* factorizations on active wetting fronts and `1.32–1.60×` more linear solves.

The math model had not lied; it had simply answered a narrower question than the empirical wall-clock benchmark. Because we refused to merge the two claims, the reuse hypothesis was rejected by the pre-registered controls before promotion instead of surviving into a misleading paper.

## Why dead ends sit beside winners on the Split Ledger

Traditional publication channels bury refuted hypotheses in a drawer, guaranteeing that the next engineer — or the next autonomous coding agent — burns compute rediscovering the same trap.

On FloodProofs, the [Split Ledger](../ledger.html) gives refuted ideas first-class real estate right next to the survivors:

- **The survivor (`Ordering::Auto`)** stays visible with its measured sparse-solve ratios (`1.47×` at 100k, `1.98×` at 250k, `1.64×` at 500k unknowns from our Sprint 1 benchmark report, which is not yet publicly released — treated as non-reproducible from public artifacts until published, with no end-to-end project-plan claim).
- **The refutation (Inner-Sweep Chord-Newton)** sits beside it with its exact `first_unjustified_step` and the pre-registered controls (`C2` and `C8`) that killed it.
- **The campaign denominators** (`registry/campaign_ledger.json`) record how many hypotheses entered the funnel and how many were dropped, so hit rates can never be silently inflated.

## Honest denominators make optimistic exploration safe

Publishing what died is not pessimism — it is what makes wide, optimistic exploration sustainable. When every `DROP` is logged cleanly with a reason and a denominator, teams and coding agents can swing at hard hydraulic problems aggressively, test them fast against `C1–C8`, route survivors through an independent cross-family referee, and ship practical engineering fixes without pretending every hunch was a breakthrough.

Real practical progress is the goal; a paper is an optional byproduct. And when a promising idea hits a physical or numerical wall, writing down *why* it broke is often the most valuable gift you can hand the next flood scientist.
