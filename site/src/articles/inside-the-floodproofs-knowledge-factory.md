---
slug: inside-the-floodproofs-knowledge-factory
title: Inside the FloodProofs Knowledge Factory: An Extensible Two-Layer Guide for AI-Assisted Flood Science
category: explainer
date: 2026-12-16
read_minutes: 6
badge: TWO-LAYER GUIDE
summary: How FloodProofs separates a universal four-stage workflow (Layer 1) from pluggable Domain Playbooks (Layer 2) so contributors and their coding agents can adapt the factory across hydrology, hydraulics, coastal modeling, GIS, AI/ML, and open workflows.
pull_quote: Real practical progress is the goal; a paper is an optional byproduct. Spend AI compute on exploring ideas, and let deterministic checkers—matched to your domain—decide what survives.
anchored: factory.html | Knowledge Factory (Layer 1 + Layer 2) | Universal 4-stage loop, 5 Domain Playbooks, worked hydraulic template & /factory.json | ok ; ledger.html | Split Campaign Ledger | Ordering::Auto survivor beside Chord-Newton refutation & full counts | refute ; proofs.html | Formal Proof Registry | 11 Lean 4 packs · 160 Tier A SLSA theorems across 5 domains | ok
---

Most engineers and researchers who put coding agents to work on flood science hit one of two walls right away. Either the agent moves fast and produces ten plausible changes packed with subtle failure modes—dry-cell artifacts, silent datum shifts, leaky train-test splits, or broken mass balance—or you bolt so much rigid ceremony onto every task that practical improvements stop shipping.

The [FloodProofs Knowledge Factory](../factory.html) is designed as an **extensible two-layer guidance framework**, not a rigid analytical cage. Instead of forcing every discipline in flood science into one fixed checklist, it separates the small set of universal verification habits (**Layer 1**) from topic-specific stress tests and checkers (**Layer 2**) that you and your coding agents can adapt, build from scratch, or propose back to the community.

> Real practical progress is the goal; a paper is an optional byproduct. Spend AI compute on exploring ideas, and let deterministic checkers—matched to your domain—decide what survives.

## Layer 1: Four universal habits that work across any topic

Whether you are profiling a raster terrain pipeline, auditing a rainfall-runoff frequency model, testing a flood ML surrogate, or fixing an open-channel solver, Layer 1 keeps the same four-stage rhythm:

1. **Capture & Frame:** Write down any hunch, anomaly, dataset question, or paper clue in 30 seconds as a falsifiable claim (`IDEA-NNNN`), paired with its single weakest unverified assumption (`first_unjustified_step`). Nothing starts as "proved."
2. **Screen & Stress-Test Early:** Before investing days of engineering or manuscript writing, lock the test inputs and run your domain's cheapest fast-kill checks. Clean engineering fixes take the fast lane straight to a pull request with zero proof or paper paperwork; ideas that fail are logged openly with honest denominators so nobody wastes time re-testing the same dead end.
3. **Verify with a Deterministic Checker:** Replace AI confidence with a repeatable non-LLM check matched to what the claim actually asserts. Depending on the topic, that checker might be pixel-for-pixel GIS parity, a matched-tolerance benchmark, a closed water-budget or out-of-basin holdout check, a reproducible CLI workflow, or—when exact algebra or stability is on the line—an isolated Lean 4 math proof. Every result states explicitly **what it does NOT prove**.
4. **Independent Challenge & Ship:** An AI model reviewing its own output tends to share its own blind spots (`Builder ≠ Reviewer ≠ Deterministic Checker`). A fresh reviewer from a different model family (or a human domain expert) challenges the work, recomputes key numbers from raw logs, and caps the review loop cleanly before shipping whatever artifact fits—a PR, open tool, benchmark, dataset, proof pack, negative result, field note, or preprint.

## Discovery is never done—it only pauses to formalize

Formalization is not a dusty shelf at the end of a research project; it is a **checkpoint** that locks in ground truth so the next cycle of discovery starts from a higher, unshakeable floor. Layer 1 wraps the four operational habits inside a six-phase [Iterative Discovery–Formalization–Re-Assessment Spiral](../factory.html#spiral):

1. **Frontier Brainstorming & Literature Mining** (cross-domain search anchored to hardware and mathematical rooflines).
2. **Fast Empirical Kill-Testing & Profiling** (1-day falsifiable experiments with exact measured logs).
3. **Mechanism Extraction from Wins & Failures** (recording *why* something worked or broke and which assumptions were tested—never just pass/fail).
4. **Formalization Checkpoint** (pausing discovery to freeze Lean 4 theorems and counterexamples, bind opt-in `L1.5` C99 trust cores, and publish shareable claims on FloodProofs.com).
5. **Trigger-Driven Re-Assessment Pass** (whenever a new win or theorem shifts the baseline roofline or invalidates an earlier assumption, auditing the [Re-Assessment & Dead-End Register](../factory.html#reassessment-register) to either **`finalized_kill`** or **`reopened`** with a new approach).
6. **Frontier Expansion & Open Knowledge Sharing** (proposing the next generation of hypotheses unlocked by the new mechanisms and publishing the living register beside frozen proofs so the community builds on both).

## Layer 2: Pluggable Domain Playbooks across flood science

Different flood-science domains break in completely different ways, so a single hard-coded test list cannot serve everyone. Layer 2 turns topic-specific stress tests, deterministic oracles, and known failure traps into modular **Domain Playbooks**:

- **Hydraulic Solvers & Numerical Kernels *(Worked Reference Playbook)*:** Our first battle-tested playbook, built across SWMM, 1D/2D dam-break benchmarks, sparse linear solvers, roughness tables, and subgrid hydraulics. It uses the `C1–C8` hydraulic stress tests (Preissmann surcharge, dry high-ground cells, zero pivots, rating kinks, reverse flow, precision cliffs, restarts, and `t = 0` startup), compiled-binary `L2` probes, seven math-forensics patterns, and optional Lean 4 `L1` proofs across six checkers.
- **Geospatial, Terrain & Data Pipelines *(Starter Playbook)*:** Stress-tests edge-case DEMs, nodata masks, CRS/vertical-datum shifts, and large tiles against 0-ULP or stated-tolerance pixel parity, topology invariants, format round-trips (GeoTIFF, HDF5, DSS, GeoParquet), and CPU/memory/I/O profiles.
- **Hydrology, Frequency & Coastal Modeling *(Starter Playbook)*:** Screens for water-budget leaks, extreme-tail extrapolation, split-sample non-stationarity, and compound tide-river phase shifts using closed mass-balance checks, reproducible storm benchmarks, and explicit uncertainty bounds.
- **Flood AI/ML & Physics Surrogates *(Starter Playbook)*:** Audits temporal and spatial train-test leakage, out-of-basin collapse, and unphysical negative depths against strict basin/time holdouts, physical conservation checks, and matched-compute physics baselines.
- **Open Software, Workflows & Field Studies *(Starter Playbook)*:** Checks reproducibility on public example projects, single-run vs. concurrent CPU core-count scaling, and turns oral modeling workarounds into automated, inspectable tests.

## Our hydraulic & Lean workflow is Reference Playbook #1—not the fence

When we first built FloodProofs, our campaigns focused on hydraulic solvers, sparse linear algebra, and exact-arithmetic Lean 4 proofs (`160` Tier A SLSA theorems across five domains on [/proofs](../proofs.html), plus honest published refutations like Inner-Sweep Chord-Newton at `0.73–1.07×` wall time on the [Split Ledger](../ledger.html#refuted)). That work proved the pattern—especially the value of logging dead ends with denominators and pairing every Lean simplification with a real-code boundary probe—and now lives on [/factory](../factory.html#reference-playbook) as **Worked Reference Playbook #1**.

Just as importantly, Lean 4 is **not** a gate on non-proof work. A clean geospatial rewrite, hydrology benchmark, ML leakage audit, or negative result belongs at the center of the factory on its own deterministic evidence.

## Let your coding agent build or revise Layer 1 and Layer 2

Because FloodProofs is meant to stay wide and useful to the people actually doing the work, **both humans and their coding agents are encouraged to adapt Layer 1 and author new Layer 2 playbooks**:

- Point your agent at [`https://floodproofs.com/factory.json`](../factory.json) and your own repository using the **Build Your Domain Playbook** prompt on [/factory](../factory.html#adopt).
- Have your agent inspect your codebase, data formats, and failure modes, draft a tailored Layer 2 playbook (fast-kill controls, deterministic checkers, failure patterns, and explicit *does not prove* limits)—plus any Layer 1 workflow tweaks that fit your team—and keep it right inside your repo.
- If a playbook or Layer 1 revision works well for your subfield, share it back via a pull request or email so the next contributor in hydrology, coastal modeling, GIS, or flood ML does not have to start from scratch.
