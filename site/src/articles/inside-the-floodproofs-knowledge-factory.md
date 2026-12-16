---
slug: inside-the-floodproofs-knowledge-factory
title: Inside the 10-Skill FloodProofs Knowledge Factory: From a 30-Second Bug Hunch to a Verified Fix or Honest Refutation
category: explainer
date: 2026-12-16
read_minutes: 6
badge: 10-SKILL KIT
summary: A plain-language walkthrough of how FloodProofs turns raw hydraulic ideas into tested pull requests, optional Lean 4 math proofs, or publicly logged dead ends using ten focused coding-agent skills.
pull_quote: Real practical progress is the goal; a paper is an optional byproduct. Spend AI compute on exploring ideas, and let real compiled programs and deterministic math checkers decide what survives.
anchored: factory.html | Knowledge Factory (10-Skill Kit) | Four-stage workflow, C1–C8 stress tests, review lanes & /factory.json | ok ; ledger.html | Split Campaign Ledger | Ordering::Auto survivor beside Chord-Newton refutation & full counts | refute ; proofs.html | Formal Proof Registry | 11 Lean 4 packs · 160 Tier A SLSA theorems across 5 domains | ok
---

Most engineers who put coding agents to work on flood models or geospatial tools run into one of two problems right away. Either the agent moves fast and produces ten plausible pull requests packed with subtle regressions on dry ground or reversing flow, or you pile so much review paperwork onto every change that simple bug fixes stop shipping.

The [FloodProofs Knowledge Factory](../factory.html) is our open-source way out of both traps. It is a cloneable set of ten MIT-licensed instruction files (called *skills*) under `.agents/skills/`, paired with lightweight Python scripts that need no third-party packages. Together they organize AI-assisted engineering into four straightforward stages: **collect ideas fast, test them hard on the real program, prove the math in Lean 4 only when it helps, and get a second opinion from a different AI model family before anything ships.**

> Real practical progress is the goal; a paper is an optional byproduct. Spend AI compute on exploring ideas, and let real compiled programs and deterministic math checkers decide what survives.

## Stage 01: Write down ideas in 30 seconds without losing focus

Good solver improvements rarely start as formal research proposals. They show up mid-afternoon as a suspicious `if`-statement in a culvert routine, a memory spike in a terrain preprocessor, or a first-step oscillation in a hydrograph.

Stage 01 (`idea-intake`, `funnel-harvester`, and `wave-director`) turns those observations into simple backlog entries (`IDEA-NNNN`) via `scripts/idea_backlog.py`. Each entry answers four practical questions:

- **What do you suspect?** One plain sentence tied to a specific repository, marked as an unverified `HYPOTHESIS`.
- **What is the fastest way to disprove it?** A concrete test or boundary check, plus which standard hydraulic stress tests (`C1–C8`) should be run against it.
- **How should it rank?** Three `1–5` scores for payoff, speed to test, and effort. The script ranks ready ideas automatically by `(payoff * speed to test) / effort`, so high-value, fast-to-test ideas rise to the top.
- **What is the weakest link?** A required field (`first_unjustified_step`) naming the earliest assumption in your reasoning that has not been checked yet.

Private rough hunches stay outside git (`FLOODPROOFS_IDEAS_FILE`), and `funnel-harvester` checks both the active backlog and past dropped ideas in `registry/campaign_ledger.json` so your agents never waste time re-testing known dead ends.

## Stage 02: Test on the real compiled binary and kill weak ideas early

When `wave-director` grabs the top batch of ideas, it locks the test models and stress tests first so the scoring rules cannot shift mid-run. Then builder agents (`stage0-discovery` and `empirical-diff-probe`) search the codebase using two practical checklists: **seven common hydraulic math-bug patterns** (jumps at weir/orifice switches, conflicting stability heuristics, inconsistent cross-section tables, wet/dry clamps creating fake water, parallel/GPU race conditions, floating-point cliffs, and broken save/restart states) and **five real-world speed bottlenecks** (memory layout, slow linear solves, file/raster I/O, GPU wait stalls, and drifted configs). Whenever a jump bug shows up in one structure, the agent checks neighboring structures sharing the same switch pattern (a *Sibling-Operator Sweep*).

Next, a fresh reviewer screens every survivor in two passes (`stage0-triage`):

- **Filter 1 (Is it real and worth doing?):** Does the bug reproduce on the unmodified compiled binary, or does a speed-up deliver at least `15–20%` faster end-to-end runtime (or `2×` on a scaling bottleneck) while passing the `C1–C8` stress tests? If not, the idea is stopped immediately and logged with the reason it failed—just like `IDEA-0004` failing the dry high-ground check (`C2`) in our [example backlog](../factory.html#backlog), or Inner-Sweep Chord-Newton failing on dry cells and wetting-front jumps (`C2 + C8`) at `0.73–1.07×` wall time (`0.74–0.97×` at the default setting) on the [Split Ledger](../ledger.html#refuted).
- **Filter 2 (Does it need a math proof or a paper?):** Routine bug fixes and clean speed-ups go straight out on **Track 1** with normal regression tests, upstream CI, leak checks, and DCO sign-off—**zero Lean or paper paperwork**. Filter 2 never holds up Track 1. It reserves **Track 2** Lean proofs for silent math bugs and core solver rules, and keeps **Track 3** papers behind strict maturity checks and an explicit human sign-off before anyone drafts a manuscript.

## Stage 03: Isolated Lean 4 math proofs when exact algebra matters

When a problem earns a Track 2 proof, `lean-formalize-and-gate` puts the math inside its own standalone Lean 4 `v4.36.0` package (`domains/<name>/`) so updating one hydraulic domain never breaks hashes in another.

Three habits keep formal proofs grounded in engineering reality:

1. **Concrete working examples (`Witness/`):** Every theorem proves that valid inputs actually exist, preventing an accidental contradictory assumption from making a proof trivially true.
2. **Explicit simplification lists:** Lean can only check the equations you put into it, never the code branches you left out. Every specification lists its simplifications and pairs each one with a real-code boundary test.
3. **Clean-room replay (`Tier A SLSA`):** `GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>` rebuilds and checks the frozen package inside an isolated `bubblewrap` sandbox across the official Lean kernel plus five external checkers, producing public GitHub Actions provenance for our five attested domains (`160` verified theorems across `11` total packs on [/proofs](../proofs.html)).

## Stage 04: Second opinion from a different AI family, then ship cleanly

An AI model reviewing its own patch tends to overlook the exact same assumptions it just made. Stage 04 (`adversarial-referee`, `upstream-pr-etiquette`, and `paper-claim-map-and-pdf`) enforces one simple rule:

```text
Builder AI Family A  !=  Reviewer AI Family B  !=  Deterministic Checker
```

Major changes and proof packs go through fresh-context reviewers from a different model family. Instead of one vague "looks good," each review lane checks a single risk area—`R-A` translates Lean math back into plain equations to verify it matches the real code, `R-B` checks wet/dry water conservation, `R-C` checks structure switches and reversing flow, `R-D` checks floating-point tolerances, `R-E` checks startup and timestep stability, and `R-F` recomputes at least three key numbers directly from raw log files. A final reviewer (`R-0`) sees **only the stated claim** (never the builder's proof), re-derives it independently, and tries to break it with a counterexample.

Just as important is knowing when to stop arguing. After at most three rounds—or two clean passes in a row—the automated loop halts and hands a one-page summary to a human engineer (`HANDED-OVER (HUMAN EXPERT)`). AI review catches mistakes early, while real compiled tests, deterministic Lean checkers, and accountable humans make the final call.

## Try the workflow on your own codebase

Everything in the Knowledge Factory is open-source (MIT for code, scripts, skills, and proofs; CC-BY-4.0 for guides). Visit [/factory](../factory.html#adopt) to copy a ready-made setup prompt into your coding agent, or point your agent straight at [/factory.json](../factory.json) to inspect all ten skills, the `C1–C8` stress tests, and the review checklists in one fetch.
