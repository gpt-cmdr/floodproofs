# Performance Engineering with Evidence — Cross-Cutting Layer 2 Playbook (`perf-engineering`)

**Status:** Draft v0.1 (2026-12-18) — claim status **`HYPOTHESIS`**, with a retroactive control check that ended **`SURVIVED-CONTROLS`** (§5, hindsight only). Not yet `REVIEWED`: a fresh-context referee from a model family other than the drafter's (Anthropic Claude) must audit it before it joins the public playbook list.
**Intake record:** `IDEA-0001` in the adopter's own backlog. It is unrelated to the example record with the same number in [`ideas/backlog.example.jsonl`](../ideas/backlog.example.jsonl).
**Scope:** Any Track 1 or Track 2 candidate whose main claim is *"faster with the same answer"*: SIMD and micro-kernel rewrites, fused or blocked loops, parallel schedules, codec and raster I/O paths, sparse linear-algebra levers, and compiler or target-flag changes. It is cross-cutting: it runs **on top of** a domain playbook (for example the hydraulic `C1–C8` controls or the geospatial starter playbook) and never replaces that playbook's controls.
**Layer:** Layer 2 (see [`METHODOLOGY.md`](../METHODOLOGY.md) §1 and the Knowledge Factory blueprint). It inherits every Layer 1 rule unchanged: the `L1–L4` Claim Ladder, the fixed claim-status vocabulary, `Builder != Referee != Deterministic Checker`, zero-leak hygiene, and DCO sign-off ([`AGENTS.md`](../AGENTS.md) §1–§3).

---

## 0. Blueprint Record (`layer2_playbook` schema used by `/factory.json`)

```json
{
  "layer": "layer2_playbook",
  "slug": "perf-engineering",
  "title": "Performance Engineering with Evidence (cross-cutting)",
  "topics": "SIMD and micro-kernel rewrites, loop fusion and blocking, parallel schedules, codec and raster I/O, sparse linear-algebra levers, compiler and target-flag changes in any flood-science code base.",
  "fast_kill_controls": [
    "P1 NaN / sNaN / -0.0 inputs",
    "P2 nodata, tile-edge and partial-tile inputs",
    "P3 FMA-enabled build",
    "P4 target-cpu change",
    "P5 thread-count and reduction-order change",
    "P6 reverse traversal",
    "P7 non-identical compressed stream"
  ],
  "deterministic_oracles": [
    "Hardware fact sheet with measured bandwidth",
    "Roofline and Amdahl ceilings computed before any code is written",
    "Deterministic disassembly gates (FMA-zero, vector width, no out-of-line rounding)",
    "Strongest feasible rung of the equivalence ladder: exhaustive integer, Kani bounds on unsafe, Aeneas L1-code, 0-ULP differential fuzz, bounded-float L4"
  ],
  "failure_patterns": [
    "Kernel speed-up quoted as end-to-end gain",
    "Speed-up quoted at one thread count, shipped at another",
    "Micro-optimisation of a hotspot below the Amdahl floor",
    "Compute-bound rewrite of a bandwidth-bound kernel",
    "Bit parity measured on one build, shipped on a build with FMA contraction or another target",
    "Remainder loop or partial tile left out of the parity check"
  ],
  "does_not_prove": "Speed-ups on hardware, thread counts, problem sizes, compilers or targets that were not measured; numerical equivalence outside the evidence rung reached; physical validity of the model."
}
```

---

## 1. Routing & Gates (inherited from Stage 0)

| Rule | Value | Source |
| :--- | :--- | :--- |
| End-to-end gain floor | `min_e2e_perf_gain_pct` from `.floodlean.site.toml` `[mission]`; **default `15`**. Gain is `(T_before / T_after − 1) × 100`, measured on the shipped binary, whole workflow, at the production thread count and problem size. | `AGENTS.md` §2, `stage0-triage` Filter 1 |
| Alternative floor | `>= 2×` on a hotspot whose share grows with problem size, with the size-scaling curve published. | `AGENTS.md` §2 |
| Extraordinary-claim prior | A claimed `> 2×` end-to-end gain is presumed wrong until routed around its claimant and re-derived (`adversarial-referee` §1a–§1b). | `AGENTS.md` §1.7 |
| Track | A clean perf lever with bitwise parity is **Track 1** (no Lean, no paper). Track 2 applies only when the lever needs a machine-checked equivalence or error bound (§2, Step 4, rungs `E3` and `E5`). | `AGENTS.md` §2 |

---

## 2. The Five-Step Loop

```text
[1] Hardware fact sheet ─► [2] Roofline + Amdahl triage ─► [3] Macro before micro + asm gates
                                     │ (ceiling < floor → DROP, logged)          │
                                     ▼                                            ▼
                     [5] Ship: "What This Evidence Does NOT Prove" + DROP denominators ◄─ [4] Equivalence ladder
```

### Step 1 — Hardware Fact Sheet (before any timing)

Record the machine, not just the result. Times without a fact sheet are not evidence.

| Field | Example entry | Why it matters |
| :--- | :--- | :--- |
| CPU model, physical / logical cores | `8 physical / 8 logical` | Thread-scaling claims (P5) and Amdahl ceilings |
| SIMD ISA and FMA availability | `AVX2 + FMA3`, `AVX-512`, `NEON` | Vector-width gate (Step 3) and controls P3, P4 |
| Cache sizes (L1d / L2 / L3) | per core / shared | Working-set and blocking decisions |
| Memory channels × transfer rate | `2 × DDR4-2133` | Theoretical bandwidth `channels × 8 B × MT/s` |
| **Measured** streaming bandwidth | STREAM-style triad, GB/s | The roofline uses the measured value, not the datasheet value |
| Toolchain and exact flags | compiler version, `opt-level`, `target-cpu`, `fp-contract`, LTO | Asm gates are only valid for the flags that ship |
| OS, power plan, background load | load average during runs | Noise floor |
| Timing protocol | warm-up, interleaved before/after, `n`, median, spread | Required for the noise-floor rule (Step 2) |

### Step 2 — Roofline & Amdahl Triage (`min_e2e_perf_gain_pct >= 15%`)

Do this with a profiler and arithmetic, **before writing production code**.

1. **Hotspot share `f`.** Profile the whole workflow and take the hotspot's share of wall time at the production thread count.
2. **Amdahl ceiling.** With local speed-up `s`, end-to-end speed-up is `S = 1 / ((1 − f) + f / s)`; the ideal ceiling is `S_max = 1 / (1 − f)`.
   - For the default floor (`S >= 1.15`), any hotspot with **`f < 13.0%`** cannot reach the floor even at infinite local speed-up → `DROP` (or ship as a cleanup with no performance claim).
   - For finite `s`, the required share is `f >= (1 − 1/1.15) / (1 − 1/s)`: `f >= 26.1%` at `s = 2`, `f >= 39.1%` at `s = 1.5`.
3. **Parallel ceiling.** For a parallel rewrite with serial fraction `σ` on `p` threads, `S_max = 1 / (σ + (1 − σ) / p)`. If the ceiling clears the pre-registered gate by **less than 10%**, park or redesign before building: scheduling, synchronisation and bandwidth will consume the margin.
4. **Roofline class.** Arithmetic intensity `I = flops / bytes moved`. Attainable rate is `min(peak_flops, I × measured_bandwidth)`; the ridge point is `peak_flops / measured_bandwidth`. A kernel far below the ridge is **bandwidth-bound**: wider SIMD, FMA or instruction-level tuning cannot raise its ceiling, only fewer bytes moved (fusion, blocking, smaller types, reuse) can.
5. **Noise floor.** A gain is attributable only if the interleaved before/after medians differ by more than the run-to-run spread of either arm. A spread that straddles `1.0×` is a `REFUTED` result, not a small win.
6. **"Impossibly good" tripwire.** A measured gain **above** its Amdahl ceiling, or a whole-workflow time **below** the serial-model prediction, is a measurement or attribution error until explained (`stage0-triage` §1.5). Re-measure on a quiet machine with a per-phase breakdown before citing it.

### Step 3 — Macro Before Micro, With Deterministic Asm Gates

**Macro levers come first:** algorithm and ordering changes, fusing passes so no intermediate array is written, blocking to cache size, removing allocations from hot loops, batching I/O, and parallel decomposition. **Micro levers come second:** explicit SIMD, branch removal, bounds-check elision, intrinsics. A micro lever is admissible only after Step 2 shows its hotspot clears the floor *after* the macro levers have landed.

Every kernel claimed as vectorised or bit-identical passes three deterministic gates on the disassembly of the **shipped build** (same flags, same target). The disassembly of the hot symbol is extracted with a fixed command (for example `cargo asm` from `cargo-show-asm`, or `objdump -d --no-show-raw-insn`), hashed with SHA-256, and committed with the gate result.

| Gate | Pass condition on the hot symbol | Fails on |
| :--- | :--- | :--- |
| **`G-FMA0` FMA-zero** | `0` fused multiply-add instructions (`vfmadd*`, `vfmsub*`, `vfnmadd*`, `vfnmsub*`; AArch64 `fmla`, `fmls`, `fmadd`, `fmsub`) unless the claim declares FMA and ships at rung `E5` | Silent contraction that changes rounding (control P3) |
| **`G-VEC` vector width** | The loop body uses packed operations at the claimed width (`ymm` for 256-bit, `zmm` for 512-bit, NEON `v*.4s` / `v*.2d`), and the scalar remainder path is the only scalar arithmetic | A claimed SIMD kernel that compiled to scalar code, or a width that depends on `target-cpu` (control P4) |
| **`G-RND` no out-of-line rounding** | No `call` / `bl` to `round`, `roundf`, `floor`, `ceil`, `trunc`, `rint`, `nearbyint`, `lrint`, `fmod` or equivalents inside the loop | Rounding that blocks vectorisation. Half-away-from-zero `round` has no single SSE4.1/AVX rounding-mode immediate, so compilers may emit a library call per element |

Gates are pass/fail scripts (`grep -c` over the hashed listing), never a reviewer's reading. Rust does not contract `a * b + c` into an FMA unless `mul_add` is called, so `G-FMA0` mainly catches explicit `mul_add`, intrinsics, and C or C++ dependencies built with FMA contraction.

### Step 4 — Strongest-Feasible Equivalence-Evidence Ladder

Choose the **strongest rung that is feasible** for each property the lever touches and record the rung in the claim. Rungs are ordered by coverage, strongest first.

| Rung | Evidence | Feasible when | Establishes | Does **not** establish | Claim-ladder mapping |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`E1` Exhaustive integer** | Every input of a finite domain run through fast and reference paths, compared bitwise (all `2^16` values of a `u16` kernel; all `2^32` `f32` bit patterns of a unary kernel; every tail length `0 … lanes−1`) | Input domain is enumerable in minutes | Complete bitwise equality **for that build and target** | Other builds, targets (P3, P4) or multi-input kernels not enumerated | `L2` (exhaustive) |
| **`E2` Kani bounds on `unsafe`** | Kani bounded model checking of every `unsafe` block the lever adds (`get_unchecked`, raw pointers, intrinsics): in-bounds, aligned, no overflow, up to stated bounds | Lever adds `unsafe`; **mandatory** whenever it does | Memory safety within the stated bounds | Numerical equivalence; behaviour beyond the bounds | Supporting evidence (no `L` rung) |
| **`E3` Aeneas `L1-code`** | Charon → Aeneas extraction of the safe-Rust fast path and reference into Lean `v4.36.0`, with an equivalence theorem over the extracted code (as in `domains/calendar_hinnant_l1code`) | Safe Rust, integer semantics, no SIMD intrinsics | Equivalence of the extracted definitions, through a declared trust base (rustc MIR, Charon, Aeneas, hand-written core models) | Float semantics, `unsafe`, intrinsics, codegen below MIR | `L1-code` |
| **`E4` 0-ULP differential fuzz** | Seeded fuzzing of fast vs. reference path, bitwise compare, with every P1–P7 construction in the seed corpus | Always | Bitwise equality on the sampled inputs | Unsampled inputs | `L2` |
| **`E5` Bounded-float `L4`** | Machine-checked IEEE-754 error bound (Lean `Init.Data.Float.Model` or `FloatLib`) when the lever changes rounding on purpose (reassociation, FMA, mixed precision) | Output is intentionally not bitwise equal | A proved bound on the difference | Bounds on inputs outside the theorem's hypotheses | `L4` |

**Rules.** (1) If the output is not bitwise equal and no `E5` bound exists, the claim is an **empirical tolerance** (state the tolerance and the inputs measured), never "equivalent". (2) A carve-out (for example NaN sign or payload, which Rust leaves unspecified) is listed explicitly and tested separately, never silently absorbed by the comparison. (3) `E4` alone never supports the word "equivalent" in a headline.

### Step 5 — Ship With Scope Limits and Denominators

Every performance PR, ledger record or article carries:

1. **A "What This Evidence Does NOT Prove" table** (template below), next to the gain numbers.
2. **The fact sheet (Step 1), the Amdahl and roofline arithmetic (Step 2), the asm gate hashes (Step 3) and the ladder rung (Step 4).**
3. **DROP denominators.** Every lever tried, including refuted and parked ones, logged through `scripts/idea_backlog.py drop` and as one Campaign Ledger record with `denominators` (`candidates`, `pass`, `refuted`, `fail`, …), so a reader sees `k` survivors of `n` attempts and any best-of-N selection.

| # | Aspect | Covered? | What actually holds | How addressed or left open |
| :-: | :--- | :---: | :--- | :--- |
| 1 | Other CPUs, SIMD ISAs and `target-cpu` values | No / Partial | Gain and parity measured on the fact-sheet machine and flags only | P4 runs; per-target asm gates |
| 2 | Other thread counts | Partial | Gain quoted at the measured thread counts only | P5 sweep (1, 2, 4, …, production) |
| 3 | Other problem sizes and inputs | Partial | Gain measured on the listed sizes and datasets | Size-scaling table; hold-out inputs |
| 4 | Numerical equivalence | Rung-dependent | Exactly what the Step 4 rung establishes | Carve-outs listed (P1) |
| 5 | Compressed byte stream | Rung-dependent | Byte-identical stream, decode-identical pixels, or neither | P7 |
| 6 | Future compilers and dependencies | No | Asm gates bind the hashed listing only | Re-run gates on toolchain bumps |
| 7 | Physical or engineering validity | No | A faster identical answer is no more valid than the slow one | Domain playbook; licensed engineer |

---

## 3. Formal Catalog of Performance Controls (`P1–P7`)

Every performance candidate MUST name **at least one** `P` control in addition to its domain controls (for example `C1–C8`), and record the result before handoff. As with `C1–C8` ([`stage0-discovery`](../.agents/skills/stage0-discovery/SKILL.md) §4a), a control is an input or build that satisfies the same validity assumptions as real workloads but on which a fast path is **known to fail or sits exactly on its edge**.

Two tests per control:
- **Sensitivity:** a claimed *parity checker* must **FLAG** a fast path planted with the matching defect.
- **Proves-too-much:** a claimed *equivalence or speed-up* must **NOT** clear the control as safe if it only holds on the easy case. If the same argument would also clear a known-bad fast path, the argument is broken → `REFUTED`.

| ID | Control object (template) | Property it stresses | Minimal construction | Expected honest behaviour |
| :-- | :--- | :--- | :--- | :--- |
| `P1` | **NaN / sNaN / −0.0** | Special-value semantics under vectorisation, `min`/`max` lowering and branch removal | Inputs containing quiet NaN, signalling NaN, `±0.0`, `±Inf` and subnormals in every lane position, including the remainder lanes | NaN-ness, sign of zero, infinities and subnormal handling match the reference bitwise; any language-unspecified bits (NaN sign or payload) are declared as a carve-out and compared as NaN-ness, not silently ignored |
| `P2` | **Nodata, tile-edge and partial-tile** | Remainder loops, mask handling and block boundaries | Width `= lanes × k + 1`; a raster whose last chunk or tile is one pixel; nodata on every tile border; an all-nodata tile; a sentinel nodata equal to a valid computed value | Remainder and edge paths match the main path and the reference; nodata masks are unchanged; a partial tile is never padded into the output |
| `P3` | **FMA-enabled build** | Rounding drift from fused multiply-add contraction | Same source built with FMA contraction on (`-ffp-contract=fast`, AArch64 compiler defaults, explicit `mul_add`) vs. off; include inputs whose exact result sits on a rounding tie | Either `G-FMA0` passes on the shipped build, or the claim moves to rung `E5` / a declared tolerance with the tie cases listed |
| `P4` | **`target-cpu` change** | Hidden dependence of output or gain on the target ISA | Baseline target (for example `x86-64`), a modern level (`x86-64-v3` / `-v4`, `native`) and AArch64; runtime-dispatch fallback path forced on | Output identical across targets (or differences declared); gain reported per target; the fallback path faces the same parity check |
| `P5` | **Thread-count reduction order** | Non-associative floating-point reductions and parallel scheduling | Thread counts `1, 2, 4, …, max` and two chunk sizes on the same input; repeated fresh-process runs | Bit-identical output across all runs (fixed reduction tree), or a declared tolerance; speed-up quoted at the production thread count |
| `P6` | **Reverse traversal** | Hidden order dependence (carried state, prefix dependencies, accumulation order) and cache-warm timing artefacts | Process rows, blocks or elements in reverse (and one shuffled) order; time with a cold cache | Output identical to forward order wherever the operation is order-free; any order dependence is documented as part of the specification |
| `P7` | **Non-identical compressed stream** | Codec changes that alter bytes while decoding to the same pixels | Encode with the old and new path; decode both with the reference decoder and an independent decoder; compare stream SHA-256 and decoded-payload SHA-256 | The claim states which holds: byte-identical stream, decode-identical payload, or neither; ratio change and cross-decoder compatibility are reported |

**Rules.**
1. **Mandatory pairs.** Raster or array kernels face `P1` and `P2`. Floating-point or SIMD kernels face `P3` and `P4`. Parallel changes face `P5`. Changes to traversal, blocking or tiling face `P6`. Codec changes face `P7`. A skipped mandatory control needs an `N/A + reason`.
2. **Frozen and hashed** with the evaluator, as for `C1–C8`: a builder may add controls but never edit or remove one mid-campaign.
3. **Fixed result vocabulary:** `FLAGGED` · `NOT-CLEARED` · `FALSELY-CLEARED` (→ `REFUTED`) · `N/A + reason`.
4. **Seed corpus.** Every `P` construction joins the `E4` fuzz seed corpus.

---

## 4. Candidate Row Extension

Performance candidates use the `stage0-discovery` §4 table with four extra columns:

```markdown
| ID | … | Hotspot share `f` (thread count) | Amdahl / roofline ceiling vs. floor | Asm gates (`G-FMA0` / `G-VEC` / `G-RND`, listing SHA-256) | Ladder rung (`E1`–`E5`) |
```

---

## 5. Retroactive Falsifier Check on Two Public Worked Cases

**Pre-registered statement.** *Applied before any build, Steps 1–3 and `P1–P7` would (a) flag every line that the public record shows as refuted, unattributable or reported above its ceiling for a performance reason, and (b) not block any line the public record shows as a surviving macro win.* The check counts as `FALSELY-CLEARED` if the playbook would have passed a line that died for a performance reason, and as proves-too-much failure if it would have killed a survivor.

**Sources (public only).** Case A uses the `faer-sprint1` record in [`registry/campaign_ledger.json`](../registry/campaign_ledger.json) and §6.3 (Table 6) of the FloodProofs flagship manuscript (`site/src/papers/floodproofs-flagship/manuscript.md`). Case B uses merged public pull requests on [`opengeos/terrio`](https://github.com/opengeos/terrio): [#1691](https://github.com/opengeos/terrio/pull/1691), [#1720](https://github.com/opengeos/terrio/pull/1720), [#1725](https://github.com/opengeos/terrio/pull/1725) and [#1743](https://github.com/opengeos/terrio/pull/1743). All numbers below are quoted from those records or derived from them by the arithmetic shown; none were re-measured for this draft.

### 5.1 Case A — `faer` sparse direct path: triangular-solve bandwidth ceiling and serial-top Amdahl cap

**Fact sheet (from the manuscript).** Intel Core i9-11900KF, 8 physical / 8 logical cores, AVX-512, 64 GiB DDR4-2133, Windows 11; `faer-fast 0.24.401`, Rust `1.99.1`; synthetic 2D diffusion-wave SPD matrices of `29,929`–`499,849` rows.

**Roofline (derived, not measured).** The CPU has two memory channels, so the theoretical peak is `2 × 8 B × 2133 MT/s ≈ 34.1 GB/s`. A sparse triangular solve does `2` flops per stored entry of `L` and reads at least `8 B` per entry (the `f64` value alone, ignoring indices and vectors), so `I <= 0.25 flop/B` and the attainable rate is `<= 8.5 GFLOP/s` once `L` exceeds the cache. A nominal vector peak of at least `448 GFLOP/s` (`8 cores × 3.5 GHz base × 8 f64 lanes × 2 flops`, assuming one 512-bit FMA per cycle) puts the ridge point near `13 flop/B`: the solves sit more than `50×` below it. They are bandwidth-bound: SIMD width cannot speed them up, and any lever that trades compute-dense supernodal factorisations for extra solves trades the fast kind of work for the slow kind. A measured bandwidth (Step 1) would replace the `34.1 GB/s` figure.

| Line (public outcome) | What Steps 1–3 + `P1–P7` say before building | Result |
| :--- | :--- | :--- |
| **Subtree-parallel e-tree Cholesky** (`REFUTED`: `1.262×` at 250k, `1.396×` at 500k, 8 threads; gate `>= 1.5×`) | The flop model alone gives a serial top of `57.3%–58.2%`, so the 8-thread Amdahl ceiling is `1 / (0.573 + 0.427/8) = 1.60×` down to `1 / (0.582 + 0.418/8) = 1.58×`. That clears the `1.5×` gate by only `5–6%`, inside the 10% park-or-redesign margin (Step 2.3). The flop model needs only the symbolic analysis, not the prototype. `P5` outcome on the public record: `112/112` bit-exact samples across 1/2/4/8 threads. | **`FLAGGED`** before build |
| **Inner-sweep Chord-Newton** (`REFUTED`: `0.73–1.07×` wall; solves inflated `1.32–1.60×`; literal rule 2-cycled) | Roofline class flags the trade: fewer compute-dense factorisations for more bandwidth-bound solves. Step 2 would demand the measured factor/solve time split and a break-even solves-per-factorisation ratio before building. The split is not in the public record, so the break-even cannot be computed here. The decisive failure (a 2-cycle and loss of contraction on wetting fronts) is numerical, not a performance-model failure: it belongs to the domain controls (`C1–C8`) and the `L1` hypothesis audit, not to `P1–P7`. | **`PARTIAL`** |
| **`overflow-checks = false`** (`REFUTED`: `0.91–1.26×` scattered, `~1.0×` at `>= 250k`) | The spread straddles `1.0×`, so the noise-floor rule (Step 2.5) refuses attribution. Bit-identical output does not rescue a gain that cannot be measured. | **`FLAGGED`** |
| **`Ordering::Auto`** (kept; merged upstream; linear solve `1.47×`/`1.98×`/`1.64×` at 99,856/250k/499,849 rows; end-to-end `1.08–1.10×` at 99,856 cells) | Macro lever (ordering), so Step 3 does not block it. Back-deriving from `S = 1.08–1.10` and `s = 1.47` gives a linear-solve share of `f = (1 − 1/S) / (1 − 1/s) ≈ 23–28%`. The only public end-to-end gain is `8–10%`, below the `15%` floor, and the kernel gain peaks at `1.98×`, just under the `2×` alternative. Under this playbook the lever ships as a kept default, but a performance claim would need end-to-end numbers at 250k and 500k cells, which are not public. | **`TENSION`** (logged, not resolved) |
| **`AutoMixed` f32 Cholesky + f64 PCG** (`REFUTED` at 250k: `1.224×` factor, `0.952×` total; kept for `>= 400k` rows: `1.973×` factor, `1.685×` total at 499,849) | Per-size gates (Step 2) are what this sprint already used, and the playbook does not block the `>= 400k` lever. The output is intentionally not bitwise equal, so the claim belongs at rung `E5` or a declared empirical tolerance (public: max relative residual `1.970 × 10^-14`); "equivalent" is not available. | **Not blocked** (survivor kept) |

### 5.2 Case B — `terrio` raster I/O and calculator: SIMD micro-fixes vs. macro wins

All four pull requests report byte-identical or bit-identical output against their previous `main` (with the declared exception in #1720). The check is about how much of each gain the playbook would let a FloodProofs claim cite, not about terrio's correctness.

| Line (public record) | What Steps 1–3 + `P1–P7` say | Result |
| :--- | :--- | :--- |
| **#1691 — predictor loops made to vectorise** (micro). A 4-thread profile puts `18.5%` of a u16 ZSTD + predictor 2 write in `apply_predictor` (`9.3%` for f32 LZW + predictor 3). Best-of-9 times: `18.0 → 13.9 ms` and `178.1 → 167.7 ms`; the PR itself calls the times provisional (load 11–13). | u16 ZSTD: the measured `29.5%` gain (`18.0/13.9`) exceeds the Amdahl ceiling of `1/(1 − 0.185) − 1 = 22.7%` → **"impossibly good" tripwire** (Step 2.6): re-measure on a quiet machine with a per-phase breakdown before citing it. f32 LZW + predictor 3: a `9.3%` share caps the gain at `10.3%`, below the `15%` floor even at infinite local speed-up (measured `6.2%`) → a byte-identical cleanup, not a performance claim. | **`FLAGGED`** (tripwire + below floor) |
| **#1743 — LZW encoder tables and predictor narrowing** (mostly micro). Encoder alone `1.10–1.98×` MB/s; whole `translate` of a 10240 × 10240 f32 DEM: LZW + predictor 3 `1.79×` on 1 thread but `1.34×` on 8; LZW alone `1.41×` and `1.12×`. Files written are identical. | Gains shrink as threads rise, as Amdahl predicts once the parallel encoder share falls. At 8 threads the LZW-only gain is `1.12×` per the PR (about 12–13%), below the floor; the predictor 3 gain (`34%`) clears it. `P7`: byte-identical stream, the strongest outcome. Under this playbook the claim must name the production thread count. | **`FLAGGED`** (thread-count dependence) |
| **#1720 — calculator expressions compiled to typed, fused block programs** (macro). Evaluation `2–24×`; whole commands `3.4 → 1.4 s` (`2.43×`) and `6.1 → 2.6 s` (`2.35×`). Plain safe Rust that LLVM vectorises: no `unsafe`, no explicit SIMD. Interpreter kept as the reference; a fuzz test against it found a `round()` panic in the interpreter. Declared carve-out: NaN sign or payload produced by arithmetic on NaNs. Rasters whose last chunk has one pixel fall back to the interpreter. | Macro before micro, as Step 3 prescribes: fusion removes intermediate rasters, which cuts bytes moved. `P1` is handled as the playbook requires (explicit NaN carve-out); `P2` (one-pixel last chunk) is handled by fallback; `E2` is not needed (no `unsafe`). `> 2×` end-to-end triggers the extraordinary-claim referee route, which the reference-interpreter fuzzing supports. One query: if the commands pair with the evaluations in the order the PR lists them, the serial model predicts `3.4 − 2.1 + 0.18 = 1.48 s` (measured `1.4 s`, consistent) and `6.1 − 3.6 + 0.53 = 3.03 s` (measured `2.6 s`, `0.43 s` faster than predicted). The tripwire asks for a per-phase breakdown (I/O–compute overlap is one possible reason) but does not block. | **Not blocked** (one tripwire query) |
| **#1725 — ARM64 GDAL FMA contraction** (test-only). The PR reports that the reference `rasterio` wheel for macOS ARM64 builds GDAL's transformer with FMA contraction; for a non-dyadic pixel size this shifts coordinates by `~2.22 × 10^-11` px and flips three integer cubic-spline results that sit exactly on `.5` ties by 1 LSB. | Real-world sensitivity case for `P3`: the *reference oracle* changed with the build, not the fast path. A parity claim against one reference build would have been build-specific. The PR's fix (exact equality except declared tie cases) is the treatment `P3` prescribes. | **`FLAGGED`** (`P3` fires) |

### 5.3 Tally & Verdict

| Outcome | Count | Lines |
| :--- | :-: | :--- |
| Correctly flagged before or at claim time | 5 | subtree-parallel, `overflow-checks`, #1691, #1743, #1725 |
| Survivors not blocked (proves-too-much passed) | 2 | `AutoMixed >= 400k`, #1720 |
| Partial (failure lies outside the performance model) | 1 | Chord-Newton |
| Tension with the gate (logged, not resolved) | 1 | `Ordering::Auto` |
| `FALSELY-CLEARED` | 0 | — |

**Verdict: `SURVIVED-CONTROLS` (retroactive, 9 lines, 0 falsely cleared).** Two findings feed back into the playbook: (1) the performance model cannot catch numerical regime failures such as Chord-Newton's, so `P1–P7` must always run beside the domain controls; (2) the `Ordering::Auto` tension shows that a fixed end-to-end floor measured at one size can demote a lever whose gain grows with size, so Step 2 requires the end-to-end gain at the production size.

**Limits of this check.** It is **retrodiction, not prediction**: the playbook was drafted by someone who already knew these outcomes, and the nine lines were chosen by the drafter (best-of-N selection, unquantified). It is weak evidence that the playbook works and somewhat stronger evidence that it is internally consistent. The `first_unjustified_step` is: *"that Steps 1–3 and `P1–P7` flag performance mirages on candidates whose outcome is not yet known."* The planned falsifier is prospective: apply the playbook to the next performance candidates before they are built, log every verdict in the Campaign Ledger, and compare with the measured outcomes.

---

## 6. What This Playbook Does NOT Prove

| # | Aspect | Covered? | What actually holds | How addressed or left open |
| :-: | :--- | :---: | :--- | :--- |
| 1 | That the playbook predicts outcomes | No | Only a hindsight check on 9 public lines chosen by the drafter (§5.3) | Prospective campaign with ledgered denominators |
| 2 | Roofline numbers for Case A | No | Derived from datasheet values; no bandwidth was measured for this draft | Step 1 measured bandwidth on the next run |
| 3 | Completeness of `P1–P7` | No | Seven templates drawn from known failure classes; new classes will appear | Controls may be added, never removed mid-campaign |
| 4 | Asm gates as correctness evidence | No | Gates check instruction patterns in one hashed listing; they say nothing about the answer | Step 4 ladder |
| 5 | `E3` and `E5` feasibility for a given kernel | No | Aeneas covers safe-Rust integer code; float `L4` bounds exist only where someone proves them | Fall back to `E1`/`E4` with the rung stated |
| 6 | Physical, engineering or regulatory validity | No | A faster identical answer is exactly as valid as the slow one | Domain playbook; licensed engineer in responsible charge |
| 7 | Any review or endorsement by the projects cited | No | Public pull requests and ledger records are quoted as facts about their methods only | — |

---

## 7. Sources

- FloodProofs: [`AGENTS.md`](../AGENTS.md) §1.7, §2, §3a; [`METHODOLOGY.md`](../METHODOLOGY.md) §3, §6.1; [`stage0-discovery`](../.agents/skills/stage0-discovery/SKILL.md) §3, §4a; [`registry/campaign_ledger.json`](../registry/campaign_ledger.json) record `faer-sprint1`; flagship manuscript §6.3.
- `opengeos/terrio` pull requests [#1691](https://github.com/opengeos/terrio/pull/1691), [#1720](https://github.com/opengeos/terrio/pull/1720), [#1725](https://github.com/opengeos/terrio/pull/1725), [#1743](https://github.com/opengeos/terrio/pull/1743) (public, merged).
- Roofline model: Williams, Waterman & Patterson, *Roofline: An Insightful Visual Performance Model for Multicore Architectures*, Communications of the ACM 52(4), 2009, [doi:10.1145/1498765.1498785](https://doi.org/10.1145/1498765.1498785).
- Amdahl, *Validity of the Single Processor Approach to Achieving Large Scale Computing Capabilities*, AFIPS Spring Joint Computer Conference, 1967, [doi:10.1145/1465482.1465560](https://doi.org/10.1145/1465482.1465560).
- Tools named in the ladder: [Kani Rust Verifier](https://github.com/model-checking/kani), [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas).

Citing a project or paper records public facts about its method; it does not imply review, endorsement or collaboration by its authors.
