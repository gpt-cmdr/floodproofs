---
name: stage0-discovery
description: Divergent mining and brainstorming skill (default Builder family) scoped to the adopter's [mission] lane in .floodlean.site.toml; applies 7 Mathematical Forensics Patterns and 5 Practical Performance & Workflow Patterns to generate up to 5-10 falsifiable candidate hypotheses (a ceiling, never a quota; zero survivors is a valid result), each tested against shared adversarial control objects C1-C8 and naming its first_unjustified_step, for stage0-triage.
---

# Stage 0 Discovery — Mission-Scoped Divergent Mining & Forensics (FloodProofs v2.2)

Run this skill when exploring a solver codebase, profiling a real workload, or auditing a numerical subsystem for high-value engineering fixes, subtle defects, or verifiable invariants. **Default role:** Builder family (high-throughput code reading, symbolic inspection, and profiling) feeding directly into a fresh-context Referee running [`stage0-triage`](../stage0-triage/SKILL.md).

> **Core Discipline:** Diverge wide *inside* your configured mission lane, generate concrete falsifiable hypotheses, and hand them straight to `stage0-triage` for ruthless screening. Do **not** start writing Lean proofs, large patches, or papers during Discovery.

> **Epistemic Contract ([`AGENTS.md`](../../../AGENTS.md) §1.7):** Work at full strength and report honestly whatever survives — **including "nothing survived."** The candidate count is a **ceiling, never a quota**. Confidence is never an input to verification: belief, encouragement, or urgency may widen the search but never upgrade a claim. Every candidate carries exactly one claim-status word: `HYPOTHESIS` · `REFUTED` · `SURVIVED-CONTROLS` · `REVIEWED` · `KERNEL-VERIFIED (EXACT ARITHMETIC)` · `HANDED-OVER (HUMAN EXPERT)`. Discovery itself can only emit `HYPOTHESIS`, `REFUTED`, or `SURVIVED-CONTROLS`.

---

## 1. Mission-Lane Scope Guard (`.floodlean.site.toml` `[mission]`)

Before reading code or filing candidates, check the adopter's `[mission]` table in `.floodlean.site.toml` (template in [`.floodlean.site.toml.example`](../../../.floodlean.site.toml.example)):

| Lane Classification | Budget Policy | Action |
| :--- | :--- | :--- |
| **Core lane** (`core_lane`) | **Full build/proof budget.** | Mine aggressively across both mathematical forensics and practical performance/workflow patterns. |
| **Adjacent engines** (`adjacent_lanes`) | **Conditional budget ONLY.** | Invest **only** when a finding transfers directly to the core lane (shared numerical kernel, theorem pattern, or test harness) **OR** fixes a high-impact defect with an active collaborator. |
| **Out-of-lane** (`out_of_lane_policy = "note-and-stop"`) | **Zero implementation budget.** | Write a **5-line note** (repo/file pointer, symptom, suspected mechanism, why out-of-lane) and **STOP**. Never drift off-mission. |

---

## 2. Seven Mathematical Forensics Patterns (Where Real Solver Bugs & Theorems Hide)

Systematically scan candidate codebases against these 7 defect classes:

1. **Piecewise branch-boundary discontinuities:** Rating curves, weir/orifice/culvert regime switches, crown/surcharge transitions, and submergence asymmetry where left and right limits diverge or derivatives jump abruptly across a threshold. A hit here triggers the Sibling-Operator Sweep (§2a).
2. **Coupled-heuristic blind spots & spectral instability:** Two locally reasonable heuristics interacting to bypass stability limits (e.g., adaptive timestep limiters bypassed when a slot/surcharge regime alters wave speed, or relaxation factors fighting damping heuristics).
3. **Tabulated-geometry & inverse-lookup coherence:** Broken round-trip or integral invariants in shape/cross-section tables (`A(Y(a)) != a`, `∫ W dy != A_full`), non-monotone spline/table interpolation, or algebraic typos (missing parentheses, wrong coefficients) in analytical shape kernels.
4. **Discrete conservation & positivity under limiters/clamps:** Dry-cell residual checks that silently mask mass loss, sub-invert tangents or floor clamps creating artificial volume, and donor/flux limiters violating discrete non-negativity or conservation.
5. **Concurrency, atomic word-split & reduction non-determinism:** Interleaved low/high 32-bit atomics corrupting 64-bit state, unordered parallel or GPU `atomicAdd` reductions introducing run-to-run drift, and race-prone shared-memory stencils.
6. **Precision, FMA-contraction & subnormal cliffs:** `f32`/`f64`/double-single divergence, unexpected `libm` FMA pull-ins or compiler `-ffp-contract` drift across toolchains, catastrophic cancellation near zero depth/slope, and cross-vendor GPU precision or shared-memory limits.
7. **Checkpoint/restart & boundary-condition state-reconstruction invariants:** Schema/version upgrades dropping state fields, summation-order residue breaking bit-reproducible restarts, and excluded node/boundary profiles silently altering resumed runs.

### 2a. Automatic Sibling-Operator Sweep (Mandatory When a Branch-Boundary or Continuity Defect Is Found)

When a branch-boundary, regime-switch, or continuity defect is found in **one** hydraulic or numerical operator (for example a side orifice), do **not** stop at that operator. During Stage 0, automatically `grep` for and test **every sibling operator that shares the same transition pattern** — for example the bottom orifice, transverse / side / V-notch weirs, culverts, flap gates, and pumps — and log every sibling in **one sibling matrix**:

```markdown
| Operator | Source Pointer (`file:line`) | Shares transition pattern? | Probe run (`left/right limit`, sweep) | Result (`DEFECT` / `CLEAR` / `N/A + reason`) | Candidate ID |
| :--- | :--- | :--- | :--- | :--- | :--- |
```

Discovery is broad; shipping stays narrow: each confirmed operator still goes out as its **own small, independent upstream PR** (see [`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md) §1). The matrix records what was checked, including the `CLEAR` rows, so a silent sibling defect cannot hide behind a fixed neighbour.

---

## 3. Five Practical Performance & Workflow Patterns

Narrow practical engineering wins are valuable outcomes in their own right. Scan real representative workloads for:

1. **Memory-bandwidth ceilings:** AoS-vs-SoA layout waste, strided sparse accesses, cache-line thrashing, and repeated heap allocations inside hot timestep loops.
2. **Solver iteration & preconditioner bottlenecks:** Stale or mismatched preconditioners, over-tight inner linear tolerances, redundant matrix assembly, or poor matrix ordering driving excessive iterations.
3. **I/O, codec & raster hotspots:** Unbuffered per-step disk writes, unaligned HDF5/GeoTIFF chunk access, redundant decompression/reprojection, or text-parsing stalls dominating wall time.
4. **GPU sync & host-device transfer stalls:** Implicit `cudaDeviceSynchronize` / blocking host readbacks inside timestep loops, unpinned staging buffers, or tiny kernel launch overhead.
5. **Silent parity & configuration traps:** Legacy-vs-modern code-path divergence (e.g., C vs C++ port drift), debug/release flag skew, silent unit/datum conversion mismatches, or fallback defaults masking broken configs.

### 3a. Bare-Metal RustGIS & Hydraulic Benchmarking Checklist (LLM Forward)

When mining hydraulic or geospatial repositories, also screen for:
- **Bare-metal GIS/HDF hotspots:** Profile CPU, peak memory, and I/O on slow Python/GDAL paths; evaluate targeted Rust / `terrio` rewrites only where profiling confirms compute/codec dominance, validating exact parity (values, nodata, CRS, schema) against the original before recommending adoption or upstream PRs.
- **Core-count & batch-scaling waste:** Inspect per-plan core settings (`0` / "all cores" defaults), physical vs. logical cores, and concurrent batch (`k > 1`) makespan rather than assuming single-run all-core scaling.
- **Courant & dataset-resolution mismatches:** Check cell-size range ratios, implied `dt_max = C * dx / V`, reliance on adaptive timesteps to mask noisy/flat LiDAR channels, and terrain/land-cover sample density per cell face.

### 3b. 4-Step Fundamental-Bound Challenge Protocol (First-Principles Discovery)

Before accepting any performance ceiling, architectural constraint, or "too hard to verify" verdict, interrogate it with the adversarial prompt: *"Is there some fundamental physical or mathematical bounding constraint here? If not, find a way. Maybe find a way despite that constraint, with a reformulated approach."* Record all four auditable steps before filing a candidate or dropping a line:

1. **Classify the Limit & Measure Distance to Bound:** Separate *true physical or mathematical lower bounds* (DRAM/cache memory bandwidth, planar-separator exact Cholesky fill `Ω(N log N)` / flops `O(N^(3/2))`, explicit CFL, IEEE-754 ULP, Shannon entropy) from *legacy software artifacts* (GDAL/GEOS C++ wrapper overhead, unbatched Python loops, closed-source black-box specs). Measure how far current code sits from the hardware or mathematical floor.
2. **Proves-Too-Much Check:** Test the proposed bound, speedup, or rewrite against adversarial controls `C1–C8` (§4a) so a shortcut cannot silently clear a known-bad control.
3. **Route-Around Formulation:** Even when an exact bound is real, ask what mathematical or architectural reformulation bypasses it — for example AMG `O(N)` or BLR/H-matrix vs. exact Cholesky `O(N^(3/2))`, implicit/subgrid stepping vs. explicit CFL, one-way subdomain breakouts vs. monolithic 2D meshes, or machine-extracted Rust↔Lean kernels vs. hand-transcribed specs, or code-carried contracts in an admitted verified-compiler toolchain such as Rattle/AnTT, whose proofs reach emitted x86 code and IEEE-754 rounding ([`docs/PROOF_SYSTEMS.md`](../../../docs/PROOF_SYSTEMS.md) §3.4, §6).
4. **3-Day Falsification Kill-Test:** Pre-register exact numeric pass/kill criteria (speedup floor, accuracy/bitwise parity bound, fallback rate) before writing production code, and log any killed line honestly in the Dead-End Log (§4c).

---

## 4. Required Discovery Handoff Output (Up to 5–10 Candidates → `stage0-triage`)

Produce **up to 5–10 concrete, source-anchored candidate hypotheses** (never vague wishlists) using the table below, then hand off directly to a fresh-context Referee running [`stage0-triage`](../stage0-triage/SKILL.md). **Zero is an acceptable count** when every line dies against its controls — in that case emit the Dead-End Log (§4c) instead of padding the table. Never pad the table to reach a number.

```markdown
## Stage 0 Discovery Candidates (`<target-repo@commit>`)

| ID | Lane (`Core` / `Adjacent` / `Out-of-Lane`) | Pattern (`Math #1–7` / `Perf #1–5`) | Source Pointer (`file:line`) | Concrete Hypothesis | Falsifier / Repro Sketch | Controls (`ID → result`) | `first_unjustified_step` | Status | Effort Bucket (`<1d` / `1-5d` / `1-4w`) | Practical Payoff Estimate |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `D-01` | Core | Math #1 | `src/link.c:412` | Side-orifice crown branch jumps at `h = D` | Sweep `h in [D-1e-6, D+1e-6]` in exact rationals + live binary | `C4 → FLAGGED`; `C5 → NOT-CLEARED` | "Assumes the submerged-orifice coefficient is continuous across `h = D`; not checked in source" | `SURVIVED-CONTROLS` | `1-5d` | Eliminates mass-balance chatter on surcharged culverts |
```

## 4a. Mandatory Adversarial Control Objects (`C1–C8`)

Every candidate MUST name **at least one** control object from the catalog below (or a documented domain-specific control) and record its result *before* handoff. A control is a configuration that satisfies the same input-validity assumptions as real models but on which the claimed property is **known to fail or sits exactly on its edge**.

> **Engineering control templates.** `C1–C8` are FloodProofs's hydraulic adaptation of the shared "control objects" practice (cases where the analogue of the claim is known to be false) reported in Alpöge & Furman, arXiv:2608.13637, App. B.2–B.3. The catalog contents are domain engineering proposals, not prescriptions from that source; adopters should extend them per engine and validate them on a real campaign.

Two tests per control:
- **Sensitivity:** a claimed *defect detector / falsifier* must **FLAG** the control.
- **Proves-too-much:** a claimed *invariant, bound, or fix* must **NOT** clear the control as safe. If the argument would equally "prove" the control well-behaved, the argument is broken → `REFUTED`.

| ID | Control object (template) | Property it stresses | Minimal construction | Expected honest behaviour |
| :-- | :--- | :--- | :--- | :--- |
| `C1` | **High-μ Preissmann-slot / surcharged culvert** | Timestep limiter & Picard/fixed-point stability under slot wave speed | Pipe with a narrow slot so `μ = 2(c_slot·Δt_max/L)² ≫ 1`; surcharge from a steep inflow hydrograph | Limiter bounds `Δt` by slot celerity; any "stable for all inputs" claim fails or carries an explicit μ-hypothesis |
| `C2` | **Dry high-ground cell / node (`T10`-class)** | Positivity, wet/dry clamps, artificial-volume creation | Cell or node whose terrain/invert is above every water surface for the full run | Depth stays exactly `0`; zero net volume created; mass-balance residual unchanged by the cell's presence |
| `C3` | **Zero / NaN pivot** | Linear-solver guards, division by zero, NaN propagation | Node with zero surface area or zero conveyance on its diagonal; disconnected node; `0/0` in a ratio kernel | Guard triggers or a documented fallback; no `NaN`/`Inf` reaches state; any proof carries the non-zero hypothesis explicitly (Lean's `x / 0 = 0` convention is not a hydraulic guard) |
| `C4` | **Non-monotone structure rating** | Monotonicity assumptions in inverse lookups / Newton iterations | Rating table or weir→orifice regime switch where `Q(h)` decreases on an interval or jumps at a branch boundary | Inverse lookup detects non-uniqueness; a "monotone ⇒ converges" argument does not clear it |
| `C5` | **Reversing flow** | Upwinding, sign conventions, flap gates, `abs()` asymmetries | Tidal/backwater boundary forcing a sign change of `Q` mid-run, or a culvert whose downstream stage overtakes upstream | Flux, energy loss, and gate logic stay correct under sign flip; no silent one-direction assumption |
| `C6` | **Precision cliff** | FMA/subnormal/cancellation, float vs. exact-rational divergence | Depth or slope near machine epsilon; difference of nearly equal stages | Exact-rational falsifier and compiled binary agree within a pre-declared bound, or the gap is reported as an `L4` item |
| `C7` | **Restart / hot-start round-trip** | State reconstruction & bit-reproducibility | Run → checkpoint → restart vs. an uninterrupted run | Bit-identical (or pre-declared tolerance) trajectories; any omitted state field is flagged |
| `C8` | **Startup (`t = 0`) & step-growth control** | Initial-condition handling, first-step behaviour, and timestep-ratio jumps that only appear at the start of a run | Initially surcharged start (head above crown at `t = 0`); dry-start filling from an empty network; `MinRouteStep` vs. fixed-step startup on the same deck; an abrupt step-growth jump (`dt_next / dt_prev` far above the engine's growth cap) | First-step state change is bounded (`abs(Δy)` at small `dt` does not blow up); no startup-only artifact is mistaken for mid-run physics; `dt_next / dt_prev` stays inside its declared bound; a sign-correct fix that still jumps in magnitude is flagged, not cleared |

**Rules.**
1. **Shared controls:** when several discovery agents run in parallel, all receive the same control set for a given subsystem.
2. **Frozen & hashed:** the control set is frozen and SHA-256-hashed alongside the evaluator ([`stage0-triage`](../stage0-triage/SKILL.md) §1.5). A builder may *add* controls but never edit or remove one mid-campaign.
3. **No control, no ship:** a candidate that has not faced its named control is not eligible for `SHIP` or `SHIP + PROVE`.
4. **Fixed result vocabulary** for the `Controls` column: `FLAGGED` (sensitivity passed) · `NOT-CLEARED` (proves-too-much passed) · `FALSELY-CLEARED` (→ `REFUTED`) · `N/A + reason`.
5. **`C8` is not optional for transient solvers.** Any candidate touching initialization, the first timestep, `MinRouteStep` / fixed-step logic, or the timestep-growth rule MUST face `C8`; a skipped `C8` needs an `N/A + reason`.
6. **Sign proofs do not bound jump magnitude.** Every sign or monotonicity claim (a future Lean `L1` theorem included) is paired with a step-magnitude or extreme-parameter probe (`|Δy|` at small `dt`, tiny openings, near-zero depths); see [`lean-formalize-and-gate`](../lean-formalize-and-gate/SKILL.md) §1 rule 9.

## 4b. First Unjustified Step (required on every candidate)

Write an actual chain of reasoning, not a claim. Then fill `first_unjustified_step` with **the earliest step that is not fully justified** — the point where the argument relies on something unchecked (an unread code branch, an assumed monotonicity, a tolerance assumed small, a hypothesis assumed satisfiable, a literature result not fetched). `None` is allowed only when every step is backed by a cited source line, falsifier output, or kernel-checked lemma. The triage referee locates this step independently and compares (`adversarial-referee` §2 item 0). *(Adapted from the standing instruction to "name the first step that is not fully justified", Alpöge & Furman, arXiv:2608.13637, App. B.2.)*

## 4c. Dead-End Log (when lines die — including when all of them do)

Every line that died gets one row, with *where* it died ("clean negative result"), so it is never silently dropped from the record:

```markdown
| Line | Pattern | Died at (control / falsifier / source fact) | first_unjustified_step at death | Status |
| :--- | :--- | :--- | :--- | :--- |
| `D-03` | Math #4 | `C2 → FALSELY-CLEARED`: the clamp argument also "proves" the dry high-ground cell conserves mass | "Assumes the floor clamp is never active on wet→dry transitions" | `REFUTED` |
```

Hand the Dead-End Log to `stage0-triage` together with the candidate table; triage copies every row into the Campaign Ledger.

- **Out-of-lane items:** Record only a 5-line note outside the candidate table and STOP — do not spend falsifier or proof effort on them.
- **Next step:** Invoke [`stage0-triage`](../stage0-triage/SKILL.md) (Filter 1 → optional Filter 2) before writing production patches, Lean proofs, or manuscripts.
