# SWMM upstream watch

Keeps FloodLean's SWMM findings tied to the code people actually run. Every finding is pinned to the exact engine commit it was last seen on and re-checked against the current heads each week.

EPA's SWMM repository was archived read-only on 2026-12-08, so fixes now go to the live forks: HydroCouple's OpenSWMM engine, which ships about weekly, and the OWA C engine behind pyswmm. Both are tracked, along with the two HydroCouple pull requests backed by this repository's `domains/swmm` theorems.

Nothing from the upstream projects is copied here. Each engine is fetched at a commit, built and run in a scratch directory.

**Evidence level.** Everything in this folder is `L2`-style engine evidence (compiled code run on small decks), plus source pattern checks and a Lean re-check of third-party theorems described below. None of it is an `L1` proof of the engines, and it has not been through FloodLean's Stage 2 audit or adversarial review.

## What is tracked

| Ref | Repository | Built | Why |
|---|---|---|---|
| `epa-develop` | USEPA/Stormwater-Management-Model `develop` | yes | archived EPA reference |
| `epa-release` | newest `v5.x.y` tag | yes | what most users run |
| `owa-develop` | pyswmm/Stormwater-Management-Model `develop` | yes | the OWA C engine behind pyswmm and swmm-toolkit |
| `hc-swmm6_rel` | HydroCouple/openswmm.engine `swmm6_rel` | yes | ahead of `develop`; fixes land here first |
| `hc-develop` | HydroCouple `develop` (default branch) | yes | |
| `hc-pr244` | HydroCouple PR #244 head | yes | side-orifice fix (T12) |
| `hc-pr245` | HydroCouple PR #245 head | yes | SLOT + `VARIABLE_STEP` limiter (T13) |
| `hc-release` | newest `v6.x.y[-pre.N]` tag | yes | the published alpha |
| `hc-main` | HydroCouple `main` | no | watched only |
| `dickinson-main` | dickinsonre/swmm5-xsect-lean `main` | no | Bob Dickinson's Lean proofs, re-checked against each engine |

OpenSWMM is built in its shipping, bit-exact configuration (`OPENSWMM_FAST_XSECT_LOOKUP=OFF`, `OPENSWMM_FAST_MANNING_POW=OFF`), without 2D, HDF5, GeoPackage or the GPU plugin. Both binaries are checked: `openswmm` (v6) and `openswmm-legacy` (the bundled 5.x engine).

## Findings and how each is checked

| Id | Finding | Check |
|---|---|---|
| OS-F1 | SLOT Picard iteration stops converging above a computable step | `repro-slot`: the USEPA#247 deck swept over step size |
| OS-F2 | `VARIABLE_STEP` ignores surcharged links | `repro-slot` |
| OS-F3 | Hitting `MAX_TRIALS` is silent and moves mass balance | `repro-slot` |
| OS-F4 | `fasnh` surface-area weight reversed | `source-regex` (comments ignored) |
| OS-F5 | Submerged side orifice: head up, flow down | `repro-orifice`: the USEPA#248 deck |
| OS-F6 | SLOT area decreases between 1.29 D and 1.78 D | `source-regex`: area = aFull + (y - yFull) * slot width |
| OS-F7 | Initial storage booked at normal depth when InitFlow is non-zero | `repro-initflow`: flat surcharged chain, InitFlow 0 and 0.02 ([`decks/`](decks/)) |
| OS-F7b | Slot storage never booked at t=0 | `repro-initstore`: same deck; a steady surcharged network should not gain storage |
| OS-B1 | `swmm_open` passes a 260-byte buffer to `realpath()`; every run aborts under glibc `_FORTIFY_SOURCE` | `source-regex` on `swmm5.c` |
| DX-1 | Egg section factor not monotone near empty | `xsect-lean` plus Dickinson's compiled probe |
| DX-2 | Rect-triangular accepts a triangle taller than the section | `repro-rt`: Dickinson's `engine/rt_1.5.inp`, plus his probe |
| DX-3 | `invLookup()` peak assumption and `sMax` constants | `xsect-lean` |

The reproducer decks in [`reproducers/`](reproducers/) are the ones posted on USEPA#247 and USEPA#248. DX-1 to DX-3 are Bob Dickinson's findings, credited below.

### OS-F7b and the HydroCouple CON-18 fix

On HydroCouple `swmm6_rel`, the OS-F7 chain with InitFlow 0 reports −7.12 % routing continuity, against −1.17 % on every other engine. Running the deck on each of the 20 legacy-engine commits between `develop` and `swmm6_rel` puts the change exactly at `b4febca8`, the CON-18 slot-area fix (merged in HydroCouple #186). Iterations are identical before and after. The final stored volume rises from 2.386 to 2.539 (10^6 L) against a t=0 ledger of 2.356: the full-pipe volume, with no slot water. The fix makes the slot area correct, and therefore larger, which exposes the missing t=0 slot storage. The remedy is to book the initial link volume with the slot area included.

### The Lean re-check of Dickinson's theorems

Dickinson's 78 theorems are about the exact table values in EPA SWMM 5.2.4's `xsect.dat`. Each week the watch fetches his repository at its pinned commit and regenerates his `Tables.lean` from each engine's current `xsect.dat`, using his own `parse.py` and `gen_tables.py`. It then builds with his pinned toolchain (Lean 4.24, core only). Proofs that no longer check are replaced with `sorry` in the scratch copy until the library builds, and `#print axioms` then names every theorem that failed or depends on one that failed.

`absent` for DX-1 or DX-3 means his defect theorems no longer check against that engine's tables. That is not a proof that the new tables are free of the defect. His repository states no license, so it is never copied here.

## Latest results

[`baseline.md`](baseline.md) has the full table for every ref and binary. In short:

- OS-F1, F2, F3, F4, F7, F7b and DX-2 show on every released engine, v6 included.
- HydroCouple `swmm6_rel` has fixed OS-F6 (CON-18), DX-1 (regenerated masonry tables) and OS-B1.
- PR #244 removes OS-F5 on both binaries.
- PR #245 removes OS-F2: with `VARIABLE_STEP 0.75` and a 30 or 60 s max step, non-convergence falls from 88–98 % to 0.1 %, and routing continuity from +64 % / −8,062 % to −1.96 %, matching the small fixed-step reference (−1.93 %). OS-F1 and OS-F3 stay present, as expected: they describe fixed-step and `MAX_TRIALS` behaviour, which the limiter does not change.
- The OWA engine matches EPA on every check.

## Statuses

`check` derives a status for every finding on every ref; none is stored.

- **current**: last verified at the ref's current head.
- **carried**: the head moved, but none of the files the finding depends on changed.
- **stale**: one of those files changed since it was last verified. Re-run it.
- **unverified**: never checked on that ref.

`run` reports **present** or **absent** for each finding on each built engine.

## Using it

```bash
python scripts/swmm_upstream.py check                     # seconds; git only
python scripts/swmm_upstream.py build --workdir /tmp/sw   # about 35 min for all refs
python scripts/swmm_upstream.py run   --workdir /tmp/sw --md /tmp/sw/run.md
python scripts/swmm_upstream.py record --results /tmp/sw/results.json   # after a person reads run.md
python -m unittest tests.test_swmm_upstream -v
```

`build` needs git, CMake, Ninja and a C/C++ compiler. `run` also needs `elan` for the Lean re-check. `record` is the only thing that moves pins; commit its change in a pull request.

## Weekly automation

[`swmm-upstream-watch.yml`](swmm-upstream-watch.yml) is ready to install: a maintainer copies it to `.github/workflows/`. It runs Mondays at 11:17 UTC and on demand, posts the reports to one rolling issue labelled `swmm-upstream`, keeps results as a run artifact and never commits.

## Credits

- **Robert (Bob) Dickinson**: [SwmmXsect](https://github.com/dickinsonre/swmm5-xsect-lean), 78 Lean 4 theorems about SWMM 5.2.4 cross-section geometry, the DX findings and the engine probes used here. This watch only re-runs his work against newer engines; cite his repository at the commit pinned in `pins.json`.
- **U.S. EPA**: [EPA SWMM 5](https://github.com/USEPA/Stormwater-Management-Model).
- **Caleb Buahin and the HydroCouple contributors**: [OpenSWMM engine](https://github.com/HydroCouple/openswmm.engine).
- **Open Water Analytics and the pyswmm maintainers**: [OWA SWMM](https://github.com/pyswmm/Stormwater-Management-Model).
- AI disclosure: built and run by Claude (Anthropic) working for Scott Jeffers, with the reproducers from the FloodLean SWMM work.
