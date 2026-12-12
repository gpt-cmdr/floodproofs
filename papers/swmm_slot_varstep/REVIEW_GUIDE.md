# Review Guide: Preissmann-Slot Variable-Step Bypass Paper

**Draft title:** *Diagnosing and Remedying the Preissmann-Slot Variable-Step Bypass in EPA SWMM 5.2.4: Coupled Picard Spectral Analysis, Two-Branch Local Limiter, Machine-Checked Lean 4 Proof, and Empirical Verification*

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)  
**Invited reviewer:** Caleb Buahin (`@cbuahin`, maintainer of OpenSWMM Engine, developed by HydroCouple), plus any coding agent he chooses to run on his behalf.

**Status Banner (`MAINTAINER-ATTRIBUTION-HOLD`):** **Review draft circulated for maintainer review; strictly held from external journal or preprint submission (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with the OpenSWMM Engine maintainer (`@cbuahin`) on attribution of `#244`/`#245` engine-side review findings and co-author consent).** Accompanying `USEPA/Stormwater-Management-Model#247` and merged contribution `HydroCouple/openswmm.engine#245` (`swmm6_rel @ b0d6bb6e`, `2026-12-10T01:55:43Z` / `2026-12-09 20:55 EST`, reviewed & merged by `@cbuahin`, alongside `#244` at `6113691f`, into **OpenSWMM Engine, developed by HydroCouple**). Co-authorship versus acknowledgment, attribution of `#244`/`#245` engine-side review findings, manuscript scope (EPA SWMM 5.2.4 only vs. incorporating the merged OpenSWMM Engine `#245` findings), and venue are all open (Questions 1–4 below). Declining, or asking for the manuscript to be reshaped or kept narrow, is a fully acceptable answer.

| File | Purpose |
|---|---|
| [`manuscript.md`](./manuscript.md) | The Technical Paper draft (math renders on GitHub) |
| [`CLAIM_MAP.md`](./CLAIM_MAP.md) | Every claim bound to its evidence and an honest status (Proved, Reproducible, Live-checked, Author-reported, Open) |
| [`references.bib`](./references.bib) | Bibliography (42 entries) |
| [`figures/`](./figures/) | Two closed-form analytical figures (SVG) and `make_figures.py` that regenerates them |

---

## Option A: Human review (about 20 minutes for the key parts)

1. **Read the PDF.** Download the 1-click academic PDF from the link at the top of the review PR description (rendered from `manuscript.md`; the Markdown is the source of truth). Sections worth your time first: **2.3–2.4** (coupled Picard $\mu < 18$ threshold and Gershgorin local budget), **3** (two-branch `getPressureStep()` and disclosures), **4.3** ("What Lean Does NOT Prove"), **5.3 & 5.5** (surcharged weir/culvert boundedness and Bellinge/Fehraltorf trade-offs), and **6.3** (the merged `#245` `swmm6_rel @ b0d6bb6e` summary, fresh public urban drainage example enrichment, and remaining open follow-up items in `#249`).
2. **Comment inline on GitHub.** In the review PR on `gpt-cmdr/floodlean`, open **Files changed**, click the `+` beside any line of `manuscript.md`, `CLAIM_MAP.md`, or `REVIEW_GUIDE.md`, then either write a comment or use **Add suggestion** (the box with the `±` icon) to propose replacement text. Use **Review changes** at the top to submit everything as one review.
3. **Or reply on the follow-up issue** on `HydroCouple/openswmm.engine`; the four questions below are self-contained.

## Option B: Coding-agent review (copy and paste)

The `T13` Lean 4 proof pack is public and self-verifying. Three commands replay it:

```bash
# 1. Get the public repository (MIT + DCO), then check out the review PR branch.
#    papers/swmm_slot_varstep/ exists only on the PR branch until it merges, not on main.
git clone https://github.com/gpt-cmdr/floodlean && cd floodlean
gh pr checkout 4           # or: git fetch origin docs/paper3-slot-varstep-review && git checkout docs/paper3-slot-varstep-review

# 2. Replay the 7-step paranoid gate on the SWMM domain (Linux with elan + bubblewrap, or Docker)
GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm     # or: bash gate/runners/docker.sh --domain domains/swmm
#    expected final lines:  FORMAL_TREE_SHA256_FINAL=bcb29c0254371ab8076bac250022965386d926e72d7d5527f02914d2d9b87342  then  GATE PASS

# 3. Read the 16 frozen T13 statements and the claim map
less domains/swmm/Challenge/T13_SwmmSlotVarstep.lean        # 16 frozen theorems, statements only (no proofs)
less papers/swmm_slot_varstep/CLAIM_MAP.md                  # claim -> evidence -> status
```

Notes for the agent:

- The gate flag is `--domain domains/swmm` (a path), not `--domain swmm`. `GATE_PARANOID=1` runs `lake comparator --paranoid` inside `bubblewrap`; `GATE_UNSANDBOXED=1` is for local development only and does not produce attesting evidence.
- No local Lean? Skip step 2 and inspect the public Tier A runs and SLSA Build Provenance attestations directly:
  - Run `48227602088` (commit `8531916`, `GATE PASS`): https://github.com/gpt-cmdr/floodlean/actions/runs/48227602088 · Attestation: https://github.com/gpt-cmdr/floodlean/attestations/78464457
  - Run `48363088023` (commit `8fd7a5e`, `GATE PASS`): https://github.com/gpt-cmdr/floodlean/actions/runs/48363088023 · Attestation: https://github.com/gpt-cmdr/floodlean/attestations/78796992
  - To verify either attestation locally, download its `tier-a-verification-swmm` artifact and run `gh attestation verify tier-a-receipt-swmm.json -R gpt-cmdr/floodlean`.
- Cheap independent checks (Python 3 standard library only):
  ```bash
  python scripts/pre_pr_check.py --paper papers/swmm_slot_varstep     # leak_scan + DCO + claim_map + offline citations
  python papers/swmm_slot_varstep/figures/make_figures.py             # prints mu_crit(0.5)=18.0, Cr_chain(inf)=2.1213, max_two_branch_ratio=1.000000
  ```
- The domain tree hash is computed by `treehash()` in `gate/gate.sh`; `bcb29c0254371ab8076bac250022965386d926e72d7d5527f02914d2d9b87342` matches both attested runs and is unchanged on `main`.

### Adversarial verification checklist for `HydroCouple/openswmm.engine#245`

The Lean `T13` proof covers the **frozen-coefficient linearized `EXPLICIT` Picard pass ($\omega = 1/2$) on the surcharged subset $S$** in exact real/complex arithmetic only. This checklist targets what `L1` does **not** cover — especially the OpenSWMM Engine (v6) extensions reviewed by `@cbuahin` on `#245`. Please run what you can, mark the rest `NOT RUN`, and report any failure plainly.

Core linearized laws: $\mu_{\text{crit}}(\omega) = 2((2-\omega)/\omega)^2$ ($= 18$ at $\omega = 1/2$, $= 6$ for unrelaxed links/inlets with $\omega_Q = 1, \omega_y = 1/2$); local nodal budget $\Delta t \cdot (d_{\text{cond}}(\Delta t) + d_{\text{reg}}) \le \frac{1}{2}\mu_{\text{target}} A_i$ ($= 4.5 A_i$ in EPA SWMM `v3` at $\mu \le 9$; $= 5.0 A_i$ in the `#245` revision at $\mu_{\text{target}} = 10.0$).

| # | Check | How | Pass criterion |
|---|---|---|---|
| 1 | 3-pipe `#247` `EXPLICIT` `SLOT` (30 s & 60 s) | Run legacy C and v6 C++ on the 3-pipe deck (`VS = 0.75`, `MAX_TRIALS = 8`) | NC drops from `88–98%` to `<= 0.5%`, legacy/v6 parity, `, pressure)` printed in `Time-Step Critical Elements` |
| 2 | `SEMI_IMPLICIT` exclusion (30 s & 60 s) | Run 3-pipe deck and `InletTest` under `SLOT` + `SEMI_IMPLICIT` | Limiter does not engage (`avg_dt ~= 30 s` on 3-pipe 30 s, `Time-Step Critical Elements: None`); confirm 60 s returns to base (`-10.08%` cont, `99.72%` NC — open follow-up) |
| 3 | Physical-chamber exclusion (`storageArea > 0`) | Run 3-pipe deck with `storageArea = 10 m^2` (`MAX_TRIALS 30`, `HEAD_TOLERANCE 1e-6`) at 30 s in legacy C and v6 C++ | Both engines converge un-throttled (`avg_dt ~= 29.96 s`, `+0.000%` continuity, exact parity) |
| 4 | Decoupled stiffness target (`5.0 * area`, `mu_target = 10.0`) | Sweep `VS in {0.50, 0.75, 1.00, 2.00}` and `n in {0.01, 0.03, 0.10}` on 3-pipe `EXPLICIT` `SLOT` | Pressure-limited `avg_dt` is invariant to `CourantFactor` (`~17.18 s` at `n = 0.01`), `NC < 0.5%` across all roughnesses |
| 5 | Regulator `sumdqdhReg` unscaled behavior | Run submerged orifice, surcharged weir, and inlet-controlled culvert at `60 s`, `VS = 0.75` | Zero rim blow-up, `|cont| <= 1.5%`; orifice converges cleanly; honestly record weir/culvert NC under non-smooth switching |
| 6 | Submerged street inlets (`3.0x` unrelaxed weight) | Run `InletTest` (5 s, true 30 s) and `Example7-Inlets` (true 30 s, `SLOT`, `EXPLICIT`) in legacy & v6; verify `.rpt` shows `Routing Time Step 30.00 sec` | `InletTest 30 s` NC drops from `~25%` to `< 0.5%`; `Example7-Inlets` NC drops from `~11.8%` to `< 5%`; legacy/v6 parity |
| 7 | 2D / split exchange conductance | Run `TwoDimensionalCouplingConductanceEngages` (vary coupling area `0.05 -> 4.0 m^2` on surcharged `SLOT` coupled pan) | Larger coupling area tightens `avg_dt`, emits `, pressure)`, maintains `0%` NC and near-zero 2D continuity error |
| 8 | `TPA` (`EXPLICIT` & `SEMI_IMPLICIT`) | Run 3-pipe `TPA` (30 s & 60 s, both modes, default `MinRouteStep = 0.5 s`; plus 30 s `EXPLICIT` `TPA` at `MINIMUM_STEP = 5 s` and `10 s`), `Example7-Inlets` `TPA`, and `test_engine_tpa_continuity` | `SEMI_IMPLICIT` `TPA` converges (`~1.7–2%` NC, `|cont| < 0.2%`, `phi`-fade fixed); on `EXPLICIT` `TPA`, confirm `#250` (`+6.22%` at `MinRouteStep = 0.5 s` is the pre-existing `t = 0` startup spike, whereas on the `30 s` `TPA` case `MINIMUM_STEP = 5 s` (`-0.039%`) and `10 s` (`-0.026%`) close EXPLICIT `TPA`) |
| 9 | Hydraulic checkpoint v9 & v3–v8 restore | Save and restore mid-run (`rebuildPressureStepState`, version `8 -> 9`, `PRESSURE_CRIT_STATE`) and load v3–v8 checkpoints | Exact step-by-step continuation parity; v3–v8 files restore cleanly with pressure-critical counter zeroed |
| 10 | Untouched regimes (`EXTRAN` & unsurcharged `SLOT`) | Run `EXTRAN` and below-crown `SLOT` decks | Bit-identical `.out` and `.rpt` relative to base commit |
| 11 | Separation of fixed-5 s `SLOT` $t = 0$ offset (cf. `#225`) | Run fixed-5 s 3-pipe deck under `EXTRAN`, `TPA`, `SLOT`, `DYNAMIC_SLOT` (surcharged and dry start) | Surcharged start: `EXTRAN` (`~0.00%`) and `TPA` (`~-0.02%`) close while `SLOT` (`-1.93%`) / `DYNAMIC_SLOT` (`-3.54%`) retain a pre-existing $t = 0$ offset; dry start recorded for all four (`-2.13%`, `+0.84%`, `+2.96%`, `+0.17%`). Looks related to `#225` / `CON-18`, not yet independently bisected on this deck. |

**Suggested format to post back on the `#245` thread** (one comment, plain Markdown):

```
Agent review of #245 against the FloodLean T13 law (gpt-cmdr/floodlean, domains/swmm)
Engines/commits tested: <legacy sha>, <v6 sha>; platform <os/compiler>
| # | Check | Result (PASS / FAIL / NOT RUN) | Evidence (command, numbers) |
Findings (most severe first): ...
Not checked: ...
```

---

## Four questions for `@cbuahin`

1. **Co-authorship, attribution of `#244`/`#245` engine-side review findings, and venue.** You independently verified the linearized $\mu = 18$ threshold on `#245` and surfaced the `SEMI_IMPLICIT`, chamber, decoupled-budget, street-inlet/2D, `TPA`, fixed-5 s `SLOT` storage-accounting, and `#250` `MinRouteStep` startup interactions in OpenSWMM Engine, developed by HydroCouple. Under `MAINTAINER-ATTRIBUTION-HOLD`, nothing will be submitted to any journal or preprint server (including arXiv) until we align on attribution of `#244`/`#245` engine-side review findings and your co-authorship/acknowledgment preference. Would you prefer to be a **co-author**, to be **acknowledged**, or for your name to **not appear**? And which venue do you prefer after hold release: *Environmental Modelling & Software*, *Journal of Hydraulic Engineering*, or an **arXiv preprint first**?
2. **Scope of Paper 3 (SWMM 5.2.4 vs. OpenSWMM Engine `#245`).** Should this manuscript **stay focused on EPA SWMM 5.2.4 + the frozen `T13` Lean suite** (with merged contribution `#245` summarized in Section 6.3), or should we **expand both the manuscript and a companion Lean extension** to cover OpenSWMM Engine's decoupled stiffness target (`5.0 * area`, $\mu_{\text{target}} = 10.0$), `SEMI_IMPLICIT` unconditional linear stability ($\rho \le 0.71$), unrelaxed street-inlet weighting ($3\times$), and `TPA`?
3. **Framing of `#249`/`#250` (`EXPLICIT` `TPA` `MinRouteStep` startup spike).** Following your trace on `#250` (showing the `+6.22%` EXPLICIT `TPA` residual is a pre-existing `MinRouteStep = 0.5 s` startup spike at `t = 0`, while on the `30 s` `TPA` case `MINIMUM_STEP = 5 s` (`-0.039%`) and `10 s` (`-0.026%`) close EXPLICIT `TPA`) and `@dickinsonre`'s step-2 jump observation, please confirm whether our Section 4.3 and Section 6.3 wording accurately separates `#250` from `#245`.
4. **Corrections to framing, canonical naming, or caveats.** Please flag anything in the **canonical naming** ("OpenSWMM Engine, developed by HydroCouple") or **empirical framing** (the surcharged weir/culvert bounded-but-non-converged dynamics, the mixed Bellinge/Fehraltorf stress-check trade-offs, the open `SEMI_IMPLICIT` 60 s regression to base, or the separation of the fixed-5 s `SLOT` $t = 0$ offset from `#247`/`#245`) that you would phrase differently. Inline suggestions on the PR are ideal.

---

## Honest limits of this package

- The Lean `T13` theorems cover the **frozen-coefficient linearized `EXPLICIT` link-then-node pass ($\omega = 1/2$) on the surcharged subset $S$** in exact real/complex arithmetic. Unrelaxed pumps ($\mu_{\text{crit}} = 6$), finite `MaxTrials`, non-smooth weir/culvert switching, mixed surcharged/unsurcharged coupling, `MinRouteStep` overrides (including `#250`'s `t = 0` startup spike), floating-point rounding, and OpenSWMM Engine (v6) extensions (`SEMI_IMPLICIT`, `TPA`, street inlets, 2D coupling) are outside `L1`.
- The EPA SWMM 5.2.4 empirical harness behind Section 5 (`dynwave_v3.patch`, `run_pr247_v3_suite.py`, synthetic decks, bisection scripts) is **not yet in this package**; those `L2` numbers are author-reported until it is added. `CLAIM_MAP.md` marks each such row explicitly.
- Section 6.3 records the **merged** contribution `#245` commit (`b0d6bb6e`, `2026-12-10T01:55:43Z` / `2026-12-09 20:55 EST`, reviewed & merged by `@cbuahin`, alongside `#244` at `6113691f`), `#249`/`#250` scope clarifications, a fresh `L2` public urban drainage example enrichment executed on compiled OpenSWMM Engine (`b0d6bb6e`), and remaining open follow-up items tracked in `#249`. They are cleanly separated from the frozen EPA SWMM 5.2.4 `L1`/`L2` results in Sections 2–5.
- The public Tier A runs (`48227602088` on `8531916` and `48363088023` on `8fd7a5e`) share the exact `domains/swmm` tree hash `bcb29c0254371ab8076bac250022965386d926e72d7d5527f02914d2d9b87342`, unchanged on current `main`.
- This draft was prepared with AI assistance (SWMM source forensics, Lean proof drafting, harness scripting, editing); `AI_DISCLOSURE.md` (naming exact public model families/versions) and raw-log `SHA256SUMS.txt` are listed as outstanding in Section 6.4's pre-submission checklist.
- Option B above needs the PR branch checked out, because `papers/swmm_slot_varstep/` is not on `main` until the PR merges.
