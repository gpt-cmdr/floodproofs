# Review Guide: Side-Orifice Crown Transition Technical Note

**Draft title:** *Eliminating the Side-Orifice Crown Transition Discontinuity in EPA SWMM 5.2.4: Analytical Root Cause, Linear Fade-Out Blend, Machine-Checked Lean 4 Proof, and Empirical Verification*

**Author:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)

**Invited reviewer:** Caleb Buahin (`@cbuahin`, maintainer of OpenSWMM Engine, developed by HydroCouple), plus any coding agent he chooses to run on his behalf.

**Status Banner (`MAINTAINER-ATTRIBUTION-HOLD`):** **Review draft circulated for maintainer review; strictly held from external journal or preprint submission (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with the OpenSWMM Engine maintainer (`@cbuahin`) on attribution of `#244`/`#245` engine-side review findings and co-author consent).** The `0.25 * D` linear fade-out blend it analyses is `@cbuahin`'s proposal from `USEPA/Stormwater-Management-Model#248`, and contribution `#244` (`6113691f`, `2026-12-09`) has been merged into **OpenSWMM Engine, developed by HydroCouple** alongside companion contribution `#245` (`b0d6bb6e`). Co-authorship versus acknowledgment, attribution of engine-side review findings, and the venue are his call (Question 1 below). Declining, or asking for the note to be dropped or reshaped, is a fully acceptable answer.

| File | Purpose |
|---|---|
| [`manuscript.md`](./manuscript.md) | The Technical Note (math renders on GitHub) |
| [`CLAIM_MAP.md`](./CLAIM_MAP.md) | Every claim bound to its evidence and an honest status (Proved, Reproducible, Live-checked, Author-reported, Open) |
| [`references.bib`](./references.bib) | Bibliography |
| [`figures/`](./figures/) | Two analytical figures (SVG) and the script that regenerates them |

---

## Option A: Human review (about 20 minutes for the key parts)

1. **Read the PDF.** Download it from the link at the top of the review PR description (it is rendered from `manuscript.md`; the Markdown is the source of truth). Sections worth your time first: **2.2** (root cause and the table), **3.1** (the blend), **5.1** (the observed `-15.8%` versus instantaneous `-18.9%` distinction), **6.3** (the open items on `openswmm.engine#244`).
2. **Comment inline on GitHub.** In the review PR on `gpt-cmdr/floodlean`, open **Files changed**, click the `+` beside any line of `manuscript.md`, `CLAIM_MAP.md`, or `REVIEW_GUIDE.md`, then either write a comment or use **Add suggestion** (the box with the `±` icon) to propose replacement text. Use **Review changes** at the top to submit everything as one review. Suggested wording changes can be committed directly by the maintainers of this repository.
3. **Or reply on the issue** on `HydroCouple/openswmm.engine`; the four questions below are self-contained.

## Option B: Coding-agent review (copy and paste)

The proof pack is public and self-verifying. Three commands replay it:

```bash
# 1. Get the public repository (MIT + DCO), then check out the review PR branch.
#    papers/swmm_side_orifice_transition/ exists only on the PR branch until it merges, not on main.
git clone https://github.com/gpt-cmdr/floodlean && cd floodlean
gh pr checkout 3                     # or: git fetch origin docs/paper2-side-orifice-review && git checkout docs/paper2-side-orifice-review

# 2. Replay the 7-step gate on the SWMM domain (needs Docker, or a Linux host with elan + bubblewrap)
bash gate/runners/docker.sh --domain domains/swmm          # or: bash gate/gate.sh --domain domains/swmm
#    expected final lines:  FORMAL_TREE_SHA256_FINAL=bcb29c0254371ab8076bac250022965386d926e72d7d5527f02914d2d9b87342  then  GATE PASS

# 3. Read the frozen statements and the claim map
less domains/swmm/Challenge/T12_SwmmSideOrifice.lean   # 13 frozen theorems, no proofs here, statements only
less papers/swmm_side_orifice_transition/CLAIM_MAP.md   # claim -> evidence -> status
```

Notes for the agent:

- The gate flag is `--domain domains/swmm` (a path), not `--domain swmm`. `GATE_PARANOID=1` adds the `--paranoid` comparator pass; `GATE_UNSANDBOXED=1` is for local development only and does not produce attesting evidence. A cold Mathlib build takes a while; the public Tier A run took about 7 minutes of gate time on a GitHub-hosted runner.
- No local Lean? Skip step 2 and check the public evidence instead: the Tier A run https://github.com/gpt-cmdr/floodlean/actions/runs/48227602088 (commit `8531916`, `GATE PASS`) and the SLSA attestation https://github.com/gpt-cmdr/floodlean/attestations/78464457. To verify the attestation, download the run's `tier-a-verification-swmm` artifact and run `gh attestation verify tier-a-receipt-swmm.json -R gpt-cmdr/floodlean`.
- Cheap independent checks (stdlib Python only):
  ```bash
  python scripts/leak_scan.py                                         # expect: OK ... 0 hit(s)
  python papers/swmm_side_orifice_transition/figures/make_figures.py   # prints r_cross=0.834958, dQ(0.5)=-0.1093, dQ(0.97)=0.0404, r*=0.98142, dQ*=0.04155
  ```
- The domain tree hash is computed by `treehash()` in `gate/gate.sh`; `bcb29c02...87342` is the value in the attested run and is unchanged on `main`.

### Adversarial verification checklist for `HydroCouple/openswmm.engine#244`

The Lean proof covers the **no-flap-gate, exact-arithmetic** law only. This checklist is how an agent can attack what the proof does not cover. Please run what you can, mark the rest `NOT RUN`, and say plainly what you did not check. A failed check is a useful result; please post it.

Dimensionless law (all non-flap side orifices collapse onto it): `x = (h1 - hcrest)/Deff`, `r = (h2 - hcrest)/Deff`, `Q_blend(x, r) = Q_orif(x, r) + dQ(r) * max(0, 1 - 4(x - 1))` for `1 <= x < 1.25`, where `dQ(r) = Q_weir(1, r) - Q_orif(1, r)`.

| # | Check | How | Pass criterion |
|---|---|---|---|
| 1 | Crown continuity | Evaluate Q at `h1 = hcrown +/- 1e-9*Deff` for `r in {0.1, 0.5, 0.835, 0.97, 0.99}`, in both engines | `|jump| <= 1e-6 * Q` |
| 2 | Band-top continuity | Same at `h1 = hcrown + 0.25*Deff` | `|jump| <= 1e-6 * Q` |
| 3 | Monotone in `h1`, antitone in `h2` | Sweep `h1` over `[hcrest, hcrest + 3*Deff]` for fixed `h2`, and `h2` through crest, midpoint, crown for fixed `h1` | `Q` never falls as `h1` rises; never rises as `h2` rises (side orifices, openings >= 0.02 ft) |
| 4 | Untouched regimes | `h2 <= hcrest`, `h2 >= hcrown`, bottom orifices, no flap gate | Bit-identical to the base commit |
| 5 | Hand value | `h1 = hcrown + 0.1*Deff` (`x = 1.1`), `r = 0.97`, no flap gate: `Q/(Cd*A*sqrt(2g)*sqrt(Deff)) = sqrt(0.13) + 0.6*dQ(0.97) = 0.360555 + 0.6 * 0.040447 = 0.384823` | Both engines agree with this to float32 report precision |
| 6 | `dqdh` against finite differences | Centered difference of Q in `h1` with `eps = 1e-6*Deff` inside the band; `EXPLICIT` and non-flap | Relative error `<= 1e-6` (the prototype on SWMM 5.2.4 reached `8.5e-10`) |
| 7 | `SEMI_IMPLICIT` `dqdh` | Near `r -> 1` compare stored `dqdh` with `max(|dQ/dh1|, |dQ/dh2|)` (about 1.3 times larger at `r = 0.99`, mid-band) | Stored value `>=` both slopes |
| 8 | Legacy versus v6 parity | Same deck through legacy C and v6 C++, `EXPLICIT` and `SEMI_IMPLICIT`, side and bottom, forward and reverse, KINWAVE | Equal at float32 report precision (note: results sections only; headers differ in the version field) |
| 9 | Flap gate, free outflow | Side orifice at the crown and bottom orifice at `hCrit`, `Cd` in `{0.4, 0.65, 0.8}` | No step at the crown or at `hCrit`; monotone |
| 10 | Flap-gate weir-regime shift | Circular `D = 2 ft`, `Cd = 0.65`, free outflow, `h1 = 0.5, 1.0, 1.5, 1.9, 2.1 ft`, base versus revision | Expect `+5.71%, +7.94%, +5.85%, +3.62%, 0.00%` (Question 2); anything else is a finding |
| 11 | Small openings under `SEMI_IMPLICIT` | `RECT_CLOSED` `0.005 x 1 ft`, `r = 0.55`; and `y_open` swept from `0.005` to `0.05 ft` | Expect a `-30%` fall across the band for `y_open < 0.0111 ft` (known corner); report any other violation |
| 12 | Reverse-flow antisymmetry | `Q(h1,h2) + Q(h2,h1) = 0` | Exactly 0 |
| 13 | Benchmarks | `extran5`, `gate_control_2`, `gate_control_3` before/after | Differences originate at side orifices inside the band (they may then propagate to other links) |

**Suggested format to post back on the `#244` thread** (one comment, plain Markdown):

```
Agent review of #244 against the FloodLean T12 law (gpt-cmdr/floodlean, domains/swmm)
Engines/commits tested: <legacy sha>, <v6 sha>; platform <os/compiler>
| # | Check | Result (PASS / FAIL / NOT RUN) | Evidence (command, numbers) |
Findings (most severe first): ...
Not checked: ...
```

---

## Four questions for `@cbuahin`

1. **Co-authorship, attribution of `#244`/`#245` engine-side review findings, and venue.** The `0.25 * D` linear fade-out blend is your proposal on `USEPA#248`, and you reviewed and merged contributions `#244` (`6113691f`) and `#245` (`b0d6bb6e`) into OpenSWMM Engine, developed by HydroCouple. Under `MAINTAINER-ATTRIBUTION-HOLD`, nothing will be submitted to any journal or preprint server (including arXiv) until we align on attribution of `#244`/`#245` engine-side review findings and your co-authorship/acknowledgment preference. Would you prefer to be a **co-author**, to be **acknowledged**, or for your name to **not appear**? And which venue do you prefer after hold release: an *Environmental Modelling & Software* Technical Note, a *Journal of Hydraulic Engineering* Technical Note, or an **arXiv preprint first**?
2. **Armco flap-gate loss in the weir regime (merged in `#244`).** You suggested computing the loss from the pre-loss flow and the head above the crest (`h1 - hcrest`). The merged `#244` (`6113691f`) implementation keeps the regime-independent idea and uses a constant-K loss, because head-above-crest gives a submerged dead zone (`h1 = 3.0`, `h2 = 2.9`, `D = 2`). That substitution cuts weir-regime head loss by `7x` to `139x` across the Table 2 rows and moves flap-gated weir-regime flow by up to ~8% against SWMM 5 values, tending to zero at shallow heads (table in Section 6.3 of the manuscript; `+5.71%, +7.94%, +5.85%, +3.62%` at `h1 = 0.5, 1.0, 1.5, 1.9 ft` for a `2 ft` circular, `Cd = 0.65` case; up to `+8.1%` for bottom orifices). Please confirm whether the manuscript framing of this merged trade-off matches how you want it attributed.
3. **Scope of the note.** Should the OpenSWMM Engine (v6 C++ and `SEMI_IMPLICIT`) results (including the `y_open < 0.0111 ft` corner and `#248` follow-up context) be **expanded into this Technical Note**, or should the note **stay focused on EPA SWMM 5.2.4 plus merged `#244`**, with follow-up items left to `HydroCouple/openswmm.engine#248`?
4. **Corrections.** Please flag anything in the **historical attribution** (who found, reported, and proposed what, and when), the **canonical naming** ("OpenSWMM Engine, developed by HydroCouple"), or the **benchmark framing** (for example, the distinction between the `-15.8%` step observed in the `#248` deck and the `-18.9%` instantaneous jump at `r = 0.97`, or `@dickinsonre`'s attributed `#248` third-party corroboration) that you would phrase differently. Inline suggestions are ideal.

---

## Honest limits of this package

- The Lean statements cover **no flap gate, exact arithmetic, forward flow, fixed positive setting**. Flap gates, `FUDGE`, floating point, bottom orifices, and solver convergence are outside `L1`.
- The SWMM 5.2.4 empirical harness behind Section 5 (`L2`) is **not yet in this package**; those numbers are author-reported until it is added. `CLAIM_MAP.md` marks each such row.
- The Section 6.3 post-merge `b0d6bb6e` runs describe compiled OpenSWMM Engine, developed by HydroCouple, and `@dickinsonre`'s `#248` observations are third-party public GitHub observations not re-run by us.
- The Tier A run cited is for commit `8531916`. The `domains/swmm` tree hash is identical on current `main`; verify with the `treehash` function in `gate/gate.sh`.
- This draft was prepared with AI assistance (SWMM source forensics, Lean proof drafting, harness scripting, editing); the declaration is in the manuscript. It does not yet name the exact public model families and versions, and there is no `AI_DISCLOSURE.md` or raw-log `SHA256SUMS.txt` yet; both are listed as outstanding in the manuscript's pre-submission checklist.
- Option B above needs the PR branch checked out, because `papers/swmm_side_orifice_transition/` is not on `main` until the PR merges.
