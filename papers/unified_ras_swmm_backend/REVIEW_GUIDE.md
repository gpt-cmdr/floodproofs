# Review Guide: Unified, Formally Verified Semi-Implicit Backend (Vision and Architecture Paper)

**Draft title:** *Toward a Unified, Formally Verified Semi-Implicit Computational Backend for Combined River–Overland (HEC-RAS) and Urban Stormwater (SWMM) Modeling*

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)

**Status Banner (`MAINTAINER-ATTRIBUTION-HOLD`):** **Review draft circulated for maintainer review; strictly held from external journal or preprint submission (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with the OpenSWMM Engine maintainer (`@cbuahin`) on attribution of `#244`/`#245` engine-side review findings and co-author consent).**

**What this is.** A review draft circulated for maintainer review of a conceptual vision and architecture paper, illustrated by a worked 1D/2D urban coupling example grounded in compiled runs of OpenSWMM Engine, developed by HydroCouple (`HydroCouple/openswmm.engine`, `swmm6_rel @ b0d6bb6e`), on public EPA/OpenSWMM Engine example decks (`L2`). It reports no new Lean proofs and no HEC-RAS GPU speed-up figures. It proposes a research agenda and says, claim by claim, what is public today and what is only proposed. Strictly held under `MAINTAINER-ATTRIBUTION-HOLD` (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with `@cbuahin` and co-author consent). Declining to review, asking for narrower scope, or disagreeing with the framing are all fully acceptable responses. No named person, project, or vendor is assumed to have reviewed, endorsed, or agreed to anything in the draft.

| File | Purpose |
|---|---|
| [`manuscript.md`](./manuscript.md) | The paper (Markdown source of truth; math renders on GitHub) |
| [`CLAIM_MAP.md`](./CLAIM_MAP.md) | Every claim bound to its evidence and an honest status |
| [`references.bib`](./references.bib) | 70 entries, each cited in the text, each live-checked on 2026-12-09/10; every web source carries an `accessed` date |
| [`PRIOR_ART_AND_VERIFIED_REFS.md`](./PRIOR_ART_AND_VERIFIED_REFS.md) | Drafting-time verification log: what was read, what was not, and the items not to be cited (see its provenance note) |
| [`figures/`](./figures/) | Three vector figures and `make_figures.py`, which regenerates them |
| [`rendered/`](./rendered/) | `build_html.py` (offline math, HTML, PDF), `sync_references.py` (reference list and 1:1 key check), `audit_pdf.py` (PDF hygiene audit) |

---

## Option A: Human review (about 25 minutes for the key parts)

1. **Read Sections 1.2–1.3 and Table 2 (Section 3.3).** Is the statement of the open gap fair? In particular, check that nothing credits this agenda with something HEC-RAS 6.6+, OpenSWMM Engine (v6), a commercial engine, or the academic literature already does.
2. **Read Section 4.4–4.6.** The stiffness lens $\mu$ and the lagged-versus-implicit algebra are elementary and derived in the text, including the secant-versus-tangent distinction for a square-root rating. Is the algebra right? Is the falsification protocol for the C3 hypothesis fair?
3. **Read Section 5.4–5.5.** Does the "What Lean Does NOT Prove" table state the boundary honestly? Is the `T10` lesson described fairly, including that its cause is a hypothesis?
4. **Read Section 6.1–6.3.** Do the status table and the four milestone gates match what you see in the public repositories today?
5. **Comment** inline on the review pull request (the `+` beside any line of `manuscript.md`, `CLAIM_MAP.md`, or this file), or reply on a linked issue.

## Option B: Coding-agent review (copy and paste)

All commands run from this package directory. Standard-library Python 3, plus `markdown` and `PyMuPDF`, Node.js, and Microsoft Edge for the PDF step. Run Python as `python -I -B` (the scripts also set `sys.dont_write_bytecode`) so that no `__pycache__` or `.pyc` file, which would embed this machine's absolute path, is written into the package; `.gitignore` excludes them and `sync_references.py --check` fails if any exist.

```bash
# 1. Bibliography: every cited key is in references.bib and every bib key is cited (70 and 70); no note or access date is dropped
python -I -B rendered/sync_references.py --check

# 2. Claim map: every anchor and line reference resolves, and the mandatory table exists
#    (script from the FloodLean framework repository, scripts/check_claim_map.py)
python -I -B <path-to-floodlean>/scripts/check_claim_map.py .

# 3. Figures: regenerate; the script fails if any two labels overlap or a label leaves its box, and it re-derives the Section 4.4 numbers
python -I -B figures/make_figures.py

# 4. PDF: rebuild and audit (page count, raw dollar signs, local-file URIs, residual TeX, forbidden tokens)
python -I -B rendered/build_html.py && python -I -B rendered/audit_pdf.py

# 5. Public hygiene scan (script from the FloodLean framework repository, scripts/leak_scan.py)
python -I -B <path-to-floodlean>/scripts/leak_scan.py --root .
find . -name __pycache__ -o -name '*.pyc'   # expect no output
```

Check the public repository states that Section 6.1 and `CLAIM_MAP.md` (rows C-ARCH-03, C-STATUS-01 to C-STATUS-04) rely on. They were read on 2026-12-09 and may have changed:

```bash
gh pr list -R gpt-cmdr/ras-commander-fast-unsteady --state all --limit 60     # expect #19-#31 open (none targeting main), #18 merged
gh pr list -R gpt-cmdr/floodlean --state open                                  # expect #3 and #4 among the open PRs
gh pr view 244 -R HydroCouple/openswmm.engine --json state,reviews                # expect MERGED (into swmm6_rel, commit 6113691f, 2026-12-09)
gh pr view 245 -R HydroCouple/openswmm.engine --json state,reviews                # expect MERGED (into swmm6_rel, commit b0d6bb6e, 2026-12-10T01:55:43Z)
gh issue view 248 -R HydroCouple/openswmm.engine --json state                  # expect OPEN (also 249 and 250)
```

For the evidence ledger, count the `status` field of `equivalence/evidence.json` in a clone of `gpt-cmdr/ras-commander-fast-unsteady` (expect 73 rows: 60 `exact`, 1 `near`, 12 `refused`; of the 60 `exact` rows, 47 are 1D finite-difference, 6 1D finite-volume, 7 with a 2D area, and 12 are author-modified derivatives).

Notes for the agent:

- Every external statement should trace to a key in `references.bib`. Entries marked as vendor, README, preprint, or title-only are characterized only as far as their abstract or title goes. Flag any sentence that goes further.
- The USACE 6.5 2D manual sentence about culverts is quoted exactly and is described as consistent with, but not establishing, a lagged exchange; the manuscript notes it is absent from the 7.0 page. Confirm the quotation against the cited page and the version difference.
- Do not treat the `T10` explanation in Section 5.5 as a result: three candidate causes are listed, none is established, and the discriminating check has not been run.
- `L1`–`L4` always means the FloodLean claim ladder; parity tiers are `P1`–`P3`.

---

## Questions for reviewers

1. **Framing.** Is the paper's central claim (an open, auditable backend with strict parity, formal invariants, and GPU scalability, rather than a new integrated solver) honest and useful? Is anything over-claimed or missing?
2. **Prior art.** Are there existing open backends serving both HEC-RAS-style and SWMM-style systems, or GPU semi-implicit solvers with legacy parity, that the paper should credit? The search behind Table 1 was not exhaustive, and absence is not proof.
3. **HEC-RAS coupling.** Public HEC-RAS pipe documentation does not say whether the pipe–surface exchange is iterated inside the global matrix. If you know, please say so with a public source; the paper deliberately makes no claim.
4. **The stiffness lens.** Does $\mu$ organize the three evidence streams usefully? Where does it fail (for example, regime switching that has nothing to do with lag)?
5. **The $T10$ lesson.** Which of the three candidate causes (dry-cell lift, start-of-step `raise_to_inverts`, or unsafeguarded partial-grid path) is most plausible, and how would you test and separate them?
6. **Roadmap.** Are the four exit gates falsifiable and sufficient? What would you add or remove?
7. **Venue.** The article types at the candidate journals are unverified (their instructions could not be read automatically). Which venue, if any, fits a vision paper of this kind?

## Known limitations of this draft

- No new Lean proofs and no HEC-RAS GPU speed-up numbers; GPU and IMEX results are deliberately withheld pending wide HEC-RAS CPU parity. Section 4.5.1's worked example is a focused compiled `L2` illustration on public EPA/OpenSWMM Engine decks (`openswmm.engine @ b0d6bb6e`), not a comprehensive engine benchmark.
- Paywalled coupling papers were characterized from abstracts or titles only. Vendor and README statements are the sources' own claims.
- The compiled-engine evidence in the cited SWMM drafts is author-reported and not yet independently replayed.
- The culvert Jacobian observations are hypotheses from source reading, not compiled reproductions.
- No archival DOI exists yet for the drafts or repositories.
- Funding and competing-interest statements are to be completed before submission.
