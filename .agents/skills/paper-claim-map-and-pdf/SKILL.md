---
name: paper-claim-map-and-pdf
description: Build mandatory Plain-Language Executive Summaries, line-anchored CLAIM_MAP.md, run live Crossref/arXiv DOI checks, auto-generate journal-compliant AI_DISCLOSURE.md, enforce Pre-Submission Draft co-author consent banners, render clean academic PDFs with mandatory raw-byte & URI link checks, and produce human+agent REVIEW_GUIDE.md.
---

# Paper Claim Map, Citations, AI Disclosure & PDF Packaging (Track 3)

Use this skill for **Track 3** manuscripts and technical notes. Every quantitative claim, theorem name, and citation in a draft must trace deterministically to a verified artifact before any human co-author or venue sees it.

## 0. Journal-Grade Rigor, Self-Published Default

Every paper draft keeps **full professional journal rigor** regardless of where it is published: line-anchored `CLAIM_MAP.md`, live DOI/arXiv receipts, SHA-256 raw-log receipts (`SHA256SUMS.txt`), and a cross-family referee audit with `0` Blockers/Majors. The **default venue is a self-published living technical report** (versioned repository + archival DOI). A draft **never** triggers a formal journal or arXiv/preprint submission without **explicit human + collaborator approval**.

- **Canonical upstream naming:** Before naming any upstream project, read its `CITATION.cff` verbatim and lock its canonical name and citation; describe merged PRs as contributions merged into that project ([`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md) §1).
- **`MAINTAINER-ATTRIBUTION-HOLD`:** Any number, diagnostic, or design trade-off that originated in an upstream maintainer's PR review stays held out of external journal or preprint (including arXiv) submission until the maintainer gives explicit written consent on attribution/co-authorship ([`upstream-pr-etiquette`](../upstream-pr-etiquette/SKILL.md) §1a). List every held item in `REVIEW_GUIDE.md`; `CLAIM_MAP.md` rows bound to a held item carry the tag.

## 1. Mandatory Pre-Submission Draft Header

Every manuscript draft under `papers/<slug>/manuscript.md` MUST begin with an explicit banner until every named co-author has given written consent:

```markdown
> **PRE-SUBMISSION DRAFT — CO-AUTHOR CONSENT REQUIRED**
> Do not distribute, upload to EarthArXiv/arXiv, or submit to any journal without explicit written consent from all named co-authors.
```

## 1a. Mandatory Plain-Language Executive Summary (Practitioner-First Entry)

Every Track 3 manuscript MUST include a **`## Plain-Language Executive Summary`** (250–400 words, placed immediately before `## Abstract`) written for a practicing hydraulic or civil engineer rather than a formal-methods or computer-science specialist. Formal proofs, exact arithmetic, and claim-ladder verification stay intact in the technical body — the Plain-Language Executive Summary ensures a busy practitioner can grasp the core finding on a first read without needing an LLM to translate it.

Required four-part structure:

1. **What happens in the model:** State the concrete, surprising, or actionable model behavior up front in plain units (e.g., multiple discharges at one water level, sudden jumps, oscillations, or mass-balance errors).
2. **Why it happens (intuitive physics, zero Greek symbols):** Give one intuitive physical or hydraulic picture of the mechanism without equations, proof-assistant terminology, or CS jargon (avoid untranslated `L1`/`L2`, `Picard`, `bifurcation`, `antitonicity`, `Stieltjes`, or `SLSA`).
3. **What practitioners should check or do tomorrow:** Give a concrete, plain-English screening check, guardrail, or rule of thumb (at most one simple arithmetic check instead of formal equations) and point to the technical section for details.
4. **What was tested/proved — and what was not:** State in one or two plain sentences what the math check and engine tests actually cover versus what stays out of scope (synthetic flumes vs. real models, no physical validation or P.E. seal).

Where a finding is also shared with a broader practitioner community (e.g., *The RAS Solution* or a software blog post), author a separate conversational companion post that leads with the engineering story and links back to the full technical note for proofs and reproduction artifacts.

## 2. Line-Anchored `CLAIM_MAP.md`

Create a sibling `papers/<slug>/CLAIM_MAP.md` binding every empirical number, theorem reference, and key technical claim to its exact line range in `manuscript.md` and its backing artifact SHA-256:

| Claim ID | Manuscript Lines | Claim Summary | Claim Level (`L1–L4`) | Backing Artifact & SHA-256 |
| :--- | :--- | :--- | :---: | :--- |
| `C-01` | `L42-L48` | Side-orifice `0.25*D` blend is continuous on `[0, D]` | `L1` + `L2` | `domains/swmm/spec/SHA256SUMS.txt` (`<sha256>`) |

Validate deterministically with:

```bash
python scripts/check_claim_map.py papers/<slug>
```

`check_claim_map.py` fails if any `L<a>-L<b>`, `manuscript.md:L<n>`, or `#L<n>` reference exceeds the manuscript's line count, if any `](#heading-anchor)` / `manuscript.md#heading-anchor` link is missing, if retired overclaim words appear, if the mandatory **"What Lean Does NOT Prove"** section is absent, or if the mandatory **"Plain-Language Executive Summary"** section is absent or empty.

## 3. Live Citation & DOI Verification

Verify every entry in `papers/<slug>/references.bib` against Crossref, DataCite, and arXiv:

```bash
python scripts/verify_citations.py --live papers/<slug>/references.bib
```

- Zero duplicate BibTeX keys.
- Zero `[FAIL]` (unresolved, title similarity `< 0.90`, first-author mismatch, year drift `> 1`, or retraction/withdrawal flags). Note that entries without a DOI or arXiv ID report `no-identifier` (`[NO-ID]`) and are not fetched live — verify URL-only or manual references separately.
- Confirm venue-specific caution checks (e.g., never confuse *J. Hydrologic Engineering* `HE` DOIs with *J. Hydraulic Engineering* `HY`; confirm exact journal abstract/word limits in a human browser before submission).

## 4. Auto-Generated `AI_DISCLOSURE.md` (Elsevier / AGU / ASCE / ITP 2027 Compliant)

Generate `papers/<slug>/AI_DISCLOSURE.md` (and include the venue-required declaration section in `manuscript.md` immediately before References for Elsevier, in Methods for AGU/ITP, and on submission for ASCE):

- **No AI co-authors:** Explicitly state that human authors hold full scientific and legal accountability.
- **Exact tool & role split:** Name exact tools, models, versions, developers, and role separation (e.g., Google Gemini for Lean proving/code harness; Anthropic Claude for adversarial audit, literature triage, and editorial review; Lean `v4.36.0` deterministic kernel replay).
- **Archival DOI requirement:** For AGU/Elsevier/ACM, link a permanent **Zenodo / Release DOI** (a bare GitHub URL is not archival).
- **Peer-review boundary:** Note that internal LLM refereeing is pre-submission QA only; never use GenAI during external peer review of others' manuscripts.

## 5. Dual Markdown + PDF Rendering, PDF Hygiene & Human+Agent `REVIEW_GUIDE.md`

1. Keep `manuscript.md` (clean GitHub-Flavored Markdown) as the editable source of truth.
2. Render a clean print-ready academic PDF (`manuscript.pdf`) via self-contained HTML + headless Chromium/Edge (`--headless --print-to-pdf` with clean `@page` margins, running headers/footers, vector SVG figures, and crisp typography) or LaTeX/Pandoc.
3. **Mandatory PDF Raw-Byte & URI Link Check (before hosting or sharing any PDF):**
   - **Rewrite relative Markdown links before HTML→PDF rendering:** Convert every relative Markdown link (e.g., `../domains/...`, `./CLAIM_MAP.md`) into its canonical absolute public `https://` URL before generating HTML so the browser never resolves links to local `file://` URIs.
   - **Strip browser metadata where feasible:** Remove or normalize headless-browser user-agent `/Creator` and `/Producer` strings (e.g., via PyMuPDF / `qpdf` metadata scrub) so local build-host artifacts are not embedded in the PDF dictionary.
   - **Run a deterministic PyMuPDF + raw-byte / decoded-stream inspection:** Inspect all PDF link annotations (`page.get_links()`), extracted text, PDF metadata, and decoded content streams + raw bytes to confirm:
     - **`0` `file://` URIs** (in annotations, text, or streams),
     - **`0` local drive-path strings** (Windows drive roots or local home/workspace paths),
     - **`0` raw `$` / unrendered LaTeX commands** (e.g., `\frac`, `\alpha`, `$$` leaked into prose), and
     - **`0` retired endorsement terms or internal infrastructure tokens** (remember `scripts/leak_scan.py` skips binary files containing NUL bytes, so PDF inspection is mandatory!).
4. Ship a concise `papers/<slug>/REVIEW_GUIDE.md` so both human co-authors and external agents can verify the draft in 5 minutes:
   - Link to `manuscript.pdf`, `manuscript.md`, `CLAIM_MAP.md`, `AI_DISCLOSURE.md`, `SHA256SUMS.txt`, and Tier A SLSA attestation URL.
   - One-command reproduction block (`python scripts/pre_pr_check.py --live-dois --paper papers/<slug>`).
   - Explicit checklist of open co-author decisions requiring human sign-off.
