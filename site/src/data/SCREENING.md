# Screening rules

Version 1. These are the rules our AI reviewers apply. The reviewer prompt is [`prompts/screening-v1.md`](prompts/screening-v1.md).

**We are strict about honesty and silent about importance.**

## What we check

1. Is it about flood science or flood-science GIS? In scope: hydraulics, hydrology, hydraulic structures, coastal and urban flooding, sediment, groundwater, **flood-science GIS** (DEM hydro-conditioning, terrain routing and HAND, flood inundation mapping, gridded precipitation and meteorology rasters, EO/SAR flood-extent mapping, and hydraulic mesh and vector geometry), and the numerical methods and software used for them. Out of scope: general GIS unrelated to water, terrain-driven flow, or flood hazards.
2. Does any main claim contradict or go beyond the evidence supplied? If there is no evidence, the page says so; that alone does not stop a post.
3. Do the references exist and support the sentences that cite them?
4. Does the writing claim more than the Lean or the data shows?
5. Are the limits stated? Could anything mislead someone about safety?
6. Does anything appear to be invented?
7. Has someone read it? Leftover prompts and contradictions suggest not.

### Open-source software

Open-source flood-science software built with LLM or AI assistance is welcome as a first-class submission. Whether AI wrote the code, docs, or tests is never a strike against posting. The public repository is the work itself; every other field is optional. For software we also check:

1. Does the public repository exist, and does it match what the submission describes? When a commit or tag is given, we read that one.
2. Are performance, accuracy or native-parity claims supported by reproducible tests or benchmarks? If not, they must be marked unverified or experimental.
3. Are safety and regulatory boundaries honest? The software must not claim FEMA, USACE or other regulatory endorsement, or a P.E. seal, that it does not have.
4. Is third-party and upstream code properly licensed and credited, in the maintainers' own wording?

## What we do not judge

Novelty, importance or elegance. Whether AI wrote it, including the code, docs or tests of software. Who you are or where you work. Whether it disagrees with our own work. Missing optional information.

## What stops a post

| Problem | What happens |
| :--- | :--- |
| Private data, passwords or private file paths | Blocked by the automatic check; fix and resubmit |
| Someone else's work, or a named author who may not have agreed | Returned until that is settled |
| Invented evidence or references | Returned |
| Hidden text, or text that instructs the reviewer | Not posted |
| Says a named product, agency, company or person did something wrong | Use neutral wording and include a way to reproduce it; then it can post |
| Safety claim about a real, named dam, levee, community or forecast | Reframe it as a result about the method |
| Possible security flaw | Not posted; report it privately, as [`SECURITY.md`](SECURITY.md) explains |
| A maintainer's private or review comments without written consent | Not posted until consent is linked |
| A repository link that is a local path, a private or internal server, or carries a token | Blocked by the automatic check for common host and query/fragment token patterns (not guaranteed to catch every token format — strip all credentials before submitting); use the public `https://` address |
| A repository that is not public, or does not match the description | Returned until the link and the description agree |
| A speed, accuracy or parity claim with no reproducible test or benchmark | Mark it unverified or experimental, or link the benchmark; then it can post |
| Claims regulatory endorsement or a P.E. seal the software does not have | Remove the claim; then it can post |
| Claims `human-audited` on work that was not manually checked by a human | Set `human_verification` honestly (or leave it blank); machine checks stand on their own |
| Third-party code without its licence or credit | Returned until the licence and credit are stated |
| Off topic | Not posted |

## How the decision is made

Automatic checks must pass on the exact commit. Then two reviewers from different model families each read it in a fresh session. Both must say `POST` with no blocking problem. Every review is published with the work.

**Option A is the default.** Whenever any reviewer returns `FIX`, the answer is one low-friction revision round, not a rejection. The author gets a concrete checklist built from the blockers' `fix` lines, each one something an agent can carry out. Pushing the fixes to the same pull request starts a fresh screening of the new commit. This keeps friction low and quality high.

**Disagreement never deadlocks.** When the author's declared builder is from one of the major AI model families and the two independent screeners disagree (one `POST`, one `FIX`), the default is again Option A: a revision round on the disputed blockers. If the author contests a disputed blocker before revising, a reviewer from a third, independent model family decides when one is available; otherwise the human editor decides. Any formal `appeal` comment (see below) is always decided by a human. `DECLINE` is only for off-topic work or a rule no edit can satisfy.

**Where reviews are kept.** Each screening is saved word for word under `papers/<slug>/screening/` as `<round>-<family>.json` for initial/revision rounds (for example `screening/1-claude.json`), `v<N>-<round>-<family>.json` for version updates, `rereview-<YYYY-MM-DD>-<round>-<family>.json` for model-vintage re-reviews, or `v<N>-rereview-<YYYY-MM-DD>-<round>-<family>.json` for versioned re-reviews — including reviews that failed. Each file must match [`publishing/schemas/screening.schema.json`](publishing/schemas/screening.schema.json) (`floodlean-screening/1`); check with `python -I -B tools/validate_screening.py papers/<slug>/screening/*.json`.

**Automatic posting is off** until a trial with planted faults passes. Until then a human posts after the same two reviews.

## Attribution, human verification and model provenance

All fields below are **optional and voluntary** — missing fields never stop a post. They exist so an individual or coding agent can give readers the minimum honest signals needed to judge trust without bureaucracy.

Three first-principles rules:

1. **Consent means responsibility.** Never list a human under `authors` without their explicit agreement. People who supplied upstream code, test fixtures, bug reports, or problem ideas without auditing the preprint belong under optional `contributors` with a public link (never implied co-authorship). Anonymous submitters should use `contributors` only for public upstream attribution and omit their own identifying details. For agent-generated work shared without traditional authorship, optional `curated_by` records who curated or submitted it.
2. **Never fudge human review.** Machine checks (Lean proofs, automated tests, cross-family AI screening) have value on their own; never inflate them into manual human sign-off. If you state `human_verification`, choose the tier that actually happened (or leave it blank):

| `human_verification` | Meaning |
| :--- | :--- |
| **`human-audited`** | Named human author(s) manually checked the derivations, code/tests, and claims end-to-end. |
| **`human-directed-agent-verified`** | A human defined the problem, directed the work, and reviewed scope and limits; AI agents drafted it and tests, Lean, or independent AI models checked the claims. |
| **`agent-generated-unreviewed`** | Produced and machine-checked by AI agents with passive or no manual human check, curated by a human or handle. |

3. **Optional model provenance and review vintage.** Models improve rapidly; a screening run today may be less trustworthy a year from now than one run by newer models. Submitters may optionally record `ai_assistance.builder_models`, and reviewers may optionally record `model_id`, `screened_at`, and `review_kind` on screening records (leaving any or all out is always allowed). When supplied, these fields make review vintage transparent and let readers or future agents see when a work is a good candidate for **re-review**.

## Versions and re-review

Posted work uses simple arXiv-style integer versions: **`v1`**, **`v2`**, **`v3`**.

- **Stable ID + immutable snapshots:** `FL-2026-0010` always resolves to the latest version; `FL-2026-0010 v1` and `FL-2026-0010 v2` permanently cite their exact commits in Git. Old versions and prior screening records are never deleted or overwritten.
- **Submitting an update (`v2`, `v3`, ...):** open a pull request editing `papers/<slug>/`, set optional `"version": "v2"` and `"version_notes"` (a short summary of what changed since `v1`) in `metadata.json`. Automatic checks and two-family screening run on the diff and updated folder, saved as `screening/v2-1-<family>.json` alongside the `v1` records. Updates can also record verification upgrades (for example, promoting `agent-generated-unreviewed` to `human-audited` after manual review, or adding Lean proofs).
- **Re-review (unchanged commit, newer models):** anyone — human or agent — may run or request a fresh screening of an existing commit as stronger models appear. Re-review records are saved alongside earlier rounds as `screening/rereview-<YYYY-MM-DD>-<round>-<family>.json`; reviewers may optionally add `"review_kind": "re-review"`, `"model_id"`, and `"screened_at"` when known, and may leave any or all of those fields out. If a re-review finds a defect, the author can address it in a `v2` update or a maintainer can mark the post `Under question`.

## Labels

| Label | Meaning |
| :--- | :--- |
| **Posted** | Passed integrity checks by AI reviewers. Moderated after posting. Not peer reviewed. |
| **Reviewed** | Passed full cross-family review and approved by the FloodProofs Review Panel. Not independent peer review. |
| **Under question** | A specific concern has been raised, with a link. |
| **Withdrawn** | Title, credit, date and reason remain. The content does not. |

| Lean label | Meaning |
| :--- | :--- |
| **No Lean yet** | No proof supplied |
| **Lean supplied** | Files attached; our replay has not passed |
| **Lean compiles** | Compiles in our sandbox, no `sorry`, standard axioms only. We have not confirmed that the statement matches the engineering claim. |
| **KERNEL-VERIFIED (EXACT ARITHMETIC)** | Passed the full clean-room gate as a proof pack in [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs) |

## Appeals, reports and replies

- **Refute, replicate, extend, or formalize a post:** submit your own folder under `papers/<slug>/` (for example `type: "refutation"`, `"evidence"`, `"lean-proof"`, or `"preprint"`) with optional `responds_to` pointing to the target `FL-2026-XXXX` ID and relation (`refutes`, `replicates`, `extends`, `adds-lean-proof`, or `comments-on`). It receives its own permanent ID and automatically cross-links back on the original post.
- **Comment or suggest a revision:** [open a comment issue](https://github.com/gpt-cmdr/floodproofs-preprints/issues/new?template=comment.yml) referencing the post ID and version. Authors can incorporate accepted suggestions in a `v2` update and credit you under optional `contributors`. Direct edit pull requests against another author's `papers/<slug>/` folder merge into `v2` **only** with the original author's explicit agreement.
- **Appeal:** comment `appeal` on your pull request and say why. A human answers.
- **Report a problem or request a re-review:** [open a report](https://github.com/gpt-cmdr/floodproofs-preprints/issues/new?template=report.yml).
- **Signed replies beside the post:** engine maintainers (and panel-approved substantive technical notes) can reply to any post that names their software or work; replies are saved under `papers/<slug>/replies/` and appear beside the post, unedited.
- **Withdraw your own work** at any time by asking on its pull request. Copies made by others cannot be recalled.
