# Wide-Funnel Idea Backlog (`ideas/`)

This directory holds the portable example schema and adopter guide for **FloodProofs v2.2** wide-funnel idea capture, automated harvesting, and optimistic parallel churn ([`scripts/idea_backlog.py`](../scripts/idea_backlog.py) + Skills 8–10 under [`.agents/skills/`](../.agents/skills/)).

> **Core Principle:** **Real practical progress is the goal; a paper is an optional byproduct.** Capture hunches in 30 seconds with zero ceremony, test them fast against adversarial controls `C1–C8`, route survivors through a fresh-context cross-family referee, and record **every** `dropped` idea with explicit denominators so negative results never vanish.

---

## 1. Keeping a Private Local Backlog vs. a Public Backlog

- **Tracked template:** [`ideas/backlog.example.jsonl`](backlog.example.jsonl) is tracked in git and demonstrates three realistic flood-science candidates (`track1_fix`, `track2_benchmark`, `track3_lean_paper`) plus one honest `dropped` item recording its `C2 -> FALSELY-CLEARED` refutation and funnel denominator.
- **Private local backlog (recommended for raw unvetted hunches):** Store your working backlog outside tracked commits using either:
  1. An untracked path excluded locally via `.git/info/exclude` (for example adding `.floodproofs.ideas.jsonl` and `ideas/backlog.jsonl` to `.git/info/exclude` — note `ideas/backlog.jsonl` is not ignored by root `.gitignore` yet, so add it locally before `git add ideas/`), pointed to with `export FLOODPROOFS_IDEAS_FILE=.floodproofs.ideas.jsonl` (or `--file .floodproofs.ideas.jsonl`), or
  2. A private workspace repository managed by the same stdlib CLI.
- **Public community intake:** Contributors and collaborating agents can submit public ideas through [`.github/ISSUE_TEMPLATE/idea_intake.yml`](../.github/ISSUE_TEMPLATE/idea_intake.yml) (`idea-intake` label) or export curated `"public": true` items into `floodlean-wanted/1` format (`wanted.json`, with `{schema, note, wanted:[{id:"W01", title, type, lean, why, answer, ...}]}`).

---

## 2. Quick CLI Reference (`scripts/idea_backlog.py`)

Always run under isolated, zero-bytecode Python (`PYTHONDONTWRITEBYTECODE=1 python -I -B`):

```bash
# 1. Validate the tracked example backlog
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py validate ideas/backlog.example.jsonl

# 2. Capture a 30-second hunch (Skill 8: idea-intake; private by default)
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py add \
  --file .floodproofs.ideas.jsonl \
  --title "Side-orifice crown transition jump at h = D" \
  --target-repo "HydroCouple/openswmm.engine" \
  --hypothesis "Conjecture: submerged side-orifice discharge jumps across h = D under rising surcharge." \
  --rough-falsifier "Exact-rational sweep across [D-1e-6, D+1e-6] + compiled binary check against C4, C5, C8." \
  --track track1_fix --roi 5 --falsifiability 5 --effort 2 \
  --mission-lane open-hydraulics-solver --controls C4,C5,C8

# 3. Rank top ready ideas by priority_score = (roi_score * falsifiability_score) / effort_score
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py rank --file .floodproofs.ideas.jsonl --limit 5

# 4. Transition status (intake -> triaging -> active -> shipped) or fast-kill with mandatory --reason
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py transition IDEA-0001 --to triaging --file .floodproofs.ideas.jsonl
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py drop IDEA-0001 \
  --file .floodproofs.ideas.jsonl \
  --control "C4 -> FALSELY-CLEARED" \
  --reason "Refuted by exact-rational sweep on unmodified upstream main (1 dropped of 1 probed)."

# 5. Inspect funnel conversion & DROP-rate denominators
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py stats .floodproofs.ideas.jsonl

# 6. Export public-flagged open ideas to floodlean-wanted/1 JSON
#    (best-effort pattern + optional --denylist / $FLOODPROOFS_LEAK_DENYLIST check; human review required before publishing)
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/idea_backlog.py export-wanted \
  ideas/backlog.example.jsonl --output /tmp/wanted.json
```

---

## 3. Record Schema & Lifecycle Rules

Every JSONL line is a single UTF-8 JSON object validated by `scripts/idea_backlog.py validate`:

| Field | Type / Constraint | Purpose |
| :--- | :--- | :--- |
| `id` | `IDEA-NNNN` (unique) | Monotonic identifier assigned by `add`. |
| `title` | Non-empty string | Short 1-line summary. |
| `target_repo` | Non-empty string | Upstream or local `owner/repo` target. |
| `hypothesis` | Non-empty string | Testable 1-sentence observation or conjecture (`HYPOTHESIS` until verified). |
| `rough_falsifier` | Non-empty string | Failing-first probe, exact-rational check, or `C1–C8` control test. |
| `estimated_track` | `track1_fix` \| `track2_benchmark` \| `track3_lean_paper` | Initial routing estimate (Filter 1 / Filter 2). |
| `roi_score` | Integer `1..5` | Practical engineering or scientific value (`5` = highest). |
| `falsifiability_score` | Integer `1..5` | Speed and sharpness of decisive falsification (`5` = minutes-scale check). |
| `effort_score` | Integer `1..5` | Implementation/proof cost (`1` = easiest `< 0.5d`, `5` = multi-week). |
| `status` | `intake` → `triaging` → `active` → `shipped` \| `dropped` | Enforced forward lifecycle; `dropped` **always** requires `drop_reason`. |
| `source` | Non-empty string | Origin (`manual-observation`, `benchmark-anomaly`, `funnel-harvester`, `github-issue`, etc.). |
| `created_at` | ISO-8601 UTC string | Creation timestamp (`YYYY-MM-DDTHH:MM:SSZ`). |
| `mission_lane` | Non-empty string | `[mission]` lane from `.floodlean.site.toml` (`core`, `adjacent`, or named lane). |
| `public` | Boolean (default `false`) | Only `"public": true` open records export via `export-wanted` after passing best-effort leak/deny-list checks (human review still required before publishing). |
| `drop_reason` | String (mandatory on `dropped`) | Exact refutation / low-ROI failure mode and campaign denominator note. |

---

## 4. Living Re-Assessment & Dead-End Register (`reassessment_register.example.json`)

**Discovery is never done — it only pauses to formalize.** Alongside the wide-funnel `IDEA-NNNN` backlog, [`ideas/reassessment_register.example.json`](reassessment_register.example.json) provides the Layer 1 template (`floodproofs-reassessment-register/1`) for capturing the **mechanism**, **assumptions tested**, **`evidence_checkpoint`**, and **`reopen_triggers`** behind both promoted checkpoints and dropped paths:

- **`finalized_kill`:** Mechanism and counterexample confirmed; stays closed unless a documented `reopen_triggers` condition fires.
- **`reopened`:** A new win, roofline shift, or frozen theorem invalidated an assumption behind a prior dead end; re-enters Phase 01/02 with a concretely distinct approach and fresh verification gates.
- **`promoted`:** Cleared the Phase 04 Formalization Checkpoint (frozen Lean 4 pack, `L1.5` trust core, or verified `L2` artifact) and generated `next_frontier_hypotheses` for the next discovery cycle.

See [`docs/ITERATIVE_DISCOVERY_SPIRAL.md`](../docs/ITERATIVE_DISCOVERY_SPIRAL.md) for the complete 6-phase spiral specification and Markdown/JSON templates.
