# Editorial Articles (`site/src/articles/`)

Drop any Markdown file `<slug>.md` in this directory with the key-value header below and push to `main`. `site/build_site.py` automatically renders:

- `/articles` (index with featured hero + interactive category filters),
- `/articles/<slug>.html` (long-form reader with epistemic scope rail and anchored receipt cards),
- the 3-card *"From the Editorial Desk"* strip on `/`,
- `/feeds/articles.xml` (RSS 2.0),
- `editorial_articles` in `/feeds/hub.json` (explicitly marked `editorial: true`, separate from receipt-bound Paper Hub `items`), and
- the `## Editorial articles` section of `/llms.txt` and `/sitemap.xml`.

## Required Header Fields

```markdown
---
slug: my-article-slug
title: Concise Article Title
category: editorial
date: 2026-12-11
read_minutes: 5
summary: One-to-two sentence summary shown on cards, RSS, and meta tags.
---
```

## Optional Header Fields

- `featured: true` — pins the article into the lead hero block on `/articles` (if omitted, the newest published article leads).
- `status: draft` — keeps the file out of `site/dist`, RSS, and `sitemap.xml` until switched to `published` (default).
- `badge: LAUNCH DISPATCH` — optional secondary monospace pill (e.g., `L1-CODE`, `C1–C8`).
- `author: ...` — optional; defaults to `FloodProofs.com`. External contributors may use their real name, a handle, or `Anonymous` (same credit rules as preprints).
- `orcid: <your-orcid>` and `affiliation: ...` — both optional; shown in the article byline only when provided.
- `pull_quote: ...` — optional highlighted serif pull-quote rendered cleanly inside the reader.
- `anchored: href | Title | Subtitle | tone ; ...` — semicolon-separated links to receipt-bound FloodProofs pages (`tone`: `ok`, `refute`, `info`, `hold`, `human`), rendered in the sidebar rail and featured box.

Allowed categories: `editorial` (Editorial), `field` (Field Notes), `explainer` (Explainer), `dispatch` (Release Dispatch).

> **Epistemic boundary:** Articles are human editorial commentary, never Lean theorems or peer review. Anchor concrete numeric claims to frozen artifacts in `domains/`, `ledger.html`, or `papers/`.
