# FloodProofs

[FloodProofs](https://floodproofs.com/) is a static site with no dependencies, no external assets and a strict content security policy.

```bash
cd site
PYTHONDONTWRITEBYTECODE=1 python -I -B build_site.py      # src/ -> dist/
PYTHONDONTWRITEBYTECODE=1 python -I -B verify_site.py     # links, policy, locked wording, forbidden text, feeds
PYTHONDONTWRITEBYTECODE=1 python -I -B ../scripts/leak_scan.py --root dist
```

Pass `--preprints-dir /path/to/floodproofs-preprints` to include submissions from the public publication index in the site. A build without that flag uses the bundled sources and works offline. The flagship page supports browser printing. Add `--paper8-pdf` to generate a PDF with a locally installed Chromium browser.

The `deploy-site` workflow builds and checks the site on changes to `site/` or `registry/` on `main`, a `preprints-updated` dispatch, or a manual run. It reuses the published flagship PDF when the manuscript, references and stylesheet match. It deploys changed files to the `site` branch, which the web host serves. The generated `dist/` directory is ignored on `main`.

For a manual deployment, the verifier can load a private deny-list using `--require-private` with `FLOODLEAN_PRIVATE_DENYLIST`. After deployment, `PYTHONDONTWRITEBYTECODE=1 python -I -B check_live.py` checks the canonical origin. Add `--check-redirects` to check the forwarding domains, or `--check-preprints` to check the public submissions repository.

## Where things are

| Change this | To update |
| :--- | :--- |
| `ITEMS`, `STATS`, `PACKS`, `PACK_METADATA`, `FACTORY_*` in `build_site.py` | The Paper Hub shelf, `/proofs` + `/proofs.json` (merged with `../domains/*/comparator.json`), `/factory` + `/factory.json` (merged with `../.agents/skills/*/SKILL.md` and `../ideas/backlog.example.jsonl`), counters, `llms.txt`, `_redirects`, and `feeds/hub.json`, together |
| `AGENT_PROMPT` in `build_site.py` | The submission prompt. Keep its submission instructions aligned with the `floodproofs-preprints` README. |
| `SOFTWARE_PROMPT` in `build_site.py` | The open-source project prompt (LLM-assisted welcome). Keep its submission instructions aligned with the `floodproofs-preprints` README. |
| `src/data/SCREENING.md` | Nothing here. Copy it from [`floodproofs-preprints`](https://github.com/gpt-cmdr/floodproofs-preprints/blob/main/SCREENING.md), which is the original. |
| `../registry/campaign_ledger.json` | Live public campaign ledger read directly by `build_site.py` |

Submitted work lives in [`floodproofs-preprints`](https://github.com/gpt-cmdr/floodproofs-preprints), not here.
