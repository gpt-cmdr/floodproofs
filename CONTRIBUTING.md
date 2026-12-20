# Contributing to FloodProofs

Thank you for contributing to **FloodProofs** (formerly **FloodLean**; hosted at [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs) and [floodproofs.com](https://floodproofs.com) (formerly `floodlean.com`))! We welcome hydraulicians, hydrologists, numerical analysts, solver maintainers, and formal-methods engineers. All participation is governed by our [Code of Conduct](CODE_OF_CONDUCT.md); report security or sandbox issues privately per [`SECURITY.md`](SECURITY.md).

> To post a paper, stand-alone Lean proof, software project, or negative result, use [floodproofs.com/submit](https://floodproofs.com/submit) and [`floodproofs-preprints`](https://github.com/gpt-cmdr/floodproofs-preprints). This repository hosts the framework and full proof packs.

## Quick Path by Contribution Track (FloodProofs v2.2)

Not every contribution needs Lean 4 proofs or a manuscript. Pick the lightest track that matches your change (see [`AGENTS.md`](AGENTS.md) §2):

| Track | Scope | Required Local Gate | Explicitly NOT Required |
| :--- | :--- | :--- | :--- |
| **Track 1 — Engineering / Docs / CI** | Scripts, skills, docs, tests, bug fixes, or performance work without formal-proof claims | `python -I -B scripts/pre_pr_check.py --root . --base origin/main` + `python -I -B -m unittest discover -s tests` + DCO `Signed-off-by:` | **Zero Lean gate. Zero paper gate.** |
| **Track 2 — Verified Fix / Invariant (`L1` + `L2`)** | New or updated theorems under `domains/<name>/` backed by compiled-engine differential probes | Track 1 checks + `GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>` + fresh-context cross-family review receipt (schema 2) | Paper manuscript |
| **Track 3 — Manuscript / Technical Note** | Human-gated pre-submission paper drafts under `papers/<slug>/` | Track 2 checks (if formal proofs claimed) + `CLAIM_MAP.md` + `--live-dois` + clean PDF scan + co-author consent banner | — |

---

## 1. License & DCO (Zero CLA Required)

- **License:** MIT ([`LICENSE`](LICENSE)).
- **Developer Certificate of Origin (DCO):** Every commit MUST include a `Signed-off-by:` line (`git commit -s`), certifying that you have the right to submit the contribution under the MIT license.
- **No CLA:** FloodProofs requires no Contributor License Agreement.
- CI automatically enforces DCO sign-off on every pull request.

---

## 2. Human vs. Agent Commit Identity Policy

To preserve clear provenance and peer-review integrity:

- **Separate identities:** Human maintainers and AI coding assistants MUST use distinct git author/committer identities.
- **Human sign-off:** Final releases, permanent Zenodo archival tags, and formal `owner-decision` approvals MUST be signed by a human maintainer using a GPG-signed git tag with a personal key that automated agents cannot access.
- **AI disclosure:** Any PR or manuscript drafted or verified with AI assistance must include a concise AI-use disclosure naming the tool/workflow role.

---

## 3. Public Terminology & Scope Discipline

FloodProofs follows **ASME VVUQ 1-2022** and **Oberkampf & Roy (2010)** terminology with **NASA-STD-7009B** credibility framing: `L1` is formal model-level evidence that supports code verification; `L2` compiled-engine differential tests are code-verification evidence proper; neither is solution verification or validation:

- Use **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** together with the **`L1–L4` Claim Ladder** (`L1 Model-Proved`, `L2 Oracle-Tested`, `L3 Trace-Replayed`, `L4 Float-Verified`).
- Never claim regulatory approval, PE sealing, physical validation, or broad solver guarantees beyond the exact mechanized hypotheses.
- Lean is the reference proof system, not the only one: other proof assistants and verification tools are welcome with a complete Proof-System Declaration and Intake Review ([`docs/PROOF_SYSTEMS.md`](docs/PROOF_SYSTEMS.md)).
- Every theorem PR and manuscript MUST include an explicit **"What the Proof Does NOT Prove"** table naming the proof system (the legacy heading **"What Lean Does NOT Prove"** is still accepted). For Lean work:

| Aspect | Covered by `L1` Lean Proof? | Required Companion Evidence |
| :--- | :---: | :--- |
| IEEE-754 floating-point rounding / cancellation | No | `L2` compiled-engine tests or `L4` machine-checked float bounds |
| Cut-off tolerances & floor clamps (`FUDGE`, `MinRouteStep`, etc.) | No (outside modeled branch) | Explicit `caveat` + boundary unit tests |
| Unmodeled engine branches & nonlinear outer loops | No | Stage 2 Blind Back-Translation diff against engine source |
| Convergence on real-world drainage / river networks | No | Stage 4 empirical `ledger.json` (including negative results) |
| Physical validation or regulatory acceptance | No | Validation is outside code verification (ASME VVUQ 1-2022) |

---

## 4. Stage 0–7 Contribution Workflow

All contributions follow [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md):

1. **Stage 0–1 (Discovery & Falsification):** Provide a minimal reproducer or exact-rational falsifier before writing Lean proofs.
2. **Stage 2 (Spec Freeze):** Author `Spec/`, `Challenge/`, and mandatory `Witness/` non-vacuity proofs. Obtain an independent Blind Back-Translation Audit from a reviewer/model family different from the spec author.
3. **Stage 3 (Proof — `L1`):** Prove every frozen theorem in `Proof/` with zero `sorry`, zero banned constructs, standard 3 axioms (`propext`, `Quot.sound`, `Classical.choice`), and pass `GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>`.
4. **Stage 4 (Engine Parity — `L2`/`L3`):** Test against the compiled upstream engine across all active code paths, record all runs (including unfavorable rows) in `ledger.json`, and run adversarial review on every touched file.
5. **Stage 5–7 (Claims, Attestation & Submission):** Keep `python -I -B scripts/pre_pr_check.py --root . --base origin/main`, `python -I -B scripts/validate_registry.py --strict-docs`, `python -I -B scripts/leak_scan.py --root .`, and `python -I -B -m unittest discover -s tests` green. Public releases require a **Tier A** GitHub Actions run (`verify-domain.yml`) with SLSA provenance attestation.

---

## 5. Adding a New Domain Pack Without Breaking Other Domains

FloodProofs isolates every solver domain under `domains/<name>/` so that modifying or freezing one domain **never** alters another domain's `FORMAL_TREE_SHA256`:

1. Create `domains/<name>/` with its own:
   - `lean-toolchain` (pinned to `leanprover/lean4:v4.36.0`)
   - `lakefile.toml` and `lake-manifest.json` (Lean library name e.g. `FloodLean<Name>`, retained as the package prefix across frozen and new domain packs)
   - `FloodLean<Name>/Spec/*.lean` (definitions only — frozen)
   - `Challenge/*.lean` + `Challenge.lean` (theorem signatures with `sorry` — frozen)
   - `FloodLean<Name>/Proof/*.lean` + `FloodLean<Name>/Witness/*.lean` + `Solution.lean`
   - `comparator.json` (exact frozen theorem list + permitted axioms)
   - `spec/headline.txt` (theorem, hypothesis bundle, non-vacuity witness triples)
   - `spec/SHA256SUMS.txt` (LF-normalized SHA-256 sums of every frozen file)
   - `README.md` (claim ladder + *"What Lean Does NOT Prove"* table)
2. Never place domain files under `gate/` or share mutable code across domain directories. `gate/gate.sh --domain domains/<name>` hashes **only** `domains/<name>/` (excluding `.lake/`, `build/`, and logs).
3. Register the domain's theorem items under `registry/items/thm-<name>-<slug>.json` with `"lean": {"domain": "domains/<name>", "module": "...", "declarations": [...]}`.
4. Run locally and via CI:
   ```bash
   python scripts/validate_registry.py --strict-docs
   python scripts/leak_scan.py
   python -m pytest tests/test_pipeline.py -v
   bash gate/runners/docker.sh --domain domains/<name>
   ```

---

## 6. Local Site Profiles (Layer 2)

Never commit internal hostnames, private IP addresses (RFC 1918 or `100.64/10`), local drive paths, credentials, or private account identifiers. Keep all site-specific compute/model preferences in a gitignored `.floodlean.site.toml` copied from [`.floodlean.site.toml.example`](.floodlean.site.toml.example).
