# Wiring the upstream `code-proof` agent skill into FloodProofs workflows

The `code-proof` skill ([`facebookresearch/code-proof`](https://github.com/facebookresearch/code-proof))
packages the `breeze`, `flight` and `cert` lanes and `muta-assist`. This page says where to install
it, where to run it, and how its outputs enter FloodProofs. Facts were read from the upstream
README and `skills/code-proof/SKILL.md` on 2026-12-16; re-check them before use.

## 1. Where the skill runs

| Lane | Run on | Why |
| :--- | :--- | :--- |
| `breeze` | any developer machine with bash, python3 ≥ 3.11, git, jq, and elan (v4.35.0) | minutes per run; small Lean files |
| `flight` | a Linux batch node, inside the v4.35.0 sidecar image | days–weeks; several GB per Lean process; Mathlib fetch on initial use |
| `cert` | a Linux **x86_64** batch node, inside the v4.35.0 sidecar image | upstream requires Linux x86_64, gcc, rustc |
| `muta-assist` | a Linux x86-64 batch node | upstream supports C, C++ and Python on Linux x86-64 only |

Never run `flight`, `cert`, or `muta-assist` on an interactive workstation, and never inside the L1
gate image (`leanprover/lean4:v4.36.0`): the toolchains differ (see
[`docs/L15_CODE_PROOF_LAYER.md`](../docs/L15_CODE_PROOF_LAYER.md) §3). Upstream states the skill
"has no sandbox of its own" and Lean `#eval`/macros execute code at elaboration time, so run every
lane in a container with the network off except for the documented initial `flight` fetch.

## 2. Installing the skill (upstream commands, verbatim)

| Harness | Command |
| :--- | :--- |
| Claude Code plugin | `/plugin marketplace add facebookresearch/code-proof`, then `/plugin install code-proof@code-proof` |
| Agent Skills harnesses | `npx skills add facebookresearch/code-proof` (`-g` for all projects, `-a <agent>` for one harness) |
| GitHub CLI | `gh skill install facebookresearch/code-proof code-proof` |
| Manual, from a clone | `bash install.sh` (copies into `~/.agents/skills/code-proof` and `~/.claude/skills/code-proof`) |

FloodProofs recommendation: install into the **sidecar image** from a clone checked out at the
`skill_commit` in [`PINS.toml`](PINS.toml), then run upstream
`skills/code-proof/scripts/preflight.sh --lane <lane>` inside the image. Do not install the skill
globally on a shared workstation.

## 3. Sidecar image recipe (to be built and hashed by a maintainer)

```text
base:     Linux x86_64 (ubuntu-24.04 or equivalent), network on during build only
install:  elan → leanprover/lean4:v4.35.0; gcc; rustc; go; python3 >= 3.11; jq; git; bash
fetch:    code-proof @ PINS.toml [code_proof].skill_commit
          (proofcert, leanified-hoare-logic, Mathlib, FloatLib come in at the commits that
           skills/code-proof/PINS.toml and lake-manifest.json pin)
run:      skills/code-proof/scripts/setup-pin-tools.sh; preflight.sh for breeze, flight, cert
record:   image SHA-256, `lean --version`, `gcc --version`, `rustc --version`
exclude:  lean-compcert (INRIA Non-Commercial licence) — never installed
```

## 4. Lane-to-workflow mapping

| FloodProofs stage | Lane | Agent prompt shape (upstream style) | Where results go |
| :--- | :--- | :--- | :--- |
| Stage 0 discovery (`stage0-discovery`) | `breeze` | "Use the code-proof skill in breeze lane on `<file>:<function>`" | a reproduced counterexample becomes an `IDEA-NNNN` card or a failing-first `L2` probe |
| Track 2 kernel work | `flight` (+ `muta-assist` for C/C++) | "Use the code-proof skill in flight lane on `<files>` to check `<property>`" | findings → `L2` probes; `TRUST.md` rows reviewed by a named human |
| Trust Core (`code_proof/trust_core/`) | `cert` | "Use the code-proof skill in cert lane on `code_proof/trust_core/<file>.c` to prove `<contract ids>`" | `code_proof/proofcert/<routine>/` + `BINDINGS.sha256` rows |

Upstream writes run directories under `<project>/.code-proof/<lane>/<name>/`; that path is
gitignored here. To keep a result, copy the reviewed receipt into `code_proof/proofcert/<routine>/`
(cert) or attach it to the item's evidence record, then run:

```bash
bash gate/code_proof_gate.sh --receipt .code-proof/cert/<name> --lane cert
bash gate/code_proof_gate.sh --print-hashes      # refresh BINDINGS.sha256 rows
```

## 5. Review and identity rules (unchanged from AGENTS.md)

- The cross-family rule applies: the model family that drove a `cert` proof may not be the family
  that approves its theorem **statement**. The statement needs human approval (upstream also lists
  "the statement approved by a person" in the trusted base).
- A `flight` `TRUST.md` row counts as reviewed only with "a named human, date, and evidence
  checked"; an agent review is not a human review.
- Do not paste internal paths, hostnames, or private data into prompts or receipts; run
  `python scripts/leak_scan.py` before committing any receipt.
