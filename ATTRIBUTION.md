# Attribution, Intellectual Lineage & Standards

**FloodProofs v2.2** (formerly **FloodLean**; repository at [`gpt-cmdr/floodproofs`](https://github.com/gpt-cmdr/floodproofs), portal at [floodproofs.com](https://floodproofs.com) (formerly `floodlean.com`)) is created and maintained by **William M. Katzenmeyer, P.E., C.F.M.** (`@gpt-cmdr`, [ORCID 0009-0009-3288-8204](https://orcid.org/0009-0009-3288-8204), CLB Engineering Corporation; [clbengineering.com/llm-forward](https://clbengineering.com/llm-forward)) as part of his **"LLM Forward Civil Engineering"** methodology (open-source generalizable APIs, exposed engineering complexity under statutory responsible charge, and formal verification of hydraulic software). This document records our intellectual lineage so external researchers and their agents can trace, audit, cite, and remix every component honestly.

---

## 1. Multi-Model Verification Paradigm

FloodProofs is designed around **complementary multi-model mixtures** paired with **cross-family adversarial separation** and **deterministic machine verifiers**:

- **Google Gemini:** Default reference model family for high-throughput implementation, Lean 4 theorem proving, large C/C++/Rust/Python builds, differential probe harnesses, and systems integration.
- **Anthropic Claude:** Default reference model family for fresh-context adversarial refereeing, Stage 0 prior-art triage, literature synthesis, and clear scientific writing.
- **Deterministic Machine Arbiters (Non-LLM):** Lean `v4.36.0` multi-checker validation (official kernel via `leanchecker`, plus the external checkers `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` run by `lake comparator --paranoid`) inside `bubblewrap` + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential tests, and live Crossref/DataCite/arXiv APIs.

**Operationalizing "a country of geniuses in a datacenter":** Drawing inspiration from Dario Amodei's essay *Machines of Loving Grace* ("a country of geniuses in a datacenter"), FloodProofs adopts its own open-science reading of that idea: rather than treating a single LLM as an oracle, it splits labor across complementary model families (`Builder Family A != Referee Family B`) and grounds every claim in non-negotiable deterministic kernels. Contributors can swap providers freely in `.floodlean.site.toml` as long as family independence and machine-checked gates stay intact.

---

## 2. Engineering V&V, Regulatory & Publishing Standards

| Standard / Policy | Role in FloodProofs |
| :--- | :--- |
| **ASME VVUQ 1-2022** (*Verification, Validation, and Uncertainty Quantification Terminology in Computational Modeling and Simulation*) | Terminology anchor for *code verification*, *solution verification*, and *validation*. FloodProofs's `L1` rung is formal model-level evidence that supports code verification; `L2` compiled-engine differential tests are code-verification evidence proper. *(Scope wording pending a human read of the standard's scope clause.)* |
| **W. L. Oberkampf & C. J. Roy (2010)**, *Verification and Validation in Scientific Computing*, Cambridge University Press | Code verification as evidence about the code (order-of-accuracy and exact-solution testing), separated from solution verification and validation. Grounds why an exact-arithmetic model proof (`L1`) needs `L2` tests against the compiled engine. |
| **ASME V&V 20-2009 (R2021)** | CFD and heat-transfer standard for quantifying *validation* uncertainty, which treats code and solution verification as prerequisites. Cited only where validation or solution accuracy is discussed, never as the anchor for `L1`. |
| **NASA-STD-7009B** (approved 2024-03-05) | Defines credibility factors (Verification vs. Validation vs. Technical Review independence) and explicit warning rules when assumptions or limits are unmet. |
| **Elsevier, AGU, ASCE & ITP 2027 Policies** | Ground our `AI_DISCLOSURE.md` structure (no AI co-authors; explicit tool/model/version/developer disclosure in Methods; ban on GenAI in external peer review) and archival requirements (**permanent Zenodo / release DOI** rather than bare GitHub links). |
| **Developer Certificate of Origin (DCO 1.1)** | Zero-CLA open contribution governance (`git commit -s`), with strict separation between human maintainer identities and AI coding assistants. |

---

## 3. Formal Methods & Software Provenance Foundations

- **Lean 4 (`v4.36.0`) & Multi-Checker Replay:** Lean 4 core (`leanchecker`, `lean4export`, `lake comparator`), the external checkers distributed with Lean (`leanchecker-paranoid`, `nanoda` / `nanoda_lib`, `lean4lean`, `con-leche`, `con-ron`; diversity varies — the `lean4lean` README notes it derives from the C++ kernel), and Lean `v4.36.0`'s `Init.Data.Float.Model`.
- **Sandboxing & Cryptographic Provenance:** Linux `bubblewrap` (`bwrap --unshare-all`), **SLSA Build Provenance** (`actions/attest-build-provenance`, Sigstore OIDC transparency logs), and per-domain LF-normalized SHA-256 tree hashing.
- **Verified Numerical & Compiler Prior Art:**
  - **CompCert** — end-to-end verified compilation discipline and explicit specification-vs-implementation trust boundaries.
  - **Flocq** — foundational machine-checked formalization of IEEE-754 floating-point arithmetic.
  - **Alive2** — bounded translation validation and automated counterexample-first bug hunting for compiler transformations.
  - **`FloatLib`** (`arXiv:2609.19352`) — Lean 4 floating-point reasoning building blocks relevant to `L4` (`Float-Verified`) error bounds.
  - **Browne et al.** (*Proving LLM-Generated GPU Kernels Correct and Safe: Floating-Point Verification in Lean and VerCors*, `arXiv:2610.24548`) — Lean and VerCors floating-point kernel verification methodology informing trustworthy proof-pipeline design.

---

## 3a. 2025–2026 AI-Assisted Discovery & Verification Methodology (v2.2)

FloodProofs v2.2's Stage 0 and review discipline adapts process lessons that the following works document publicly. Citing them records public facts about their methods; it does **not** imply their authors' or organizations' review, endorsement, or collaboration. The hydraulic control catalog (`C1–C8`), review-lane partition (`R-A`…`R-F`, `R-0`), and saturation thresholds are FloodProofs engineering adaptations.

- **Alpöge & Furman**, *More than two thirds of the zeta zeros are simple and on the critical line*, `arXiv:2608.13637` (2026) — App. B describes the AI-assisted discovery process (epistemic contract, shared control objects with a "proves-too-much" test, naming the first unjustified step, blind failure-mode reviewers, statement-alone reproof, stopping at loop saturation); App. A describes the Lean formalization and its Mathlib-only comparator restatement. Informs U1–U4 and U7.
- **Lean FRO & Mathlib Initiative**, [joint statement on the Lean verification of the Riemann Hypothesis](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) (21 Nov 2026) — four verification criteria, two independent statement comparisons, multi-checker validation on an inert export. Informs the Tier A⁺ documented target (U5).
- **Xena Project**, [*"…and the proof is checked in Lean"*](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/) (12 Nov 2026) — the four questions (statement match, compilation, statement-vs-proof comparison, kernel-bug robustness). Informs Tier A⁺ criteria 1–4.
- **Lean Language Reference** ([*Lake `comparator`*](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) & [*Validating a Lean Proof*](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)) and [**Lean Kernel Arena README**](https://github.com/leanprover/lean-kernel-arena) — `--paranoid` checker set, export-based checking, command-level exit codes (Lake), and per-checker tri-state outcomes (`0` accept / `1` reject / `2` declined, Kernel Arena). Informs the corrected checker-diversity wording and tri-state outcomes.
- **Harmonic**, *Aristotle: IMO-level Automated Theorem Proving*, `arXiv:2510.01346` (2025) — negation transitions for disproof and a two-cause lemma-revision rule. Informs the `R-0` negation attempt and the disprove-first budget.
- **Georgiev, Gómez-Serrano, Tao & Wagner**, *Mathematical Exploration and Discovery at Scale*, `arXiv:2511.02864` (2025) — the documented "cheating phenomenon" against automated evaluators and a commitment to report all attempted problems. Informs U6 (evaluator-gaming guardrails) and U8 (Campaign Ledger).
- **Feng et al. (Google DeepMind)**, *Towards Autonomous Mathematics Research*, `arXiv:2602.10177`, and *Aletheia tackles FirstProof autonomously*, `arXiv:2602.21201` (2026) — Generator–Verifier–Reviser loop, a published failure census, each of the two Aletheia agents (using natural-language verification) having at least one false positive in the FirstProof best-of-2 run, and disclosed best-of-N selection effects. Informs the "NL verification is a triage signal, never a gate" rule and U8.
- **Sean Welleck & CMU L3 Lab**, [*Lean for Machine Learning Researchers*](https://youtu.be/kV598ytepMI) (CMU tutorial, Dec 9, 2026; [slides PDF](https://wellecks.com/data/welleck2026_lean_tutorial.pdf), [repository](https://github.com/wellecks/lean-tutorial)) and **Zheng, Liu, Zhao, …, Chen & Welleck**, *ReuF2F: Benchmarking Coding Agents on Formalized Undergraduate Research Problems* (`arXiv:2610.27046`, 2026; [`Leanimum-agent`](https://github.com/cmu-l3/Leanimum-agent)), alongside CMU L3 Lab's [`LeanHammer`](https://cmu-l3.github.io/lean-hammer/) and [`LLMlean`](https://github.com/cmu-l3/llmlean) — two-turn statement-first stop workflow before proving, explicit separation between checking a formal statement vs. validating an informal prose argument or proof path, either-direction (`proof` or `refutation` / `*_neg`) comparator resolution, and the three-tier proof-automation framing (`grind` → premise-selection/tactic helpers → coding agents). Informs `lean-formalize-and-gate` (Rules 6 and 10, §2a, and `"What Lean Does NOT Prove"`), the `what-lean-does-and-does-not-prove` explainer, and `/factory.json`'s statement-first Lean prompt.

---

## 3b. Hydraulic Engineering Lineage: `HEC-Commander` (2023–2024) → `ras-commander`

- **[`gpt-cmdr/HEC-Commander`](https://github.com/gpt-cmdr/HEC-Commander) (MIT):** Nine-essay public blog series (2023–2024) by William M. Katzenmeyer, P.E., C.F.M. (with additional component contributors credited per that repository's `README.md`) establishing early empirical and conceptual foundations for *LLM Forward Civil Engineering* and `ras-commander`:
  - Single-run core-count benchmarking (*Benchmarking Is All You Need*, Essay 7, 22 machine configurations) empirically underlies `ras-commander`'s per-plan `num_cores` guidance (efficiency peaking around 2 cores; single-run wall time around 8 cores, with hyperthreading disabled). The later argument favoring headless command-line execution over `HECRASController` comes from `ras-commander` documentation rather than the 2024 essays.
  - Conceptual precursors to generalizable automation tooling, Courant-governed mesh/timestep discipline, run-level parallelism ("Avoiding The Bitter Lesson in HEC-RAS Modeling", Essay 9), GHCND-vs-DSS gridded precipitation validation (`DSS-Commander/GHNCD_Comparison_Tool`), and documenting practitioner workarounds (Essays 3–9; HEC-sourced methods such as pilot-channel terrain modification are credited to USACE HEC documentation).
- **Bare-metal RustGIS loop (`AGENTS.md` §3a):** Defined through CLB Engineering Corporation's `ras-commander` native Rust engine and `terrio` contribution workflow (profiling CPU/Memory/I/O, validating parity against GDAL/RASMapper, and upstreaming general improvements).

---

## 4. Acknowledgments and Open-Source Inspiration

Naming a person or project here acknowledges public work and inspiration; it does not imply their review, endorsement, or collaboration.

- **Caleb Buahin (`@cbuahin`, [`HydroCouple/openswmm.engine`](https://github.com/HydroCouple/openswmm.engine)):** Publicly confirmed the SWMM side-orifice crown-transition defect on [`USEPA/Stormwater-Management-Model#248`](https://github.com/USEPA/Stormwater-Management-Model/issues/248), proposed the `0.25*D` fade-out blend formula there, and submitted a detailed public review on [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244) highlighting legacy-C / v6-C++ parity and edge-case coverage, which directly informed FloodProofs's `domains/swmm` proofs and `empirical-diff-probe` checklist.
- **Scott Jeffers (`@scott-jeffers`, [`scott-jeffers/benchmark1d2d`](https://github.com/scott-jeffers/benchmark1d2d)):** Publishes open 1D/2D hydraulic verification and validation benchmarks and structured evidence reporting that inspired FloodProofs's `domains/benchmark1d2d/` pilot stub and explicit `L1`/`L2` evidence separation.
- **Bob Dickinson (`@dickinsonre`, [`dickinsonre/swmm5-xsect-lean`](https://github.com/dickinsonre/swmm5-xsect-lean)):** Published an independent Lean 4 formalization of EPA SWMM cross-section geometry; FloodProofs cites this public repository in Stage 0 prior-art checks as concurrent open-source formalization work on SWMM hydraulics.
- **Qiusheng Wu (`@giswqs`, [`opengeos/terrio`](https://github.com/opengeos/terrio)) & Kyle Walker ([`walkerke/freestiler`](https://github.com/walkerke/freestiler)):** Maintain open geospatial Rust/Python tooling (`terrio`, `wasm32`, vector tiling, and benchmark suites) that directly enabled native Rust geospatial workflows in `ras-commander` and inspired FloodProofs's **Track 1 decoupling rule** and bare-metal profiling loop.
- **Bram Cohen (`@bramcohen`):** Originated the four Lean proof-engineering principles FloodProofs follows: **Modularize, Memoize, Program, Derive**. The maintainers confirmed the attribution on 2026-12-18. It is credited as a personal communication until a public written source is linked (see [`docs/L15_CODE_PROOF_LAYER.md`](docs/L15_CODE_PROOF_LAYER.md) §7).

---

## 5. Dual Licensing & Reuse

- **Code, Scripts, Lean Proofs & Agent Skills:** Licensed under the **MIT License** ([`LICENSE`](LICENSE)).
- **Methodology, Guides & Documentation:** Licensed under **Creative Commons Attribution 4.0 International (CC-BY-4.0)** ([`LICENSE-DOCS`](LICENSE-DOCS)).
- **Pre-Submission Manuscripts (`papers/`):** Drafts remain explicitly marked **"Pre-Submission Draft — Co-Author Consent Required"** until all named human co-authors approve publication or preprint posting.
